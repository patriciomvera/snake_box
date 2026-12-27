import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s27957 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309929) (lf 90117) (lf 90117)) (node (lf 1564833) (lf 123156577386536) (lf 1564833) (lf 1564833)) (node (lf 53331750412305) (lf 111057654505546) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007157) (lf 1099008063799459948) (lf 2007157) (lf 2007157))) (node (node (lf 92918464454791) (lf 107214061338670) (lf 92918464454791) (lf 92918464454791)) (node (lf 12550791339) (lf 8264979114614571089974) (lf 12550791339) (lf 12550791339)) (node (lf 67626206978123) (lf 93467883945996) (lf 67626206978123) (lf 67626206978123)) (lf 9298289549712696230074)) (node (node (lf 10035389081661512728584) (lf 1008885487811067920) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416630952) (lf 131956025983066) (lf 12416630952) (lf 12416630952)) (node (lf 843877) (lf 97867675353126) (lf 843877) (lf 843877)) (lf 1056865)) (node (node (lf 1261025489527685140) (lf 16912449560) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 98531217821735768226848834) (lf 945837291984273428) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 115462009143366) (lf 16040943787) (lf 16040943787)) (lf 3424567))) (node (node (node (lf 873778601320824964) (lf 3252619) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 270361) (lf 9297996778346138517550) (lf 270361) (lf 270361)) (node (lf 131956429430928) (lf 7674512142180183867400) (lf 131956429430928) (lf 131956429430928)) (node (lf 138555110105330) (lf 8117459212916736180292) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 10403029131) (lf 117660831105096) (lf 10403029131) (lf 10403029131)) (node (lf 129754989936780) (lf 138550948364346) (lf 129754989936780) (lf 129754989936780)) (node (lf 9224371956933029609626) (lf 91269397528596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 139105067180221)) (node (node (lf 1812111379) (lf 138548129792016) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150620029098) (lf 8855446081551400173658) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1089999768121016514) (lf 103365502009386) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3350935)) (node (node (lf 14698111115) (lf 85766739230748) (lf 14698111115) (lf 14698111115)) (node (lf 57729796874311) (lf 1507423) (lf 57729796874311) (lf 57729796874311)) (node (lf 16980517101) (lf 14093713490) (lf 16980517101) (lf 16980517101)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3441023) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1135007169977434164) (lf 1368103) (lf 1368103)) (node (lf 1089990970752647314) (lf 9127657480) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577650871) (lf 9002947965552190685254) (lf 16577650871) (lf 16577650871))) (node (node (lf 1206980094371930116) (lf 117660831105108) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 63225878454323) (lf 113255335444552) (lf 63225878454323) (lf 63225878454323)) (node (lf 12839492374438441861148) (lf 828760197903564820) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 9335178535360133824700)) (node (node (lf 15944596496403) (lf 1134999473395925016) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980091067) (lf 936823495659749384) (lf 16980091067) (lf 16980091067)) (node (lf 7986815079) (lf 120958225186866) (lf 7986815079) (lf 7986815079)) (lf 3293461)) (node (node (lf 86322065875085) (lf 1134992876326420508) (lf 86322065875085) (lf 86322065875085)) (node (lf 129206509461643) (lf 16376127604) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 909830491170488380) (lf 16040714415) (lf 16040714415)) (lf 3440975))) (node (node (node (lf 7305658333200028598407) (lf 1597464) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035923583082487942) (lf 14362001460) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14430134471) (lf 7748515291257270468616) (lf 14430134471) (lf 14430134471)) (lf 1153058410315284664)) (node (node (lf 9731956875) (lf 79170474541072) (lf 9731956875) (lf 9731956875)) (node (lf 11363716799950764785684) (lf 119860592590926) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1843423) (lf 882786897804951572) (lf 1843423) (lf 1843423)) (lf 2056431)) (node (node (lf 85771907383428) (lf 1135007169977434136) (lf 85771907383428) (lf 85771907383428)) (node (lf 1614019) (lf 882782499154460684) (lf 1614019) (lf 1614019)) (node (lf 66528037642281) (lf 111063291478076) (lf 66528037642281) (lf 66528037642281)) (lf 3162407)) (node (node (lf 8117414157133615939732) (lf 95668786282536) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 114912858267791) (lf 891820484734795844) (lf 114912858267791) (lf 114912858267791)) (node (lf 140753663525072) (lf 108864000032838) (lf 140753663525072) (lf 140753663525072)) (lf 3178845)))) (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 1564827) (lf 1008898681950863400) (lf 1564827) (lf 1564827)) (node (lf 62127843385361) (lf 115455701016658) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867093) (lf 8117450201319434911804) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 92368171745412) (lf 1597492) (lf 92368171745412) (lf 92368171745412)) (node (lf 15772115115) (lf 1008906378532159542) (lf 15772115115) (lf 15772115115)) (node (lf 138003542139091) (lf 107761535320076) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366109)) (node (node (lf 88520417976457) (lf 837748701165731856) (lf 88520417976457) (lf 88520417976457)) (node (lf 33539064487979) (lf 136354475212896) (lf 33539064487979) (lf 33539064487979)) (node (lf 942187) (lf 108862791794726) (lf 942187) (lf 942187)) (lf 17249018097)) (node (node (lf 1269787) (lf 119852807913496) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1098983322371915796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 134153707094086) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 794657) (lf 1008901980485648430) (lf 794657) (lf 794657)) (node (lf 102158438020456222141603906) (lf 9002677715489687502856) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023543) (lf 936856481612562500) (lf 2023543) (lf 2023543))) (node (node (lf 13624270987) (lf 138551552344136) (lf 13624270987) (lf 13624270987)) (node (lf 1360147563759878158) (lf 8265105217603160948794) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 68725987057755) (lf 97866467393556) (lf 68725987057755) (lf 68725987057755)) (lf 141304224719037)) (node (node (lf 5570453523) (lf 9298239956233342550032) (lf 5570453523) (lf 5570453523)) (node (lf 1548349) (lf 12819300447) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 120957688315946) (lf 7047258181) (lf 7047258181)) (lf 3178765)) (node (node (lf 15944730714125) (lf 1080949679992504348) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535120437257) (lf 13154115652) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211023) (lf 129757136912476) (lf 7584211023) (lf 7584211023)) (lf 3342661))) (node (node (node (lf 2617319431) (lf 107212047974416) (lf 2617319431) (lf 2617319431)) (node (lf 88859811084653856798556166) (lf 1008908577555300404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995624981) (lf 882806691161735176) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710259515496) (lf 9002956972751445442630) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 86321394720901) (lf 981902379597906006) (lf 86321394720901) (lf 86321394720901)) (node (lf 133603213631667) (lf 131948912214088) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103053766813) (lf 936849887495585812) (lf 139103053766813) (lf 139103053766813)) (lf 1056863)) (node (node (lf 46731190542357) (lf 1008901980485435416) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564859) (lf 1062924286098661384) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 12617973820) (lf 16040911047) (lf 16040911047)) (lf 3424537)) (node (node (lf 121506572230797) (lf 119857237147676) (lf 121506572230797) (lf 121506572230797)) (node (lf 1053955576127045770) (lf 936846585403932722) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 70926084186217) (lf 103366441893948) (lf 70926084186217) (lf 70926084186217)) (lf 3244369))) (node (node (node (lf 40133315338247) (lf 123158389325848) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727112241161) (lf 16643981364) (lf 57727112241161) (lf 57727112241161)) (node (lf 14430036119) (lf 7674737322161552801800) (lf 14430036119) (lf 14430036119)) (lf 8389615707)) (node (node (lf 11745222795) (lf 6862891436130552741904) (lf 11745222795) (lf 11745222795)) (node (lf 1396180759362191382) (lf 138552290541646) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1843297) (lf 7748542319452104507412) (lf 1843297) (lf 1843297)) (lf 1958111)) (node (node (lf 5838675991) (lf 5637734424) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 990868890211549196) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 12617318460) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522857)) (node (node (lf 270359) (lf 11274715176) (lf 270359) (lf 270359)) (node (lf 131405532717199) (lf 990899676537126980) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986896947) (lf 111063023288394) (lf 7986896947) (lf 7986896947)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 1204357) (lf 1204357)) (node (lf 1564815) (lf 9298167911833444024360) (lf 1564815) (lf 1564815)) (node (lf 123709085573265) (lf 1062970465587028060) (lf 123709085573265) (lf 123709085573265)) (node (lf 112434676557187077582389332) (lf 8117459208518689669180) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1006739467) (lf 107214598209590) (lf 1006739467) (lf 1006739467)) (node (lf 1548459) (lf 8265123229802647207990) (lf 1548459) (lf 1548459)) (node (lf 138003542139035) (lf 9396092940) (lf 138003542139035) (lf 138003542139035)) (lf 114852675792889672658419804)) (node (node (lf 720655664502898824) (lf 1008885487811231760) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 103916399648939) (lf 138555109113976) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 11140923430) (lf 1990885) (lf 1990885)) (lf 3162371)) (node (node (lf 6107389979) (lf 1135024762163740696) (lf 6107389979) (lf 6107389979)) (node (lf 127008023044231) (lf 12819185706) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314408036) (lf 129755928952906) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375425))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 123156108116112) (lf 131953073193006) (lf 123156108116112) (lf 123156108116112)) (node (lf 102158438020456222074355730) (lf 12349145096) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130803) (lf 9002956971651933814852) (lf 16712130803) (lf 16712130803))) (node (node (lf 7453250302387237781643) (lf 14631329882) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 13825065032) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718605853) (lf 108861583835156) (lf 68725718605853) (lf 68725718605853)) (lf 139104664527069)) (node (node (lf 14161191059) (lf 10469212184) (lf 14161191059) (lf 14161191059)) (node (lf 33539064504349) (lf 860264503768612872) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443613413) (lf 882806693443436586) (lf 16443613413) (lf 16443613413)) (lf 3375377)) (node (node (lf 33537050976269) (lf 102265050841116) (lf 33537050976269) (lf 33537050976269)) (node (lf 50033081278475) (lf 14094426194) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194347) (lf 134156257230956) (lf 16175194347) (lf 16175194347)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 981891930814890000) (lf 10134560903) (lf 10134560903)) (node (lf 96218610196615) (lf 113254932742196) (lf 96218610196615) (lf 96218610196615)) (node (lf 64327672045637) (lf 101164197412872) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693423836756607080) (lf 1098992666073170000) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 702640716170477700) (lf 1080983764853276707) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133053390700723) (lf 1135024762163740744) (lf 133053390700723) (lf 133053390700723)) (node (lf 1135030266232520860) (lf 7305757411287486660628) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 974959)) (node (node (lf 83418980840616371656237074) (lf 426008) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 21475885116) (lf 860280996711710732) (lf 21475885116) (lf 21475885116)) (node (lf 15503777959) (lf 13960151120) (lf 15503777959) (lf 15503777959)) (lf 3391773)) (node (node (lf 103914654638221) (lf 138548935098396) (lf 103914654638221) (lf 103914654638221)) (node (lf 44535523139655) (lf 108863999959110) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323209296) (lf 936856486981271620) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3277139))) (node (node (node (lf 40133852209157) (lf 107212853280796) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416524455) (lf 1080977167783411764) (lf 12416524455) (lf 12416524455)) (node (lf 16711950551) (lf 8117513223126915891208) (lf 16711950551) (lf 16711950551)) (lf 16980599019)) (node (node (lf 13892968591) (lf 756683905725431824) (lf 13892968591) (lf 13892968591)) (node (lf 101717107859607) (lf 16107044948) (lf 101717107859607) (lf 101717107859607)) (node (lf 12987084341976450596896) (lf 9002947938064399990804) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658067569)) (node (node (lf 12282159239) (lf 138546787188760) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 1098983321835044876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742795) (lf 111063828348996) (lf 7315742795) (lf 7315742795)) (lf 3326251)) (node (node (lf 778267) (lf 8264979106917989695528) (lf 778267) (lf 778267)) (node (lf 8781650092566125297806) (lf 1098986074036666436) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 1098992670636671056) (lf 16443662547) (lf 16443662547)) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (node (lf 2214830097) (lf 95663149187118) (lf 2214830097) (lf 2214830097)) (node (lf 123159329751184) (lf 76974940848136) (lf 123159329751184) (lf 123159329751184)) (node (lf 139104933028083) (lf 9002947960054632546364) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2885804043) (lf 13087752250) (lf 2885804043) (lf 2885804043)) (node (lf 15906201741) (lf 1008908577555415098) (lf 15906201741) (lf 15906201741)) (node (lf 138003407790235) (lf 909828289194442764) (lf 138003407790235) (lf 138003407790235)) (lf 139105067245805)) (node (node (lf 936836693155233928) (lf 117657408552976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 138001260109995) (lf 1008926169741606996) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 891813892429758502) (lf 1892547) (lf 1892547)) (lf 3285391)) (node (node (lf 14698127515) (lf 1135043453861691416) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575395639430) (lf 93465468461098) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639378441600868452) (lf 13959495760) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3506497))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 1384581) (lf 12214255668) (lf 1384581) (lf 1384581)) (node (lf 133605361344659) (lf 111059801817096) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577880279) (lf 1098986069003403332) (lf 16577880279) (lf 16577880279))) (node (node (lf 9887580933094851559428) (lf 16913031292) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664227982) (lf 15033172040) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718556701) (lf 120956211920916) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513900345131228)) (node (node (lf 14161240211) (lf 92362466721816) (lf 14161240211) (lf 14161240211)) (node (lf 8389107765) (lf 9127583752) (lf 8389107765) (lf 8389107765)) (node (lf 2007269) (lf 12349489202) (lf 2007269) (lf 2007269)) (lf 3490065)) (node (node (lf 85835946946058649289785356) (lf 10469572636) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12175328519691862294538) (lf 1564776) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 7674692309255023198258) (lf 16040943823) (lf 16040943823)) (lf 3293515))) (node (node (node (lf 13355835527) (lf 107212852920344) (lf 13355835527) (lf 13355835527)) (node (lf 127004935774343) (lf 131948912115764) (lf 127004935774343) (lf 127004935774343)) (node (lf 1761367) (lf 8117414143935113560072) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 1098999263142936668) (lf 17249018101) (lf 17249018101))) (node (node (lf 5301739535) (lf 1135030264486920288) (lf 5301739535) (lf 5301739535)) (node (lf 33538661834773) (lf 1135030259721961544) (lf 33538661834773) (lf 33538661834773)) (node (lf 794719) (lf 7305793440084505690132) (lf 794719) (lf 794719)) (lf 2105591)) (node (node (lf 85771907383428) (lf 138546787024920) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 801717705861644300) (lf 565315) (lf 565315)) (node (lf 66527500755017) (lf 15839199340) (lf 66527500755017) (lf 66527500755017)) (lf 3359007)) (node (node (lf 121506572181645) (lf 1116978477548601372) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912858300615) (lf 12819300456) (lf 114912858300615) (lf 114912858300615)) (node (lf 140753663541484) (lf 1098986073566904388) (lf 140753663541484) (lf 140753663541484)) (lf 3490135))) (node (node (node (lf 40134926082057) (lf 107213658587176) (lf 40134926082057) (lf 40134926082057)) (node (lf 101166412513416) (lf 138546787287092) (lf 101166412513416) (lf 101166412513416)) (node (lf 16644833494) (lf 828743704692031500) (lf 16644833494) (lf 16644833494)) (lf 16846315707)) (node (node (lf 18143082815497) (lf 95667175669776) (lf 18143082815497) (lf 18143082815497)) (node (lf 9076653869361651925142) (lf 123159664394326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345474257) (lf 990873288862040084) (lf 141302345474257) (lf 141302345474257)) (lf 8658034785)) (node (node (lf 13745439023113) (lf 14630469656) (lf 13745439023113) (lf 13745439023113)) (node (lf 125357547602052) (lf 882786897200971796) (lf 125357547602052) (lf 125357547602052)) (node (lf 16846266603) (lf 13154189380) (lf 16846266603) (lf 16846266603)) (lf 3522863)) (node (node (lf 10551960966120767406094) (lf 113260972589096) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 53331750412361) (lf 108858631249990) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315731) (lf 1062970470687408220) (lf 16846315731) (lf 16846315731)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3178861) (lf 155653) (lf 155653)) (node (lf 1826977) (lf 131952670539816) (lf 1826977) (lf 1826977)) (node (lf 62127843434513) (lf 1062960569982378058) (lf 62127843434513) (lf 62127843434513)) (node (lf 66528306159669) (lf 7305793462074738245692) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 92918464454789) (lf 1135014320159031342) (lf 92918464454789) (lf 92918464454789)) (node (lf 11745452171) (lf 12214403126) (lf 11745452171) (lf 11745452171)) (node (lf 104576584825608357357961242) (lf 97865930522636) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072701)) (node (node (lf 79724190736521) (lf 1134986279256490000) (lf 79724190736521) (lf 79724190736521)) (node (lf 16644513974) (lf 136354072559706) (lf 16644513974) (lf 16644513974)) (node (lf 876645) (lf 12349390886) (lf 876645) (lf 876645)) (lf 17249050873)) (node (node (lf 1261021641035644936) (lf 113255335444504) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 98530627489893313900199942) (lf 990873288258060308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 120959567364166) (lf 16846250187) (lf 16846250187)) (lf 3506487))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 6509830169) (lf 11677532206) (lf 6509830169) (lf 6509830169)) (node (lf 1728595) (lf 7748299118475156291592) (lf 1728595) (lf 1728595)) (node (lf 136355885498596) (lf 891820485338775620) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 11476770955) (lf 119859854393416) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 8265069188806141919290) (lf 1433647) (lf 1433647)) (node (lf 9224371956382669815962) (lf 6936723450620822208532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 139105067049149)) (node (node (lf 3422724115) (lf 981863889644453904) (lf 3422724115) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 9150666044325327929434) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 107763548586026) (lf 1876069) (lf 1876069)) (lf 3211529)) (node (node (lf 14698373275) (lf 10469408796) (lf 14698373275) (lf 14698373275)) (node (lf 44535120453641) (lf 12819333180) (lf 44535120453641) (lf 44535120453641)) (node (lf 16980484325) (lf 129756465823826) (lf 16980484325) (lf 16980484325)) (lf 3227973))) (node (node (node (lf 1613957) (lf 3506559) (lf 1613957) (lf 1613957)) (node (lf 30239724216359) (lf 102259413696564) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206034056095482002) (lf 129751499767816) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 8117513257211776352326) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720907) (lf 123158389325908) (lf 86321394720907) (lf 86321394720907)) (node (lf 92487031301390908245950482) (lf 117653516222536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12839492372788973043740) (lf 7674647256766074994708) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872510601273245884)) (node (node (lf 29139004465171) (lf 95661001654296) (lf 29139004465171) (lf 29139004465171)) (node (lf 139100906021021) (lf 945830694914506760) (lf 139100906021021) (lf 139100906021021)) (node (lf 7047274567) (lf 11946229810) (lf 7047274567) (lf 7047274567)) (lf 3326229)) (node (node (lf 103914386186389) (lf 113260167282716) (lf 103914386186389) (lf 103914386186389)) (node (lf 129207314768011) (lf 16375513183) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 936852088934760508) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490127))) (node (node (node (lf 1122313) (lf 13086916632) (lf 1122313) (lf 1122313)) (node (lf 1035927981128999046) (lf 14630469684) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 16577650899) (lf 8117450172732132589576) (lf 16577650899) (lf 16577650899)) (lf 2056315)) (node (node (lf 9731956871) (lf 1008885487810838544) (lf 9731956871) (lf 9731956871)) (node (lf 1387172460931489812) (lf 123159127523406) (lf 1387172460931489812) (lf 1387172460931489812)) (node (lf 1827035) (lf 9002893894868871446548) (lf 1827035) (lf 1827035)) (lf 2056383)) (node (node (lf 10470203524) (lf 12482723864) (lf 10470203524) (lf 10470203524)) (node (lf 1630403) (lf 891789698409218060) (lf 1630403) (lf 1630403)) (node (lf 62129453998121) (lf 114361826410556) (lf 62129453998121) (lf 62129453998121)) (lf 3326247)) (node (node (lf 8117414157133615939724) (lf 7600842277067709333544) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 131405666967695) (lf 909834883244310596) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 936859785516154954) (lf 1990771) (lf 1990771)) (lf 3244381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 1134999473396285480) (lf 1826971) (lf 1826971)) (node (lf 62128917192721) (lf 1062964968028889170) (lf 62128917192721) (lf 62128917192721)) (node (lf 68727597867061) (lf 882808888037507132) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 92368641532038) (lf 123158389325876) (lf 92368641532038) (lf 92368641532038)) (node (lf 15771984011) (lf 12214501430) (lf 15771984011) (lf 15771984011)) (node (lf 121510733439131) (lf 108861046964236) (lf 121510733439131) (lf 121510733439131)) (lf 68727329366077)) (node (node (lf 114908697043081) (lf 9664266256) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104750433446281258) (lf 138553498501216) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 106994141370981130044981282) (lf 114360350015526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17249018081)) (node (node (lf 3959660571) (lf 123151745450008) (lf 3959660571) (lf 3959660571)) (node (lf 127008023109831) (lf 12819152934) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 114362765934666) (lf 1941613) (lf 1941613)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 10805813393) (lf 113261375242286) (lf 10805813393) (lf 10805813393)) (node (lf 102157552558725185994768402) (lf 91268592222216) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 9002947964452679057476) (lf 8121147479) (lf 8121147479))) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 1360147563759845390) (lf 8265123232001670463546) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 53332555816989) (lf 12349243412) (lf 53332555816989) (lf 53332555816989)) (lf 141304224653533)) (node (node (lf 10134659219) (lf 9298275985030361579536) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 107764958093380) (lf 4094124085) (lf 4094124085)) (node (lf 7852630117) (lf 11409358890) (lf 7852630117) (lf 7852630117)) (lf 3244301)) (node (node (lf 33537051025429) (lf 1134992876326256668) (lf 33537051025429) (lf 33537051025429)) (node (lf 57729259970569) (lf 13288333382) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 134155183489116) (lf 7584210991) (lf 7584210991)) (lf 3162439))) (node (node (node (lf 4764803079) (lf 13087408144) (lf 4764803079) (lf 4764803079)) (node (lf 88859811120682653817520134) (lf 1080966172666970164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158341) (lf 891813890416492552) (lf 64327135158341) (lf 64327135158341)) (node (lf 1693423836756623476) (lf 9003002008747719229510) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 9731940485) (lf 1008923977362178134) (lf 9731940485) (lf 9731940485)) (node (lf 133602945163411) (lf 136347495596104) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103322218653) (lf 945857086750343188) (lf 139103322218653) (lf 139103322218653)) (lf 1007735)) (node (node (lf 46732801155093) (lf 1135002771930857496) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564855) (lf 1098983321566609416) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 13154844740) (lf 16040911015) (lf 16040911015)) (lf 3473689)) (node (node (lf 121508719730843) (lf 123155772080156) (lf 121508719730843) (lf 121508719730843)) (node (lf 1053962173196812426) (lf 97863514972210) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722695761) (lf 1062952878501363772) (lf 62129722695761) (lf 62129722695761)) (lf 3162451))) (node (node (node (lf 22541666164743) (lf 131954482479128) (lf 22541666164743) (lf 22541666164743)) (node (lf 162734700568614) (lf 16912449588) (lf 162734700568614) (lf 162734700568614)) (node (lf 135804116164807) (lf 7748524298456525225992) (lf 135804116164807) (lf 135804116164807)) (lf 8389615675)) (node (node (lf 13892706443) (lf 702640711539064848) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 14362001492) (lf 101717107957927) (lf 101717107957927)) (node (lf 12986944728738600452128) (lf 7748569341049868779540) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1958079)) (node (node (lf 5838921751) (lf 117653516124184) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910847266882) (lf 105012756545548) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 129754989428796) (lf 1925227) (lf 1925227)) (lf 3162411)) (node (node (lf 778273) (lf 1008898681950601256) (lf 778273) (lf 778273)) (node (lf 131405532684431) (lf 107759119622212) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 1098989372101787722) (lf 7718199347) (lf 7718199347)) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 8191210140627507527822) (lf 9298275998224501112872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 132505178595473) (lf 129749620686943) (lf 132505178595473) (lf 132505178595473)) (node (lf 112434528969722038816768052) (lf 891816087292264508) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1812045835) (lf 1008913531129298998) (lf 1812045835) (lf 1812045835)) (node (lf 1400973) (lf 8855419040162426601526) (lf 1400973) (lf 1400973)) (node (lf 138003407855819) (lf 129751768203276) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658419772)) (node (node (lf 7674566190327676371080) (lf 1134986279256653840) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103916399648923) (lf 981897974504915022) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 129753513033766) (lf 1876163) (lf 1876163)) (lf 3187075)) (node (node (lf 10537361555) (lf 1080983764853276696) (lf 10537361555) (lf 10537361555)) (node (lf 1035945575865442498) (lf 11409285162) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639371844329750628) (lf 134153975529546) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3408193))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 319523) (lf 8265069182209072152622) (lf 319523) (lf 319523)) (node (lf 133605361377491) (lf 103363220307976) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130791) (lf 990899677141106756) (lf 16712130791) (lf 16712130791))) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 688200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 68725987057749) (lf 111060607123476) (lf 68725987057749) (lf 68725987057749)) (lf 139104664527037)) (node (node (lf 12013723795) (lf 85767544340504) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860085) (lf 630578720997998600) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676933) (lf 936849888971980842) (lf 15906676933) (lf 15906676933)) (lf 3408145)) (node (node (lf 51129237020685) (lf 8264979100320919928860) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519692063694914) (lf 14093639762) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175194343) (lf 846777896961278002) (lf 16175194343) (lf 16175194343)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 1008913528579162128) (lf 11208302727) (lf 11208302727)) (node (lf 127005338443943) (lf 5637734452) (lf 127005338443943) (lf 127005338443943)) (node (lf 51132995510293) (lf 7231970428395444469768) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130805) (lf 990907373722501202) (lf 16712130805) (lf 16712130805))) (node (node (lf 1171471) (lf 1080983764853276739) (lf 1171471) (lf 1171471)) (node (lf 133053122240658) (lf 1008926169741606984) (lf 133053122240658) (lf 133053122240658)) (node (lf 138553297944732) (lf 7453331363877431509012) (lf 138553297944732) (lf 138553297944732)) (lf 974943)) (node (node (lf 83418980840614172431630340) (lf 5637570584) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 175930450870304) (lf 765688908842614796) (lf 175930450870304) (lf 175930450870304)) (node (lf 1108016365720617126) (lf 14094368850) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3473693)) (node (node (lf 121506840682637) (lf 927827290783072284) (lf 121506840682637) (lf 121506840682637)) (node (lf 43435743043599) (lf 114362028589136) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107217) (lf 945863686236028996) (lf 132507192107217) (lf 132507192107217)) (lf 3293523))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342766217) (lf 119852807913524) (lf 11342766217) (lf 11342766217)) (node (lf 1835222) (lf 9002956938666584981512) (lf 1835222) (lf 1835222)) (lf 16980599003)) (node (node (lf 7600842263877932630150) (lf 92368640737296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 16643981396) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305041) (lf 8117513229723985657876) (lf 15101305041) (lf 15101305041)) (lf 8658067553)) (node (node (lf 14429642887) (lf 13825064984) (lf 14429642887) (lf 14429642887)) (node (lf 11953940565910645915652) (lf 747678908379611156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 114362363281476) (lf 7315742763) (lf 7315742763)) (lf 3359023)) (node (node (lf 188431) (lf 11274879016) (lf 188431) (lf 188431)) (node (lf 8781650092566125265038) (lf 909835982755938374) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662515) (lf 990907379091210322) (lf 16443662515) (lf 16443662515)) (lf 3514795)))) (node (node (node (node (lf 1204363) (lf 3178869) (lf 1204363) (lf 1204363)) (node (lf 270365) (lf 1008901980485484590) (lf 270365) (lf 270365)) (node (lf 131955422773392) (lf 828739306377019400) (lf 131955422773392) (lf 131955422773392)) (node (lf 139104933028069) (lf 9002956967253887303740) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 2885902347) (lf 1597512) (lf 2885902347) (lf 2885902347)) (node (lf 1548429) (lf 1135009369000837178) (lf 1548429) (lf 1548429)) (node (lf 9224371956933029675210) (lf 990893082487259148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067245789)) (node (node (lf 936836693155217544) (lf 119856431841296) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 138001260109979) (lf 1117012562409111636) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 990893084232089638) (lf 1990891) (lf 1990891)) (lf 3293443)) (node (node (lf 12550627475) (lf 92369446043676) (lf 12550627475) (lf 12550627475)) (node (lf 44535120453701) (lf 1098983323848310826) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 129756331606096) (lf 16175177963) (lf 16175177963)) (lf 3522881))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 1876137) (lf 100061195714612) (lf 1876137) (lf 1876137)) (node (lf 1089990970954113218) (lf 114358336749576) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880247) (lf 9003074065242245660740) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206973497100812292) (lf 113262784577614) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8781505959233624260750) (lf 16107044936) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839492374438441861204) (lf 9932963860) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513900345131196)) (node (node (lf 14161436819) (lf 11274616856) (lf 14161436819) (lf 14161436819)) (node (lf 8389107741) (lf 860290892048072712) (lf 8389107741) (lf 8389107741)) (node (lf 1876165) (lf 103366038880306) (lf 1876165) (lf 1876165)) (lf 3522833)) (node (node (lf 85837127537679366701088780) (lf 85767544700956) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233317385788735498) (lf 852063) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943791) (lf 9002947954557074407474) (lf 16040943791) (lf 16040943791)) (lf 3342667))) (node (node (node (lf 11208417415) (lf 13086818328) (lf 11208417415) (lf 11208417415)) (node (lf 127005875364007) (lf 138546787188788) (lf 127005875364007) (lf 127005875364007)) (node (lf 12617996332616565440534) (lf 846751503716155400) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 141303956283577) (lf 1099008059235991656) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5301723147) (lf 702640708586242064) (lf 5301723147) (lf 5301723147)) (node (lf 64325524299827) (lf 1135043453861691464) (lf 64325524299827) (lf 64325524299827)) (node (lf 778331) (lf 7674728321559367811092) (lf 778331) (lf 778331)) (lf 2105583)) (node (node (lf 85771907383428) (lf 100060390408216) (lf 85771907383428) (lf 85771907383428)) (node (lf 581699) (lf 105015709630476) (lf 581699) (lf 581699)) (node (lf 62129454227497) (lf 16376070260) (lf 62129454227497) (lf 62129454227497)) (lf 3440927)) (node (node (lf 121508719730837) (lf 1134992876326518812) (lf 121508719730837) (lf 121508719730837)) (node (lf 131405666967755) (lf 12348883039) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507124990160) (lf 936857586492899398) (lf 132507124990160) (lf 132507124990160)) (lf 3359067))) (node (node (node (lf 79791760533807327459983364) (lf 1080971124227833896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 1080987063388209204) (lf 1400875) (lf 1400875)) (node (lf 2031840) (lf 8117234002149041668108) (lf 2031840) (lf 2031840)) (lf 16846250203)) (node (node (lf 44531361882121) (lf 79169669464080) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 131955757547606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821457) (lf 9003001981259928535060) (lf 17248821457) (lf 17248821457)) (lf 1056889)) (node (node (lf 18143619751945) (lf 15033171992) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630279) (lf 891794096455729172) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 129755526299716) (lf 15906726091) (lf 15906726091)) (lf 3162419)) (node (node (lf 1319067) (lf 11274977320) (lf 1319067) (lf 1319067)) (node (lf 62127843434569) (lf 1062958370959122502) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 1098999267706437724) (lf 16846315699) (lf 16846315699)) (lf 3342691))))) (node (node (node (node (node (lf 90119) (lf 3244397) (lf 90119) (lf 90119)) (node (lf 1269911) (lf 136350717116456) (lf 1269911) (lf 1269911)) (node (lf 62128917192777) (lf 114356189388880) (lf 62128917192777) (lf 62128917192777)) (node (lf 68727329415221) (lf 7674728343549600366652) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 756683911430455428) (lf 107214597963828) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15772016811) (lf 100061195862070) (lf 15772016811) (lf 15772016811)) (node (lf 104576584825608357357895706) (lf 12349177868) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 68727732084845)) (node (node (lf 114908697059469) (lf 9297978747454954586128) (lf 114908697059469) (lf 114908697059469)) (node (lf 16644513960) (lf 138553095848026) (lf 16644513960) (lf 16644513960)) (node (lf 942181) (lf 103365233573926) (lf 942181) (lf 942181)) (lf 17249050865)) (node (node (lf 1261025489527685128) (lf 1008919572671741976) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 98531217785703672605851654) (lf 81370840555540) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 13288407110) (lf 16846250155) (lf 16846250155)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 270353) (lf 927837185985019950) (lf 270353) (lf 270353)) (node (lf 50033618231379) (lf 8117233999950018412552) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554908754148) (lf 9002902928456405270596) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13624254603) (lf 123158389325896) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 9298086856935755857978) (lf 61026049810471) (lf 61026049810471)) (node (lf 1810525) (lf 93468420816916) (lf 1810525) (lf 1810525)) (lf 141304224719085)) (node (node (lf 5570207763) (lf 1134986279256752144) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 9298239996915272777818) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 111062083518506) (lf 7315726437) (lf 7315726437)) (lf 3293449)) (node (node (lf 8043618171440365453450) (lf 85767544537116) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 12617244732) (lf 57729259986953) (lf 57729259986953)) (node (lf 1135039063399416036) (lf 134154512400466) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 56628003282983) (lf 12482723892) (lf 56628003282983) (lf 56628003282983)) (node (lf 51132995625029) (lf 134149546344456) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440393833) (lf 945864780378947654) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 9731940491) (lf 131954482479188) (lf 9731940491) (lf 9731940491)) (node (lf 92487031319405306755432466) (lf 119852807913544) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103322218715) (lf 846777894948012052) (lf 139103322218715) (lf 139103322218715)) (lf 1056887)) (node (node (lf 46732801122323) (lf 11677319192) (lf 46732801122323) (lf 46732801122323)) (node (lf 16980091037) (lf 990866691188293640) (lf 16980091037) (lf 16980091037)) (node (lf 7047274535) (lf 129754318340146) (lf 7047274535) (lf 7047274535)) (lf 3375385)) (node (node (lf 121506572230805) (lf 10469670940) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053962173398212802) (lf 882810542271004722) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 945859288189517884) (lf 1974385) (lf 1974385)) (lf 3178833))) (node (node (node (lf 13745036271623) (lf 117660831105048) (lf 13745036271623) (lf 13745036271623)) (node (lf 1035927981531652230) (lf 15033172020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14430134423) (lf 882780300735184904) (lf 14430134423) (lf 14430134423)) (lf 8389615731)) (node (node (lf 11745239183) (lf 1134986279256260624) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 131955220676686) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 7748524305053594992660) (lf 1827031) (lf 1827031)) (lf 2023663)) (node (node (lf 1237015) (lf 1008908577555300376) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 909804096918732812) (lf 1663171) (lf 1663171)) (node (lf 66527500509225) (lf 115461338054716) (lf 66527500509225) (lf 66527500509225)) (lf 3375401)) (node (node (lf 8117414155484147122316) (lf 8264925063722461151272) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 131405532717255) (lf 936856481008582724) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679251) (lf 945866984770912330) (lf 7852679251) (lf 7852679251)) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 1237135) (lf 9298122875837170237480) (lf 1237135) (lf 1237135)) (node (lf 12396716473473078771784) (lf 1098993770618060882) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 66528305913909) (lf 9002893916859104002108) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 92368641532036) (lf 878304194132918326) (lf 92368641532036) (lf 92368641532036)) (node (lf 102816082649227) (lf 123157516910646) (lf 102816082649227) (lf 102816082649227)) (node (lf 138003542139083) (lf 114358605185036) (lf 138003542139083) (lf 138003542139083)) (lf 68727329235005)) (node (node (lf 114909770817677) (lf 927820693310603280) (lf 114909770817677) (lf 114909770817677)) (node (lf 11585104750433446281242) (lf 136355548954736) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892581) (lf 115459861659686) (lf 1892581) (lf 1892581)) (lf 17248952545)) (node (node (lf 6107144219) (lf 138546787287064) (lf 6107144219) (lf 6107144219)) (node (lf 118211393151111) (lf 882796792805621798) (lf 118211393151111) (lf 118211393151111)) (node (lf 68727060930667) (lf 120959835799626) (lf 68727060930667) (lf 68727060930667)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 15100813469) (lf 11677630510) (lf 15100813469) (lf 15100813469)) (node (lf 102158438002440724053245970) (lf 93467615510536) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 8117513256112264724548) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624369291) (lf 1597524) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 9298167921729048674362) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605909) (lf 103364025614356) (lf 68725718605909) (lf 68725718605909)) (lf 141304224653501)) (node (node (lf 10403094675) (lf 756690501989793816) (lf 10403094675) (lf 10403094675)) (node (lf 4094124061) (lf 115461539487826) (lf 4094124061) (lf 4094124061)) (node (lf 7315693637) (lf 129753781469226) (lf 7315693637) (lf 7315693637)) (lf 3293453)) (node (node (lf 51129237069837) (lf 100066027552796) (lf 51129237069837) (lf 51129237069837)) (node (lf 57729796874249) (lf 13556768842) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 15838576744) (lf 7449731119) (lf 7449731119)) (lf 3211591))) (node (node (node (lf 4765048839) (lf 107212048072720) (lf 4765048839) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 1135009369000722484) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734814781461) (lf 936849886690279432) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583272) (lf 1098987168515031110) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10537279629) (lf 1080981571400237142) (lf 10537279629) (lf 10537279629)) (node (lf 133603213598867) (lf 138546787287112) (lf 133603213598867) (lf 133603213598867)) (node (lf 138553499295962) (lf 990893083024130068) (lf 138553499295962) (lf 138553499295962)) (lf 1007727)) (node (node (lf 46732801187861) (lf 102258474123288) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564847) (lf 666609717040283660) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 13289062470) (lf 16577781959) (lf 16577781959)) (lf 3490073)) (node (node (lf 88521223348365) (lf 131951865233436) (lf 88521223348365) (lf 88521223348365)) (node (lf 8634058124478159274122) (lf 105015978426428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084153425) (lf 1098981675520393276) (lf 70926084153425) (lf 70926084153425)) (lf 3195219))) (node (node (node (lf 13745036271621) (lf 138551552344088) (lf 13745036271621) (lf 13745036271621)) (node (lf 1333122667058085896) (lf 113255335444532) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 118211661586583) (lf 891787499989942280) (lf 118211661586583) (lf 118211661586583)) (lf 8255135803)) (node (node (lf 11745222791) (lf 85771570872336) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957911) (lf 14630469716) (lf 101717107957911) (lf 101717107957911)) (node (lf 12987084341976450695200) (lf 8117504222524730900500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9445859000902036996286)) (node (node (lf 12282159251) (lf 119852807815192) (lf 12282159251) (lf 12282159251)) (node (lf 11953868501719538221060) (lf 76972794044428) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 134153036005436) (lf 7449976939) (lf 7449976939)) (lf 3244331)) (node (node (lf 221207) (lf 8264961092519480180776) (lf 221207) (lf 221207)) (node (lf 8781650092566125297862) (lf 1062957277017636932) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577896691) (lf 945870283305795664) (lf 16577896691) (lf 16577896691)) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 95662343880750) (lf 1318945) (lf 1318945)) (node (lf 132506252353681) (lf 134153237332072) (lf 132506252353681) (lf 132506252353681)) (node (lf 112434676543674628493180980) (lf 8117504244514963456060) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 2885787659) (lf 1135014320695902262) (lf 2885787659) (lf 2885787659)) (node (lf 1941675) (lf 12482838586) (lf 1941675) (lf 1941675)) (node (lf 120410684874907) (lf 134149814779916) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792889672658288700)) (node (node (lf 936828446616682632) (lf 113259361976336) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 138001394393267) (lf 8265105228598277226574) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925351) (lf 134151559610406) (lf 1925351) (lf 1925351)) (lf 3219847)) (node (node (lf 10537361547) (lf 1135030259721961496) (lf 10537361547) (lf 10537361547)) (node (lf 963883583311200390) (lf 860290894329774122) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639378441600868458) (lf 115462680232016) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3440961))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 352291) (lf 1080959575597416494) (lf 352291) (lf 352291)) (node (lf 120410953375891) (lf 107761266884616) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130775) (lf 9003002007648207601732) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944059559947) (lf 16107724912) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 14362001480) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53332555767837) (lf 114359142055956) (lf 53332555767837) (lf 53332555767837)) (lf 139104664395965)) (node (node (lf 14161207443) (lf 1008892084880637976) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860061) (lf 666607518017028104) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941733) (lf 101166479114282) (lf 1941733) (lf 1941733)) (lf 3440913)) (node (node (lf 51131384569877) (lf 8855274910680699322396) (lf 51131384569877) (lf 51131384569877)) (node (lf 12175256455500754599946) (lf 14765514844) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 990893085037396018) (lf 16175194319) (lf 16175194319)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 1080971122617221136) (lf 13355786375) (lf 13355786375)) (node (lf 100616656707719) (lf 119852807815220) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045589) (lf 7305757404690416893960) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554745) (lf 9003002015344788996178) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1140973575) (lf 1080983770423492698) (lf 1140973575) (lf 1140973575)) (node (lf 133053390676114) (lf 1117012562409111624) (lf 133053390676114) (lf 133053390676114)) (node (lf 138553499295900) (lf 7674692292762348781588) (lf 138553499295900) (lf 138553499295900)) (lf 14093889000144529899614)) (node (node (lf 83418980840616371454885892) (lf 123151745187864) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175930450870304) (lf 12818939916) (lf 175930450870304) (lf 175930450870304)) (node (lf 62129454243913) (lf 14765457500) (lf 62129454243913) (lf 62129454243913)) (lf 3490077)) (node (node (lf 121508719763613) (lf 1008892084881096732) (lf 121508719763613) (lf 121508719763613)) (node (lf 100949364644900102929465358) (lf 114361558098000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347153) (lf 990899682509815876) (lf 141303419347153) (lf 141303419347153)) (lf 3359063))) (node (node (node (lf 40133852274697) (lf 107212853379100) (lf 40133852274697) (lf 40133852274697)) (node (lf 101716168335497) (lf 123151745450036) (lf 101716168335497) (lf 101716168335497)) (node (lf 16644833494) (lf 9003001974662858768392) (lf 16644833494) (lf 16644833494)) (lf 16980598971)) (node (node (lf 1187857) (lf 756683907872915472) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 16912449620) (lf 135801968418983) (lf 135801968418983)) (node (lf 17248821469) (lf 945837292588253204) (lf 17248821469) (lf 17248821469)) (lf 1056893)) (node (node (lf 14429905047) (lf 688152) (lf 14429905047) (lf 14429905047)) (node (lf 15302435010) (lf 12819005460) (lf 15302435010) (lf 15302435010)) (node (lf 7181262891) (lf 115461874925636) (lf 7181262891) (lf 7181262891)) (lf 3440943)) (node (node (lf 778263) (lf 92364614467624) (lf 778263) (lf 778263)) (node (lf 8781650092016033906830) (lf 945864779774967878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1098993770148298834) (lf 16577880275) (lf 16577880275)) (lf 3539297)))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 6509830173) (lf 837765193840148526) (lf 6509830173) (lf 6509830173)) (node (lf 1080987069898670224) (lf 81372987424776) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135043461982863588) (lf 7674737355146901635140) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5033517067) (lf 113262784528456) (lf 5033517067) (lf 5033517067)) (node (lf 1941693) (lf 12482936890) (lf 1941693) (lf 1941693)) (node (lf 8191345281055680184474) (lf 101164465848332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067245757)) (node (node (lf 1204243) (lf 123154966773776) (lf 1204243) (lf 1204243)) (node (lf 138001260044443) (lf 1080987063388209236) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 97867943788586) (lf 1925315) (lf 1925315)) (lf 3318163)) (node (node (lf 14698111123) (lf 95667980976156) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 12819251250) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484331) (lf 134154378182736) (lf 16980484331) (lf 16980484331)) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3383707) (lf 13221601413) (lf 13221601413)) (node (lf 1876101) (lf 981884780365135924) (lf 1876101) (lf 1876101)) (node (lf 981902380672499858) (lf 115457848393736) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781975) (lf 7748542346939895201862) (lf 16577781975) (lf 16577781975))) (node (node (lf 1206980094371930122) (lf 1080977173353726030) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466419) (lf 16643981384) (lf 1466419) (lf 1466419)) (node (lf 12839366271999406669852) (lf 129752305074196) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513900345000124)) (node (node (lf 7748434236364146507923) (lf 927833887449874456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570810909) (lf 882780300131205128) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 107764085456946) (lf 1892455) (lf 1892455)) (lf 3178773)) (node (node (lf 85837127663781805736280084) (lf 1008892084880998428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129207314800843) (lf 15839256684) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 882808893406216252) (lf 16040911055) (lf 16040911055)) (lf 3359055))) (node (node (node (lf 13355901063) (lf 286744) (lf 13355901063) (lf 13355901063)) (node (lf 819750800968704134) (lf 13825065012) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12618104422856248672278) (lf 7305793433487435923464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16712114361)) (node (node (lf 5301723143) (lf 79168327057424) (lf 5301723143) (lf 5301723143)) (node (lf 64324987412501) (lf 13825114190) (lf 64324987412501) (lf 64324987412501)) (node (lf 778327) (lf 7748515297854340235284) (lf 778327) (lf 778327)) (lf 2105535)) (node (node (lf 10470203538) (lf 12214255640) (lf 10470203538) (lf 10470203538)) (node (lf 614467) (lf 846753702135431180) (lf 614467) (lf 614467)) (node (lf 66527500738633) (lf 107764756545596) (lf 66527500738633) (lf 66527500738633)) (lf 3490079)) (node (node (lf 6936696433977169445004) (lf 8855419025868775440412) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912858300559) (lf 134153237889140) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153054011731837136) (lf 945864785747656774) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3391835))) (node (node (node (lf 79791760605864921497911300) (lf 107214061240366) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736874783047434250) (lf 1135030259721961524) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1794139) (lf 91268860657676) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 82209907356971112272592904) (lf 9664102416) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653868811560468630) (lf 138552827412566) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101206689) (lf 1098959680724336660) (lf 15101206689) (lf 15101206689)) (lf 8657969249)) (node (node (lf 10330320810210796666888) (lf 16107044888) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 47834058006599) (lf 909808494965243924) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726059) (lf 134153572876356) (lf 15906726059) (lf 15906726059)) (lf 3424565)) (node (node (lf 1319063) (lf 117659019165736) (lf 1319063) (lf 1319063)) (node (lf 44535523123217) (lf 945866978798223434) (lf 44535523123217) (lf 44535523123217)) (node (lf 16309182643) (lf 129754720993384) (lf 16309182643) (lf 16309182643)) (lf 3178857))))) (node (node (node (node (node (lf 155655) (lf 3309933) (lf 155655) (lf 155655)) (node (lf 1269903) (lf 138549740404776) (lf 1269903) (lf 1269903)) (node (lf 53331750363153) (lf 990907373118521426) (lf 53331750363153) (lf 53331750363153)) (node (lf 64329148440629) (lf 7748515319844572790844) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 79174032212100) (lf 4832264227) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550758539) (lf 963870381587365942) (lf 12550758539) (lf 12550758539)) (node (lf 121510733439179) (lf 103363488743436) (lf 121510733439179) (lf 121510733439179)) (lf 70926889558125)) (node (node (lf 114908697059465) (lf 837748700360425488) (lf 114908697059465) (lf 114908697059465)) (node (lf 1531963) (lf 131956428636256) (lf 1531963) (lf 1531963)) (node (lf 876647) (lf 107763280150566) (lf 876647) (lf 876647)) (lf 17249050849)) (node (node (lf 1261025489527668744) (lf 1135020364117164056) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 98531217821732469624815622) (lf 1062930883168428052) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 129755660517446) (lf 15772246187) (lf 15772246187)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (node (lf 6509830161) (lf 95663149350958) (lf 6509830161) (lf 6509830161)) (node (lf 50033618214931) (lf 666607518621007880) (lf 50033618214931) (lf 50033618214931)) (node (lf 138555110105316) (lf 7748569367438147846212) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11476787339) (lf 131954482479176) (lf 11476787339) (lf 11476787339)) (node (lf 61026049777679) (lf 1135009369000935482) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332555817045) (lf 6936741465019331723284) (lf 53332555817045) (lf 53332555817045)) (lf 141304224719069)) (node (node (lf 3422773267) (lf 9298122862643030704144) (lf 3422773267) (lf 3422773267)) (node (lf 9224227823600260169882) (lf 9298276037806919712880) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 114360618450986) (lf 7852597349) (lf 7852597349)) (lf 3326217)) (node (node (lf 1286173) (lf 1008892084880834588) (lf 1286173) (lf 1286173)) (node (lf 57729796874309) (lf 13154902084) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 14764802140) (lf 1957999) (lf 1957999)) (lf 3293509))) (node (node (node (lf 1543577607) (lf 878287698908119056) (lf 1543577607) (lf 1543577607)) (node (lf 56628540137479) (lf 102260219002932) (lf 56628540137479) (lf 56628540137479)) (node (lf 64327672045651) (lf 846777894142705672) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926621122665) (lf 8707809067571555745862) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537246859) (lf 138551552344148) (lf 10537246859) (lf 10537246859)) (node (lf 102816619585683) (lf 123151745450056) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890977949) (lf 882806691967041556) (lf 123709890977949) (lf 123709890977949)) (lf 1056879)) (node (node (lf 29139004497941) (lf 95663149137944) (lf 29139004497941) (lf 29139004497941)) (node (lf 138551150198940) (lf 74773770788872) (lf 138551150198940) (lf 138551150198940)) (node (lf 6912794663) (lf 134152364916786) (lf 6912794663) (lf 6912794663)) (lf 3408153)) (node (node (lf 103914386186381) (lf 117658213859356) (lf 103914386186381) (lf 103914386186381)) (node (lf 981897982089117834) (lf 882803389875388466) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856946281) (lf 990895284463304764) (lf 62129856946281) (lf 62129856946281)) (lf 3211601))) (node (node (node (lf 22541129293831) (lf 119859854393368) (lf 22541129293831) (lf 22541129293831)) (node (lf 1384489) (lf 16107044916) (lf 1384489) (lf 1384489)) (node (lf 16577650887) (lf 9002893888271801679880) (lf 16577650887) (lf 16577650887)) (lf 8389615723)) (node (node (lf 13892722831) (lf 702640710196887568) (lf 13892722831) (lf 13892722831)) (node (lf 1396180759362289686) (lf 136353267253326) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1827023) (lf 8117459186528457113620) (lf 1827023) (lf 1827023)) (lf 2023615)) (node (node (lf 3691192343) (lf 589848) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 945832893937762316) (lf 1728707) (lf 1728707)) (node (lf 108807456308923179341512744) (lf 120958896275516) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424553)) (node (node (lf 8117414157133615890572) (lf 92363808997416) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113813078204559) (lf 945863680263340100) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 990902981044699210) (lf 7852679219) (lf 7852679219)) (lf 3342685)))) (node (node (node (node (lf 1138821) (lf 3375473) (lf 1138821) (lf 1138821)) (node (lf 1564823) (lf 9150593959243499175976) (lf 1564823) (lf 1564823)) (node (lf 132506252353743) (lf 120953259155548) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727329169461) (lf 7748524327043827548220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1138699) (lf 13087719478) (lf 1138699) (lf 1138699)) (node (lf 1053944579064422538) (lf 131953610063926) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 121510733373595) (lf 120955675049996) (lf 121510733373595) (lf 121510733373595)) (lf 68726792364093)) (node (node (lf 114909770817673) (lf 79170474934288) (lf 114909770817673) (lf 114909770817673)) (node (lf 11585104750433446215706) (lf 138554572243056) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 120957419880486) (lf 1925349) (lf 1925349)) (lf 1157563659344281824)) (node (node (lf 6107127819) (lf 1008923970718318616) (lf 6107127819) (lf 6107127819)) (node (lf 127007486173319) (lf 91266445205542) (lf 127007486173319) (lf 127007486173319)) (node (lf 68727060930661) (lf 13556842570) (lf 68727060930661) (lf 68727060930661)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 15100813457) (lf 123156980039726) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020455122562727954) (lf 97865662087176) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 945863680867319876) (lf 7986667575) (lf 7986667575))) (node (node (lf 13624500363) (lf 14362894422) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 9298239979323086733370) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398294557) (lf 107762072190996) (lf 51133398294557) (lf 51133398294557)) (lf 141304224522429)) (node (node (lf 12013707411) (lf 85766739034136) (lf 12013707411) (lf 12013707411)) (node (lf 8389107771) (lf 12818645087) (lf 8389107771) (lf 8389107771)) (node (lf 7852564549) (lf 134151828045866) (lf 7852564549) (lf 7852564549)) (lf 3326221)) (node (node (lf 18143888187405) (lf 819740899725983772) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 13959422032) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 16375513192) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3227975))) (node (node (node (lf 9597689991) (lf 963877532305375248) (lf 9597689991) (lf 9597689991)) (node (lf 100617059377319) (lf 589876) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158293) (lf 945857085945036808) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756623464) (lf 945870277937086544) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 10537246853) (lf 1135024766928781398) (lf 10537246853) (lf 10537246853)) (node (lf 102266796662930) (lf 1008923970718318664) (lf 102266796662930) (lf 102266796662930)) (node (lf 123160135155868) (lf 1098979474081218580) (lf 123160135155868) (lf 123160135155868)) (lf 1007711)) (node (node (lf 83418980732527781374738436) (lf 4832264216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 21475328032) (lf 747674510333100044) (lf 21475328032) (lf 21475328032)) (node (lf 16577781927) (lf 13557497930) (lf 16577781927) (lf 16577781927)) (lf 3375389)) (node (node (lf 121506840682645) (lf 136349911810076) (lf 121506840682645) (lf 121506840682645)) (node (lf 1695823) (lf 107764488331332) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242064) (lf 891820490707484740) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3227987))) (node (node (node (lf 40133315338245) (lf 878301993364799516) (lf 40133315338245) (lf 40133315338245)) (node (lf 162734700568584) (lf 1008919572671742004) (lf 162734700568584) (lf 162734700568584)) (node (lf 9076798001593970114710) (lf 936823496263729160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599027)) (node (node (lf 13892706439) (lf 702640712344371216) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 15033172052) (lf 135802102669491) (lf 135802102669491)) (node (lf 106390194929471084095471648) (lf 936830093333495828) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8658067577)) (node (node (lf 14429642899) (lf 123151745351704) (lf 14429642899) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 1062926485121916940) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255283307) (lf 108864805060676) (lf 8255283307) (lf 8255283307)) (lf 3309867)) (node (node (lf 221199) (lf 102265856147496) (lf 221199) (lf 221199)) (node (lf 8191291231262545068174) (lf 1062957271447494724) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846332147) (lf 114361558171728) (lf 16846332147) (lf 16846332147)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 11677368366) (lf 2214830105) (lf 2214830105)) (node (lf 131956429430990) (lf 1099008064269221996) (lf 131956429430990) (lf 131956429430990)) (node (lf 112434676557187076642734132) (lf 936852083566051388) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5033271307) (lf 107214866546746) (lf 5033271307) (lf 5033271307)) (node (lf 12684976269) (lf 102260219117626) (lf 12684976269) (lf 12684976269)) (node (lf 138003407855771) (lf 846777894411141132) (lf 138003407855771) (lf 138003407855771)) (lf 114852675792889672121417788)) (node (node (lf 936836693155233932) (lf 9664364560) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 102816351084699) (lf 1008923970718318676) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 882806693175001126) (lf 1990887) (lf 1990887)) (lf 3227907)) (node (node (lf 12550643867) (lf 1135039055815114776) (lf 12550643867) (lf 12550643867)) (node (lf 1035941177349128326) (lf 882798991828877354) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639378441399517284) (lf 120960238452816) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3473729))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 417827) (lf 837769590141796404) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 108860778528776) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130743) (lf 1062957271447568452) (lf 16712130743) (lf 16712130743))) (node (node (lf 9887580933094851559428) (lf 16644595832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1071961176664260750) (lf 14630469704) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725987057693) (lf 115458653700116) (lf 68725987057693) (lf 68725987057693)) (lf 139104127525053)) (node (node (lf 12013756563) (lf 1080949679992307736) (lf 12013756563) (lf 12013756563)) (node (lf 4094074909) (lf 12818907144) (lf 4094074909) (lf 4094074909)) (node (lf 16443547845) (lf 7453331375972059414570) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 51131384569869) (lf 9297996768450533867548) (lf 51131384569869) (lf 51131384569869)) (node (lf 12175328513094792527882) (lf 14764728412) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 1098979476094484530) (lf 16175194287) (lf 16175194287)) (lf 3260747))) (node (node (node (lf 11208351879) (lf 1135014318145765392) (lf 11208351879) (lf 11208351879)) (node (lf 127005875314855) (lf 123151745351732) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327135043605) (lf 7674692286165279014920) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130745) (lf 1098993765584797778) (lf 16712130745) (lf 16712130745))) (node (node (lf 3154255887) (lf 1080987068958376032) (lf 3154255887) (lf 3154255887)) (node (lf 1089973376620322962) (lf 1080987063388209224) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1826911) (lf 9002857866071852417044) (lf 1826911) (lf 1826911)) (lf 2105595)) (node (node (lf 83418980840616371656237060) (lf 131948911951896) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 21475885088) (lf 9396019212) (lf 21475885088) (lf 21475885088)) (node (lf 62129454243881) (lf 1507432) (lf 62129454243881) (lf 62129454243881)) (lf 3522845)) (node (node (lf 103914386137229) (lf 1080949679992766492) (lf 103914386137229) (lf 103914386137229)) (node (lf 100949364644900102929432590) (lf 120958627864668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837136) (lf 107764488405060) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3424599))) (node (node (node (lf 40134926016521) (lf 1008913529384468508) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416524425) (lf 131948912214068) (lf 12416524425) (lf 12416524425)) (node (lf 2031830) (lf 81373255860236) (lf 2031830) (lf 2031830)) (lf 16846315739)) (node (node (lf 9346855575561) (lf 9297915697060171284496) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925158) (lf 119861129461846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304993) (lf 9002956945263654748180) (lf 15101304993) (lf 15101304993)) (lf 8658034801)) (node (node (lf 963870385950048390) (lf 14362001432) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125357547602052) (lf 9932890132) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040960235) (lf 120959433146436) (lf 16040960235) (lf 16040960235)) (lf 3506479)) (node (node (lf 778255) (lf 1008898681950765096) (lf 778255) (lf 778255)) (node (lf 1712209) (lf 990900776048754758) (lf 1712209) (lf 1712209)) (node (lf 16577880243) (lf 120958627938396) (lf 16577880243) (lf 16577880243)) (lf 3162467)))) (node (node (node (node (lf 1597587) (lf 3309941) (lf 1597587) (lf 1597587)) (node (lf 2214797329) (lf 8264979110216524578862) (lf 2214797329) (lf 2214797329)) (node (lf 1080987069898670224) (lf 7231790284410349322248) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135043461982863588) (lf 7748524331441874059332) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9597722763) (lf 13086916680) (lf 9597722763) (lf 9597722763)) (node (lf 1941645) (lf 123157785346106) (lf 1941645) (lf 1941645)) (node (lf 9224371956933029675162) (lf 7748524300655548481548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180253)) (node (node (lf 1543675923) (lf 131951059927056) (lf 1543675923) (lf 1543675923)) (node (lf 7010609527555859234970) (lf 1135039055815114836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 12349423658) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 12550627467) (lf 783712102706954268) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 1564856) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177957) (lf 120960372670546) (lf 16175177957) (lf 16175177957)) (lf 3178821))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 15302197380) (lf 1008906378532012084) (lf 15302197380) (lf 15302197380)) (node (lf 1089988771729391762) (lf 120955406614536) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577781943) (lf 936857581124190278) (lf 16577781943) (lf 16577781943))) (node (node (lf 1206980094170578948) (lf 1135020368882270286) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 32439284441139) (lf 16912449608) (lf 32439284441139) (lf 32439284441139)) (node (lf 105181121531399715726983196) (lf 134150351650836) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 9445872513899808129212)) (node (node (lf 1220629) (lf 92364614205464) (lf 1220629) (lf 1220629)) (node (lf 12685107357) (lf 909801897895477256) (lf 12685107357) (lf 12685107357)) (node (lf 7449944167) (lf 114361155321906) (lf 7449944167) (lf 7449944167)) (lf 3277077)) (node (node (lf 85837127663781805736280076) (lf 1080949679992668188) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416439435) (lf 15838576735) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911023) (lf 891816092660973628) (lf 16040911023) (lf 16040911023)) (lf 3408207))) (node (node (node (lf 13356032135) (lf 548888) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981531660455) (lf 688180) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12618104422856248573974) (lf 7674728314962298044424) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17249018041)) (node (node (lf 5301985295) (lf 9663873040) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299797) (lf 117661569302606) (lf 64325524299797) (lf 64325524299797)) (node (lf 778319) (lf 8117450179329202356244) (lf 778319) (lf 778319)) (lf 2056439)) (node (node (lf 10000416900) (lf 1008906378532012056) (lf 10000416900) (lf 10000416900)) (node (lf 680003) (lf 882810539720867852) (lf 680003) (lf 680003)) (node (lf 66528037642313) (lf 108864268189756) (lf 66528037642313) (lf 66528037642313)) (lf 3522847)) (node (node (lf 8117288054694580748428) (lf 9298239962830412316700) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 131405666967751) (lf 105015977771068) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541456) (lf 990900782021443654) (lf 140753663541456) (lf 140753663541456)) (lf 3490139))) (node (node (node (lf 79791760605869319544422404) (lf 13087653934) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 10994736881380117200906) (lf 1135039055815114804) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51133398278219) (lf 828753600296828940) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 10035389081661512728588) (lf 79170474770448) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 136901614297257) (lf 123159932829786) (lf 136901614297257) (lf 136901614297257)) (node (lf 9445746397716005126304) (lf 93469628776486) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1056881)) (node (node (lf 10330320810210796666888) (lf 16643981336) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 47834057990151) (lf 936830092729516052) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943819) (lf 114362497499206) (lf 16040943819) (lf 16040943819)) (lf 3359031)) (node (node (lf 1319055) (lf 119858042454056) (lf 1319055) (lf 1319055)) (node (lf 62128917192783) (lf 990902975072010314) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056519836713138) (lf 134152767570024) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3211625))))))
set_option maxRecDepth 524288 in
private def p27957 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3415a42bb869a0aea1fac4e707e9126e271849a86eb0d841ba43cd86ca0f321e3c365078d0f161b283c487df139c1f743ed89ce0fb21f9c4e707e50bde1a582f685f70d2c17d42fd86960bf221dc36708750c9e1a4832686430d24190431f86920c7a221c367088510f61b3843c87330d8c1cc446f89ca11ba17cc34b05f10e5e1b1839687270d8c1c9439586c60e521e4c36507910f2e1b283ca88830d9c22044a389c6128a24fc4e3093d1276271849c8943138c2504e7786ca39da27fc4e109fd3d7e1b38f5e9f4314e47854eb786963ada7cfc5b70bbd3e760c08f9b8fde1d2641387489f3300bc1b84f979e460dc27cac5170c3d1d9e41387668fb31fcc3ec4781904e1e027c9c05704253e462db85d89f1f0a0418f4f8d80e630c27c5c19703b9097612e825f001a143411f4f898c263e1e1b88f858f4e207a7c1c1231c353e062a786609eff03b4074802086e30d641b84f7d8a3200641304f7b89b21c042764f799972359c0d88c8e887f0d9c21f4163869a03940b14f7784360cb47bac18b03793dce2278e2c9ee3115c2278e2e8eaf1e743ab4483832219b421284829edf19d419044f189b213c21bcc03706f13db62d985b10a41209641388249ed7136410e84b509d93da606681e49ecf33ec71a844d1ca9386e1ac802f02a63c8c1b8443f8bfa10fa706c7050b421aea66bccd71c3611347064f659afa32fc2268da4887f04ec21f432386920c8a042c03500a602123b8c78f0ee13d8e09884409ec3004c00c80849ebf138c272843a9ebb153c2a586ec858708dc1614f5b86ce04c421f4f598cea0c8a7abc573046a3b1276dc7051db520061b3843e8e4b20043f487249eab00cc0444d899b12364c1e88d9c9d4b17443b9cea50ee53d4e06b82aa864b0d241924f51869219d41924f4f832e078a7a6c6ef0c161a527a5c22b019a045a15cc34d05713d2629485689e8f0ad42ddc5bf0b7614821b6c35906d93d1611a809504fd3d0e1d5852906e13d0613882f904c93cfe61880fb19093cf601f81589e772c0458784a9160d3ce637886949e6f341c1348d789e630d242f785f3064d3a661ae85751d323cc279ac02d1e5d3cce1a485ef0be60c82798c235013a09fa797c52d06e51dae296857306b208d404a802d04fe1dac1b947a78fd21e9a796c53b008608fa795c5390c3d1d063f487409e5319741824f278d6a1882792c35903663acc76a8f238f521d0e3c7874298eb31c463a844b18c53c8628a85170d013c7e28785110d013a062a88e809e3b05340de4f1b8b56035c1544f1981ca045a78bc6f506a51b0e06680c70d86015c0104f1586b214b41b74f1399120a6c6ae4f11812a3b2a787c52b0d16165a786cef90e061bb277bc22f1ded1dee14182850795046e416877a822b046c0ff81149e1700fc11f411381ce044a784c13b08851c8e39187a09e0f00a41b74f0585d63a02781c0211d0e0b2c17c4f0189ca3a24010819304253bfe3c88efd907a1dca77dc8350ea13be6338866f0a413bde07281189deb15fc2e14ef3814a0f220f7c1ef01fd3bc633984c90d7d3bbe2d585d09ddb02941e54eeb868a1b02774c0e502293b9e26c82291dc613bc772c7990fe31fcc3f84ee384520d5a770c0391cc2008276fc66d03220c3276ec3490cfa3b6e2d886ec9db3138c1a4867f0dd90dde02083769daf17f409d82d283cf17b429086330c4507960f281fb03cd3b162858ec50b2d3b5616e845702460552769c0ab0a321454147819b00411c8e41787229da316dc2ee4ecf8cea1bb2766c6890b2d3b2e01280fb01753b26389879e9d8f144c28683969d8b200c41687f69d8715c42c94ec18ae6164a75fc36f1d7b165c75dc7a3100b20844024eb98d16185275ac1a702b51dae75a876a8e331c6440e86149d6f19040ba82f88f631ec475ac82d0f3d3ace297802f08ae0dca758c5fb0cfe0b52399c101106620d4399473f901a1cfa757c1850c9e3ab63a687f310513aa62da85dc82c716dc15c415d8ce6127a046c16300220572045c08d001a022a2ccc3651d5116562cc85030b29178673081588bb7176c36d85e09d5715c42cb4ea98b0e02bc1e44ea38cfa0c82730c12d0256084a3b0c5691d461d8215bc34d056d1d8e27385c107e91b0e0e081cd018e084c09587628d831b0436b86c28ec7034401081c1039a39821f8c4e707e11c8639087629d4f1b542e8883b1d4b20f440747ab905a1ec2389c7130f553a8e41687fc8f730d843dc4ea1905a1daa74fc7ad0f651f4638c87d08fff150c1c247158e2a1ffa3d6c7150f593a761b0853b06ed3a6e3da88210f9d3a661db871d0edd3a5e2cb87b1105a200a74acc87053a324a3dcc53706f10ace1a682b28e3b1c743dc4e93905a1d82748c36106ed1db6410876c9d1f15142b44e8d8262058239bc8150e6d3a2e11580c903bd3a260b7817300413a1e0b8816d00413a163398199093d3a0e06b81009d03017c1314e7f8f0e20f44184e7d825e0b4a313c08101060082310c6270a22188273dc5f305a539e60fe820503c539de0ca8199079539d60ff820703c539ce28b82c904c939c64588425115d39be09780210a3e0b52736cd6b0b9635a2735cd450b96350a732ce651cce39a655c840b1215399e20283fb15c53996583891f080e2aea731c0571cc3016c1094e5f8072058272ec22906a5) (ReplayFast.packedGroup 6 0x67416750998a62187a84bc0490495420e2e09082a12b3eac20d509380ea0612847ced7211e0b42848c6df0c7619047ad849ea11f17ec24f508d8066021a76fc2bf1dbd42260b59088a11704bc1674f8989da3e2434a508989ba18bc15f82e70f0a1b52843cf7f057142161b383650939420e07882b8a10318bc17341ad8e6e06b407e50198c1e053467d47c1a0321f0283fc19d042541f610383f0907316ac1208f52837f062c3358839037d41ee3a48758a0f3098417d50778eae1a523a8c4b70ea141d614182b6a0e7093c15a82b30dca083417d507185023eae0788faaa0df02ec836c72f0f5141ae2b490698e2a1e82833c063048209e2768c2991da1419637186bea04308b481050639cc2057a830c67d05120c9281cc3492071417e0198f07004141761038118806f00dc74e505b8e921e541ab4fb780ba11a42a683988377085c0a481871f6e06ea82cc199098e078a7e0c2291f81415e097815ea0ab143c28d8622a09f0a1c82747dd8fba1fb2829c355037e41463aa87989fc31c1c7f0504f858e0082826c2730565064e0c981950c4d412e2798c3e8193032478050238316408a824c193032a0082811c3352045411e0b381848e77158c03b873aa08b1cd40805043832e3d427cdc4f11f36061a820c6d90dbe1afa81fc59710131cbc404503d8262057a81dc6390dd90f562d683d4a07319e419190378bee1bb23aec5ad05511c7638e875ca06b00b405f503380aa021a818c585051d40be33e8324a05b19cc26286bea057062c19681bea0530cec78b50279dde3d4c1348100a04b3fc43708324a04719ac18750218e1a13fa80fc2290e0213c280ec697203720743c950198fae117a80bc075020140561138075202713c47cd8184a02300f474e4fef8dfe3fba39ac7490e69403e78d8efd0e61403604180cb0229402e1a98fb50309402674382faa00f037c1eb50058cfe128a801c59f0a41400606580c500413ffe1be8ffd8c5e05ac22f4ffb81b20f5c1d285d09ff3035c07fc3551f9603fa7fbc67903360b341934ff58b563fba7f9c0e51fe30a0415b4fef9f9e3ee42e74fed8fb61d3a41cc6970eaf1d5c41c4feb845e039c08c4fe9832219b41874fe7832212127f2c05304c107be0f781be9fc714cc1ba4fe1845a132c27f4fdf833212827eec5a907a93f6e03b81009fb3113c7134fd78aa20e627eacfb10b9d3f4e0d1867f09413f460a481bc9f9f086c7e64fc79f8e1fc63cc87f109e13f3637f83549f971ce43cc4fc981ca0ada7e3c70106a93f1601a823e9f8703947d64fc18e020d5477284ee9f7f204c2e84e5d8e0239727dec67309413eee2d4837d07ad3ee63cd88189f6f3bec3a34fb19f6213c27dac74d0f313ece2d485d09f631fc440b4faf81ca0a047d6c5b7056d3eae2e082b69f5316b415547698ed2206239dc1010e7617427d3c7d10f493e3e27686971f1320743f64f478f321fc47bd4f438f4e1d727a0c16903013cbe6ac8d1f1a961dac6424f258e3e1faa783c04f00a2084a38dc71b0eb93c0e0fc87fa8e771cec40c4edb8b6a0fca76ac52f1f113b3606c81009d7f16d42ef4e99889632ba741c7870619211609d85fd05a9210e006801702c1210605981148d8700e4361483f9e82098241ec34b1e0520ee1ac8ebe906b0d347a348338a563b32417c3491f1d120e26d8482905b00a47a148278ce23b6a410c09d1d3120561ac8f2e8fff0d6478347f3805e3c923bdc3650ef51fa61ad87fe8fbf00bc76a427f846a09fa13ec23504f90eee1ae83ba8f3b089474144ef89b213ba1c0c35b07010e1e1ad8386849708cc125424984660922126c23304990ede1ae83b6858b08dc162436f86b20dba1b5c35906d50dce1ac8372885b0d7c216438386b60e0a1c2c35b07090e261ad838888530d7c214443186be10c2215c35f0855121626d848487ab137c1ea475b8f3a1d6a3cdc79d0f351e163ce87848ef31e743bc47698f3a1da239dc79d0e7507e63f981f88eab1fcc3aa47c38fe61f0a3c7c7f30fbd1ce63f987388e9b1fcc3a6400b8f1e002a397c78f0e5d1c9e3c787268e371fa438d472d8fd21cb23e9c7e90fa5204e40a88128efb209c3be47d7904e1f5a40ec83510651f7641a87dc8f1320d43c447f7907a1fda38fc83d0e3d1f6e41e87da8fab20f43ea47bd907a1ef23c3c83d0f0d1dfe41e877e901b203440e47e5901a1f923f1c8210fc51f2641087c88f6b20843da472b90421caa2d7c82f0b5d1f1e41787c68a1720b42854711905a1c423e5c82d0f951b5642286d4901720fc36a47fb90861b523fcc8410da91fde41d86d48b5f202c2d7450b8fee142a3afc7fb0a151d763fc850a83f31d740fc475b8ebe07e23acc75b03f11c7e3ac81f880171c7c005471b8e36002a38bc71700151c46388800a8ea3087426c84ef0fda20d43a8818b037a20cc33586950fd620f43c382dd0619117626e845c88b7137422d445f89ba117a1ebc4df07ad0ed61ae83b487730d741dc43b386ba0eca217c35f085d13b626c84ec89d713642754f7b84523dea7b7c3491edd0de61b0837882bb138c0ae408584e602127acc3491eb13d8e1b38f629e0b15447824ee38e023b8a784c5fd1e113bb61b28eec9d670d647594fa580aa3b1a779c3651de50dde1b083769f4700f47484ea386923a8a742c4c91d0901060208e9c856b)) (q (ReplayFast.packedGroup 6 0x3aec79a51cd803605828e5c7a90e5e45028e4c12f02b1471e1e88384a38b0dcc8e1d06d017d47061d587fea37f1514024826904913d1e11487011e8e0d5a213d06d06dd0dfe213837f0e2146f603980b8a377014c04451b98be646de09782d4a36b442c83688148ff320943fc4385809a151c1c247178e2e1ed41db51b389c2139423951b1825e46be01f815ea35b11fc55b47198e321e928d5c5331f4546a62998376a34f004421e51a58a36110a0a9c1530f51468e193834681bb17cc16a40db81b6037438851a185fa0c0a8cfc29f03c51d7606f875ca33b3c8c0a7519b868a1afa8cccfbf06ad42de33690b71dbd0d4637f83509f7f3efc3cb51978a6a3c2a8cac12f1e793d7e2f88f5ea32704c421e4bb18bce048c1b8879f0f521e9408d874317613c261b38f08a32314d47e2518f8af60f128c6c0550729462e31581690df60d5c3ca87490fae20940c2845f074a193a8c4c67f03460c928b1c52d22c53f5e02f8fd69d9f1c147674567a0d2159a8c3c1351001461640f8614a30701341245181a18a127c0cc83468773025c1dc517f8a1210ba8becf4522f70c1c1a351798ce6126a8bbc47f15d945d631e8520a2e715ec1e451718b0e0f2a8b7c4f3082d02de03280b6a2db03ec060516b812e02ea8b4c0930e21459e266819909a9458626684d522bf0664251511988f618d423950b38e0611ea84bc6890975414e2a183a500960e121dbc0970ae20eda75cc2eb04c53a5e2a29096982f11642394c1585d60b4a0a9c74302a5303632090b297db143c28683d9072e2f7e00a83c897bb025c2b88e97076d2f36143819f063d2f167d38372977b121c7b14bb1901a2e6e16287df066a18525cac65d1e4d2e2610d905296eb04a42f5842e96e314c43124b6b80120b125afc5730b2d2d6e32e862296ab19743104b518f3620aa5a5c6fb06ad2cee0aa873f16631e941b947218e421ea239ec7110e791d065af9119171608cc1a4834b069a457c8b08b55059e0b44872801b0bc6146c1478741178a2e246068b9b06b211342b98bdd04ee2d2c5b88c148e83457c5ba834906960b3c168851b069a006c14785e3023a43945aa916116be44645d3845716620a6c3a08bb096630d645c5823316b62d4413b857316622dc45b5474188ae0d642c58b8b04661b8c36e86bb0e822f345ca82770ae62cec5ef8b71905a15147a1474188ae00bc1a482df0d163ae4526881f065a1d025aacbbd053e2d525afcb710a5e14ac5af829f17d92dc61a4834b178a14b48888b71053e305a896c03122594596008801b01a1458e1b98ebb0b2545861a4834b22213ae622785e51d712f1615e8bc4a2bf0d241a5908aa2bb00c40859032906715cc41943b988fe0ee28adc07d0e4a159a8acc5430acd45568aa8806a2af014c84651558e5a450274fce9f076d1dbe3b7872d2215454e2f888008e4700a41b8872300f92e2e5c5915304e22e7a8a9c34b069a09728a8c0290e4e1ea41b747598f021d628a7c5150b49453675681808ee743843b98f52a297116423b51498a621ac430e514786960c027c1c4571f05451628d861ea287003400b815e97e3005c1324bc586920d2c5f891111789450604a80baa27f172c55d513d8b0e02bc147513b8ae6142a3a0c74102a944e62ba83b6a26f09c478551358a2a0f22899c4df01be07e2898c55100be0992897c57b1dd944b6043912b802a0342894d0510379449e1ec85988703150c1c05125890e3bb2891c461224301541cc511f8a6e0dd288ec4f308e5446e2f8861ca2330d241a582d7827617f416b51178af6169288ac4f308f5203e40785d0a227010c74e51118be60b42887c32d149944361848a4ca217025405f510989e61352883c1d90119441600d815ea20715cc7a25101869643fe32e8302a1fb076472f50fb8d62188287cc643060543de1d2854321eb012c1c350f388420fc2878c4611eb543be29b8378a1db179c30950eb8be23d8a874c03521cf14e411f50e586920d2c16882cf0a22438e008823ea1c316ac2e74edb88263b6a3fbc66b0fed437e19c832f14854376197816b0c5e0afc1738f170efe1e4207fc6ff044a03fa86dc517072e436621b846ea1af1c242ec50378bf640da34bc66b0d2d43562798418a0eb00847bf9074a1a714dc7d150d18e1a08bc20a84fea19f0adc15c828504a61482866c62b0c91432e2be85a487ab037c1ea50c98db21b942ec50c7809200a403f872306d943160d1867f093d3e263798f88a187038407180209f973f2c1ab50c1831619ac18650bf86823d4285ec63f05f942ee317816b05d111760b4862b08b942e63c0878aa16f1e244054ee19b0a0e7c6bc41bf866a06fa3c2c4f1216a1e143fa40a381463b8285ac1670c5a0ba27d9c5611f6542ce0ba846ea16318ac3254135827204d410950af87ea105a856c03302b542ae00780150111404e1119012a1530884853c3391e2d42961a481970425428e26384fea143065c192509f8dae177a823c075208d42060b59080a13b1e243c9506ba0d60dba821c34320853f9e3368fe6a137065c7ac50278be6188a3a9c18d095e3c7239bc5ab01ae1d3c3a98efd0e6e204c81341ef84321ce43aa81ee8ef717047d580f105721dec128825307320fd23c1c16b0c5e07e43c182e6a08b08640a38075208a061a792c4d902d23c94278508fa11e) (ReplayFast.packedGroup 6 0x4b4602c8396a4eb18ac1be927508bd4b3e7ae8264a59b152c13c52cb8c561fda964c43308dd4b1e49a814d12a941760fd905ca58b15fc7794ff7803e3fdc7b64f1d83fa3c7295bd2b70e894b0e73f8696a53b10cc94e4a638952298a365c60b0df21b2a960c05102ed4afe37782170292182495852bd87f22b9295dc3370ea5491637086db0ba64912940c21b066e0d4a71fce3f25014ae621985fea56f063438f52b58a2e146c2e152b3828e0cdc930c21724c20d4a78bc14904420cec25c8f1724c31e543cc87490eaa4982958c1670c5a4532957c16723b54ab617c82f702e20982276c6f3028e13b2955c20d02313c7610681168eaf12e43ab47ef83160cc478e47ed82924532276c4b7042e13b43f787ed0e923bec930d26103011b2e36584ec8fef1fdc335833510621a52954cccd09e633228fac5bd23e94a8e0ba92a318194a9e37586e90bc1476e11091daa54b052c306914ca54717f417e51db828e0cdc8ed52a1849e0bfc13c529f86ce17f4290529d859e17fa94dc031011119462f886228c9b1944362864ca5334a2c2ed4f4d81e6084a365c7ef0fda209440e864b0d963d3294bcadb159a183452d52958c1a29aa949c4a3040a11ba275c22302ce13aa948c0df0f8305ac3e047578d2a1d5c0de528f8c1e29a23dfc81d0f7d0c2e335830a8f830df431787c09bb737bc6ed839d1ba138fe71f8e3907423892946c4c91fbd45368a6864aa51716d420c50b789b642da07ec0fd0e6a411a7cec01b002e03ca275cf9d09d54a260ba82fca50f4a2494389a8a513051c0a48a76a50f052c4eb49af93aa49444d747c18f820f5a942c22b09cd4a0e25b833b1cb931a600d819518d14a0671f8e2aa4ff059c909527d8942126c0ce88008f0b1be43c2527b9f6a480a3c2c2230f0949e60b38180a4ef1314250527583e60f5a939ce6102ed49c637586e90dca0bf418b8212a0f741ec0c0526f8e02404a8ecc221028e0cdc8ec8182a4db04dc109526b8d1e1a2c6fd52698a8e0e22933c1a303361102756c1851d5a192a932c17505f5498e00b8086a307151c8c1524f826e494a0f4c111249e04520c3c14702f9060e0c381e9030549860f681bc8ea31bcc3a8525f872e03b41595069a4b2017c2e08e509e933d24834836aa4bb066c313500b8442402a92dc1a3064d496602f8260a4af012491a525580ba11a41cc525386260b52928c2230c5a059c37c84f10fde1d243c088252426060416e864a98bf338462f8cfc85c7052c30682e2a49f08bc20b524d8dde182c3254f038c5a059c781524b80a6014417e52498e4247b2923c1672025491627986b8a45f003c91743878f3e1c4c1c3472584421c92921cf9d09e149061be845ea47f06040f681b8a47b08a41fb87249f8f08a43924f7b841a044272ecf7b1dca3972392c7011f8d01f6392807ca47704d4221523987b6166291bc65d08f50306316864e817b030400080bca46b00a48a8807ca4672094408523181ca0aca917c015010d48b60fd8207022148ae11581dca4530f6c779522780aa0e5a162c5e702460b12912c56706dd488e2b8883aa44308ac088518782460b0a7fdc4091ff53d7e7af9186a19f16ec867478389ba1e0a7cdc2231f35427e370909e9e4b088c792483d8a3e20f241dc52d107531b61128c6ca3a714ac8e9516d804a45b23b9c5ab0ee5411e10f90469feb1bfc7fa4ff9844a3fe280cc4b92031405620390148ea30ccc3a851ed8a5247b2767c3491d9d487e01683729d5714b47554fbb87f63eea637c17118dd3a5e1348e96a1b318e486c50c1866a4302851c22d214540a610d9028a0b308b482c4f3586b23cd2416c35910593b6e0738eda9d0b138c742521d83f6081c08b51c18a52470290dc0950ae609f290cc487079502de1ae8097016e1c420b0c03f03b6058290bc03302bd485602a8f54a42718b4173521185024622907c4c7204148360cc849ea4171b9437085ff1ed9482602e8394a40f08140fe81dea1b7005c0b790da9ca315241cb4e4d80b2084a720ce41123a0ff45714e41880e0fe448a4e1d9c3a101c202891e9c3b24742048b0698df095417d4c6d869e3bfc7a94c6982be077a632c22b01c6084a62fc45108ae33e262ecc5d18be31bc1d28c6c98bf31746348c5f0742319262ece1d18b938a613b808a9c3b31bc70e8c6c98bb31a462e4e1d98de0eb470e4c6d98da38a2637c3a918dd38fe71f839d0736394271fce4d074e3902711c545049131be1d5839f1c7d31b61d683a31c4531a66368c6f073a31a2636c3a7073631b2902d03705a9139e27380e70425480e110818090cb219429052018436089411088daa3ff1f8c3e751fd884a12bc67951fb86560cb44d351f9857e0b828fbc587015e13241e54ffb8b5203643cc87970e721f0c4098ffb020147d62dc8520a3e71b841f84ee78e023b9a8f8c6db0dc21ae283fc4e320fd47be1178415022d40ae10d902a8587179c16151ed873a3e628f5c32903b947a62f9861ea3cf42c43ea8822a2ff14e48bf51e58a7200ec8bfc271047d0ee623f917f0771478e13b808896b714e45ad51e184e643a285ac02f06e21e7c08d8123058642d470d5177888a45da8efc2eb05a147760ed808ca27708d4292913aa3b706048eccfb506a5475e0db80bea3ab41a47a451d38d1218428e8c3070ed5473e1ac84511066))) (q (q (ReplayFast.packedGroup 6 0x408c73f8694a777259c485807313e517b62f785ed0dd92d4611286fb16a20d5a9d1c5390c493f6e11283fd1fb53ea606f8fa89da33f0c38684151da24e8a9dcc5a10bb54ede37f8229080a1fc29dac6330c6214829d9c35703e61e543a49092a08f089482d9046a763168486b53198b3a4c627e5c2251f9604029d7c40f0b6a4eb638685de88bb05a431586fb06ae1e543a487d7104a480c22e844f0c953ec67d88eeea127087c8494fb59f6a4cba278c6fd09e14eae1df83f4a7531c0c35c53a78da21742278c227081613c29d2c46d00ba0e629d1c0e523dd1cee2d580d70e754e861c992e3273f15343764a9ba1be2a6a9cecd551ab21a246ad539b9fae0ae42e092e29caf11142288e5698bf33f47b88c5ea6a308949a85233844a0d52866c55f0b5648cc8664a9b86562a6a999c6f72665395625684251ca94e666728e4308a6387a9c7d38f07d94e5e2f8843a99fb33f471c52d18a2e4b429cad3611aee36ac22b8cb8a727114c6ba5233a46617429c8c4ad0c123d9a9c7c39900b20fc29c6cd77075630fa9c5cda11af2113465d53899aee367c2268cb8a70f16a41fd85d0a70b1b8436b85d8a7071bec9c0c2290fe14dfe37086d70bb94df63e1877682af1c242ef415182ae000c0a8537ba2ce48ac26a5379836606dc65649df865e277a6f0cda71b060e746bb4ddb9bb64ce46eb839b1bc14d160ec9344a4ef19cc93b52a38c824a8a803c5ad200d436e31c90daa51b19cc94652658c82499292cc55124b148a62bf9228a1b305bc86c509b8686426a05bc025016d0dfe1ad837e8e77102439d53779aae4dd66a5839d1a9941a62a59068a6e727ec2b28ab2a6e30f7c728536f9d760daa9b6c22f09fd472e01691cb06dd4d9e08585daa57b004400b808884db09b43b3879491ab233446a84251189399e9b38e6725794dae0558317026e06929b4c0551ca14d9e7338b06a6cb00cc95353638a660de29a1c185267b3ed41a74f878a920f94913405380a64d327b2c6e10dca11bc102849e8fc71f8c3d14a1da67a26e24cfca1d065a267a67ece57089a33f230bc52f005e115c7c386169d334d0c74c8f64a6c34d8465f8451195d4d8622a84531af94d7e2e98114a6bb08bc2088112a6b7039408853598a96097a2e7c5cf265d4d5e6188d5704d2340a930c14924c14d567738a00a6a715241ef85c2a6a3173c7e6532d9aae352c1d58c30a31701e40c251398442462a7dcd32d1575173e7dc85ce98e7027489c471b88a21114639404d809a1c6a9a7ccc7199e112c6654e1b824a113470d534d8a9609829a5cdb108ae32f29a4d34908ae11346fa53499bb2113c6e94c29a692307c611844b18514d269a48457089a31ca9a4cc67089e31829a3c5cb18854d1601c8e8ca6874d0c7b24cb3996632e46579177196d4d0e22784571ae93b862f286149bdf303423c4d6f9ade30ec6cc83ab1ae535be6b783a7075a30d26b7cc41075235e261bcd6f188230dc1ce8c349adf3b841d283ab1add31366e88c4d075637ba2b2c5650ac62c3270bcce10752309a62bce1718b6314c1d38c569c2f385c1d683ab1c09385e70583a91c2d4d061f28ef49dab00bc22b8ed4a62717f4989503f8ae6025481f80ba9dc7352c6a6839f186136169a08ee31af20e6c6c253419ae635fc1ce8d98a67f11842394fbf8dfe3efc7e7533d939a0fec4e1533b89562bb299ccddb074e0e846e7533795e212d44e646e98dd61ba499ac13508794cce2af85d0a66333cc2258cdea65f1bfc1ab532d87fe2ac22e7c6ff0b9d3a6674c8cb69dc70e841d38d6e8fe31fc47714fd58dfa3f52995cfb91f994ca61148221043624d278cc51105a90a5e14b84f31e314c9e09885fe9de30d1477852138afe0f6c1e2430da42607b41864f898c1212cc7c45325886611da991c04d04953f4625c8fd0a5874b0c81148e9866e0cac4745321898e3f7a519c0d901ae28ca98fc07509e63092926c29f0bb542c601d80d094974ad4525862296a32d448584e359c5613cc71a48239046493298ec5770b494c6e37086db053e0a6c35d53198b46148298bd2fd00413e4e37586e925ce3e4c1325315a2ca397a989c13b08814c4626286b8920f0cac483530f9c82242a934c04d24d14c36018808681fb01d407e530b83f613fa984c38d00c148fe10b8147247d44ae006912aa5271b843729292a60f37c466482df1b8545661ce9158a60b167c2ed530386523f1a980c2c7068d494e37586e90dca0bf410992fd24a54bfe29885a4a5fb1bac374813324d9466e37086db0996466a97dc287016149760cf925ca5f308bc0738411022d4bde17c827505f94bd60558580a5e704dc31352efa5de4bc64e8832f13614bbe941832d15414bb637086db16b61aea975c0e707dd4ba60718060a36f465419f91b6a5cf016c96745818b020a3a972c22b019a0442971c54907253dee0fe8f7aa5c3038c0b880609497143452552df802a003412a8e8700c136de16c8db6a5bb373466282dd1b652a1e0b48167150d4b6e637883c936f0cac19b8339136d4aae0fe92aa955b47ec55689b3067a2922940c2a106460a3a525c50f0b8506e610d8337250241440dc49a9a5b626a41968a4aa5b70cdc19589b4a59f1bac37086e90db64b3a96cc57f07914b5e71a8e59073a392a96ac0e7082d4b4e050809f04250c4e09b8313059d) (ReplayFast.packedGroup 6 0x10cc8fa4377878a13741bb8af7242a3fac575521587ee0ed426e8afc9fd72f0c307837709ba298257bc37715ed0ed638383b495ef136c29dc4dd15ed0ed6262930b24ed0dde29d800106ea3fac1da8bc309b60ddc5f584c508962adc604839b24293fae29d847117862c467f5928f16214a561f683f108c20e2c103867b09453fae30492949d5f4a4c1f6467b8cee19ec290453b88e22bcc1da847127ea00041ba8feb12e90f161e293e90a7611c475753f595961b4c0f586c90c9e20ac3cd83569d5f00041ba83b517860ddc5f58ab315e63abc4ba453b878a0ed45e184d9181e14ec5f5845115dd4fa69f493f389ba2baa9f4c3c5076a00041bb8bc29fd72fac757c3a91d5d248e26d87c5163626245628eaf00c601d47f58922a7832fe41cd8beaa2eb039c1f94fa788c22dea1bbcc0f08a211545f583771709123e2978fa6878b0f1426d84dd0f8e123c57b47c789ba136457c448f878a2f0c26284dd15d62bf43078a60878b0ed400087c7091e0f141e5800f1d222faa589c47115fd0f1624787c716260f14892c0ad07953abe36981eb03ea1b247574b2d8dca0f942374b13891e136c26c84f715fd0f1624787c7078a2c4c23083f7165a084437583f2965b2c4c23287c709ae084c05492189627123c3e38bc309b60f14589844b15d92c4e26d84d7165a2ba45fa839b156d2ba623483e704251f1626f84db1625123e3e383b51786121c247912515d20efc3e284f709ea302422593ed0fa21e949f483b518122cbc1b2800109ae4fcc744821307ce0fa423793c122e94fce5e1852f076a008c0198fa727d70ea45a353e99d662e123e2cbc3076a449424387c5261d3d2e0738f4aa68b387455c4ae995d22f0a8e6c00f23994c3e26c8aeea24b0ed40008e4186ea2faa3e3cbc30f8e0ef4574c4df09b22b8c262847115ba2ba43048ae68f8f15fc2c1800106ea0ed45e184db09ae148c27a8b2f17d61bb42318aed0f8b112c604452389b6136457f440d9c824c3a1dac53b17860ed45d485cb0b16149c1fb83a7224a10343e287c70e261e849a28eb306d63c543ff84510896008c0168b6327d20dac22584510ffe13649f593f3180e148c5a153f3814a0d941b584510ffe3acc23093f317062d14098805500414fce26d84dd090e2bda9f5c44b27d62fd29edc7b107754d161d083808f9315ec29043b5876a14ee0008374876b14ec5e1852709b613745d493db076a00b49f88fa706de300c605879f0f921c4c6088381090e2fec2308af6876b14ec5d493db1786149c1da8b6f18161f246088ab308ae4d145c347c98a4e11443e4836aa7b74f6c016829f16ad4f6e5e185271f4e0dbc3cf8713070213745d593db17654fc601693e50f620dba40fc7d3103d2d8e5b393f316c62ccc28b9122a7d32d945ff8bfd268a2df21ddc4df09b602742ba83baa7b7118455a453b874e0e8400083ad06ea2f8429d8b3ca3c700d48f1453b80aa00d48f18bce800314ec000521588c22fe27c3c3b327b6425a206c4df09b20ecc20687c70f65148e55c8abb1f0e13d42eb400197522f0c9f485231776000429a9215005e4fc4228836b0f3e1f243e593eca7e314442918c11170644943e287c70e261e841c0836b17ee112c8788c06a42b14d49f485231f4e0dbc3e4c79f0f421c4c3e38381224a302c3e48bfaa24b137c26c85cb08191f2623087af89ba2ad2000cbbb17864fa4288852309be1364000802d1f4e0dbc3cf87a10e261eac3e3838127ca10342e5853518162fec601848708c210ea000cbc327d2148c00083b588964fb43e887a506d5000629a8bc327d22eec9fb84a509be137426c80010702449422b8eb30f421f1c20685cb18162fec2308aea8003143c29184df09b613643d787130f921ed43cf840d06de172c00083b527e1449628884df09b2449420685cb18162e1c8788bfaa24b1444287852309be136c3e287c70f561e848e0836f00020ed49fa912517fa43c45f951258a1e44945fa8b43047648529fbc5110a46137c26c853516de172c20687c50f8e1c4c3d083811d660dac22593f2a7cb137c26d93e4a7eb2df48928b80a7e72d9c5a690f116c52e665b682991731425e26d84d9212d3e9e22583711f4e4fb29f8cc1116de300c8928c0aa7db136c26e85e508514fa628985230a1a136c26b84dd17520ea41d3839b168e2cbc5fc922724aa015489084611812112c2f284290fa21e949f880e706e63acc011802d170a2db49f693e8a7e3021c0118372a3ff00d404344bb89b613742f28447097647fc21444bb89b61364344844709754fbe0528020a7db4b4c084930ca7cf136c26e844b0bca4f9c40a53eb88a2115c5fb934516f54fa601081091cc14f9e7d384288767137c26d857107650e0626f84dd07014f9604b83b4a7c73e9c9ee53e1806a02229efc1b309794f7626d84dd024a10aa9edc7ab0fc14f660988020a7af012c1c145918d1614ac2c853d59f8a14347f2530fa61e2ae42008ab0a7a7186430d91f4a7a30d2c31b86eca007166c80153cf8b6e055a39dc6ff0e7545c60579170a793017c9e453cd8c6a1982731ce6304c923c6478807512714f2e4a7807311f54f262a88396a78f01e403b88dca78b40dc1685297a52e4a3c529860b15954a3e304928ea78717e42fa86eca78318e437685f908dd4efe57a8a5f0c162bca9dec6ef0cd6)) (q (ReplayFast.packedGroup 6 0x1e543cb882510264e9c327475b82ce1d6a277c6f5031a12c45c4448589de1f7424247238a520eac3914b978a1a2cbe28b8624861b0ccc1864b2b891210ea594d349269d2c4658893be964b0c1417d486190c20082591c1831643088482d4b1b8af60f2a22ec22108b91f061fd85a90f812c4e939821295d31b7c2374427874e109a573c52d0a5214bc72d4427884e02f256ac34b02da49b4549c63705f1295682481dc93bb3db42ec4993881e40824c4c02b036202fa4b6d3672619248e730921691c7088411288e291a716b494848d1a6321aea411d37918ee06d464347ed938a2bd425b8aee8f9f08d404a8710809b08cc02647c9a0de1ffa3dac125089e1794217430d857e18b433588230efe1e1c18647afa4b203c49e444f189e23b949974753833208b426381e0890712b4241474da136065c7a781e10c9300e482b455d895e1d4c7f684828a774adc0c043ef845603340f143799eda177a000c53b07de00041fb83791fc218821bcc53b06f2000430086d309be07ac0fa86c9138625cc56e87ed15cd14ee1f7837909be13742388ade834313140ae419d8342067226bc03127dd0fbe26f84d915c60de61f783790002196423d43ef86f200041f4c70b0e0e18821f2c14714e90de61f28379261d0f961f4837907ca136c2388b1b158a262400086010da607ac0fa86c907ee135c49143e588e20fbc1f2800089af0eb475643ef86f20fdc9b6891707d211c41bc8ab30002180436981eb03ea1b244ba8af300ea3ab21f4c37927e50f9e2f785f124190eee26a90c4876b068c33f83228743302c2268bee86f313741d084d906f22be21d0c379076a1ebc1bc8001223e0fdc26b84770ca60e841f391210a1a145c2de86250ce61314376820109fd0ed626d853b06f30ed41fb83bb1d7e0de21f3c64927d62faa1ddc3b503fe00041fb83bb08e213fc1f2c4c50c410eee1dd83b507d20f9c00084d9223e0f921f3c6df08d60f9a1f4c0e70422083426b83f70dda0fa41b1838b000213641fb867b0a62175c9a243e988de124c1f643e587422ae21ddc6e5076a08341f5846f000217c41b383e90b7216f4073820707ee0eec85192770e9a0e844b389b91e2e2afa1ddc5b509b24d121dac3b507760fdc3da800109ae13641f7846108ce0f941f88ab9223e15745958beb0bda1f242eb8bef0b962c1a2aec4d7074e302459784450dda123460743e5876a11ec1dd86e1076a0fbc23083e507ee41f48af83630aba0002324c3a7075a2cf22aed3d309a90fbe00084d907ee0fbc1f98ab9223e15721dac47100020ed43104559897241dc7e843b58ab200041dd911f07ee428c30086d303d607d436484c5076a13fc0fd815d08c20fcc2ae89b90fda259a2acc0010776447c23883f70c92156426284ff03f6057423083f30aba2af22acc4710ab1192623883f7076a1566310800087770fdc3da800109b60eec2ac83f107de16e42da836308c2148c238874d0c922c0a3a6c5370a4119263e784db0c92157c58046498002180436984db03d607d43648beb0c9230241d48829089a1d340bf89788ab3000488f855908c20e843e745598002447c2ac87cf89b62ada3dac5bd07160fca2acc5590abb0f941d0d3c1074e0e845f045598aba135c1fb83f30ab20d2c3e78beb18120ea43da47cf87ee0fcc23384d706961bb42c1838d0aba0e9c1d68be7167a234c8928ae88ab30fdc1f9838d0aba15643e783a7075a2f9c59e88d111a713dc1178be9010e11240198b7891a30fdc1f9846709ae0e9c59586ed0b0611a41dd800109b613fc8a4869b0bae2fbc34085cb214a264c59189dd15264afc59247cf97d60fdc1f9855d09ae0ea45978c090f6b2d1c2268445170a303c01984f715d239840e2815a8abb11ec2acc4db09b22c4a1ddc0010da6136c26b81eb03ea1b2426c83bb0ab2157432e8b2917b617b41d083e517a115762ae84db1605157626c86c903ea07ac26d86d30ab214444bc80010c021b4c0f581f50d92192c414874d030a0eb41d48e4087771b4c26d81eb03ea1b2426c83f707e216d41dd855995a611c44b68ad5254a29521ddc7b50bc6136c26c87cf16422344469847116460e9c2ae855907762e5c5f185710e3a0eca1ddc0010f6a0eb41d383bb17311ed600085f10be6178c3da43bb800217c42f985e3074e0eea3e7c0010be217cc2f187b50b960e9c1d68b9907772e5c5e383bb0f9d2e5e28883748f9f136c26e8be317ce2d8409484311d364f921ddc4db09ba1f3c8d58be317ce2e5c09484311d360eea5cccbef21de2d223e7c299177d1ed626d84dd18022f2c604812908621f3c3da83b307764f945cc8c128f930d9429887c8833b06740104af7840a08348f984a287cf081c1f384a2822708ac0894353a03a0d4a3f7d05106a50de626d8379156e137c26d840915c2039c48d437989b62c021bbc3790229000626c800106ee136c57f474f87da0fbc37283c5841a11ba000d28f078a0ddc3a787ef06ce000457b87c68fdf137426c83f707da118457c474fa51e0ddc1e2800107ee1f1c7578363252a0f14370915f07ee4a3c1bb87c71d5e119c1b1907d200a1b842528feb06ee000436781f103d613644e58a9f23ea17fc53282bd0fde0cc4741874ea0fb126c24e86e120f940160d19004a51f137c26c837715c5485626f84d915c53fae1bb930e95ef) (ReplayFast.packedGroup 6 0x12e4456449188f619b445b836306ca0d9c2ee84910c521b7c37284a30936081c25284e307ea13cc90e85590cda22dc45c88ad115622d4377860909be43443fb45dd86ca0d9c36b84f50935124633688b706c60d941b38491210a128c25286e109c64fd419688b9115a22ac377860909be4ef434a827b103a3f2443f85ad22f6202c606940e8ab302cc9fa8ed10bba162c37d821b205606fc3aa93fb117e220c26f85ad0ff5138e0c5866d116e007c00c801d002622e4456884b0dde0cd430482190ab22182248c36306ce0814237820909c6336425284910dda169c8bdc66d116e22e445688af0dde182426e92ca99f3069c8bd4cd98a3e144c336861d034e22e4456889b09723362336c66d193e11ea336c8b708f622c426d866d24c233e43ec9415115a12bc3fcc89b109622b40d3801f00320074009808710c2056c0a4931e8fb30fdc1b18367082a22d444d86f721a250442af87d90f8649d44578c0d111e18b43fc80c0a82b33e41e7926108f603f645688730996106c1a280fc99f349841fb88b10cda136c23d88b706c60d9c4558ce707da21fc45a889b0b561bdc2af8cf91d4d504e20888aaa4c322c423d8fe1116e1bec00f8019003a004c456887310c212bc1969260a8231bdc1b1836721a21fec67cc62b0c5a33e4457540f8c5a223aa06ccf10896336aa05c36306ca0d9c6748ceb07a2339266cc01f06c2004c1b192d702b63362a04c52923da150c7a154078b6a1762a02c3a508bd0fe61fc840511794fd61b1836527e9500e11580cd26b522362898013047d21be28f801f05a621bc84d888ca8030e746574847842e087c42353fb86c60d9c31593faa7ff137426d88c89eeb0cd47ba53fd874a0eac70f489586c60d9c0b4816711294fee3168894a7f31c0437a88d8a7ef105c21093f581ce0fd29f9c6f51f954fbe1be9006a7331bfc2e8502181b2035c8105129a25248ca991c01f0032007400988608417082c37651518c6e0bda887c197063d10c626e84db086126de88789b6a1a316ac2d4902190fe339c4554e9ba2a201fa723c5472645391633088cf8dbe1aea44ac895181a233a1f6c36306ca16d420783ec9c5b104497543d387a641ea64fc4c5193d384610f80730201383e37282b4912f0d941b38897200a228a704c36306ce059c0b48893181a232a67ccc0d111d1b2e11186ca993f0d941b3917890b321d442c8870898f131c64f4ce78b820d8c1b280f107e931c610281fd03c1318e63888ad10e6318c2394cd986c20d9c66c8e2d089e337a66cc36306ce33641ce8e43089a339a66cce53089a33e2631c8b318c60d8c1b38c0d08f618d4237820503fa39e40f0813f06c60d8466c8c5d07ee007c00c801d0026223c275886099b3006400980cd010d318e4598c9f094e22c242cc85900320d840098847010e318a638c8ad003e00641b0801321a203f44238871010e21640ad8c6380ea308c6358c63089a3092635c449088a307a611c36106ce308c638845318c103f686880190026021c07e499386c20d8c1b38e211c3e112466c48bb86c20d8c1b388b1115622bc212837d273103f6009801d21a222ec059902107ee264c00f801906c60d9c42588ab113603641128c6b115e303443080fd111d31ae64f88b106c20d8c1b3842506fa387c63583ab1c89327e0cc90849177264c11690d1003239e40f290591e9e423445d88b11172226c44c84ad065e31661b083631c1238441cf8c58917717141b1836506ce1a0c2d09041116222ac44d846f115e10941be8e0f1c86327c7238e3d18d600942ca88091d3522061b1836501ae0364440489186c60d9c0b3816911211d8e07887629123224460688c0910322ec3b18880a7d70374422813702b94fa638185db248a17629ecc50d0a2e2772978c5f90875116e0b487490fae480c224845aa5074a0c50047af8f5e0ada887c33b25e126de97889b7221d3e261978f88a13b427481453c18cb21c3a9dfd0831ca20ae22bec5310af94b0e19a92c2a2e70f648b953a7a78611027c5c33f1f154a0e4cd9283140d4de620985daa5f7067c97d536f882a4eb29a7c0e70826045a9a4c9fb140e27a480c899aa50f0fe453d514f8b6a4da22bbc5770af21bb27a6d2d31e992abe286914e93bf14c42f886248afb16ec290857d056d24de9438937029a255a4dac9df136a0cec55749df865a277a9a2d08325b24d128a2c50f22894d162cc82b4a61f1e8c4028594a61717c422052bf8c32186c29052b7845e045a952c02d06dd4a5613b90e8a5234dbc2ca528f8e120de282dc51b20b54a26017836ea4ef039c07083c89bff14bc2948dfea4e700b4936c5290a8a48928f9c0c72399475e36c86e50bbd2dae1848b6b04fd475635892fe9f63039415c4f978ac61bf42028fb082a33e5c0a851498c824a2285cc3ab23aa470283ec48726251dbe3b79102a0ef0a24837c67d064d416e14288349dbf0ccc15f8edf21724202828c3d9241140ee2c1848d079540761ec93c89fdb45c47d583c69fd702a41ee83c69dcb1c4c8294eaf879e414a3acc1670eb249fa752cea51e353ab6287851b0c493a6e04b91d68587114490f4247823608cc2f381230a161c4412382c289cb139481d4e83811a4e5272dc5110b4939060ba86411d6e0bf412783049797347c69c83091a912e6611581e0971300cc9ec47dd8dee)))) (q (q (q (ReplayFast.packedGroup 6 0x19749fe8c5e8303004c07e801f02be13cc238851f0a26147428c83670d8a0fb40c8818110c621940a691fd10ce327c312901910d9060607e847107ee211c0a3839b1182224442684dd030201d41e9874b184a06b483d439b828e03f4238839b193e1d1c4648559109d1d1e1b391fd11610e6e28f851306c20d9c3128c2920320e6a0c8c0fd07da004c00f815f08e20d9c450885b113e05a4423814723fa060445188970e8e327c0c883311df63f4445446c589e6226c304c8ad0906004c07e801f02be11c428f851306c20d9c45d8c9f210a18941038c2918be0e9430444e389c622940ad80fd003e004c1b18367182e232c6068635112621a40af846f02ce08140fe820d0d8a1d3c429877f8dfe411a3a7c15b25ca1bfc8ed88768d8b21a40ad80190026018c043810b0dfe476480591eb10ed1a460ad86fd20263e6c0a5889089c70fdc0d5415b916a006427191e302b5138e44d836106c630da1cdc07510ad056e07e87091136147c0ad801f05a60d841b18ddb07ee1b1467385b71f224ec43488295053a0a7c7d68fc30736081c0ff90d503c6318c4db84e318b11a4699180190026018c04386911da2222c70488d927f20ce480546c586c60d84446889b1bb60fdc0ad80190a32004c1328279010e10544598691a646018c0ad87011f8e491c7cd8885028e1f64195886e87f31c247c8439b9fe2081c417420386c20d8c62e415b81fa056c17f888c83571c049c0415b82b606ac43d886b00320d840098363114e022403c877f189106ae0ad81ab1ec20d841b18ee31862212443c807310b506ae0ad8019002602240d580fd037a3df40728fc30b6e2a4c38486370696147c00f839b0222080c376831905a90e6e07e81bd07363df20d5c013003202241b18edb06ce30340b2820d25563dec1fb841503560e6e1498fc28357004c00c808925ca4ca41cd885b113a2284452887d10e21c047e3924301be06ac792439b86c20d8c771415b8d2221ac1b18367181a0e6c1fc847306c60d9c60688cd003e0d840098483114e231445e862906fa23546258dcf098e0ea4226844502b50fe6466816904420d8c1b2836700c6061445387450faa0fe446b8483117a0df49208ddd0d8a23548059005098e327c4da43f986c60d941fc926e87371a4400c801310aa021c348886b06c60d9c60688cd02d20e6c46b8701202a229a1cdc86b06c60d9c606801f06c2004c45388c50c5201d446a8c491896131c22684450736056e0ad92a88d230064009874f010e03f431b86910bb91f669378fc7067222523a7c3611a96099c3a7477f98960e74628474f81fa190c1b18c311aae35342a190b88d230d8c1b38c0d0a3e4e8c239866d882a4ee2314c36106c60d9c6ee8dd3073e313a1fcc3f725d60fe2304c22f003e004c972811902b613cc33689928bbb1c24330453ba79a11ca256c6e10d7906460c8818b114621c4263847289070d8c1b28e2c837b18dc17d40fd81fa06f443940fd8906226400f93230026069c0ad84ad044622dc37c80fd06c20d8c1b28367200a22b42678149096a33cc66f847508963034958888e895b03f445944818c1a2d421e9c0d311010b9e0148e9a837b12b42418899213603f428f801f06c60d9c2ee40fd803e006400e801310c20f4c1b1836701fa30342568483116e144c44c88ad0c12223c33a848109b618b40b38873042e0524257818d030241ec3a287470efe3bec17381bd057a0ca47b78323040a11bc37293f51156037c140887e87a70d8c1b380fd181a12b41e984cb115a1824447884b108e21cc26d81672042052429d43d391360064009808707a612b4241801f0a260d8444c88ad1096120403a815b07da31ac0a48c248ab312bc03a8c2487db007c009815b10b10f4e07e836306ce30342568483003e0064289801d002622644568609111e21840b383ed090221cc1e984af28261fe2240c6750e0e0d0c265855921350f4e30484db0032004c00f801d10c222b41b1836506ce21cc0ad818d042e052467483d319c90fb607e84ad06c60d941b38fe10e9e18a207ec4ad01fa3f8424083ed0c5322ac43988ad003e006400e801310c2056c0a4940a87db03f4240836306ca0fb497588b51096226c45b83670abe102472740fd916e0d841b383f701fa120445688ab115e339c1f6887f116a226c37b855f219a38bc22884f31ca503f607e84818c5222b207ec89b01fa0df445740fd879e12b464f93ff116e0d8c1b283671c7a13cc72188ad0c1212bc24087d901f91826241836506ce226480288b0895b11ec456851f0a26187445b836106c6226c25688b90c1238fa256c89b115a147c289861d090622dc1b0836306ca0d9c44c88b9200a182445884ad09e64b5a314c6291ce119b61b183670cda11442258e428cdb0d8c1b38e49088a392a314c48306ca0d9c80288988bbb37bc16945d78cea0d047064559a04e1af2248c6df0d79120e45b85590dde19ac28f85130cda18741b183670bba124426388ad1162182426d84ad0c523034457862b1caa120c3ed878f09e613d441894110ff61a4445a85a70b16175a248c49110e5177645b8559115a17744594629916e1564447830d1111177633582291f1112460d3851f0a2619b430e88b7003e0d8400983670922134c2ac88b1115a056c9c845598cda22e2248c66d092219ac45c44e39172) (ReplayFast.packedGroup 6 0x4ec2fe8c149bbb179446549dd805227726e7c5271d1d33ee2978f9899ef0b748c347df88ae1f7c79180188f5f41a43d7925899e707041094ce38066178266eccf319c633dc2288cdc99c711142238ce299e74cc467d4ceb8156084a0c3c21b030d0f1e1e483c70b06127a674c21311321782673cdad1af60eac1ce8c4326d2361a645cc9119120eac1ce8c1926d2322a45fd1b3117d22b68d988ac917b46cc45e43eda3660fb2212d1b3084933968d993c499bf46cc7a64577a36615da66cd1b3274d2c4e8d98b12999746cc8314923a366248a56ad1b315a933268d99334993f46cc9024c6ba3664b4a632d1b3278517b68d985ec98c746cc9d04c5fa366398a62dd1b327a131668d98c6498a746cc7674c4fa36640da625d1b32149028e8d980a2826b46cc09a487ba36621ea611d1b32071305e8d98f06904f46cc4134c05a3663d72361d1b30d8521d68d9887497cb46cc76e45e1a36617825ead1b31cc11bb68d986ec842746cc10947ef84360cb43f78f768c53086c19b86290fb52f268d993c324752ebe8d981c10bc12e268d988bf072d2dfe00480030175055609081a902a92dae28b85f505fa4bdc7f24b518b963b02531c52f14c52d062f2913a9657145c311478385fe11e20c7c18f0f052b0e9248e4694c70b747c143b98f561f2c1dc4a5580e602f24ffd1a507990546017815086db00bc0aa8f2306d9277607d87c893b718542848f0e93b314a4017837282a73acc0178152935f26bc4ec49c9924212a448d49b5940e12a44ff4993896e2c2c57f84b1139512de25b89d10952272225bc4ab096e2c12464c8c914d5129e25384b52675129e4e484a71389238e31986310dca224486b44e186921384383867511590dd674e8375001a3b1a46cc60f09721a5246bd30506f12356262936c91a30cbc72e48cd8bce14ac34585730c2a206c750811b16d5232e092844d085923265318a64918f1ca488548c19d261c5474b82e5118123168a483029187059c43248c1a1f215a233bc5ab02b510e633b8439241922fe02e8e4c917b21ec0ef48bb9132077a45cd12f0796160c35f48b781de0082242c1f3030908760c6821d090922d633986ba91671b9436d86609163052c0b4927b069d22be1a281e4915b15249cf401380264a3a2bec0130af922ae00992be9153004c98c48a780264f62452c013210d228e009905a9143004c5c444d78026135a44fc01311a119ee009867a913b004c4ee419d8026067244dc01314a90de600983788193004c06448998026412244bc0132769225600990089127004c9e948918026400a447c013262d2236009904e9117004c92e41938026064a444c01325bd221600991f49107004c9054881802641d243fc013218521f600990ce8147004c05145bb802616ea43dc01320bd21e6009900090ef004c7b64835802620d2361c0130d8521d60098f0c90e7004c78041e78026079a438c0131df121be0098e8690db004c74446278026189a010c01300411486009852090d717e4244844290d3197430f486782ba0d1a432c2212685082e104820a90c708941ab46c58dea1b12044c081011121862d5939889df0cec277422384463e5a278c22909e11cee112873a90b703647ed48598bf22caa161c52f0585215e11488e290ab0894997485384e64f52428c00116fd213e0008bae909b00045f2484b80022d02424c0011809211e0008bc8907b00045ea483180263dfa417c63b25b513b619e84ec904717c47af47fb8c7620f23fcc54b1f251f6e10d92ba8fb3039c1f847d58e0e40b23a7c0d91f951d2e110815a803f089437f801e8e8f03642ac46d1a29211da362c32f24651a4620393828c533bec3c9834e8c1319cc35e45598df63f2a28fc01301ce0d2c0ba864125ee139c97980a1022d14761a28f688a330df43de87d507ae1b4492045138292052c4d144e38b824b62263c4611fad120e2d4815a884b194c32c86ec87db174c2ea85ec87a7114c2268df286cf00bc1b3439b8c66154a1b3d19d06e10d965628a97159a2b0c76f8a8486c70ce44e8404d8a8e01321b0c0291075080e4118f78835b16d40ab41918946127433984d48303060419c833713b5060653c833b1349056e37f919881fb03f462983a51c1503f61cf839d18b5022612892e88027004c444401f9ff64cba00ec2211f6a480a00cc52f06e1004e00f8019003a004c430889b0112056c07e8019002606b40c88203010e1bfc8ec81811186224443a870b26da402c2658339118d06061b08013003e02240af818086c3022444d815b06c60d941fd836125d622aa1b0c01906c2004c1b1808718b906b644d808902b61014348819186c20d8c0318c5c8303052c07e836106ce33ac664865d2819022607e84e308e213cc0c08089035a138c279818101fa006400980870112120c00f815f08e222ec456408982b603f400c801301121bfc238851f003e0d941b390050936421416a86df0cc6081497b90d1115e2264844888e8303138c07e84f308e2060426381ad0c1206420d6c013003e057c07e836106ce228442d889f1146052c2128ccb19ba33cc32e845119ed0646009801f02be06444568361029606b41cd8075109e1094428439b98d630920d6c36106c60d9c6118ce5073e33720c8c0fd0a3e144c28e83610a320d8c1b3886310ca219c21286291846)) (q (ReplayFast.packedGroup 6 0x197486b93851a6648a49538271052608ec88986eb144208149748c6308c213543f688d0944313a426a8325094212dc92849598bb6223e14f84ea8dd71bac44744eb86060c0492084eb04ee0a849bc8599022a0fdc11d82391d224e1491684e90e1219744a684d5094212dc92383231dae4654468ce2511a12536115922508e523460c08fc68fd7020c1a492fb20bd13ae18192410e12197432b925b0ba63dcc91684eb0fd63b64905808d096e13a4268829522260c7c76b8e2503011fae2758f73136e482a275d25b0ba63dcc1008f25245a104c1fb865706021c242cf924109d2500c1158f0103c63abc905813f094a133433d827107360dec80f87eb0f7a13ac19583391442401c55244eb929a13ac52088d1146d25364a688d112b1496e1808277022949464db8e5ca4930a4c79993a2a48f4bbc7e3524185364902921c0830c4e21b409a846ea4833dcc08a923b87ee4c0a912c1150826044411c823b10fe436c44e520ba47a04527b9c27706013d9e55f8a950ea226e2712cf671c4a3dcc66e47ed89d21fb22c0c3470b020a821b2c36514a50186436846100c1274609a8cd88fdb1fb425984b513a148161278162a3fb1c1469990c9114e3bec41388aaa3eb17cc9d151eb821e041c10951c7a5ce11bc2f893a289cb139437651b38e12229a8d5cd33270a432445388271f2904f62f8813ca34b16dc9ac4315862a0b428cecdf304c1263e4c785da97b30d2c0e58bd908e546669ca8e99091213327a7c21b06ad3abe7578f4ea2ab1b8435f474582d2061428c8744a15345547604427805a109a703c457089e381a12fc24104be30165c58c049a2f482468b501ba29249646064d17a4b242f41c948b1844222c2349c6f50d26406c8544c499a2e09a462451879a460eac616517b83c6079401988989f1f0814058886e9c270c940cd8e430641284e3798f8e941b305c7094a0b9f8e2bba121c2431f51129e2538aff15de12bc4e5445d94262504505845d1419456e61f83a51b0518f631e8552911f223c0108135110544be1a482129f2b22ac35d4c5180721782626cc4d18a20eb41d48dd698a331241d38c509c9f09a47274e9f8a1a3e521e8c575013a0f4474f91c6a1ab4b8401050d19e8e2992731c8bf1cc6084a49cc8b509a91c964f587251271433e1d58c42a19b35a461983ab1ab9430e6b48c3304d2341285bcabd0c162afa852cba7166e0eac5dc509b8e0a1aea4c7c29f0229261690c8e9892bf3f0455c494992be26144a488d3131d422665d94011961421e5468af9145e234c57150858a5214946bd507b9dce2bba462c8c508f141d60d58ab8a0c704248314fd99ede0be271ace351fb2336a834cf6f05f9054e22b815288d711ac37646cb927627a45038a05136a1b2a810ca4f20422ae2327c6f70c9d418e0818bd50c4d3e4e19386791f250f564a483d5130938868f8887497cb0d243768be51c41162636f85889f03064c0ef40c99f02198431b82648187030c06445898b123dba82fc88b10da084a82dc67f24b52f660ba821297a7376c1cb8bd317b20e9c5d3504f8e0a1762824c53107da189268cc5450a86346281cc19b042604cc1934177802a05da81bcc6510014086541896724a22af2108d0211c8508061008211022140b62f68f2aa057405463581a4a04b08ac0ef502185ea0bbc13c4f7d980a317a351c6a31ef9405608681050425402693e843aa0073dbc376500188e23fc645f83949fb71c0c62d4fd18c8211e27d6c5b7069a1c2444b86ec9f3730141314f9988a63372712ccdd08ae3d9a710c6790a411396272863d0a4114ee29d847a9c3f0eac1d28e1f1c4a111c710478594d228ec3c28a749f2f22ac4594f938cfa14827c4c67b25713e0e6328f7f826a20027bec6af0dd93de67bc845308aa37627bccdd508ae37ea7bbc45119990e5e45683969edf18fc31d85209edb06742504f698b061bb232dc6550cb61bb27b0c6350dd93d7e2a1856682ef006c0bb4f5d827a20c27a6c5a9216d1ab635086ad0dd93c9632b865f0dd93c8e75b84789b7f311c6de839f1b7d3b4e1ca922708d23b4c1094e038c4e21fc0584d338dba1bac2ec4d319a6234d41d38d3298ab225c33040fd81fa31547014f0d87e24f2462e4f078aa621c2780d22d24553bee45990d69df318dc3304edf84822e2c62782f50aee148276ec191099d3b6e38186ba9da3081c0ff81e09d9f119c37646d78dbe1b5c3304ec783a607241094eaf98a63b642664e9b80aa4f249df4e8f9d5e1662709c1770425315670983ab18a93a262a18e60859b0b342904e87912e21d2738c6a50bd9398e23483949cc314a491245678a52159c9524e558022390a727c0490a8a456a473c12f00412376344868f1ad9236e72788e711ba053446d48e78292052c4734e4f91c223fc0a388ee9c9b16a47df41178402084408b4e4b8cf6126a026c5710099392628a828e885f14242b5842f08fa0f326c0c35b06be3602721cc4f05a529c67218a7107f64a1a538ce4314e210145374497892e082a136c26d06ad391e33d84a0863b0c741474e4394b229441ff8a569b6b36d40918ccc833f067c0cd80209c7f36149b48d6e86ef46ac29983769c7b104c7544e2d880e06aa706d1892625203e1fd8519101d0a36146819f2049382e18888449c131bb445f93709be7016c02b82129bdf) (ReplayFast.packedGroup 6 0x4dc43c85d90b624e140858e3d114e0bdc0ac8f2d053608fc7ca85110a72292416a82eb03461354970839308c23a640c087ea858f013423d801305ee3cb438485d90b623e449c282ed111e0fdc71e88a70d2a0b24163889d047a14e445985d705d628dc91c82a1065227b251bc87f25ca056497d802125c20e4c2308e9909db297c5778975138a13b457a49ed87ee2fb44b2469593da0a84147800f00361a524f6cf2d06960ca451b801713d928de1948f2d06960b54288823f001a27b61cb89659f8e20ba176c88f08f61c2400988a7009a0bdc083810f1f2217647f292fd1f8a27b428882ed05aa494c93882a0911f004c2ed482f986e2ae23dfc03f1cdd1a5678c823e8cdb11247cc8e3080270a7c026866d0b3611ec2cf8f6f0bba17cc00985a106964122336c29d009a19b4384859f0b420bdc1a58695245a4d7c6278c5b0f7e0c648c48f2d1e1648ac269865d0fd646640c047eb894e359a3dfd0e305a91a5617b8fc48cdb0bdc182457d9e3a475c97b449b8df64aca186c27120d10bde02682f705fe11ea17bc04d061a166c2cf82f70196031441788911ede095c44a42f7809a0c3424d82730b3e166c24d8f6f01060d2c17d82f7112a0a5410281fd041a05b478e80b1269e17542e9918f0dda19fc64f44eb9ede0bea24dc59f0b3604547bd935f1ede17547ec82fb07ab095c76f430d861a4d9c186804d01960314437834b0bb609e4864901504aa0be409b8878861b0134902830d08e6214c932430d809a3dec23d8a93041e29220b1c2912345013623d830d06a61c2447185dd041e01341a680e502c64f3c7c883ed04a615f2107c5a123f90136186835311c61774384804d019a13ac13c8241053e0a6c149823b1716435c2ed9385113a48a496792e7021a17c479980172056135424d404d86a60c3447185dd146e083c86b804d04f24f248e38472809b0c341a988e3041e435c8a785dd0e12229c239808104ca4e8c2f880831a66176c083810f2486006c0af85e3011e292488f804d07aa3e047b292130fd60d1c55684a71b8d0f561a9830d11c6083c86b85db0bba1c24453911f229e02041328473149234cc083810f2486023c9d185e30be2020c00d815f08de0594026806307ee4e143008a37094a1354266937b067e457c19483af16161bd41ea900b0cd625921eac6f520161a543df83d4809b043c1fb866d1f023d943f692131bee326c68d8dd51bce377c6da8df90a4a0d64016804c8cdb4c0c9bd420f86a6238c2ee820f111e0452107c35311c6177451b8a810cda083c8244a8191c628dc78e866c94fb16c42d98f9694433f1c532430d86a60c344f8c7050b4217642d885b31f2e11ea166c2cd0649253609b82128d9745ac4048ec2896f3f1c500430d86a60c3436580cd14420a4c8c484b68d970c347d7835313e248b408a8413129a4e1451082a106461664524825d1dae4d5c2518a01140e27a419c86ca9493432438491f50cc128864f8830d1f5e0d4c19f825d26ae4a0a4a6c9f1022a48b418683490b3e4d7c2ea829d052a284418f44b789a235246aa84b71299284672a823e93e30d4c8c8847b13db432487485dc861b0d4c18680cd14220d1c1498f2d1f8627c2275c29f26cd0c362758353142204541fb8f2d14420c344f693571d0209746df9403136d27b64f689e90672281a510ca11022a0fdc1a984eb06520d1ca01825d26ae27b24f8c25d13e128461a984eb23224de47968fc51f4a4ddc18649ed9f8e27b2507cddb061927c69ab89b713e6372462383ab1b79277e9778aac9367355c1d38d4a89d70d4c38484eb219219844d980cb21cd26ce38485d90b6243243308f91270a38f429c823f1f424e8c7e2800f0be248b42c083c922be133474544eb853e167c2cd870906a613ac8c88c55111f0804824466d96e2277c2398517244e11ba275d19102290d4e1a9866d06a613ac4478302926b24d48fd8337149124d68fd89b2911f1c142d085d90cba4c6a275c30106a6168438285d909d60d042eb92ed0be609dc9168f5889d70d4c2d083010e0a38f469990c9270a176441385b3047621dc181865d1f2a1ae41a2888e86a713ac1a9841524990c365278abd152a2afc1868a8289d70d4c51085db020a043469980cb019a13ac18185e10cba24d24f6c9ed142227ac507830d13e1288614f8352929b272c19d8b0a92932a044bd435386a6105492d435389d60d4c5858a8d12f6272c53286f5255d0d4e18083030e120d4c13b894c86a7252418083030cae1c2411584eb0b1609dc100922d26be078c7578f25094a198c510897b1616088419c83529443255453e8a4904420cbc1a94949853a3dcc91684eb12920c0c1a3865d270a288449ac4d5150224d24a4c29d1ee6045420983f7060213ac115833f28060c0c38492251291287e0a48a5e9293252450f8221210e2b645448acf21ba295a4cacad912de2b1c78b89bc926b265449a4a819616272c78b8aee943f2a645518a81143e234c55443538dea0d4a4a4c94912dd26564ca89552032262a4accad9137a42744ac4a37882606b2510c291232a0c9a4acc9bd20462a62349c66b0d25234636088b5099d13ae27585a106064ec432e85db0dc248ec84d488f88e6133c86d929c859b0a24166832289d70c04275888f26ce032c06280cd248213a44ac83f70826041408683030e12))) (q (q (ReplayFast.packedGroup 6 0x106224bc4970425395679f8d508a9b49941c992090a9a0bea15dc5c1057538f631a8398857703c415d4e35a05e1482712c015034a37ca6fec02900f531fe294852d1bf9306e64e8c1b04d231fa69dc221265d1816302850a9a67151485c4cdd802623ea669c5ab1fa904de09b832499a3253416a4aa186560ce45504ca7957e0cec4dc4ca39e8e2ae24e0c339066e2702461d0df1536296a447ca9f065e2c2a1e8cca7194633441e88cd28dfb2bd419c8a5e8d4b05340a5893086c70d8c4d1833b14d50d8e19b836283ab1a9434c8aac8397081444741bb83aa072c1094117822e2e7c8a38117a226045a0c4c8c31aad045e08b808b02124a6c60b86fd19ba045c94d80550116042c6c2811701160424085870b09fe072425281890166018c4dc896703762aca37ec11701164a6c02a810b1b0a045c04580cd00c6004c37e4cdd8116004c182848a996f06742514c9f8cf6127a0e8c5cb1979071e0e881c704251626372858897b30b5495a8c9e953332b46b682dd1a75274665a82df1b392536099894c9187172c6ac48a78b66154a336ce2519ba11543364117822e4af490b448b8aca355a08bcf2d022d120e0d589ea822f43a408b4413995e111465b4117822e018c209848309163a649ca93611dae13cc71590d0891732ac6ad8a8b14be25d416f88c289070c04209d1910826022c31b8483006a2a62241c11707ee229c245841109e64e544fd8af115ba25d455985630905122e32f86370696045c0878107114e11cc0ba91eb1a663a649ca84970916459c37084cf17b21aea24bc49713a11da665d8daf05ba350a209c037022e229c045847b082213cc87483f700c64e542b28af313f62bc456e826f0ed2104a46cc137026644bc168456591b21594501855f140938c66df83ca9c5732ac6ad82dd1a71389e8ea86b1228938162d88d1e822f3cb408b4a378e06198208bc08b01ea28dc6b98c8d022e3544182864323223f1494a8d991b3642142888d9d1c0a115c228844b196a365c5de8d949c0b4a546ce802d06e61ea43d287a30e5e203440291411a4e0a446b18f0f0d1614243084a379e5a28da551c96914a6051c4dd4a37946e229c8c88aa29bef18946efd2b50bd936fe2bf8f689b6b10f474c496592ca4e52692c40515652a0e16582fc946f3cb408b830506020d2c0458a83256e28dc93b4a838602022c90e8f1d0696229c5414183828e060a541c06307fe139c11586fd1506361237ecab912ce2aec52789b90dfa476251bc57f0b063c924b2c4871d3121ae4b2802f005a31da2eec14719710ffe7338a36822f022c95e8117243a3c746928f2d2322022c78e8117257a229c55183050602197c32e83ff25f24adc238918d01ca36142ee804c87ff21ac6c292eb15722ac455d83ff20e921ae4358d3395662bbc9db8af09a4b3d5462c90ac8bbb17744004d1b9d5a4bfa62acc5b1f35301609890ac97a7299c47e840b14c92dc62d18c5496d72b244b48695144d2d461ec9135244d2b5e2bb85a4959f0fcc2cc4aad8696400a540d34515012aa671a8e27088e38aa552d03b0dd92a8e6ac8d4b1aa2355c1d3913e953342ac8dd8894951306ac56b4a8380aa478a435d39510d63a62540d171076a44f2241c221090529266b68cad08ae357251bcfb91571283e6ad8cab08ae352a4f6c47109a921ae89188ad08c221aa4efcd4b195611346a949dd8a2e110a4c7c5bb05712596644802b195d23566468cb50362235246cc9f3157a158455d48d59ae634fc6ce86931969233628d8e5a914f004c045463f8dea1d3a31dc8950c7618fc44890c89147442c05f80971a49223e0fe81dc8fd70ea44ee47df8a4a2d4210ec4ab04391f2616d88cc8e9b0cf446c469584421052349c02f0fbd055601581548bbb17f45b545d78a1e228a17cc6ff05f116c601691b4862b17ec18a428d81d20a322c0c70711a915f61208c048abb0864894442780521f2220ac5ab0b9d0d0e1a1874c83d3004c0f444138dee3eca1bbc529084d0d4e198855c85f3158c9c342cd83360b3217bce191c0a115c66a42c79622356a09ec5f30279014e5598ab70c52293a009c013082a4ee4009841526de176c029829f26bd014e00984150bb60a7c009936f0b6a4da420a85db06ee167c2c5909f23ae1c348f7804f01c2014c16383530c4e0a547fb8a0f0bba18045e98abf152a259c52790df0d250b1e00991ef01c210542ed859f0e1a15f41bc82cb0c4d014e00991ef009e4f82026ce991565004e163870900a6168402686370696209c9c285d90b663e5414d804d05ee004c163863700a616841a588270e123e449c285d90b663e5417c832927720fdc71e8f7b05fa4f24130800d1d3a2592029c053053e175c2c0841300a6167c17b8f0b1e01104e02682c70c6e004c2c08f7b05fa16c420993c90d2a444c41746958bae004c2c085b1245a014c1fb8fc713be0a5418f45d7853a014a2d8c98f0b03013417b8013058e18dc17cd24b27c1014e02682c70c6e004c38482f71c7a176c9c28f910bb216cc956805302e205b48f181a390f23dea029c63707ee0bf49e48053269a005402b92e505f20a4c14d9113064226dc07e81a285f31604916816306450bb643782f8858f004c17b804d060a3c8a0d1ca4f1ece2ae2009c88f058e004c23d8709009a0d2c0668105018a032c437810d0426) (ReplayFast.packedGroup 6 0xd342d1859d0836420c2e083051d0e096c180477b98423354643834d119a106c7d590830b8203c414c8281049e21f482c8f1f0ef60c0c3858f6099ab03a46108c8708363eac8418281049e26dc07e8fd7198711c41814c87869a168c2ce87070836420c2e080f104a621f44388e710d7a1394262877a984303a42108d6e96d7336c67783ab18412b5e9c68da68d2b1a549e4850d24bd2a9608290ae9507081c1fa483190620aca4f1c2af1101243e6858d9904d230ea474ccc319aa386416e8db88a7b13cc336446b98ca11aa074c29d053e14d407482950b4a445c2bc853d2142069c4618c871aba30cc6b4802d19fa20d683691c08a7b14f407482950a6a233441a858b194e23a4690453d84822e2c074853d0a6a138c385865715ad13d6117935a89c709c418244ad9aea35f42238d7687a313d455240e981d214f418289090cba0f447f0808d095a168c2628ab31d32469c11f44ad9d062aca1e8c0e90a7a0c1432e84f3232e243a17bcfab22e21d8a074c29d053e03a20ead38908924e4a074c53d01d20bdc32e8e27060607547f0808d205d07562ce85a31ede0d2c38386991352197423b902703a90bde14a853d0b160bdc6908fe10663400c52742f784e208e4074853d0e0e162c1fb84f309fa1af424884ad0dc619cc72b8b6b1cb219b404682d782be04b40f140e98a7a1c1c2d18295047209c47078fab0d2a2a0c91882b3056a197432b8f071cae081c07484e3011a12947a882d714a62b244dd89690dfe4aca16bc41b05ae287454a8a4f029a0cc41e842d785ee278c66182d71d3136ee14a8e0e9537094c1578e868a7b0a5414f853c94334e5450c4a898072397c8e4812d063d290e72f9315025604b480a4a299bbe188a4f1ca43065a2682474c3f713c514f629e811507ee48b414e88e91d2a3c044cacca71f8e2652474c29d0a7a04541fb8f7b245a08042c58f51082e3eac273822b14b223a2487d395156523a654481ab145123567d580e503d114f629e85310cba409c2c5862121f6188c3598f33084223544578d2111d2296246ad137118914f614e853d1c1a46c474c890e8d2b3eac9e4883525a20aca29ec8d50b1610846908535011a3c2c01f913702be443c23d84732232099c7fa812b0262190c23786950a7a2a6a678c2711e09330e6788cc305be36ea678c2d905b633c2699c181136e3cfc33648a99ae6366461d8d331a1514f62ff853d1c0239946b98d99217230ea2ffc8a910e217fa815c65f0e1d34866758d2091ab1084815893511a9417e6b48c331aba34cc682502f840626e2815c421126a358a4e8c9d11ac51c863908e969e7b465479e812b05f93fde13282ff04c13a5614e8535007e02340af83ef02623fdc2664d219d2a35a46198d211aba02542948426a03f451483483029ebb0acc103820d1eb9406610381ff03b9383e1828303047209c4541ce0f15053fd615a883505661b943708831025e4c9a734c9d702be21bc09782fc950720d4159820d150620c25e6d189179a0f2a68bc34b0726345c6319209072a145c02c831a940f1b648d0433d93360cf45034e1d86360bf2514ca291fea26f22e1c5c30dd922de07588b6935315dc9a986ec926b38747348aba91d32f4c49a89a9081623a2256c6db0959400e19b89b894b306ac49a49e3957626e47fa8a2289231b64248463d871618f24cfc5ab0b52278a0eac531229230342f8911b115216742a581d48d2b296434a88fb0816295a477c99f135216ac477490988e20c120e2c1cf038a084a477c8ef066e24224ebc00f2209170e2be85c288d73d8c244846b1c5d24264eb82250b9d23be477832d12113fde55791171845286647f8a1914ee089420a490f958e2b24278890e942b26e41968a948d2b253c50a869514b13dc62d188710d793d6e8458e7d0bf717ec8504a1b9436255434a8a7a9caf168c72b4f0788363f8218dc21306363342737c86f05f939662308e6e9caf1af43708f069ca719cc9784e33802e3ae2717cc651eb5319e72b8e2f088e38e2630ce591c66112c729471b8e3631842238c66954f0ce41958aa693eb25a44fa8073121d3cfe8c4931306420c7c2fc92669de7059c00e4e3583321272706d3132312211221dc43b256a39ba69bc2d1256a339267ed10b017e025c69b46e78dbe1b9437384e499eb15ec89248d991b20b4a16bce0d05ad0c660578319051d160e2c18ef28b273cfc2c94ce199fa3dc467a844b19c1308e33d84a288331c14a03841893df308c4f78e349fcb21c435d4fd5917e084c5c480eb004133ae6438d6301f630ca053c0a719d538d66118e3497bf0e4c1ca851517bd3f1623883949ee74cb47b94fc39caa242a7dcc32d13893ece3848faf80263e6e94c85d89f330d8c8664f97802e03cc4a64e3d8c6638f2700c38b08e537e69358e010d1a37e27c7cd6d1ad61a246b34f699b7e3bb20b9c1731ed13e0623092e29eef32441d58c189ee709e49ab89f2950302bc5404f6981de4c22663cf79198e3ddc6674f67805a458a7b2c02d1eab15cc8b14f3f9d760dba791c20d1f1d3c76054821299830b6c16f8cc09e331b7c2a94a099e8e2822761c973200e2512757c0cf018e2252635cc6b01a13a2e4e2832d153939be632843a93df0a24290475193d227bc4cd8a070ea22802712c0171c4915369e4854c9ccf25341694e5b8026)) (q (ReplayFast.packedGroup 6 0x3ccc22b8d6c832309c443f86bb12b6417418a8267019a08ec14990bf2226064438384c51e0e396421f8e991d1510fe07a8e991e650646955905d099e10fc36c870306060bf47068191150e25947454a8781ea2594799495b90fe0c544ad86c1222609c413380f5019a0a4c4b5cd33272a3cca4adc31512b60334884495b89e60c54066887f087e1c0c88a487f85360c523e0cc371565197e2328f7e8caf1a3446e8db089c336a43458daa88773aec65743c78a5614946d7416b950e25ac0b5895a849715141254315862a48b48128f7b0456139c08a801322dd0c56889801301d20f1c32f8271062a045421d86c10c86444c133836320bd10ee279843e862b0f1c32f865705fe04548898f7b245a09c4009823b0522235443f8315045e1044238811109c2034c21d87c0862b195c43f801308e6105c0b9863d1c420d1c7c98ed7062a11bc9b88f2490ff004c279916f08e6133c26a81730d464dc49648884878f444c00980e908f6045427983c70d820d8c5888d6c878f11ec1178111022a13cc2088477222648b4138823910fe038418191491a4204ec0d0866d078e24e64ba89c514be051c659443f9272133a21dc271087e10ec82d855323e20d1a03ec07d0ad11aee36d86e10d753e6633a87070d753e5645683989c930ed47248c229eef3d647248fe49ee309c414982b289330fd4056849904152dc63588b70901f037c407462b997618ac60e431d8156082c2c2831c9e0b15cc2cb42098412081c78247c18cda2acc5758af115161f0456e4d6581ce3592326c55f0c99359600984169ac335946b38d5d22ee35827b0cddf16b53d26353869b04153c1609a8f049bab37541e98ccc893312641e54a0b8cda282a782cf7f256a40da595c50d1655399e7e389bc9c771b9c2374e39929a399a71bcf0518852b9e5738e3b1c7214ac71b4e3b8a4a149c71d4f33986634140248d5d18661c8c6b44317862e334278fc6dd20c93aee65d83ab1839165e29585971d763aca733ce67256a2422690d30110fd1c66690882c892b14bc38c4139827212524ffc0131e3e045224ac0ad092a27fa433d0c510cd3cc62af87dc9e3f4b540884d419a02344c68a87c919fd34a66b38dab1b5235043e48d289e3b00ec11f4e5d84d236ba24dc3631cba29944e58b09093625ea78ccf4712393c1e35d8f191fc93c166168c33188a1f246174e43849e420a1b5c52906d5320e63b8c9505ba320a484c9091c853c061e3849c9b4b11442228da4813f027c0794ee584d23432769cc1904d231f275cc4491ba52c5626c84dd09be2c5274ac9d707913a1e2d08c709ce33cc41a34e578072057a713cd391a920b6465549c99a9e347c5e588209293272448e47ed8fda25222a9c6ed0aa619ea70ecfc114c938665888dcc98eb367c2258daa98cf31d49524c6198ce3182707c6b11a3506f679181bc96e316743558b70975f08245d74201a256080231ec5bd0c790c662c383189c07015476942118db20842407c5a9101d091e16e824680c300340304dbb8106380a508d0e5142136e614d9248975f07ec5d748b9814a22e21adc35b281133d63818f9498f333140db81b518f10b4644c81e2826f0b4c09b82d0998b33146e381b3192d05de67a81771635182638384c50c1133d667a8f1d16351b0e1208b8b0d85098e6f982629a433b943cf4d1794d60cbc52246e78db21b9a63ac02d23851c6e38d8c7499fb00fc2f04cef9a92356c16d8d3899b7095c17d4cd59a92356c16f8caa99a325341674c878f0249fa0cac195016118ae1348ca088bf18ac0b491e708bd31c67f180e893c709444f1488184a22202610c88104c92e268d480e894b3004460a85171d71286627d870e93530044931449788ca118c24b49238a523d22484c349059d23be0ce8c228ef70a0c41846ad991206cc6bb46998a92448226bc96711622ad20eec92303b90a668ec8a4e8403459426b41a584ee045a074c0e9022e09dc074c29901d230dc6b786990cbe42940d2820089c3139c7f841a5845e10442388fc50726318c00a801701c622fc55784e10ce64b940d24201853e0a7410046a19eee3222100c29901d243341008d6f082e039c910836284030a6410080e90d32195c6b783f7186e105c07383df24421ab479290cd0cea296234cc29f01d230dc6b7829908f6104427984fb045e08049168111117e2e241cb8aaf09c21a8434c877b219a3a0c745477b899639d234ac2f722610c6e14a82f685330a740748d6f05323084074831b186e496427e84fb0d2a2424182865706020d2c68b89a907c22abc46692551c391a5661080e905320c6c27d84f309fa30dc92c90cd07ee162c20d83e1060a19741808f710696145c270869519a242f40b68c711cf2033c0af4695811a3a0c4778a188637308427e84f306360a7c11c82d686370c6c7cc80e8863703a461b8c2104720a7c18d822d09960b5e16b81e48637106c1ec83e1053216749a98c210e0e08e414a829f0b460fdc2c5831b060613f4279865d08e23dc435e808d0a2e1384371867325e22864733866d11de2a6218dc2710e0e0d2c7b78f23155a0bf433784fd06350bde7d586948533308414c80e918ba03b423885351b750a6684a80e918421dec6438cdb19aa0a6482c841b21060bdc4848fd699b70a0484a4cd5936e03f448480eda73603b40788394990f) (ReplayFast.packedGroup 6 0x441c14d8293016601043a08d35176a1b7437186bd06922f045ce8b9117460b6c346910c9b870a7c2ec4d3da2ca43f269acd35252a2e7a69acfa117160904880827887370e6c2904cfd9bf237346e386891b951d8613487611d2d29ee14182af0dca08e444a490194f6004c4804cfb869207ec103819719f9327601691c4967700bc59d4c99a46a01246814c7f8e1a3e7a5d7cd1319fe31f42d88d06966334f465782dd1af926d64da8a00959f2afc19c8a4e948b065c7ad831e93e3064418249e98a5e18524e4c19d0881067e0cf8f50936301e411086ff0ac609b24d1c9c913620cac4d149c9865a0cdc52248cf88ae33ea462cfd71d6e1a52450d1131ee50c5607d83149087121c8b8476d8a5a0ea42c9472b9086013c0068baf039a305a05fc0950eda1cac4029103017e0cd45af480984ee064219ec33d13d11c660f081d90d8219748bf91b9118915ae6d38c3f0e32360a23ec6ed084a41540f34419920e10646ac442380aa47fa20cc4192226352a20cc4231aae106406681e11572242c27889f11575106606780cd120e444c0f0847d0832108223ecc4d20664ce2211c90718fe1a0c0d38423193a00b44048de91b8a34d448381e108f61c0c4e44423920e0d141508683034e108c4048c848847108c71088cf068a07942b590eb1b8645c423e84451bc915ae467914313ae444c3418e8507ce40f445090f100463b8c41d4423920e31fc46783450d0615ac2b88b31159e32648fb86db1cea07944eb8de708463a1264ccc991bc60e9c2e5930f2549379e1e58de6959f2cc42b8856b119e241c1a28683094a1b6c73a81e513ae108c74283cb1bca378c2228db68847108c2f88e3321e22b3a598c571119e0d1470f8e2103ca370c2228b311c674a348758de49c4347dc6a74e1f87ee078423e907a9c0b004c5784dc3868a07946f38b31a2e23a14261c03f207911f64838c7f119e444c1a281e1094a1b6c78f81e508fa43ac8b8847b1a66109433a8c7488fb1a0c0d3847d1d0a130c598903c9b6f14b41d385cb2521202604b8eab101240d2467c345120e1ae451b88ce999f4b74660ccc11b6e333a08ac0cd0229241e889834503c2168407489071b86381470f84209c0b07842d08e05222603a46a84e1f83260fbc5b8cb7108f538161fb83ff1e9624d26e1c117120f0a7c0f085a11c0a108449a9113068a0a5482185a101d231346e18e55120e23ea702c1e1045603344ff48d38d76413a467c1e108f5215e42b8356915f35cc6cd8cb51b1600bc91146b98db2233a338c0cf1d2114769bf909a8997245c2038aee871f186c30c889c86eb0dd49e48f72871b01d4479434391a6293a0f0c1e10d721c1c2658345270a1afa0f0c343099622bc7f0851d0d720d0c27e87070996381477883452336033c0f086bf1172081c44c867107ea0e3c1c688ab08ed381635c84cb1dd5369647e8917123222c446f4c75953a0cac52f451d9fc2147420d445f8dee117a28ec34309961472595c30311120c1235cc34509960d0c14f81e485771d8c15d85c11d9e3f5a1a1cfe106861ae42bd8e7709fa132c1a2919e8d730d0c35c870713933bc48b846b986861c1c26586b91d0a0d1478f90411ed20a8235cc70709963bc48758f630cde1ae23f1c7e306e512b62568da518e912466ac8c851c0a352a1a1c491053e0d0c1a28707099621d636086bf165614e443844919fc20d1426584fd228638ca1a1c4cb0e0e0d1472486bf0ce2388430d84911e3e466c43a8fe109fa0d0c8dc89d72286387c7278fa121ae094c1478e33019a106c1e789c89c9f450c27e839b1f8a0f845ea91ae9c933f8427e84cb22860d1414f8e33807e0b42710c4cb068a124470f87070cc1387e1a28707099601044b5919b1e3e1b042f68b5a8923194c2484b318fca008c5984e0d8cba409a6e2d10b10122d7a6e0d22d0326045a60ac5110a1a38cc60a4d398b960e9c2c94b419dae4314847435f86be2d02699cdc11b8a371c8bb8dbc9a4310245434cb39aaa32ac6428d4b1a721fcc6ad44179cb6105a630cf3110a92f361208fb09733103c7544b8988224d748088c4c95d305a48c54a87843e01d437d93b31f95146606c8ecd0a321cc2541c1170229046608b8118950307645214a5d820a2ebc80a4a39a656218236dc6db22a9285e009928a940f13cc72d916e858b0b7416244039576242c2018ab092d7168407447bf979a2a0c18f41ff8ec60fd410381ff041a2ba47be463d8c7a19ea38dc71b1c3e318226bd34b1af5078e6be8c45075636ba0c8c19112d604520c8c7bf045603344ff87bf019a48b497280e7002606448b783ee83231efc97280e303c6039c2388395032201041948c371566135c52747bf811a0642114c22904422552368d0cf1af5078e4b581150322004c5c4896b1ef648b40c886d104e20a8401f823b011a275c81e90570456078ca018a811c921efc2668a071eed1efe115922d09e6078a368c191011a0c0c19f914313ae09c43df86d08b13162417e496b83222596066808c91a728e452e8a6111a6285a4adc22f01ce104408c487f939a10144e545338a6603a22a4c54926810c562e58e4e83230c5414f8190887f13cc9ca419190fe0c54138826712b6064482e8b990d8203d4149911312d5064643f831504e2099c0c880b301ea033414984d3222646244db8f13195a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ed4849476186823e62146c5450ec1066e140828d064a066c11c80210eb7094441847179b32150c6bf46e38696202413c4697942e1082343c8c109e60f7c36b8a3722c11a16590920286bb0d7404b87168697444c5cf81a517162ee42a28ba706962cdc13490f9217116be294906a80fb012401485290a8a0eac03e43df89e611cc50383df118213cc230846908ce0e2c2d78edd08f61a14942842508421a6c2668c230a624e12342d2371dba1b8c20c91608b5f3d248b3453f88c2454a273c6ff1e9d091e1338246892b1684469447d9e5a25aa187c0cd14e24092174cc9301f6366a158c2b1019a4652153c03f0cba11f45c84247a77601dc03c88de8317115c2978bb082a70eac04c40db84d2373a022c52b0bce009c24a88cf1daa1a1c342879f008a1e82060c457005e0d642f3812309ce3cd40a98b3b0d0e1a143cf87a5042e06a408d880d19ee0b148768167204618b43c5878d0f121e040fc880b05d202442b68246813300bc22b8494808b1a4c531821702360b140c58cf70bce048c11b8457005e0d64060830f0ae6142c022875b0a7e3c0a022c04501321c42060c62d02ce048c11b802f06b21e2c3c687890f0220940fc880b216a030406d853f0b8e15b415385ae837f062c34b81bf258620dc3e7804503f12e6e29f856d1d892dae6ce80fb1929276e1d5826924d9185622b8614801702d4032800a930b381c66b475b8eb620ac06048718d1614ac4ed46158a5e048c2f38b9a892b125400c415596d6385c5b583ad02a915de4c2939489cf14ac30a8f851e6901ee07d80250e4e1cbc03d80051d950c4e1ff81e1143904ce00982cf062634dc09984e6855716ac1554387986e30c46a58d4d1aae47040258543070d109e74c843f267d047e29088710aee1afa023c0950a5a1fac1ac8573035e06a4012883b0b261ffc21386f10f3e03dc750921b0b56174440b81f9023e011c3e74bcb82161c62351cbcb09aa133c23d91190e061a8c45a4bcb89aa1a9c34d91190dd9018600a80608dbb1b748314a818dba2a025e0c52922b12ed6110835686930d2481c40a38dba028a58fc707163d03ae07593aa8a67167c2994ba3839a1b746794a9ba3d2407a2ffc5a30bfd08463728210869b0d3454d45938a5a164a5cec3491c25030e11580c2955314f45544a438dba290a31cc5170c7122ae45593a8962307845884b1f8ce64c42588c22b019a106413b89fe94e3064c9164a5198de0082107c5a1041e19749f447058b421c12219c43308e51c163828fae8803295c5288a7108023372582c2691da633fc7b28d06954316d4206c01308192a7637b86f115b52a260c883008dcf31e46628c9b03623332361c6e70d8529be7378302931f03944c74a4d9d0e293414e8d48949b168488980e908320cc2254cabf09522ada522c0e510f9284e1108337267a061a39ecc4101f636620aacc27074e307a090c1210e7a05524d4c6ff0dea2c3a4b6d1ff04f12376015836f0f521d0c46e8c66921f00ac4c481b111bb00240a748c187b2281a454c049005214b48e083ab04d215143cf926d246a0b9c85c8e930b92087c9588e968ff30eac29487f8907f001491a47f9a46a001421347c98a5a42a22bdc273022d11062bd84872432484c00d844119b2144435585d5222d0f16949915f07ea1b7c1e2463d8c7a13923a0caa11a2d1cae07d92568e334c34896804f00a23b1a02dc241171644ac02b805b1d8d1b0e44b84788d03177c2da8e3e8ce326a490b46398c723e2232bc6690952284a270c8fd07fa101c53743339d6e3b7c932431f853a3852176d237011a07845aa42638be2197a07fcf8f0cae1382069c2b10476098c149829f05361b7401c80b3063e1d0404690571cae40f40e6867105da2f54069871916aa12b46948a9d06661bf448b8e6d01fd0cce58f8a77066623746b5432d8f3e23043d0431fa62a1a0419684191a2e36e418f468188320cb418f8db915410cb614d8d48863f0a6c6a4803920ae0a4c14d831f221e2a2218fc29b19de0a7c18f8a47065e0cb453c89a508bb0764360431f856208ec01c831f136e0764338903d09590c7e14f829b0e821b02176ccfb063d0ac67d08293053e0a6c78e8511056239f498a81d9148a1b041808cfd19de2f2c52642b19e3a14347968fa105260a7c14d82b108ba0bb436e80390dbe1ae417a8321262a07640e081cd018e33f4848919d207a3fb46998aa114d5117634082b1022e3e8414f829b24ca4d5c3618d491ab6356434586b908b91b0e7578f3c8d030ac431b82ed8072415c8f982ec8c93243c45442b1860a18dc78e85110a1e14347d08293053e0a6c36e803920ae023472b903d23e6450c73481d903820734887812b17aa20fc3608fab05623c043408f2488ff350c6d68d2b0f9236ba1f1c2790d2a03f2131d315018e07340e083e30c920a7c36e803921920bb423f81171e5a3c747b9850d04c511fe1f19315053e4e142ed87f9083207340ec829b0dba1cac361813117aa18849068cfd1fd62c445828deb1bf611fc6fa472b8dba09e4395896c8ff34c5406381cd03820f8c324829f00721c2486483f90bb2010417687f91ee626a472b43e3a62a07340e0829f21924e142ed86dd0072395c665914302562e4438483f90dda0f8c66f4b9186060c141388e6888fb1b6436f86e508f91d060ec8d3c8dbb) (ReplayFast.packedGroup 6 0x170e1a585c287a30d2c1e84bc986963962235c34b08d507161a581c497730d2c7634bb186963f525d7c34b1c492e9e1a58e30929b0d2c4a641bb869606ea061c34b0185071e1a581c6973f0d2c6df4b918696377a5c5c34b18a92dfe1a5924296bf0d2c8f54b3b86964122272c34b09c928361a58a0c966f0d2c7314b21869640b2108c34b04210e5e1a583968cb70d2c32d4b13869637ca582c34b1c1129ee1a58e0294ab0d2c6744a378696338a50fc34b179122fe1a588be915b0d2c45648bd869622f21f6c34b07d910961a58424942f0d2c672496b8696337a4b2c34b19b1243e1a58b1291bb0d2c66548c786963322452c34b18c917b61a585ec91030d2c631487b8696317a439c34b20fd21c61a58c5890470d2c41148418696313a09ac34b0269209e1a5887a900b0d2c60b47ef8696209a3bdc34b10e517861a585e08e6f0d2c5ea46ed86961bb2109c34b04251cce1a58f8282d705ac55d801d12cd1b7640086a586964ad4632462b86962f6400d8f968c2f087c80b45e98b763f222e4c34b228603cc665440d85b20b6c65f43ff881a0ffa2cbc6dd022d165610b927886db003c1b6459183da02346564583854208ec2d2456d894a07b43f7451f86963c92285c3410335142630d86191489066e072819a8a0741cc1278a7b1f6111fe0b78472861f281c187447d8c4238621b6c01b0ef50d9e20483fb12290ac644088a483db069c0f689750d4a25420f6c147143d06e60a3833723b647647e381ed00c60fdc42081b8854b147c4ad424d8f9e231a122c34b1bed08662be8278841709e432e86e282a30d2c91483d90282105c2c18e6308ce13ec105414187b22f7a05cc34b08c2208a003c267022e001a011c2e51dad001e13380231e5a3cdc39980070172324414f829b052600ec6d690c31a56439c2b9896508fe1a2c15885970c5502e6003802304ce4d5c7968f370e6602e486181411b5a465c23e82950c5634ac0d880950052442c64e87290a063a847a283070e81050605c90c30046001c688804904ce3cb479b8733005214b479a879f0f521e943d18e930e861cbc4068805017e0504315803f1e163e8428889650d1621c4787859505b6141c284856d1a86184473e812f0dee0b94126815101f63a920a8c72f1d6a02f20a0c90f0362295205cc0071a22008c1338f2d1e6e1ccc14e8dad1e6a1e8c40287a90e5e1e7c750852d009208cc5dd802906b20a446958f110ed615cc90d8f5516be1f3c183866b054a0914378811d1d4e142c2f485e305aa350a003c02304ce3cb479b873304d214a4416879f0f521e943d18ea10e5e203440280070c56465c7d08d1312ca02e4769814121860a444b58cff175e2c145bf91cf1e221dac90d8b5f0b9203e439b8f7482831a2c78785950a12158430840b984ce001c3158fa10046465c1348f2d1e6e1ccc14d82930562350486140078046099c7968f370e6620b43d18805075609a41b38965000e31f414f829b0526344c8618cff0d160b7c2b986170ac21642003c36712ca008c1338f2d1e6e1ccc41687a90e5e1c9c3cf83ab04d20544861829d1a26001c0398a631a0225ac09282191c1621148e88cfe800f25ac0148009000e02e40a08dfc82a320b43d4872f075614a401482df03620db40a8800923790d9e01182671e5a3cdc399882d0f521cbc3cf83ab0a5209a429c8f1d1da62374686812512d6430c0d88a5506cd25ae0148359052233fc3e780672281237608093568fbf06cc46e473380464d5c399862b08ae11344b2810104311cce0118267007e3e844b2844b207a08667728da08047099c9ab8f2d186a25ac6228fa10c56008c2268c3d020317c45ad40239882099c4b58c4521ce00ec7698fa10c563cb461a852900462c8462140239882099c615935712d63114873803b1da6008c7d0862b1e5a30d42948f350f3e1ea43d18ea10e5e201408090c3052230b42d8876b1eaa486c8a08b5f0fbe08640d9866b1e72035c399410184ce3cb461a8f350f521cbc3a1879f1d261e8c8738023002214a42a281b1017e243c4c480bd043e0014004809116760b6461785f31cf60b941268a170ada0aa43bb8739020236dc32e86831e55285e2948f671a72403c708496b84ce31047968c350c0225ac3158457142e004401d8ed3166e310c79a8a370f4614242f185e70bca20146178c3d05aa0c1c3b58c2d1c163c3c8614b37988218044b5862b142e00ec76982671e5a30d422b852916430a7414a90c3185a06c404a8c9c946f3104300896b0c56285c01d8ed304ce30ac7968c3508ae0d642a28f350f3e1e943d1913b101a201451b4a1784ce3cb461a823f0a6a310c50b8c1905260a6c61690c30d163c1250bc2671856310411f853518863cb461a845706b2151479a879f0f4a1e8c4068805142e44ec51bcc2d0522430c16f8870942f099c11f853518863cb461a8f350f3e1e9440687a3100a2c8461e85090bce3c3c61790c3108a0a44183876b185925ae1338c411e5a30d44b2803f232e285c6218a371da63cd43cf87a50f462034402896b164331042938c2b0a8a17941af8c2d0522430c34586110ac2165251bd19705260a6c1588e36942f30d4225896ba07a30f24b2cc451cba345241bc271182a08fa418c96501a5202e1a58bca8f1b444c61b419b85020adc370819a8f170fa427f4789843e)) (q (ReplayFast.packedGroup 6 0x2df41cf845717e6140c9f38bfc8a07137426c8461162d0ece23e84dd09b20ecc16193e715f21ecc22b87ad166a2e041c18fa689f313d424381b716920eac60944f59016213a243c84f09e6136455c4485909e13cc0db8bc316f62fd45fd845706120b0c5f9447d805200bc59a4161838a2d840b08b4d038a06dc5b7802f1786115c1618b65109e13cc18493e716cd0c2626d84d9090e2c62161c3b30f6220520b0c1c502c22d9c0e2847d1786112c9f687cb10361f443d281c5036e2dbc295868b1dc20b6c5ac812f16da20b490b8b3282c30714161830902c22d92184c1c516ba213c26d84d9090e210c83e8bbd24262d4c79f8b59114a0c2427c8aaa82c32f0c0e281b716de2d7434584db09b215c41d987ab100605845768af50faa2bba0b0c1c5036e2dbc5e1844b16ce04c40b08f0f16b911f68ee8b5c838b071442742c3826205820e2cbc30586123401693e717662f0c16181c5091a00b429583730f4a1f9484b847d02721214260cbf709da303a23ec02d0a560dcc3d287e5212e110426c847d17fd12368898ba888fb13cc57741c597860b0c29581b709be444c246847d038a13d426084f3082e136c26c83db16162bfc74286a289eb137c24284c197ba2f8a0e2c48d08fa2f0c161852b09be00b49f38457176612140e28bdd16f9123e26f84dd24d1071623e911d08ca071401f8e8c838b04c427981c5082e00fc45b447d88fa2eda246c47d176e2f0c30784f309b2299223ecbc308a2111c22a847d17ce01045c0447d85862f0c344847d222606dc26e84d917c22de4230919315f22c7c57e447d8d12136c26c911316f204c424684c10fc21c4c098839508f9123601f8eb4872b137c8298bea858706dc161911317dd0b0e5e1852f036e12345fd82c31816118409c8c030882114488e8c10827311841ec8395162a04e427e88be858706dc2468bfb178614bc225844127da300c3e888c10f4a0b0c608448d836e304c0168bc30a5e06dc26d84d9073a13b49f8848f08a2300c6058c1109e6121c5694489894e3c52242c4db09b2121c2798afe88fb485c59e446b89b613649ef4441a7ca1ec490f41ff89ca18f4246867b091215440ff414188c205020dbc29f178611f414a829d16ae213c5c98ba522262ea40db845108ae112c5db8b77176613cc503803f026211042108697116e175423583f4836f00b42978095109e12145d681b7176e23045d58bbb09db0e7400c84a79d920e02242d3db243d11f6009911301d22e820dbc1b7193910de2288457170502b61ce8380815345cc1ec80a9015a28ec20b43f3805a3c521c1c4df09ba012c1cf838287cb00ec5ea41ff981a07fa0bfc0750c2e1cd40bf43e395aa222443c42b3954e291c1978a78852f1b8491493208503444c62e42538dd23e7421e419784a60e4c44081971e4109ce38685d884a722fc1ca425183c218820f4c5a707e506e62428fca827b004c129813d128e28d469d87950ece0944513413d84e604f408b8253002607a42e0895b21063eac120828112ea06e458e89b1158d06e6072811725ca25d4142829504823b9c25284a70ce60a5c0dc87030afa22aa0dcc7010f0a06e44d742979fb611ea140cfab07ee0a4c54141e9827a045c12981e907ee3bdc1ff41e981ca07a405992e51c0a0a044b489531266260c2b183371c990a0637f8bb50f2a1e643cb87490eaa204c140829714a60be45364297866e48fa139c13d022e094c009827312b62bc44ba86ff176a1e5c4098add05f22aca140c9bb05f2274a139c0e5027a045c97284ec84df262c1f289d484a704f44fd425180f2158c13741dd8456064c08581dc83372534010413d945a04f4194819b18e904f65168281027a09cca01413d850209cc0468a2d05020944127825308fa0394889823b047209c443e82970a1204f4149829b07c62aca14bc63122261984459870b08e63f2461090d9052610dc77483f70d0e282a09ec0e5047621f42f985ef0a3608e40098f7b245a04f40b189e30b050a0623e8a2d09ea0a0407282b321060a4c0f44281811a03941598281052a3ec42df86e10bae0a5c4558347195a0db60f689c4852f0db431380830102039415982951f6216fc37085d72106140c1178599026a32dc269829719e9140e841836d0c4e039423990db047621f227aca2d01ca0acc0669403045629c414881dc88fb28b423d80e50a060c0c28584f504e60acc148847c89eb13d414d847c8a07140c1278fb106da1b9411d82391012409c737450b8606142c1488d488a172a5c00991130606142c7d5923105ee09cc27a8ee305361f545424a9781ca0a5414f904d09e92a2615f8ca880672374019803902210aae1558eff09cd28ee27e8b36874b30c46ab83a51a9923fe47f8a7712a61dfc51d4a8594a62a145658ac1158a2b2454b862d0df63d321a5c34b15110a9e1a582a68d470d2c351411f8696047a099c34b0265098e1a5826288830d2c220463d869618f2627c34b250927c61a589f08e330d2c38c40a78696029a404c34b101130b61a5900094bb0d2c52e42bb86960aea0c8c34b0321309e1a58f9483ff0d2c0ff4a29869628a2611c34b1ec10c5e1a58316983f0d2c71c465f8696197a60bc34b18a12f7e1a58cd097b30d2c8ce45538696154a0bbc34b02ed125e1a5849697ab0d2c63541dd869607725e5c34b1c5d) (ReplayFast.packedGroup 6 0x2145c74001909e000427981c50172213c5ab848d09b613640f5816102fe06cc25e87e10fca1f2c3d281b71e6a276409c80a917f104e605c884f17f604e4605417f909e02e40bf848d003218045bd901d015207c45b98b87166a22a45c2416182fe05845c28b57091a137c26d84dd09b206cc25e87e10fce1f94389872f0f4a487c2808389000a40d20f5c1c502fe12345c181eb03e22fdc0a08c0e83e3213c00084fb017200641ec805526e23e947e283970bda1f14339861c83d705fc5c181c50172213c2468b5700322d145eb8101180e4f743e687d10f5a1e941c18f3517ee02a460841c5891a07ac229844d180e07145fb8161181d07ae0bf848d170611145c081c516f605845c241c5817204e44274161891a14a45ab802d073a129c1b740b982c205fc5ab848d09b6136405c8bff16fa06cc22984bd0fca1e944ec8c00817305845ab93e50f6e1f9405c848d16ae1104294817f181e11ac5c240b9909e000427e8b5702c24f943d5879f02fe123400c81c5170611145c08b850a5247049f88b35073a02e45bd41c582c21234229844d180e303c427800109fa058424680190a5247049448b45073a2fdc05cc461231a0f8405c41618612000626d84d915fe058400084d9139605fc5ab8bb703662dda000d21502fe000426d81eb03ee1b2426c81c503ca481c1948aff0332313c4bd891d06aa1e6439c86171571071600c81c50d6213340b0c019038a14c490a884f0f8e383c2ea83ed0b6a05840ff41c5909e00640e283df1755071629187c709b22bbc55c81f1038a2eea0f8c17f091a0da400c8b87074210d429f8bfb073a304a0bfc01902fe17c49d181f5066a4a34046417f83ea05fc19a813f109e006426f84d90f8e2b8c57781f105861a6c251820707be4a4c1fa42c3827e0cd40bf81f509b22bbc0f884df15c61f1c427801909aa0f7c1e241f1a00a136454f80190c021b3c0f881eb0d9245e471a8b0b0586272a0fac4db09b22bfc0bfc17f09b62adc26e8437156905fe19a813f109e006426f84dd076605fc208843115bd05fe427813f07660cd400c84dd02fe10c44bb417f909e04fc1d9800103d607d40fb817f09ba246421bc335003210c6046928d08e218821d9c00109be136c0f581f503ee2b844bc841102fe246a19ac335109e0ecc208813f003200040f581f503ee137404681e10c4211c455a897702fe24621d9c08d00320cd40f08ead1d290e061b98fc50c410dce0f0808c866b137c26c8ae30f8e213c00c84db09b20f6c1ec833506e643ac6068a9086e71f1c09f80190c021b4c0f581f50d9213645468c0d09261094584914d12f50cd642783db00320cd48758493027e006430081eb0d9213642128372866b213c1ec83db0f8e04fc00c860103d61b2426c852301d60cd4237863506e72c24958897a866b13643e3848d06d208140fe816f104e20ba184c4f3109d0b0e19a87568403109431041c596ae1234016839d091106de22493dc82c315e43588425213100ce1c08033168d04a62f581290861054688f801882830e7425391ec814b0f7c00cd113003100ce26f84dd27ad00660e28bc302c2006401980a516c22fa422a80d316f10296019801902c207145e18451086e034c5b44033806600640b080a5005211f40698161014a00cc0148bc302a20c2427a87cb04024fb40db8bc302820ecc5df4141909e06dc6088c07058605045ff4309814a00cc0148bc30a5e1e7c1b94201836e2f0c5fb83b317f505460db8bc317060ecc5c340a5803205840e281b71786136c26c8b6117de2fa43448f8717c602940a887e1097e069c858415197861f2c9f68be70e26213c0db8bef02c22fa47c38be300660e540a08be0806700640b0884f038a06dc5e184db09b200cc5b08bef17d22cf434481511f0e2f8c0528b5104022f840d384bf0fc21c4c2478085171905460198b3d02c22fa40e28b6100322f0c22a844716f20c245f34033803205845e1803302a211442258437168a301c184d08d180a01440278ba282a300cc00c816102a22d1418480d317050c260db81611822213c5e1802f05862ffc0528b510981054601981b71786054401783b3169206dc5e1802f076600646098031178600bc1d981b709da40cc5fd4151803200cc0698b7680672f0c00c8161038a06dc5b78b691666114425d909708fa1f840178713010a2d3c2478b628033006401981c516ad00ce242884e803305841848019109e07145b08b79020a04340194019838a2f0c243801908a2112c21b8b69180e00e481e40198052213c5e1847d0586043408283b317fe05445fb839f07063b2400c43b38a5e0eca243c1b7170e06dc42781c516de00e40828063090e302c9728e8c890f2f0c0db8c1108a200a42978bc527d90c261848161090e2ea227ac39f07063b244674487804e2f0c09f84370a5e06dc26d83730f3e1c4c3e583830f6a2efc5e1852f06e61e943f2884f0586425c6038bff02722fda184c13f02c2213c5e18309086e00bc23e848582162ce223ecbc30a5e07140db8b6f16d20ece3f190968613213c0e28b6102162cf20b0cba902c2213c5408161109e121c27a83b311820c2459a839f16f50c26427847d09e606dc5e18457061212141cf8b4927ce2d0a242c84f118206dc5e18bfb27ce12121d9c16109ea11f4243884f09e62f0c27c83b3167e))) (q (q (ReplayFast.packedGroup 6 0x42840ee805704f20bfc32e82cf11061a5c02dc2970879015e89586e10526428401e92c504e2015c02d88b310463f7c0e641dda256075e1168696839b1d046b041c7a25601440ee4033853e0fe43848013236643242ec80330cc229f4808808b1ee646948fa92ac80670a7c1fc91b3002600cc8958ff7000e4c5438485d90b6a19747cd8a0727d24d22019c29f0e1217642da8033052e105a019c1170cba0a7c0e080cf018e1c242ec85b507f200cc0098f9b09fa40442e482530a7a1f020e0c709002611c47cd405780ae027a0aec6610dae18dc12f405d84e24962019c0130e120174019815d039a070458286e1053e435a0aec1d700b900ce31981f7006644aa02ec70900ba4dc46e1405da022004c14f805d00b2015402f912b038e2ee47b9805f00aa1c2432e86c103f211c40ae41f988e613f42078753032d07de36f8635184d03c600980f112d907d6376867b174d006e00d91e883e32b741fe8ab283d7220c2ef41e7880e12a20eec04f038d076e1768d9c83b3093c06780c704aa21bc44c896a83af004c98a41d589c210020e9c5391c1907260a38337195907160098c7082bb05cc20b4085800e417a00dc29b223e006c042808d01ea17cc92786b50d661a0c0e281c902ba02948b8836d039f21ac65e8ca518ee32bc296903e83930d0442241c58be6493c35a8fbd26261ad400d8085011a17cc9278fbd03a5006e0e786b50d5217cc01e81c5068246e442282d527d6006c0e482ef174e074e0528938839317cc1a082d50022005c0e78539052208fc839896d0be61acc35481c50a720d0416a889d00361ad49f591b9007a073c34e868323c215f417a852102522e9c2dc862b039235bc20188ae839f0d0488841c989fa08c20e2c5f306820b5400887b8837f06cc65a41b78afa0982022c00f18d10006000804482ff00040df40478002011a060c00101810586000875882a300043fb4141800207e209cc0010e3d04be00086d482531aa434e86ec823b224c32d403d825210644838345007a04bc08e80cf018e0a4c8bf904302721b6c82081410ce64fac32d8a6e82833bb445c870320a904e626486a71dda2e9c32a9054825f04a44838345010a00fc069903d05423a148b84129883200f4176811d018e033c20c8907007a14e4149917f02520c0c43790270b1104a608e80cf083200f48bf9295120e444c1a2808503c2190c3818655235604a409788930d361bb2097c34503c21b6c76890f2825310747328648823b10641a2803d039614e432e8305204e4154181827103ce0bf2078c05504f100f601e8418817344ec652403d807a16841a288d2807b02140f08421007902a62a2832c807b00f413b808503c2444c49a8d6f20e900f604281e10d060d148898495022e10644838301060a1b0435d86b91db619d401e80b901e2406415091f708420fc46b780a881e3129406380cf0392074c78e850d17b2001c7378a09108a3a6205cc4190602241c1a283051db600f433a866f0d82129435d8117092a02140f080b9018e033c0e481d310de084c078841d1cca0a4c15a91df11d2434205cd113068a02140f0868320320a8415c91f708420fc478680a99cca22ba01ec675068a241c35c86c1007a073c4eb82a1007e40c446e82ad1cd102960ea841327110216066822b03c227fc05280a903b6021408b80ad820e0772054c0a9244202140f08d648153045c040822b068a45ea052c0a51b824092052c22b03c227fc08b80830102226c35a86af101214ea042c0cd16222a0a01ec1d708b900c62658ab28033150c68440039186443c6534001806200040a88bce800300044278003014a2eaa000c031107a00c40018bd10002006414982f6803300f40318bbb075600c400c85390002021413c8f1c810b006429c8001053600ec26d84d9098e15447eb805f203a099447784671d6e2b4c2f984fb08e2047c30f403d800600044278bab22ba2ce2018c019252a2ce4246803100020a7c00c8101004e00f46098c09089a4f743e887a5102900f65d9844d27c620b2018c03d00622dda01ec0190a720a9c428403380ba005c01c81c1039a2ec2018c0010072034c0868105019a1782001c1511752000c1ce8bba8007000c5d98151175200cc01880190be2188c32e8bda806700c400c85f10a52150c05687130ffa000400c86231e3a190c1338568806314e400c40038002000c01e87b90031000e001803100662de2018c0310006213400084df27ba1f343d6808517d6042c8298b3c810b123c5c684df17d6414c0428b3c8063000c00c8031178e17cc5ad8bce8063000c019803108922fa409487cd0f5a213400084dd101602a459e403380062134000803302521f343d6848f171a0e5405c8b3c815343dc5f54033827e2f1c09780011cae00c6000801921a62de2001c003088a113401881290f9a1eb4019403180620e0c389879f238200045c28039181e2a040ec91c9108d00c608e800101520004018813920ae211a09cc001021619c208ec00110962cd45408b44815321444058b828007000c3cf87130f964f74019400389b6137405493dd085610a4001811d0a0a0dc41ce839f168e485c5c240a98f9a1eb40548033815a123c0198001170a21245c780b98216455a019c383168e0e7401940a98f9a1eb41c18141168e050442481410f9a1eb424780010216) (ReplayFast.packedGroup 6 0x107c1b3437f8ad635da1b8c41706d30ffc02543679cca012a1adc42100950d4e3858ef8869b16d4728430d850a0d320fac3db03e90b161448320843f1c249d78f9a83fb023411588dc835f4e5442c8e9882ff18dc44a401d82d200720a9cab706a62ad208dc40306ce2b941fe891e81d3004c0748314822300f40c2400185ba0002067c5e7005a0d6416e87f30246054c4678693019e298c3cf81af0dde05e408d817f0589028e39b80a30c4e04420edcb911e55063e08b808123c504ce09980e517bd026647280791225012e0c784c31aa232d40c78099020236646ce91131ae6115c02541bfa22635ba0c7c1bf1b3a02640ed8d951ae6112c0c741db83b6010465a41db837e36746ca844f03b506fe6a881db1b2a0bb465a844d1ae614dc7d181bf0711076e1c1809906d2063e0258d98813306946a8404b9876012c65a80991a7e354401f8d73105a0eac29488371a16001c0544099809632d46b98c3b1aa202640ed8cb51ae620b41d5852905b6358c14e8d9b0bce1e9440691dd1b2e474c321830504ce09c40548d0a81330eac529404b827e012c04c8d50809730ec6a88d7303a604fc416879f0f961c4c1d580291b3a063c6bf8717009643d43f481fd1b2a1ed42f2821f046a221c693829113a1087e09283cf0f960dfc1ad808f076210bc6c541fd9dae37bc1728d0b000e2b0a04cccb51ae630ec416879f0f961c4c6b780991b3a07f432e8543229643d20a8c54102a1026665a8d3f024635cc61d882d0f4a20343d487430f3e046c0148d6f06b20dc42f382dd019e1a4c53182c50c2a129404c80010c8e05e410b817e831f20b43d487270f3e1f2c749802906b20af4678830d1a16001c6ca8233071a01248df81250f6a3774391871100fe035c10f818e86e3365c65a8d731a7e179c16e837101310c3676b8cf105ca3a5c68541fd9ae636740808d950cba14e42948b5b1c1a178c69f88cb08b207f45ca90fb1ac6176c16c8a771c36117c53441fd8cba415429c8e0d08ea1e2c794830303fa0c321c6c72110590e26646802b0cba04046ca81250712365c224838d223e365c29c8c8d1ae60a746cd88150b6206143cf8d27007a0ee430f8d8b07ce45c21c6c389027e0ab21c4c1011b2a14e432e8e0d172a188469f8d63007a0b644d2844d0707444c6b941bf991a04fc0df81b11b2e2e546b143718d1a1a246b1829d1b350d569ca8f6309590cd60468cab065b031c5514315949a0c542d1859d0d6e1aac34f86b10d063f8c6ed8c4d115a49548919121244e227c22c846709ca0f3c2f185ff165a0fac5b8860903c213dc9b2821319562ca49b58d31065a0cd46de8dd71bb2374c2938125085a1f4c16f9184866b0e9c6e48de91f722082196cb29195637c46e88ded260e27a440f8ddc862b13cc5b841038c4e040c4a64309804a14941d68314836b35240da8d5485df37541e98eb8837f06fc64642d5a776091c1c6893a859f4f1c47842c3859e17ec16942b9845622ea0d1c70d173105b60b681a2856b019c3e742ad83ca0612153c2070931033e2f382dd1da9031e06380cf125d0a963738184852f499412b83328503115c6bc424f89e645820f4c29d03c907760b4821f00ea07720c2c931030a07a44e39139137107a60c289b903d2272c9c18e2d10fe004c47641e983d21c3400988ed137206144988a8707fa270c0fcc5b507ee177a0f4c18512621bec1108357137207a44d689cd0abe34843ee88ed07ee287411782a5030a26e44e6893103d226b432081750c86266c4d88241164907de03c809e83d324c44dc818503d22734316855f0c9e20ac3cd8d3a83d3061437d8013208e23b20c2c185035607a40c284e910fe26e20f4c01311da061471689b8830b273c4e58185002623b4498821f137201d423889c702d207749d789c283bb0ff428c4185939e272c4e681850dfe24c45da87950e9208844dc8ae903b906164e789cb1262273411086ff133607dc4dc81f905fe34ec4d687950f2e059c3a487d7102611c44e382811ffa3ffc0c2837b0746270c2e8841101ce07a20fcc1dd03f20af44dc89cd12621c2c22c824f050226b431b91510cc23f5c88f9374850305a4110862f1a761e543a487d7280a0612127c1f9057a24c44e68221049e26b469d82a70f2a056c3c085a70b5642ec5e6899c849f26e4498816908b21bfc385863722a2093c7eb899d101e270c208866123c20a020fcc9cd052e26e449882211a761e543cc87490f8607e44d68471138e05a40c28063054e4a845c4899d27de270a153c931139a088469d87950e9205a44dc818500c62e2450e41f9926207e469d429792620bfc69d89ad03f31e543c0908103b907de4e589cf139a23b44dc893108e2271c0b4878883bb11c44e341d78df62c8a0e3cf4713d5033e0a4814d129d031e0a4814b1341027e08b8c4080b7234476e83291415015e5cf83c10e16105a019c29f21ae004c0199165038216d496286e100ae105c50384fd041e404414d829300760f947b68205087a0c940e64033853e00cc86b85b50026015c06380cf07f2027c384823b113a016c32e81d70dd5016e86b801307f21fec967896c80af0a7c00980172256435c2da92c5007a070402b81c700a2013c20b871909fa0a5c02d80371896073202bc29f0066004c0e0912b21ae16d4370801707f20a6c14991130476)) (q (ReplayFast.packedGroup 6 0xa7c6c28fc2869b444c1c641b7869a176c2cf85a1072e16dc0db8394869b176c2cf838d1d2200341a6839782ae0c121c6c5db0b3e166c84f838d24b231fc7d6847a871b176c2cf909f071a1c240d68397001a08fa1c6c11707190e5608b85db0b3e166c84f91131ee60e547d68304872b045c7b98395222636144f943958bb6167c2d08007036f0c1492c8241213e004c3848157036e169c0068e911b0a288c4858acf18d90da6386836887030eac1c043898a723c721c0c26900fd0d4688981a526ed0d169a38c40865f222c1a48a0c8657084c09a89c885ef004c501858b052a0bdc037822107ee0cac208899f0b9d0cae1fb806f0356088420a89e4862f20dc0068a58843b29cc4d28a7514f219a4379821c861f1fbc33a8c530b6633d2185cb5f08ca4472167cc77192a115c64442819b5e0a0465d40d3819a034a162c29f0066176a15fc2df19510ab62068a9884ff312c5ef426d874e49b203ec26900f9098e006875a849b00a44ed4225805a1f22081c103022d083633e82c48227081c089420b8a2218e2090cb910a41024e049812084133a8c3df41ef80262a920f3c1fb0411073e014876c82df125c3994145841a098a01cc03914b9044e0fd831681cf1ebc00340c3839e051427483ff07ee079c0cc81ef22ea1f641df822b117e12942398c4f01ce05bc061811283df13a42528145039e079c0cc86e1241a10cc0f74113845622f408941ef84560ffc073865f189d079e0e78013030a4cdc25a8d24839f13a40e78031096a04420e7c1cf080e2afc2598ab2839f24842598916828b13a40e7814503ce004c4a441cf8416004c0f78405039e2c02105c1ef080e073c48d41ef956e073e2558110828b13a425484051e7504ce0b48684823b1c047b587f50f3613a442b4119881201d49f980d583e61e2205ac2cf2796279a059c29b05264622037c06f00d20e22037c06912f60c6c1ca897c80d3259c18d897d023a2604378885f12ea02cc46f8409044a02d406a8119128a16ac4a883390c1e48cc51c8ff926a21e543cc879105c2157c3be87391dfa25fc3ce8f1b00d20bfc037876f049a25740a291f88233035418d80b312fa237c204804b083604744c08e4320e23eac4ae896304f60cbc36287910f0e0c2c15f895081ab0c6c059897d11be1024025841b044a04744c086f112760b542b1873b128a420c120826c816b0c6c059897d11be1024025841b12ea04744c0833b09720c6c4be840920521e640f780b50f26207437880d50e9a254206ac11d130240a43c88efd06760c6c4be840910ba217c366866b0cce19947f78fbf12c6163c2aa90710ebe25143b8827f1e3502ce4ba811d130208bc06a80e708224be44ad8f4b023202cc0628c172022061427786271b0a25e409a887308d23edc57b80a50d320f4206ac975023a260418d897d12e616a41fd804b0266061425c902906761e4c06a8fbf103a24ec2af897f0e16073c279820b2792456a0e7c22f0106041c04080370bc210fc3008f390cc60e5c5038de082670c6c4be897307f6012c11780cd0266073c0418107010207f450388ba839f25d44b98133063625f41fd804b25ca038c1878041007e40f450384ad070230da099c31b12fa04744c0893b0266035617c88190f360d42034c06901aa3f2a099c33912a1047608e8133060a09f2099c133120e3a1c0e74133826609f620c81cf830a023415641338cba047418d897d0dfe073c1a28341030a258c099856d23e104ce18089510e06316c3398132839f04744a8893b063625f44b385630e061bfc76d86c10d7622d433a84a512f2258c19583510f321e443cb878f0f0e204c7f38fe905f20ebc04e8c730aea25cc3dd877104fa1cec77788df07ee1f6208ec11d12fe073c46f8967063625f4186c40918c1047618d897d023a10640c28951066e3f3c0e788df04361bfc4b38ffb12e60b844a28fab210608ec18642e188121e4477e87990e7216ac7a990670f39073e08e8419030a254419b911301ea1a0c1be808d03da0a6c148829d039d047618d897d073e07840c284e70f2e204c1d1811d12fe0b841d0841112e6259c2d4933285c3047418188df023a25fc18d897d073e07840c284e70f223bf43ca877d12a20cdc4ba81ed0c1a12041708977057a39048a48839128904ce4bc862912e904761cf82ff12a204cc4b3831b12fa237c00f897303c2061427387990eaa25d463887db12f219cc08e8b1e826707840c28951066e2574383822f06fa02340f6834112c604cc54443a387ee0c6c4be839f0742237c2048966874307840c2858112f225d43148950873f0c6c4be897b07120e562028966871306ac4bd437d8b22061218dc20f12f6004c46f8e2d12cd083e10793af12e5083e88989670026237c107897f0df60c6c1bd83fd01b20df461b431b8026237c1fe80d9079e083c4bf86fb06360df60318fca8637083c4bf870d0026237c1128c3716961e643e18ec306363e42107c0130712103c4b983f7072a083c46f80d912ce24ec16a885b1f961cc436387bd07ae0df41cf420f8026237c1c4840f12e6259c11282ff12a225741078981214e1e543eb8fff073f11c44bb43958712103c4b3911308e20e548c69376872b0dd4771438d860a3dca1c4c96722261c2434042ad83da32aa084c2030559040e0848102870741bc82d83ca86cf) (ReplayFast.packedGroup 6 0x4c09a86270156029c1858465141a11e43c188b30dae4fdc7b681d880b70a540a28117020e043c009819b03ba44f402d81350c4e02ac053830b08ca47c47de8a1f03b21c1c9fb405b83360774083810f007a045c14a8a37028a020c1fb8e9d03d24464859913d00b64bd418e41e98a7a075a0eec10f020e045c04180810506008409a894d054600f451b81451d3a04f411d853d0cda21f4267820b08e5066e08b80810106041c087888b03ba0a1c0cd41d9a74a11b44ee41ad9d3629ea0c0c3471116058a0a2c1ad0c4206b408b80830216041c08788dd028a13cc9bd8329028a13cc25281170106041c08788dd21de0fdc0eb806f07be38744af814b2111051608b8083020e043c46e81ad21de020408582b9028a04240eb8347014a3f4c0c04145822e020c083810f11ba042c04082b9035a19640f4834711162d7c0a290c503b107a6085810883cb045c083810f140e44741df8b7e83b3484c2f693a2839b14c42d2931d0af210920d6c11704ee09f20c0c1352615055e6428d5503661242077d0bf1429034e96381490296269a030c03f0bc101761778caa80b30fa4514404d912604a2018c03100b2017420b822d140e0184069803f009a0a741684061853e00c402c805d140e07a202ed11300c231c402c805d053e013472893ad08f501760d28c7100b200c40308303007a004c02e8d8506d20dc446b822d241e463c1288477252e4a8c6c48c4503b22dac486406198e2427c02c80310a66004c14f93cf0a3e19740268e51222636140258aa1045a483c2388ab304a63a64441803f13ae239a02cc29f1fc60a7463880310b3614cc02c85d5275e16d4026803d00c2079473c803f207a275c44c84730d8638ec8b98e01093a2f940e6406183fe133202ccc710b6a055c9d7847a809b003463885331d22013402c830321fe1c2447180ef00c105ce21f81d681df005c006803118e2004c2da85d30b6e0824550822d08e2483c0eb825302be3a62030c15702e603bc0304173801a31c4018804d0606055c20b8a07045a0a7416b4061802a01741fa8b1b03ea09642a94059809a00c4638818100be0a5400b829d05860164299803d060643fc3848061044e31c4018804d0606060414a8017053a0b0c00685331d2205cc2da815707ee41d4887803d0e8243320b9cc7125c6105c0ab40618e1211c40b98061082e07aa026c00d0a663a4463880310b36060400a803d00ba0bfc12a886f153641a414e81ad00b208c40b98061072222441b88017001a31c4386884102be174c71f804c846300f43c1870d044f4ebc1168197a0b2065a0d6c017001a2cac0af9018830309dc02e40c78cda075a018c08d03ae31c42d0803116763f8c8848e82806331c40638fe300621c343408ab2818f31c402e8fe30b42099c0c08157053e06b45aa80c71f024b8c4f6866c818f17146c280c705020b3c6588f5f195d06066388fe30b4214cc113847b0e1a0de47418e99264a134a018cc710b421fb426a80130062060418f42279d0e1882109c3a90e55072e2a285ae838b0d540eb405d98e20a740db81cb0b42045c0e2805d081e4f247f18247186e329a0e2c1c50397017411681b709e60a7c16b803f03c907162d0811700ba001c19e8fe3048d017602e81c50842072a104c5d30095072e113804a80bb444c29981c5036e08fc0078417052a3eac785829d01161a5c11383010396017418b82090425072e0e585a1044e001c4da9354839706dc2ea8533038a166c34b8301155a3dbc11f8011001e3c2c14e829f011616841138ed91d62084c003906903961d42109c5d50a66166c34b8aad1ede105c14a8fab053a0a7c02e82f1054e0cdc1ee903b0426079411843378b420fd480c89b7219a26520ffc1ff08e5089e1ff81c5126a0fdc2da839684471c0c72241dd86823d620ebcab303ba2bc40eb891708121bfc0378075044606147e58a5f03e6284a111c22303c22bd40eb891703ba046457841d783ba2bc437f8223027a01bc2d5822106ae1e643cb87c31026075c06692f915ba0fec06f8fbb26660cdc57541d780de08840ee8af10dfe089c1ab87950e9207c40c2836d03ae0bfc2ca8a8a83af01bc11081dd15e21bfc11383570f2a20940f88af30c9a075c300806303210cde2388af2844f07c411383f7201a3a744d94227827a088c025841115ba0cdc06f8226866f1bf411181e1030a0cdc52f42278446012c2088add00de088409e81dd15e23f3451c87990abe1f0c5798fbb044d0776009891703ba00c41fe93af15b90776009891700de2a1c57981dd04450e362b1867684472bbc0fcc1ab01863d1a0fbc07900dd07c64fd81f103ee0e540d58aee83ef2bbc5598af1080a012c210813d044601ba0f8cab303e227ec08b806f03ee245c009895b027a2bc456e85ab0ac60fec3a541f783ee2bc40eec1f915ba0774113c47115d507e620781ac83ef1cec4d8801f145a09048418adc83e327ec57981f70026245c0f8804b156601dc0fc8aef081e1d1c56e41f98026245c37c82270fe107c60fb8013122e07c41c681f903ed0e560098030871b0e340fbd37313f601bc0fb8ab2871b2bcc009870d122e2bbc3488ab2869b27d41a6807900ee23821a6c8f500ea24fa123d3af002617146198d691aba09348e08d050f424f2438a8d5f048e2f020dbc34d036e045c2ed80132226)))) (q (q (q (ReplayFast.packedGroup 6 0xc4889805705ee3b8a083c05908f503fe289806e81d32ae44d8838d0482420c51740c1845602c602c89fe815b08ac02c805713fd02766e48c47192e36f4044c835017901e611592e5019a081c0ef40598822015c03c80ad00b209e488993c9186d01e602c80ad011210441fb801300de088404e8a0314622b9403c80df0e8a2bec0588efd0f222d2c2388b0c81633ea4121824124ca2a3a04ec2211a761e643cb87c3102602744fc89e127de21844fe84710ac902761c682f914550166056808900b2104402b83f7002601bc5118ab11576037c11080c113e602c469d85610ab615943ca87990f2211c488987490f863bf455a8fdd1f521d74121816904820a3404e91331892306c0be81a918cd03061fb8059015a02245118411156216b4037822100262aec02b80f504ce444c0ad8d4b190a1fe461840ad80ae02b40c884fb011210440098c228163004c0378a23157616ac3a540ad860a1c2c0448411002613cc238865d015a010474e80110dba0772056c3050cba13cc044841100ae02b40b9865d08e21c2c1178013027e02340e18373185a03a403789a903ae1c6c05840ad860a197423884f30e1600c40448059045e104402b80130d8201bc4d480ad027e02c406080e982621b72060c1d70062197436084710e1602340cb871a816304cc55a40ad80b20422044c059045e015c9ad405980ae004c044878d157603340c280cb0162001c120805701121e3402c84112022290c056813d1582037c15540b180ae02243c6805913e502b6873843e8113016420880132792001c50180cd015a24b449e808909cd02b6208805900264f240038a031a7627e4044c79710261e643e183f7082201641bd93c9000e004c50189f30b52401c9998a05011203348088a43027a197421340898112355c80886430822015c07a8c311a9602b403e93c91a0502b602b80591a961e3400984f31aaa0e1c0378abb03e205a437f84530d090226009848b00b304142088057011206447b8823b0cba004c02c408989f613cc88980cb018a0334082822f0822004c03080ad195602c409a887908ee075c0b7886d08c23de40448a4a8163444c27980cd020a08bc030805d03ad02b60668105045e018427980ad10f2253409a80e8815b08bc02b80ad162609e2056c01700ae10441178105015a11c4066806109f613cc0098205016203040f380e98536444c0668cab00ba06d471389a4818303b404440b1983e044c13140ad8a9a0f8a055cee320e9029e5cb8660814700f4046408391664f345e5408185ba030202dccd5040603fc4d54057822e051440481170106041c08780570102295451b80ad06520594031886500dd015e88980a3014e051429d870300ae1354239911900b6045c04080830216041c0878193015a06ec3bd80b108d2079426640578146015c05381450a761c0c23986d7022e0204041810b020e043c45d80ab018e11942fe832a8157045c0a28181199d029e08381451166045c041810f006e1c2c27981fd02de031a02bc145014622cc08b8083020e043c02b80a7006e1c2c27981fd02de19b44a940a78026015c4ab80a3020e016c0a288b3056e250c08583f7045225547e38cd30652162c1504057814e015c083805b028a028c45982b707ee10442388342814f028c0a280a70e0614ea053c1170146015c053808101060fdc03180e9015606745af81652026223c80540e981ea1c0437f89008157045c051822900ae029c083805b028a22cc15b810b07ee018c0748b5f14e20d1c4db80ab0542059c2c58a3f1482195c51e40e98146015c053810700b6051445982b7022e042c1fb806302ca02ac0568329201502ae00983470542162c8098a1a814f041c02d814511661b5c08b80830216043c1fb888b064e0d2419780a712123b5c23883af0e06444c0fe8f8b07761354336821c80af028c0558117021e041c56a86270c6e051436b88b300b6222c19380a716be0b24179805702ea414411d839a8157028c0558117028a1b5c4598c5b0e16043c0838ad50c4e3f6c02d810b068e064c0ca8b5f02ea414419483f7082e03ac4648e1c8157051445986d71fb6045c02d80830216004c150857b0476445c0de40a780b6045c0858107021e222c1a48dba8147051408b8809022e028c01e868300b60514041810b020e043c07a91130bc221ac053829d15ce321468f903f1ab1029e15080e90211028e2bd80a30606051416340a3822e09dc932847680b7016c08b8081020e043c03180ab0336028c053816500de0a1c3a088648157043c0838117010602ac20881ad0b3213ec2798081002604d431380a708ca4b040ec844305061a920eccf6d0dbe1b842c285f90476148412b855283370514055811701063a740f440ab822e02040418107021e02ac0579171004211fc43940ab80b6051408b80810106042c083810f03360764538819d0156134405181dda226031a0ecc145022e004c0ee93f703b207ac23c41d996be05d40ec41eb901222ca0ecc1170102105c00981dd27ee16f43b1826503d6020c0cd86e1196e0f3c02d8295028a042c6c081d91326360c6d48d0f1b1a36ac6d38c8f1b3e150c1e382330ae20edc2f2871c83b3045c040810b021e07620f5c01303ba4fdc370819b00b6093a0eecb5f082e380492a41d9852245ea0cdc145022e02040418107021e) (ReplayFast.packedGroup 6 0x1b640748021164214e431b8a108043000400786e50db202b4889805701ea2b9c08386370696285c7f9815d265a352c61880071931005e1158057019a02c2000c00f0dbe1b6402c8057002a06443718219000208ac06692e5280648b4071887b01923f42000c01700ae00540c891130002352a00bc057001e1b7c36c801503220864371823b0bee0bd41088a4517e1000602b800f0dbe1b6400a8191043208ec37280e900020ca44db89ef06420a4c9164001802a015c0c880211956444c00b8b29015a016c14d8dcd1b96311c6d98dc90756000202dc00f0dbe03a402b922d02c63522010c00f047208ec00a80570dbe1b640c8821901d246540ac812d02c60b3409e401780b6005c066800f0bea1b9436f86d901d20a6c1498f2b00422e7405983210c823c2202dc00f0dca1b7c28f800f0dca005c0658105021a04d402d82b10c6e015c14d823b112e03bc13c405b801e1b6431b86430dbe444c02b80f50602016c12f8d031a9630c403e8d5680b7005c082800f0dca0a4c15b4017801e17d437280e900ae005c07294031fe60adc7d88347136e0a142a785210a72008431b834b1a91008607489b7068e015c4f88d48802f003c231801700b211d200bc01500ae003c2fa86d90c6e18d41a5802104f2032400b88008043005402b800f0c6e0d2c36c80831dae01641fb815d000e008425281c7198212da010d11319650056074800f0dca1b7c100400f80ae0184060800f01d2016426a400f80c2003c00a808d030a03a41b1806f00b20fdc03c8fd30261005602b922d1ef603a48898059002608aca018c4f03be130c0eb84ad0a724f04122400f8216018402b922d1ef603a402c800f04564b94a018c4f03be0fbc43880e1079a00fc4738021098610e48c0847b01d24e8c02c80570dae11cc1a581912035003e02b8061245a03a40569113013a016c1508347060e041c00786d7064e46546638f2e801f015c04e834b00c248b4085800f0a1a08ec02d80ad054203a41a3823d00b2235420b8bed07b600541e5838310ce04ec60a90d4802b015c0308f7b002a47340758261018e0bf202dc05908f60a448b8827b01d2444c02c805707ee016c370867f227a26dc7d8901d01fa3f1c4ac405b852245c404e805700c248b47bd80e9093e016c90889b7108a02ac28f8d488157015c15788b305fa0d2a02dd17100ae0184916849f052202bc007823d013a042c7bd80ad00260a3c9408ed7111a016c97085490155016e8ca80e9015a0bac02d40ab8a3e0bea04ec539001f018407480d3001e45c404e811301562d040998145868e04f64db8d488267015c91680e9028902ae074805700c23dec17d855101560a446538d48822703a428b8868813b003c8b880af01a6145c085805700c248b47bd80e9013a291409e828f1682051204ec00f22e202bc069810b00ae03a402c8013013a0d2c4f8813304b60a3c33f81128267015c069800f015e45c404e89f10696145c0308f7b131e0bf418c92390a3d027628b810b00ae018491680e902662d0404e898f051e051633f81630769027688980e900ae03d42a5825d1fe60d1c4db8f0b0dce0272099c10b00ae01847bd80e9015a3f6417d919504b60a3c188805a8157444c02b8c36801f034c28b8061015a0a8407483470266416c5a0810b00ae3dec312851701d2444c02c805707ee004c09e823f001e0f2444283d91db240ac055413d8322336a099c061015a0a8408580e900b20f2c00791cd047e04cc4c9813d00ae064491680e9018e1b5c0b1413d81d2016424d413381d22cbc069c10b015a018402b922d01d2148406985f1193e45c473882a081a7042c03080d2822740ac28f83db0b85034e04680ad00ae48b4074805901a60a841a381131f25034e2908057245a03a41488133136e034a099c08d01d2016433c832302274a7c1dd80c681a70234069410b80c203a402c80130216044c8158b9e8227146c287851500ae48b407491131c8e3ab40e2407981d2015c03c81128263264c2ee8e1c8217015c030922d01d201640989061067e042c7e989931aa9042e0858061026208e402b922d20ee04cc1e190c5168204ec528413380c2146c098867d00ae48b483b9061236e03a402c8013173e1c3c2bf8425018f444c98980c68263146c2878515015a018402b922d01d2444c09882a1068e08ac0ef93a30986327c0e241318a36143c0858a4500ae018491680e900b20a2c2c3903109421d0414883ef1326359a085c50f1e16143c03080e900ae01e411f810b02270d1c084410b8022003428d850f0a2a015c030922d1ef60a2483b85e920f20b4a030c29b02160414066810d00c2034e02c83f701a632b2085c0cd01d20d8a077c51b0a2a0334086810500b244c446c8265041a2ebc20b83bd03dd03a60778113060a0c0c02c80e90c821e0a074c0ef02260c1413880ef02260c0c07481d300ae042c17e411381d2197407740d38356034a077c41900b20fdc0d580ee821f055c65540e981d202b41fb810f06521b042528ee6821f48f4074c27d00ae064402c803d26520fdc009806f160e28040748416821705c40b640ef811a32ac069c0d304dd039e16c818a815b0a7c056810f01ce015c916829500620a746a480ef194d039e14a80312226015c77180e70215043e02b803104ce444c07a8c311a96355c3fc8c848217)) (q (ReplayFast.packedGroup 6 0x4f400a80310e1611c41168aaf214622cc1a98177271d053e01892971ab504f609e8015021903fe49b840901fd05167718334800700d4018932d0005015602a80f2827b012c00a8086826700c407e8133226104ee00a8000826b17049674133806203f414b8fd681fb00d413c40dd81ba32ea007c1d7001e33846148a1507560eb455440dd83a2012a056c29b015a00ec149803d01fa067a056c389007a03d406e8271229202c46618001800202b204ec001013901f6000807c816b000405a4131800219c208ec001023902660008098825b000410f411b8002075208ac00111fd044e000834c821b000408d410b80023c62083c0011b4904160008bd28207000416a40ff8002236a07ec001225503d6000916481e7000484640d180020342078c001120503be00088f281db000447c40eb80022392074c00112150396000892481c7000448a40e180022472069c00111f9033600088f68197000448240c3800224aa045c0011251021e000841a81070004493405380022482009c001123500361b38001801a020c00081be801b004c0068abe8027004c0c2806f1e2e075a009c08300020452006c0870106256c00080870b02003400980530625021e0068ab90186328a028c0ff03ad013e384889c806f00541394035810600d47148d56806b020c7148035010e01546a6804f073a020c71480371a95013e0418e2900b602b406580831c5200d4917857b011605fc043804f00a211c4066822d2226450c4028c4b03320d9446389de819b020c71483348197020c71480ca8117020c714805b015a020c714808b019700f419a408b810638a4065803709e635546a5808b08a218846ad408b810638a401b80cb09f6352c01a808700aa35342bd8d030116355c02d826706d61e7c3898e93070a460c1e782a3019a076c6ad40cd8106022c0628a9d1c5200dc6a5857b010638a401a808700aa022c6ab8d191a9a340c06583f704ce018c1b589230f3e1c4c1c2874f11f6182c489400380063522065c083011600d40438055006e3614062804b1c52355c2e58d59053a35245268ace819300bc0a7873f0f4a276440a8dac818b008455d40c186b23d0c1f940b3802a1472058c0390e0a02c400a81a3140d02c600a829b0db6413a057c0151f5d01ce0d58ab90042012c20780b3018202cc025840f001a01cc9008021015e18dc062834f0f321ce416a80b0818b0054194830f142902be0108305015d01ce01081ab018a27dc006891112de01cc52b803d15b24fcc19c80c783e62192062c0210096103c0f080b30183003416a8ab10c7e2afa059c00d121502c67668ab0815f0034485805b00420c6c7c689f2804302c405780210026083c55f8abd12161bd44318795159e293c3be82e3156502c6057870d002a08ec44e8273007a00e4889924509e602342f880a5156502be01c83f720e9008600a80130e1200847cd4059811a0cb46564021802a1c24010838f0042011600a93e88043016417f801521ae176c23884fd09e600840578045040a081c0cc88c704fe08ec44140af811a0cb465e8cb9197e1a2455f4059804202ba022c22d006600540d183f9002611c4279802103be0114057914305fe03cc4874021a23e19741628015034601641ba85c504ce0082057c0151df502b649a835a81570004210409d802a162c51189a915761dcc4854083822e099c055809d001a03d401b818f0af6352c6ab8c851366340c6ff802d2396020c68f82951ab102ae00680c5020600dc055409d813a031408190d3001a02ae14d818f0b2e26cc7138a4e813b063c877806f001a018c00980f51a96355c64289b306ee2aec2e682988107172c136407d91d6102c4df4047812a14b40238c6680f300541fc4061a1060dc2010d3770041016e009808b002648bc00a80590bb60fdc02d80350af603c431d83512041016e02c80151f65016601c80590026022c917803709e6103c38680150af614e486485d901e2227445392d90be2392c6a98d5526ee46b46a74059802a1c34009808b1f2200dc20783f700c615ec0788efb26ee2af448586fb0ab21d3c06b8a2480af09c418b4039802a176a010cc851a9600b40104015a2260a7c14a829d0072168401880151dc6352c6ab8d491a3e32142948095157e0cec6334039802a00c49b193770af60a7c0039363002a17140188d031a96355c6a68c850a8e159a00ac013006200549e4911308463dca00ac0150af6005408b801300aa00c44b64015806200e413c8031002a0a548d888c4802b00e42a8925500be16d42d0801300620a7414a8891053e444c34a9073118a005473982cb01ba175402b8c4d1185015e62b8ceb19aa23ea01cc0310072496445040398b6a00c4076908307163a040db85d50a6a0cca010cd4d1aae3a246a54017806209e200ac0310b36167c7ec83d509d5003e4c28cac801b012c000c107002a005c000800f0dca1b7c36c80e900ae18dc1a5800d000e097c7f98144801b005402b800f0c6e0d2c0008021002e1b94074805907ee0cf4392800d1fe60d1c677400d801a08f4287800f0c6e008400b86df01d202b402d91cd02b204b4095816300724a0202dc057002a0d2c0108e2a801b005402b800f0c6e0d2c0008021002e1b9436f86d901d201641fb823f1e3a3c2c006922d1716058c0038ccf09050086000800f0dca) (ReplayFast.packedGroup 6 0x14e414f911b007a1b6c38387d501ea259201bc035002a13cc01390d3053e20c46b78abb0096002c2e5938b02020622019c0150001009e0139113007a0a4c14d883103ae292474c8f3f0e81009e0eb8293053620c48088a491d323cfc4d140258072012a005c00b006a310a005c0250c86002c6ac804109c6001c689800b1062324c6d680271af642140199256804b356401b8d7b001620c46498025007e36b4013803b1b623e848bf82670396344a01dc0371b5a35ec8e087a10e2a1e9440687a90e5e1e7c3e59085001620c46498025004e036c68980571a8a179c2618da308962dd4309861105b635ac14891dd1a5a36a4258910a804f009c6bd80378082002a013c3ab1b59002e6d680452226421401a86d11af60d646ac8cbd1886009c944879f1d26002c26b80371a8a015c6898007046601240e58e97237e00cc86382e501ae324c0bd803b05260584388809b1a5900de88980350da235ec65e8c43001636c402c80e719260a6c6b5400ba226421401a86d11af632f4944879f0e2601141ac8d591886009c0058267000e019c1c4805719260ba46a2823702461c443e780971a5a36448938036801718048899085006a1b446bd8cbd25121ea4393879f1d2601141ac8c43004e002c68982330092072c1268e97237e00cc1c086f705ca18b406b8c9302f205ec01d864b05261c444148d2d01360502005cd592226421401a86d11af632f494487a90e5e1c9c0228c43004e015c8f28d4519260ba411b8123001601fc04980051b5226245ca8d6a80171ea4397879f0e2601148898d7b06b232f401a8c43004e019400587cf0e2202dc6968d91203a00da022d113006a1b446bd8d59197a011402b82711a8a01346498389053636c40738d6a809b00d46219113210a1b446bd8cbd25121ea4397804d012a34b41488089036235aa02cc0e7019d013665e80351886009c05d4045a226421401a86d11af6310c689800724ad00ee09281231a8a3b5c6d1403989e6000201bc0971b223a3c6c340338a8a03dc07c80fb004a01241198063210a35ec36883590b5e1ffc93682e70dee1e7c7498e970492059c8708811102e1e040a0927f024e45a2010c329001e0d8a00ac021006600541828301006e04cc384809d02ae16d401c83f700e60e4c61b4037802a3cb2019c0150042040c6184021822e005604385c5018a0054149829b026e00ec01080d101420c9405889b7002a444c13b829b2199008601b8137002a0a6c14990a1007200cc0588621222609dc418843f00b2008200ac04d22260054022802106e2420c138932c80b735c41d58c38809b0054022805b04ea018200cc5450031005600a803780720fdc01080af0e1206ac0708b09150e01ba00ad113004200dc2d38039275e0fdc5038079009a00540388a2b01b201bc30b87310f7a028c1eb407181ae0aa43bb87390f39005600a8021191601c48428ce70b8a3b0440380350f4e30d461b8c3f243e3e042228c3c80f3005401c93af006e00846458071210a339c1fb85c501da038c03c8225012a3b0440380350e5a30d401280ba80f3037c03c80a386f600d461b404d809a008203cc5ad200e4df41544071a22602cc05185c5018a01bc6208c371af201d403880b515ae01e406386a080f302c414d807900a5031e29680390b8a089469591270d96363a05ac039094a13cc08540b384ee021a051c0151b59021e02d802122264cb203cc68f1ad101760c28abb01d20cc437f855c809f12b40eb40458e1a053a015c14902f2051c0158138808701bc1108043008a0fdc03a800f06520d3c3cc8739018e185a021c0750442003c194811100864cf40c1404588e2003c0228329009610240eb8afb1162299a022c045009e0442022c011008a010a027c079002a013c0088039025a01141fb8a332089013e2039303001d013603a806e80871c0c02183f7020a3afc08d4043801e0ca4510400f80221254026804304ee00040268011006200f40468edb0cea11c48898e53001d0136008870304461b5c09e86bc8087444c0218011009e13cc059804c809f045c01e86c11d0600c40898c30809b010c08b803d011a11c400884f30096013466a80311db635bc0d78ab2809b045c0468a4f016a075c07f8c1c8087004409d8edb026e000200bcc4505be3072008d1130086186c008823f006a021c30c87030ca6047c02686bf0afa005a026c7030cba00d401e86e10ce601345e48144809b197404381d701460172021c03d011a186c008869d047e013c01a808703ae18643298129009a16ec32e92cd1dea003405284712011004632e8043002200d401e810d0a7e0512086c087008600fc05281d6810f186430d815910ee2214043810d0095056634d8424809f186430d8015009d039e01780e682af00542ec414f802a3e4209ec031062904de00a9384826700548d940a984d202a2036c5251735002e036800a810314ac040409388a61f7a015c02b0125027600a81c080b30acc86640038006005409e814f2226286409b80590a6a432c88b85a50af20aec00a931d006203f4099824126ee02720a7c059009504de09d8059009613cc14f829d232e0422001c13b029e00540189113119a1b5c1a98295053a04dc001414f802a073202cc059002a346a02cc059222600c44d94059949e053c4e0829d00b1053e0a783f70276))) (q (q (ReplayFast.packedGroup 6 0x3354026c291092233e479740479af2324465d8c41008e34aa021c2a3010100967ae802480830a8c036403f9e461622018c1f7003900ae003801d80de03bc00e8087023227ca00ec03f003a021c077802b081227ca015c18501de00c4043806f04423f343cc87390f2a1d244f9802b002500c6018833c807f021c07784f1140100c6007803d030a280408e81d6804b07e403080ed004a288c517806900c201ec076402b80ea185c0f98186804b1024511401f826a17b2001c0330062010401a932d0066003c55f80250c42007c001939c804b00cc020803f006a04fc0128471186e057c8d8812b152601e2012c4710055007e01984f3026200a46ab803309e6012c00f8025011500ee09d800f000500c6176914301e600a427980410986013a015c055007600c40469143045a3f1401f88dd07c200aa01dc70b001e450c1cc8e3d014d00b61fb802d0049008602e8e668027004c019800f14d5004e52780d300b20464037400f802613cc010803b001e1c1c43a403b804207841b98031053e0a92010c0211fc61acc0f08e8303ad0086889802103c2023402181e1011a00ec0eb404383ae14e4024403b8026444c21f402186e611c400893a91ca6077200ac2911a3d004e02681e10026444c07a81d71cbe00540088471163e36d200ac013009a07840c2821b01ea397c03781ed1956005414d879506fa07243a489a31e821d840568a60802b2d2c997805a8027005427b821503c2061402681d70026004423893a900422c7c083867500862a540a98a4e802700540f0808d030a07b40eb84f703f600d40268cab00a2004c0d08101163d004e037801300762c0c6908ab680a318a425780d318f6309407d8cec802b0784046870709fe014426284a5006a00548898154802b061455b818d0029013601a802c80931944052404584e202a4650401f826200b200ec03d003a007c02480c3008a2b6c37f8075081208841ab87950e9206e2024c03d00a600f4024801f1a422afa024c03d0091007e01e804d12e203ac00e830d1331007601e801f12e22b340448a5b003a11c4568401d8296007200fc03d00ee007c4c6807501c9007e03b806b007a007c17f806f00ea019403380cb02963bca00fc07700c606fc035803d003e01d40338d3b08e213cc3ca80831aaa116c1bd83a4803f01340758855003e1e5417089870f02252c8418e43048211c44b090bb132101de01a8c31006a06fc03582ff222601dc17681d7188a30d4228904a80cb03c4032877f148101de0df8c370cba109c006807e80d7045c03b81bf07ee00f403580871282033403dc6ff00ea03547e5406b807a01dc035809f0ac6012203bc03d157d01ae03b8098805b06fc5268002805706fc04480290312012a014c1bf0062002c025807d0052444c6bc4029805600c4005852d009606fc000802d010e09c40358029185649cc60c40298052073c2838e6080d7310464882131a2100b6005852d009606fc2e5834519221cf441f87ea805700c4005852d06b206fc02580070482015c0168f150f521cbc04585cb068a39ac13582370eca0004648807b22da1fac03581a7042e0244015808d01b900b6016802900023062045c1bf011101f62e5808880bb01f44de4015802a017203ec01500f9022600a8aba810f00545014081802a048203fc015022901e600a816a80e7005450c4071802a1592036c01526a5019e00a808a80cb005453f4061802a28c202dc0151619016600a8a66809b00544cb4049802a2c3a022c015164d00ee00a8b00805f36bc3458d68804b172c0054017a226002416f832919aa32ec013805719421514119800b18ee001c345852b001a21ac657802f06b20dbc41d926d0c06191c322806d1eae1e7c3d4856f025e0694749872f0ef2005c01291bf1e3602f2012c00b0012009c101801705be015c63b8025194100be00685af195d009665d801506120092006c015001200d421d8d6f186e0b7c99690cd0062002c573829b10d61a84017829100ae00ec61a8d231af2341c024823500461ca4401883315ae13cc00683cf1182002c451805b02860d72011c5451d260d7c74b80231ae900ee350932d00620d64759879f0f521cbc01d8c411a2234ac024910b02861f3a01dceb30f3e0d6400583ab230e30ac11a8f050ae61514302402f801210ec16e876916620eac6174009a226001401a81e2800b444c01d804519aa009c6b6803100ae0af468a8001001636bc65f8d7d005e15142948c9507e606c42b381cb0f3e1e8c63385c71d2602fc0028009011e025c0488e231a5e092c6c982a90b0e15dc3ba8c8701910116022829d0015011602682bd05220ca48898d7d1b5e14a465f829b1a5e15cc6be802f192a011404a883b0b26319c33581b3218239fc79c404d852234bc11a91131afa36bc2948cbf005e351c6ad8031001615cc0008c95008a025441d85930582319c37885c7018206cc0a840459afa00bc64a876b029a1dba01dd1131afa36bc2948cbf005e001c02280271a8e0a6c14e8123192a002c6ad83f30f3e3a8401d8c450522002c64a83f30f3e0d6469782b52395011600380571ab500ee02b885305220a8c90d8d2f0102347201cc015015500de2968ebd1029009e54c82ad057e351a000c0150002075c01b829b004e20c486980a5007211c49cb91530ea603d201cc0270536) (ReplayFast.packedGroup 4 0x841e786ad028e0dfc01b80930ae6320200ace9f228a01cc02183db164100460028039001e13ec8a28041164100360068009002608ec00286230be6389a006c0010076002488f8291000a3c9c11d8049021d002601a804b0052444c009800d0012001401c800f216d0016002911f0cba352c0098017011200140088abf0076002c2c6858f00020ce46428d4900a2005200bc005003200d47968c37003e197401540058006004c01d801900163cb402580330002005c023800501120074003855700ae2cc4641802706b20fcc148879f1566181c22b80b88097004c01d9113009d00ce0018013003200b6796800c8047003c0194019a226004c01d80030032197400891f5274617c4026401f8cb2004432e8fd700be4f248fa93a31d6e007a00cc00100a6000c43580130076002c01a808904ce190c1e38009002e011c016804b00aa09c4042829100b2006401140598006014c2138ab280ab004c01d8003009d014e889800300a6004c17f90ff0019014e88980352659014604a83f318ce1e7c0d38ea122f901364ef804d1c4d008e2b485af0ffa30d46838d2300462cc2015c0fd0055013e6a58cab0016356c66a8a0f0522013c68f86831e09011e00080351ad20a440234045806a307465d8c77195e01141f9404d80020132027c0012226)) (q (ReplayFast.packedGroup 2 0x36bc6208d2b0ae60d8434190b68013000400280708007000c009802d0003000c004800d000200d4014803909e60422004c0130076002488f8329001600d4000800d020208e413880050476006c14880250052004461b8047210a3c9c024886b008a003c00a803f0605003e61b803b00161a0c007803d06e2) (q (ReplayFast.packedGroup 1 0x3cb401d800b003a00c4003804705b2355c02b8d428007000c002803b001600240178023157d00160018005000200d4148829d0016004c79680091af2) (ReplayFast.packedGroup 0 0xc0008fa1001232ec01a8c410026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27957 : (runProg 6 (evenMask 217) (s27957,get4 s27957 0) p27957).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h28 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h106 h108 h116
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27957 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3799,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z745 79),(R (R Z5281 u38 38) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2039,(R Z6619 u116 116),Z2039,Z2039⟩,⟨Z2965,(R Z7687 u28 28),Z2965,Z2965⟩⟩,⟨⟨Z173,(R Z4344 u106 106),Z173,Z173⟩,⟨(R u86 Z1051 86),Z5594,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2303,(R (R Z6932 u24 24) u88 88),Z2303,Z2303⟩,Z3175⟩,⟨⟨(R Z378 u24 24),(R Z4822 u90 90),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5808 u38 38) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2509 49),(R (R Z7307 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R (R Z5028 u38 38) u76 76) u102 102),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1786,Z6147,Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R (R Z7533 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3575⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3854,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u32 (R u15 Z764 15) 32),Z5453,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R (R Z2082 u100 100) u102 102),Z6741,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7737,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4568 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u86 Z1126 86) u88 88),(R (R Z5679 u38 38) u102 102),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2345,(R (R Z7054 u24 24) u88 88),Z2345,Z2345⟩,Z3212⟩,⟨⟨(R u1 Z411 1),(R (R Z4875 u38 38) u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1495,Z5863,Z1495,Z1495⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7400 u24 24) u88 88),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3328⟩,⟨⟨(R u79 Z659 79),(R (R Z5105 u90 90) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1824,(R (R (R Z6355 u24 24) u28 28) u88 88),Z1824,Z1824⟩,⟨(R u86 Z2794 86),(R (R (R Z7554 u24 24) u88 88) u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3883,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5520 u90 90),Z917,Z917⟩,⟨(R Z2134 u106 106),(R (R (R Z6803 u24 24) u88 88) u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3063 127),Z7781,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4652 u106 106),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1242,(R (R Z5761 u100 100) u106 106),Z1242,Z1242⟩,⟨(R Z2372 u38 38),(R Z7095 u28 28),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3228⟩,⟨⟨Z460,(R Z4936 u76 76),Z460,Z460⟩,⟨(R u86 Z1535 86),Z6003,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2596 49),(R (R Z7497 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3418⟩,⟨⟨Z702,(R Z5156 u100 100),Z702,Z702⟩,⟨Z1913,(R (R Z6398 u24 24) u88 88),Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R Z7635 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3683⟩⟩,⟨⟨⟨Z139,(R (R (R Z4088 u38 38) u76 76) u102 102),Z139,Z139⟩,⟨(R Z966 u81 81),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u108 Z2217 108),Z6842,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u79 Z328 79),(R (R Z4744 u76 76) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1311 u28 28),(R (R Z5791 u38 38) u102 102),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7134 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4990 u76 76),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6063,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2665,(R (R Z7514 u24 24) u88 88),Z2665,Z2665⟩,Z3498⟩,⟨⟨Z720,(R (R Z5213 u38 38) u102 102),Z720,Z720⟩,⟨Z2010,Z6535,Z2010,Z2010⟩,⟨(R (R Z2911 u88 88) u116 116),(R (R Z7657 u28 28) u116 116),(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z749 79),(R Z5294 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2049,(R Z6663 u116 116),Z2049,Z2049⟩,⟨Z2977,Z7693,Z2977,Z2977⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4388 u38 38) u90 90) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1058 86),(R Z5613 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2327,(R (R Z6949 u24 24) u88 88),Z2327,Z2327⟩,Z3194⟩,⟨⟨Z390,(R Z4842 u106 106),Z390,Z390⟩,⟨Z1452,(R (R Z5812 u38 38) u102 102),Z1452,Z1452⟩,⟨(R u49 Z2518 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z618,(R (R Z5037 u76 76) u106 106),Z618,Z618⟩,⟨Z1791,Z6166,Z1791,Z1791⟩,⟨Z2750,(R (R Z7538 u24 24) u88 88),Z2750,Z2750⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z5469 u100 100),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z2104,Z6747,Z2104,Z2104⟩,⟨Z3018,(R Z7751 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z233 65),(R Z4588 u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z5694,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2351,(R (R Z7082 u24 24) u88 88),Z2351,Z2351⟩,Z3216⟩,⟨⟨(R u1 Z426 1),Z4902,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1500,(R Z5907 u28 28),Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3372⟩,⟨⟨Z676,(R Z5112 u90 90),Z676,Z676⟩,⟨Z1831,(R (R Z6363 u24 24) u88 88),Z1831,Z1831⟩,⟨(R u63 Z2814 63),(R (R Z7562 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4012 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z940,(R Z5528 u90 90),Z940,Z940⟩,⟨Z2143,(R Z6819 u28 28),Z2143,Z2143⟩,⟨(R Z3092 u44 44),Z7786,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z284,Z4676,Z284,Z284⟩,⟨Z1274,(R (R Z5771 u100 100) u106 106),Z1274,Z1274⟩,⟨Z2384,(R Z7111 u28 28),Z2384,Z2384⟩,(R u63 Z3235 63)⟩,⟨⟨Z472,(R Z4962 u76 76),Z472,Z472⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6023,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R (R (R Z7501 u24 24) u28 28) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3434⟩,⟨⟨Z706,(R (R Z5160 u38 38) u102 102),Z706,Z706⟩,⟨(R Z1920 u102 102),Z6423,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2870,(R (R Z7640 u28 28) u116 116),Z2870,Z2870⟩,Z3691⟩⟩,⟨⟨⟨Z148,(R Z4108 u76 76),Z148,Z148⟩,⟨Z980,(R (R (R Z5557 u38 38) u90 90) u102 102),Z980,Z980⟩,⟨(R u108 Z2224 108),Z6849,(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z340 79),Z4756,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5795 u38 38) u102 102),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2454,Z7146,Z2454,Z2454⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5014 u76 76) u100 100) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,Z6087,Z1712,Z1712⟩,⟨Z2671,(R (R (R Z7519 u24 24) u88 88) u116 116),Z2671,Z2671⟩,Z3515⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5226 u38 38) u90 90) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2019,Z6555,Z2019,Z2019⟩,⟨(R u49 Z2927 49),(R (R Z7664 u28 28) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z5309,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2065,Z6695,Z2065,Z2065⟩,⟨Z2986,Z7701,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z195 1),(R Z4444 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5643,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2331,(R (R (R Z6956 u24 24) u88 88) u116 116),Z2331,Z2331⟩,Z3198⟩,⟨⟨(R Z400 u88 88),(R Z4864 u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1478,(R (R Z5816 u38 38) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R (R (R Z7317 u24 24) u88 88) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3317⟩,⟨⟨(R u15 Z634 15),(R Z5046 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1811,(R (R Z6294 u24 24) u88 88),Z1811,Z1811⟩,⟨(R Z2775 u22 22),(R (R Z7544 u24 24) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5478 u38 38) u102 102),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2109,(R (R (R Z6794 u24 24) u28 28) u88 88),Z2109,Z2109⟩,⟨(R u127 Z3045 127),Z7758,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z244,(R (R Z4604 u38 38) u102 102),Z244,Z244⟩,⟨Z1174,(R (R (R Z5753 u38 38) u100 100) u102 102),Z1174,Z1174⟩,⟨Z2358,(R (R Z7086 u24 24) u88 88),Z2358,Z2358⟩,Z3220⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4912 u38 38) u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1506,Z5954,Z1506,Z1506⟩,⟨(R u113 Z2572 113),(R Z7424 u28 28),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3392⟩,⟨⟨Z688,(R (R Z5129 u38 38) u102 102),Z688,Z688⟩,⟨Z1886,(R (R Z6378 u24 24) u88 88),Z1886,Z1886⟩,⟨(R u127 Z2834 127),(R (R Z7566 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z949,(R (R Z5543 u90 90) u100 100),Z949,Z949⟩,⟨Z2153,(R (R Z6826 u28 28) u116 116),Z2153,Z2153⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7831 u116 116),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R Z295 u102 102),Z4697,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5778 u100 100),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2398 u102 102),Z7119,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3241 63)⟩,⟨⟨Z482,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z482,Z482⟩,⟨(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),Z6042,(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1628 u24 24) u28 28) u31 31) 32)⟩,⟨(R u113 Z2636 113),(R (R (R Z7505 u24 24) u28 28) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3452⟩,⟨⟨Z711,(R (R Z5164 u38 38) u102 102),Z711,Z711⟩,⟨Z1978,(R Z6459 u28 28),Z1978,Z1978⟩,⟨(R Z2884 u24 24),(R Z7645 u28 28),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3703⟩⟩,⟨⟨⟨Z156,(R Z4152 u100 100),Z156,Z156⟩,⟨(R u82 Z998 82),(R Z5563 u90 90),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R u108 Z2274 108),Z6870,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u79 Z346 79),(R Z4770 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1375,(R (R (R Z5799 u38 38) u102 102) u106 106),Z1375,Z1375⟩,⟨(R Z2479 u44 44),Z7157,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z555 79),(R (R Z5020 u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1736,Z6098,Z1736,Z1736⟩,⟨(R u49 Z2706 49),(R (R Z7523 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3525⟩,⟨⟨(R u15 Z734 15),Z5254,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2027,Z6566,Z2027,Z2027⟩,⟨(R u113 Z2946 113),(R Z7672 u28 28),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R (R Z5424 u90 90) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2078 u100 100) u102 102),(R (R Z6717 u24 24) u88 88),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨Z2992,Z7717,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4480 u38 38) u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u86 Z1112 86),(R Z5668 u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2341,(R Z6974 u28 28),Z2341,Z2341⟩,Z3208⟩,⟨⟨(R Z404 u88 88),(R (R Z4870 u38 38) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1491,(R Z5843 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R Z7334 u28 28),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3324⟩,⟨⟨(R u79 Z648 79),(R Z5056 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1815 u100 100),(R Z6339 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R (R Z7549 u24 24) u88 88) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 (R u82 Z902 82) 86),(R (R (R Z5512 u38 38) u90 90) u102 102),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z2128,(R (R Z6798 u24 24) u88 88),Z2128,Z2128⟩,⟨(R u127 Z3056 127),(R Z7767 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4620 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1180 u88 88),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2367,(R (R Z7091 u24 24) u88 88),Z2367,Z2367⟩,Z3224⟩,⟨⟨(R u65 Z450 65),(R (R Z4923 u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1513 32),(R (R Z5975 u24 24) u88 88),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R (R Z7489 u24 24) u28 28) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3397⟩,⟨⟨Z692,(R (R (R Z5148 u38 38) u100 100) u102 102),Z692,Z692⟩,⟨(R Z1896 u38 38),(R (R (R Z6390 u24 24) u88 88) u116 116),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),Z7581,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4052 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z953,(R (R Z5548 u90 90) u100 100),Z953,Z953⟩,⟨Z2189,Z6835,Z2189,Z2189⟩,⟨(R u108 Z3109 108),(R Z7850 u116 116),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z309 15),Z4720,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1294,(R Z5785 u100 100),Z1294,Z1294⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7128,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3249 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4978 u76 76) u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6051,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2655,(R (R (R Z7510 u24 24) u28 28) u88 88),Z2655,Z2655⟩,Z3460⟩,⟨⟨Z715,(R Z5176 u106 106),Z715,Z715⟩,⟨Z2004,(R (R Z6482 u28 28) u116 116),Z2004,Z2004⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z7651 u28 28),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3722⟩⟩,⟨⟨⟨Z161,(R Z4216 u100 100),Z161,Z161⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5571 u90 90) u106 106),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6889 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3163 127)⟩,⟨⟨Z364,(R (R Z4804 u38 38) u102 102),Z364,Z364⟩,⟨Z1390,(R (R Z5803 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2494,(R Z7167 u116 116),Z2494,Z2494⟩,(R u63 Z3270 63)⟩,⟨⟨Z567,(R (R (R Z5024 u38 38) u76 76) u102 102),Z567,Z567⟩,⟨(R (R Z1762 u100 100) u106 106),Z6131,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2731 113),(R (R (R Z7528 u24 24) u88 88) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3543⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z5277 u38 38) u102 102),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z2035,(R Z6591 u116 116),Z2035,Z2035⟩,⟨(R u113 Z2955 113),(R Z7683 u28 28),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3810,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z746 79),(R (R Z5282 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2040,Z6623,Z2040,Z2040⟩,⟨Z2969,Z7688,Z2969,Z2969⟩⟩,⟨⟨Z179,Z4368,Z179,Z179⟩,⟨(R u86 Z1052 86),(R (R (R Z5608 u38 38) u100 100) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2318,(R (R Z6946 u24 24) u88 88),Z2318,Z2318⟩,Z3177⟩,⟨⟨Z380,(R Z4825 u90 90),Z380,Z380⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5809 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2510 49),(R (R (R Z7308 u24 24) u28 28) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z5029 u76 76) u106 106),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1787,Z6155,Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R (R Z7535 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3578⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨(R u15 Z765 15),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7738 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4572 u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5683,Z1129,Z1129⟩,⟨Z2347,Z7057,Z2347,Z2347⟩,Z3213⟩,⟨⟨(R u1 Z414 1),(R Z4884 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1496,Z5866,Z1496,Z1496⟩,⟨Z2541,(R (R Z7401 u24 24) u88 88),Z2541,Z2541⟩,Z3352⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1825,(R (R Z6358 u24 24) u88 88),Z1825,Z1825⟩,⟨(R u86 Z2797 86),(R (R Z7555 u24 24) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3635⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3885,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z922,(R (R Z5522 u90 90) u100 100),Z922,Z922⟩,⟨Z2135,(R (R Z6804 u24 24) u88 88),Z2135,Z2135⟩,⟨Z3071,Z7783,Z3071,Z3071⟩⟩,⟨⟨Z275,(R Z4660 u106 106),Z275,Z275⟩,⟨Z1259,(R (R Z5768 u100 100) u106 106),Z1259,Z1259⟩,⟨(R Z2373 u38 38),Z7100,(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3229⟩,⟨⟨Z465,(R (R Z4952 u76 76) u90 90),Z465,Z465⟩,⟨Z1536,Z6007,Z1536,Z1536⟩,⟨(R u49 Z2597 49),(R (R (R Z7498 u24 24) u88 88) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3420⟩,⟨⟨Z703,(R (R Z5157 u38 38) u102 102),Z703,Z703⟩,⟨Z1917,(R (R Z6399 u24 24) u88 88),Z1917,Z1917⟩,⟨Z2855,(R Z7636 u28 28),Z2855,Z2855⟩,Z3686⟩⟩,⟨⟨⟨Z141,(R (R Z4096 u76 76) u106 106),Z141,Z141⟩,⟨(R Z967 u81 81),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u108 Z2218 108),Z6844,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3124⟩,⟨⟨(R u79 Z331 79),(R Z4747 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1314 u18 18) u28 28),(R (R Z5792 u38 38) u102 102),(R (R Z1314 u18 18) u28 28),(R (R Z1314 u18 18) u28 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z4993 u38 38) u76 76) u102 102),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6067,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2666,(R (R Z7515 u24 24) u88 88),Z2666,Z2666⟩,Z3506⟩,⟨⟨Z721,Z5214,Z721,Z721⟩,⟨Z2013,Z6539,Z2013,Z2013⟩,⟨Z2912,(R Z7660 u28 28),Z2912,Z2912⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R Z5297 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2050,Z6667,Z2050,Z2050⟩,⟨Z2978,(R Z7694 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4408 u90 90),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u86 Z1059 86),(R (R (R Z5618 u38 38) u102 102) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2328,(R (R Z6950 u24 24) u88 88),Z2328,Z2328⟩,Z3195⟩,⟨⟨Z392,(R (R (R Z4859 u38 38) u100 100) u102 102),Z392,Z392⟩,⟨(R Z1469 u31 31),(R (R Z5813 u38 38) u102 102),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u49 Z2524 49),(R (R Z7313 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z621 15),(R (R Z5038 u76 76) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1808,(R (R Z6238 u24 24) u88 88),Z1808,Z1808⟩,⟨Z2753,(R (R Z7539 u24 24) u88 88),Z2753,Z2753⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R (R Z5473 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2105,(R (R Z6765 u24 24) u88 88),Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z7753,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4592 u38 38) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5698,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2352,(R (R (R Z7083 u24 24) u28 28) u88 88),Z2352,Z2352⟩,Z3217⟩,⟨⟨(R u65 Z434 65),Z4903,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1501 32),Z5915,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2546 49),(R (R (R Z7408 u24 24) u88 88) u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3375⟩,⟨⟨Z677,(R Z5114 u90 90),Z677,Z677⟩,⟨Z1834,(R (R Z6367 u24 24) u88 88),Z1834,Z1834⟩,⟨(R u63 Z2815 63),(R (R Z7563 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4016 u38 38) u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z941,(R Z5529 u90 90),Z941,Z941⟩,⟨Z2144,(R Z6820 u28 28),Z2144,Z2144⟩,⟨(R (R Z3094 u28 28) u44 44),Z7793,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u86 Z285 86),Z4680,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1277,(R (R Z5772 u100 100) u106 106),Z1277,Z1277⟩,⟨Z2390,(R Z7112 u28 28),Z2390,Z2390⟩,(R u63 Z3237 63)⟩,⟨⟨Z475,(R Z4965 u76 76),Z475,Z475⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6026,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R (R (R Z7502 u24 24) u28 28) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3436⟩,⟨⟨Z707,(R (R Z5161 u38 38) u102 102),Z707,Z707⟩,⟨(R Z1922 u102 102),(R Z6439 u116 116),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2871,(R Z7641 u28 28),Z2871,Z2871⟩,Z3697⟩⟩,⟨⟨⟨Z149,(R Z4112 u76 76),Z149,Z149⟩,⟨(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R Z5558 u38 38) u90 90) u102 102),(R (R (R Z992 u18 18) u24 24) u28 28),(R (R (R Z992 u18 18) u24 24) u28 28)⟩,⟨Z2229,Z6850,Z2229,Z2229⟩,(R u63 Z3128 63)⟩,⟨⟨(R u79 Z341 79),(R Z4758 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R (R (R Z5796 u38 38) u102 102) u106 106),Z1369,Z1369⟩,⟨(R Z2476 u44 44),Z7152,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5015 u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1733 u38 38),(R Z6090 u116 116),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2700,(R (R Z7520 u24 24) u88 88),Z2700,Z2700⟩,Z3517⟩,⟨⟨(R u15 Z730 15),(R Z5231 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2022,(R Z6559 u116 116),Z2022,Z2022⟩,⟨(R u49 Z2932 49),(R Z7666 u28 28),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z757 79),Z5312,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2066,(R Z6703 u116 116),Z2066,Z2066⟩,⟨Z2989,(R Z7702 u116 116),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z199 1),Z4456,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5644,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2338,(R (R Z6957 u24 24) u88 88),Z2338,Z2338⟩,Z3199⟩,⟨⟨Z401,(R Z4867 u100 100),Z401,Z401⟩,⟨Z1479,(R Z5818 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2528 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3318⟩,⟨⟨(R u79 Z645 79),(R Z5048 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1812 u100 100),(R (R Z6295 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7545 u24 24) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5484,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2121,(R (R Z6795 u24 24) u88 88),Z2121,Z2121⟩,⟨(R u127 Z3049 127),(R Z7763 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z247,(R (R Z4608 u38 38) u102 102),Z247,Z247⟩,⟨(R Z1176 u88 88),(R (R (R (R Z5754 u38 38) u100 100) u102 102) u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2360,(R (R Z7087 u24 24) u88 88),Z2360,Z2360⟩,Z3221⟩,⟨⟨(R u65 Z446 65),(R (R Z4914 u76 76) u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1507,Z5955,Z1507,Z1507⟩,⟨(R u113 Z2573 113),(R Z7427 u28 28),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3393⟩,⟨⟨Z689,Z5134,Z689,Z689⟩,⟨(R Z1892 u38 38),(R (R Z6379 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2837 127),(R Z7567 u28 28),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z950,(R (R (R Z5544 u90 90) u100 100) u106 106),Z950,Z950⟩,⟨Z2154,Z6829,Z2154,Z2154⟩,⟨(R u108 Z3100 108),(R Z7837 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z300,Z4699,Z300,Z300⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5779 u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z7120,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,(R u63 Z3242 63)⟩,⟨⟨Z483,(R (R (R Z4972 u76 76) u90 90) u106 106),Z483,Z483⟩,⟨(R u32 (R (R Z1629 u28 28) u31 31) 32),Z6043,(R u32 (R (R Z1629 u28 28) u31 31) 32),(R u32 (R (R Z1629 u28 28) u31 31) 32)⟩,⟨(R Z2645 u116 116),(R (R (R Z7506 u24 24) u28 28) u88 88),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3455⟩,⟨⟨Z712,(R Z5165 u106 106),Z712,Z712⟩,⟨Z1990,(R Z6466 u28 28),Z1990,Z1990⟩,⟨Z2888,(R Z7646 u28 28),Z2888,Z2888⟩,Z3704⟩⟩,⟨⟨⟨Z158,(R (R Z4156 u38 38) u102 102),Z158,Z158⟩,⟨(R u82 Z999 82),(R (R Z5567 u90 90) u106 106),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),Z6873,(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨Z349,(R (R Z4775 u38 38) u102 102),Z349,Z349⟩,⟨Z1381,(R (R (R Z5800 u38 38) u102 102) u106 106),Z1381,Z1381⟩,⟨(R u108 Z2491 108),Z7159,(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z5021 u38 38) u76 76) u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1737 u38 38),Z6107,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R (R Z7524 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3536⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2028,Z6571,Z2028,Z2028⟩,⟨(R u113 Z2947 113),(R Z7674 u28 28),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3842,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z5427 u90 90),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6719 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨Z3002,Z7722,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4556 u38 38) u100 100) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5671 u100 100),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2342,(R Z6978 u28 28),Z2342,Z2342⟩,Z3209⟩,⟨⟨(R Z405 u88 88),(R (R Z4871 u38 38) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1492,(R Z5845 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z7339 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3325⟩,⟨⟨(R u79 Z656 79),(R (R Z5064 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1819,Z6346,Z1819,Z1819⟩,⟨(R u86 Z2783 86),(R (R Z7550 u24 24) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3619⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3880,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u86 (R u82 Z903 82) 86),(R (R Z5514 u90 90) u106 106),(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R Z2130 u106 106),(R (R Z6799 u24 24) u88 88),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3057 127),Z7768,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4624 u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1181,(R (R (R Z5758 u38 38) u100 100) u102 102),Z1181,Z1181⟩,⟨(R Z2369 u38 38),(R (R (R Z7092 u24 24) u88 88) u116 116),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3225⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1516 32),Z5986,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7490 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3399⟩,⟨⟨Z693,(R (R Z5150 u100 100) u106 106),Z693,Z693⟩,⟨Z1897,(R (R (R Z6391 u24 24) u88 88) u116 116),Z1897,Z1897⟩,⟨(R u127 Z2847 127),Z7617,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4084 u76 76) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z961,(R (R Z5550 u90 90) u100 100),Z961,Z961⟩,⟨(R Z2211 u44 44),(R Z6836 u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3110,(R Z7852 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z315 15),(R Z4733 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1295,(R Z5788 u100 100),Z1295,Z1295⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7130,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3250 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4981 u76 76) u100 100),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6054 u28 28),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2660,(R (R (R Z7511 u24 24) u28 28) u88 88),Z2660,Z2660⟩,Z3463⟩,⟨⟨Z716,(R Z5177 u106 106),Z716,Z716⟩,⟨Z2006,(R (R Z6483 u28 28) u116 116),Z2006,Z2006⟩,⟨(R (R Z2908 u88 88) u116 116),(R Z7653 u28 28),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3733⟩⟩,⟨⟨⟨Z163,Z4244,Z163,Z163⟩,⟨Z1023,(R Z5581 u90 90),Z1023,Z1023⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),Z6897,(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨Z366,(R (R Z4816 u90 90) u100 100),Z366,Z366⟩,⟨Z1392,(R (R Z5804 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u108 Z2497 108),Z7169,(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z576,(R (R (R Z5025 u38 38) u76 76) u102 102),Z576,Z576⟩,⟨Z1765,Z6135,Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R (R Z7529 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3553⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5278 u38 38) u102 102) u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2036,Z6595,Z2036,Z2036⟩,⟨(R u113 Z2956 113),(R Z7684 u28 28),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3813,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R (R Z5283 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2047,(R Z6643 u116 116),Z2047,Z2047⟩,⟨Z2972,Z7690,Z2972,Z2972⟩⟩,⟨⟨(R Z188 u76 76),(R Z4372 u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u86 Z1053 86),(R (R Z5610 u100 100) u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2319,(R (R (R Z6947 u24 24) u28 28) u88 88),Z2319,Z2319⟩,Z3182⟩,⟨⟨Z383,Z4837,Z383,Z383⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5810 u38 38) u102 102),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u49 Z2511 49),(R (R Z7309 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5032 u76 76),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1788,(R Z6159 u116 116),Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R (R (R Z7536 u24 24) u88 88) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z5465 u100 100),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z2084,Z6744,Z2084,Z2084⟩,⟨(R (R Z3016 u90 90) u106 106),Z7740,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4576 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1142,Z5686,Z1142,Z1142⟩,⟨Z2348,(R (R Z7068 u24 24) u88 88),Z2348,Z2348⟩,Z3214⟩,⟨⟨(R u1 Z415 1),(R Z4888 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1497,Z5867,Z1497,Z1497⟩,⟨(R u49 Z2542 49),(R (R Z7403 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3357⟩,⟨⟨Z669,(R (R Z5108 u90 90) u106 106),Z669,Z669⟩,⟨Z1828,(R (R Z6359 u24 24) u88 88),Z1828,Z1828⟩,⟨(R Z2800 u102 102),(R (R Z7556 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z924,(R (R (R Z5523 u38 38) u90 90) u102 102),Z924,Z924⟩,⟨Z2141,(R (R Z6805 u24 24) u88 88),Z2141,Z2141⟩,⟨Z3073,(R Z7784 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u86 Z276 86),(R Z4664 u106 106),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1260,(R (R Z5769 u100 100) u106 106),Z1260,Z1260⟩,⟨Z2377,(R Z7107 u28 28),Z2377,Z2377⟩,(R u63 Z3233 63)⟩,⟨⟨Z469,(R (R (R Z4957 u38 38) u76 76) u102 102),Z469,Z469⟩,⟨(R u86 Z1546 86),Z6015,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2598 49),(R (R Z7499 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3432⟩,⟨⟨Z704,(R (R (R Z5158 u38 38) u102 102) u106 106),Z704,Z704⟩,⟨(R Z1918 u102 102),Z6410,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R Z7637 u28 28),Z2859,Z2859⟩,Z3689⟩⟩,⟨⟨⟨Z146,(R Z4100 u76 76),Z146,Z146⟩,⟨(R Z969 u81 81),(R (R (R Z5555 u38 38) u90 90) u102 102),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u108 Z2219 108),(R Z6845 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z334 79),(R Z4750 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,(R (R Z5793 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7139,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3257 127)⟩,⟨⟨Z512,(R Z4998 u76 76),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6071,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2667,(R (R Z7516 u24 24) u88 88),Z2667,Z2667⟩,Z3508⟩,⟨⟨Z722,Z5218,Z722,Z722⟩,⟨Z2015,Z6543,Z2015,Z2015⟩,⟨(R u49 Z2920 49),(R Z7661 u28 28),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z5302,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2051 u38 38),Z6670,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨Z2981,Z7696,Z2981,Z2981⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4424,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1063,(R (R Z5621 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2329,(R (R Z6952 u24 24) u88 88),Z2329,Z2329⟩,Z3196⟩,⟨⟨Z394,(R Z4860 u100 100),Z394,Z394⟩,⟨(R Z1470 u31 31),(R (R Z5814 u38 38) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2525 113),(R (R Z7314 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z622 15),(R (R Z5041 u76 76) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1809,Z6255,Z1809,Z1809⟩,⟨Z2755,(R (R Z7542 u24 24) u88 88),Z2755,Z2755⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5474 u38 38) u102 102) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2107,(R (R Z6779 u24 24) u88 88),Z2107,Z2107⟩,⟨(R u63 Z3025 63),Z7755,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4596 u38 38) u102 102) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z5704,Z1167,Z1167⟩,⟨Z2354,(R (R Z7084 u24 24) u88 88),Z2354,Z2354⟩,Z3218⟩,⟨⟨(R u65 Z437 65),(R Z4904 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1503 32),Z5931,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2547 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3378⟩,⟨⟨Z680,(R (R Z5118 u38 38) u102 102),Z680,Z680⟩,⟨Z1837,(R (R Z6371 u24 24) u88 88),Z1837,Z1837⟩,⟨(R u63 Z2826 63),(R (R (R Z7564 u24 24) u88 88) u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4024 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z943,(R Z5531 u90 90),Z943,Z943⟩,⟨Z2145,(R Z6822 u28 28),Z2145,Z2145⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7795 u116 116),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u86 Z287 86),Z4684,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1280,(R (R Z5773 u100 100) u106 106),Z1280,Z1280⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z7114 u28 28),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,(R u63 Z3238 63)⟩,⟨⟨Z478,(R (R Z4967 u76 76) u90 90),Z478,Z478⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6031,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R (R (R Z7503 u24 24) u28 28) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3437⟩,⟨⟨Z708,(R (R Z5162 u38 38) u102 102),Z708,Z708⟩,⟨Z1923,(R Z6450 u28 28),Z1923,Z1923⟩,⟨Z2876,(R Z7642 u28 28),Z2876,Z2876⟩,Z3699⟩⟩,⟨⟨⟨Z152,(R Z4120 u76 76),Z152,Z152⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z5559 u90 90) u106 106),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2230,(R Z6853 u116 116),Z2230,Z2230⟩,(R u63 Z3140 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z4759 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1370,(R (R (R Z5797 u38 38) u102 102) u106 106),Z1370,Z1370⟩,⟨(R Z2477 u44 44),Z7154,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5016 u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1734 u38 38),(R Z6091 u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z7521 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3521⟩,⟨⟨(R u15 Z731 15),Z5243,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2024,Z6562,Z2024,Z2024⟩,⟨(R u113 Z2940 113),(R Z7667 u28 28),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,(R (R Z5421 u90 90) u100 100),Z758,Z758⟩,⟨Z2076,(R Z6706 u116 116),Z2076,Z2076⟩,⟨Z2990,Z7714,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z200 1),Z4468,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R Z5663 u38 38) u100 100) u102 102),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2339,(R (R Z6958 u24 24) u88 88),Z2339,Z2339⟩,Z3200⟩,⟨⟨(R Z402 u88 88),(R (R Z4868 u38 38) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1480,Z5824,Z1480,Z1480⟩,⟨(R u113 Z2530 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3320⟩,⟨⟨(R u79 Z646 79),(R Z5053 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1813 u100 100),Z6306,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7546 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3616⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3875,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2122,(R (R Z6796 u24 24) u88 88),Z2122,Z2122⟩,⟨(R u127 Z3050 127),Z7765,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z249,(R (R Z4612 u38 38) u102 102),Z249,Z249⟩,⟨(R Z1177 u88 88),(R (R (R Z5755 u38 38) u100 100) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2361,(R (R Z7088 u24 24) u88 88),Z2361,Z2361⟩,Z3222⟩,⟨⟨(R u65 Z447 65),(R Z4917 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1510,Z5959,Z1510,Z1510⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7431 u28 28) u116 116),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3394⟩,⟨⟨Z690,Z5135,Z690,Z690⟩,⟨(R Z1893 u38 38),(R (R Z6386 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),(R Z7574 u28 28),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z951,(R (R Z5546 u90 90) u100 100),Z951,Z951⟩,⟨Z2155,Z6830,Z2155,Z2155⟩,⟨Z3101,Z7839,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z305 15),Z4700,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5781 u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R (R Z2400 u102 102) u106 106),Z7121,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨Z484,(R (R Z4975 u76 76) u90 90),Z484,Z484⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R Z6046 u24 24) u88 88),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨Z2653,(R (R (R Z7508 u24 24) u28 28) u88 88),Z2653,Z2653⟩,Z3456⟩,⟨⟨Z713,(R Z5174 u106 106),Z713,Z713⟩,⟨Z2001,(R Z6467 u28 28),Z2001,Z2001⟩,⟨Z2899,(R Z7648 u28 28),Z2899,Z2899⟩,Z3716⟩⟩,⟨⟨⟨Z159,(R Z4164 u106 106),Z159,Z159⟩,⟨Z1004,(R (R Z5568 u90 90) u106 106),Z1004,Z1004⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z6880,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z353,(R Z4777 u106 106),Z353,Z353⟩,⟨Z1382,(R (R (R Z5801 u38 38) u102 102) u106 106),Z1382,Z1382⟩,⟨(R u108 Z2492 108),(R Z7160 u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z557 79),(R (R (R (R Z5022 u38 38) u76 76) u102 102) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z6114 u24 24) u88 88),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u49 Z2719 49),(R (R Z7525 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3539⟩,⟨⟨(R u15 Z737 15),(R (R Z5270 u100 100) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2029,Z6579,Z2029,Z2029⟩,⟨(R u113 Z2952 113),(R Z7677 u28 28),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),(R Z5447 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2080 u102 102),(R (R Z6734 u24 24) u88 88),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z3012 u106 106),Z7734,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4560 u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R (R (R Z5673 u38 38) u102 102) u106 106),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2343,(R (R Z6979 u28 28) u116 116),Z2343,Z2343⟩,Z3210⟩,⟨⟨Z406,(R (R Z4872 u38 38) u102 102),Z406,Z406⟩,⟨Z1493,(R Z5847 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R (R Z7398 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3326⟩,⟨⟨(R u79 Z657 79),(R (R Z5093 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,(R (R Z6350 u24 24) u88 88),Z1821,Z1821⟩,⟨(R u86 Z2788 86),(R (R Z7551 u24 24) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 (R u82 Z909 82) 86),(R Z5516 u90 90),(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨(R Z2131 u106 106),(R (R Z6800 u24 24) u88 88),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3061 127),Z7770,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4640,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1235,(R (R (R Z5759 u38 38) u100 100) u102 102),Z1235,Z1235⟩,⟨(R Z2370 u38 38),(R (R Z7093 u24 24) u88 88),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3226⟩,⟨⟨Z455,(R Z4929 u76 76),Z455,Z455⟩,⟨Z1519,Z5991,Z1519,Z1519⟩,⟨Z2594,(R (R Z7491 u24 24) u88 88),Z2594,Z2594⟩,Z3412⟩,⟨⟨Z694,(R Z5153 u100 100),Z694,Z694⟩,⟨Z1911,(R (R Z6394 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R Z7633 u28 28),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4085 u38 38) u76 76) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z964 u81 81),(R (R (R Z5551 u38 38) u90 90) u102 102),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R Z2212 u44 44),Z6839,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u15 Z318 15),(R (R Z4737 u76 76) u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1298,(R (R (R Z5789 u38 38) u102 102) u106 106),Z1298,Z1298⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7131,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z4982 u38 38) u76 76) u102 102),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6059,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2661,(R (R Z7512 u24 24) u88 88),Z2661,Z2661⟩,Z3465⟩,⟨⟨Z718,Z5184,Z718,Z718⟩,⟨Z2007,(R Z6490 u28 28),Z2007,Z2007⟩,⟨(R Z2909 u88 88),(R Z7654 u28 28),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3735⟩⟩,⟨⟨⟨Z164,(R Z4332 u100 100),Z164,Z164⟩,⟨(R Z1046 u22 22),(R Z5583 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2295,(R (R Z6918 u24 24) u88 88),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨Z375,(R (R (R Z4817 u38 38) u90 90) u102 102),Z375,Z375⟩,⟨Z1393,(R (R Z5806 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u108 Z2498 108),(R Z7171 u116 116),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z586 u28 28),(R (R (R Z5026 u38 38) u76 76) u102 102),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨Z1770,Z6139,Z1770,Z1770⟩,⟨(R u113 Z2733 113),(R (R Z7530 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3566⟩,⟨⟨(R u79 Z743 79),(R (R Z5279 u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2037,Z6607,Z2037,Z2037⟩,⟨(R u113 Z2958 113),(R (R Z7685 u28 28) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3816,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z748 79),(R (R Z5284 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2048,Z6659,Z2048,Z2048⟩,⟨Z2975,Z7691,Z2975,Z2975⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4381 u90 90) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u86 Z1057 86),(R Z5611 u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2326,(R (R Z6948 u24 24) u88 88),Z2326,Z2326⟩,Z3188⟩,⟨⟨Z386,(R Z4839 u100 100),Z386,Z386⟩,⟨Z1447,(R (R Z5811 u38 38) u102 102),Z1447,Z1447⟩,⟨(R u49 Z2514 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5035 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1789,Z6163,Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R (R Z7537 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),(R (R Z5466 u100 100) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2096,(R Z6745 u116 116),Z2096,Z2096⟩,⟨(R (R Z3017 u90 90) u106 106),Z7748,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4580 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,(R Z5692 u106 106),Z1148,Z1148⟩,⟨Z2349,Z7071,Z2349,Z2349⟩,Z3215⟩,⟨⟨(R u1 Z423 1),Z4893,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1499,Z5872,Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R (R Z7404 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3359⟩,⟨⟨Z671,(R Z5111 u90 90),Z671,Z671⟩,⟨Z1830,(R (R Z6362 u24 24) u88 88),Z1830,Z1830⟩,⟨Z2806,(R (R (R Z7561 u24 24) u88 88) u116 116),Z2806,Z2806⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3980,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z937,(R (R Z5525 u90 90) u106 106),Z937,Z937⟩,⟨Z2142,(R Z6818 u28 28),Z2142,Z2142⟩,⟨Z3082,Z7785,Z3082,Z3082⟩⟩,⟨⟨(R u86 Z281 86),(R Z4672 u106 106),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1273,(R (R Z5770 u100 100) u106 106),Z1273,Z1273⟩,⟨Z2378,(R Z7108 u28 28),Z2378,Z2378⟩,(R u63 Z3234 63)⟩,⟨⟨Z471,(R (R Z4959 u76 76) u106 106),Z471,Z471⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z6019 u116 116),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2610 49),(R (R Z7500 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3433⟩,⟨⟨Z705,(R (R Z5159 u38 38) u102 102),Z705,Z705⟩,⟨(R Z1919 u102 102),Z6411,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2860,(R Z7639 u28 28),Z2860,Z2860⟩,Z3690⟩⟩,⟨⟨⟨Z147,(R Z4104 u76 76),Z147,Z147⟩,⟨Z970,(R (R (R Z5556 u38 38) u90 90) u102 102),Z970,Z970⟩,⟨(R u108 Z2223 108),Z6847,(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z335 79),(R Z4754 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5794 u38 38) u102 102),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7141,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z518 15),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6079,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2670,(R (R Z7518 u24 24) u88 88),Z2670,Z2670⟩,Z3510⟩,⟨⟨Z723,(R (R Z5225 u90 90) u100 100),Z723,Z723⟩,⟨Z2016,Z6547,Z2016,Z2016⟩,⟨(R u49 Z2921 49),(R Z7663 u28 28),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3826,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),Z5308,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2064,(R Z6691 u116 116),Z2064,Z2064⟩,⟨Z2984,Z7699,Z2984,Z2984⟩⟩,⟨⟨Z194,(R (R Z4436 u38 38) u102 102),Z194,Z194⟩,⟨(R Z1075 u81 81),(R (R Z5622 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2330,(R (R Z6955 u24 24) u88 88),Z2330,Z2330⟩,Z3197⟩,⟨⟨Z397,(R (R Z4861 u100 100) u106 106),Z397,Z397⟩,⟨(R Z1471 u31 31),(R (R Z5815 u38 38) u102 102),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2526 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R Z3316 u96 96)⟩,⟨⟨(R u15 Z633 15),(R Z5043 u76 76),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1810,(R Z6283 u116 116),Z1810,Z1810⟩,⟨Z2764,(R (R (R Z7543 u24 24) u88 88) u116 116),Z2764,Z2764⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),(R (R Z5477 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2108,(R (R Z6793 u24 24) u88 88),Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z7756 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4600 u38 38) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z5706,Z1168,Z1168⟩,⟨Z2355,(R (R Z7085 u24 24) u88 88),Z2355,Z2355⟩,Z3219⟩,⟨⟨(R u65 Z440 65),(R (R Z4911 u76 76) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u32 Z1504 32),(R Z5943 u116 116),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2549 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3380⟩,⟨⟨Z682,(R Z5120 u106 106),Z682,Z682⟩,⟨Z1871,(R (R Z6375 u24 24) u88 88),Z1871,Z1871⟩,⟨Z2829,(R (R (R Z7565 u24 24) u88 88) u116 116),Z2829,Z2829⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4028,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z948,(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),Z948,Z948⟩,⟨Z2146,(R Z6823 u28 28),Z2146,Z2146⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7820 u116 116),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u86 Z290 86),Z4692,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5775 u100 100),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z7117 u28 28),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,(R u63 Z3239 63)⟩,⟨⟨Z481,(R (R (R Z4969 u76 76) u90 90) u100 100),Z481,Z481⟩,⟨(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),Z6039,(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1627 u24 24) u28 28) u31 31) 32)⟩,⟨(R u113 Z2635 113),(R (R (R Z7504 u24 24) u28 28) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3451⟩,⟨⟨Z710,(R (R Z5163 u38 38) u102 102),Z710,Z710⟩,⟨Z1977,(R Z6455 u28 28),Z1977,Z1977⟩,⟨(R Z2883 u24 24),(R Z7643 u28 28),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3701⟩⟩,⟨⟨⟨Z154,Z4140,Z154,Z154⟩,⟨(R (R (R Z996 u18 18) u24 24) u28 28),(R Z5562 u90 90),(R (R (R Z996 u18 18) u24 24) u28 28),(R (R (R Z996 u18 18) u24 24) u28 28)⟩,⟨Z2241,(R Z6866 u116 116),Z2241,Z2241⟩,(R u127 Z3151 127)⟩,⟨⟨(R u79 Z344 79),(R Z4761 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R (R (R Z5798 u38 38) u102 102) u106 106),Z1371,Z1371⟩,⟨Z2478,(R Z7155 u116 116),Z2478,Z2478⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z5017 u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1735 u38 38),Z6095,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2705 49),(R (R Z7522 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3524⟩,⟨⟨(R u15 Z732 15),(R (R Z5249 u38 38) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2025,Z6563,Z2025,Z2025⟩,⟨(R u113 Z2943 113),(R (R Z7670 u28 28) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),(R (R (R Z5422 u38 38) u90 90) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2077 u100 100) u102 102),Z6710,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2991,(R Z7715 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z201 1),(R Z4476 u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1110 86),(R (R Z5665 u100 100) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2340,(R Z6971 u28 28),Z2340,Z2340⟩,Z3201⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4869 u38 38) u102 102) u106 106),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1490,(R Z5839 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z7333 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3321⟩,⟨⟨(R u79 Z647 79),(R Z5055 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1814 u100 100),Z6311,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7548 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5509 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,(R (R Z6797 u24 24) u88 88),Z2125,Z2125⟩,⟨(R u127 Z3051 127),(R Z7766 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4616 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1179 u88 88),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2364,(R (R Z7089 u24 24) u88 88),Z2364,Z2364⟩,Z3223⟩,⟨⟨(R u65 Z449 65),(R Z4918 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1512 32),(R (R Z5974 u24 24) u88 88),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2575 113),Z7436,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3395⟩,⟨⟨Z691,Z5137,Z691,Z691⟩,⟨(R Z1894 u38 38),(R (R Z6387 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R Z7577 u28 28),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z952,(R (R Z5547 u90 90) u100 100),Z952,Z952⟩,⟨Z2156,Z6832,Z2156,Z2156⟩,⟨(R u108 Z3107 108),(R Z7841 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z308 15),Z4712,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1287 u81 81),(R Z5783 u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2401,Z7127,Z2401,Z2401⟩,(R u127 Z3248 127)⟩,⟨⟨Z485,(R (R Z4976 u76 76) u90 90),Z485,Z485⟩,⟨(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R (R Z6047 u24 24) u88 88),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32),(R u32 (R (R (R Z1631 u24 24) u28 28) u31 31) 32)⟩,⟨Z2654,(R (R (R (R Z7509 u24 24) u28 28) u88 88) u116 116),Z2654,Z2654⟩,Z3458⟩,⟨⟨Z714,(R Z5175 u106 106),Z714,Z714⟩,⟨Z2002,(R Z6479 u28 28),Z2002,Z2002⟩,⟨(R Z2906 u116 116),(R (R Z7649 u28 28) u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨Z160,Z4176,Z160,Z160⟩,⟨(R u82 Z1010 82),(R (R Z5569 u90 90) u106 106),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R (R Z6887 u24 24) u88 88),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨Z354,Z4783,Z354,Z354⟩,⟨Z1389,(R (R Z5802 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u108 Z2493 108),Z7162,(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z562 u76 76),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6115 u24 24) u88 88),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2727 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3542⟩,⟨⟨(R u15 Z739 15),(R Z5273 u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2030,Z6587,Z2030,Z2030⟩,⟨(R u113 Z2953 113),(R (R Z7682 u28 28) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3848,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),Z5450,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2081 u100 100),Z6738,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3013 u90 90),Z7735,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4564 u100 100) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R Z5676 u38 38) u102 102),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2344,Z7003,Z2344,Z2344⟩,Z3211⟩,⟨⟨(R u1 Z408 1),(R (R Z4873 u38 38) u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1494,(R Z5851 u106 106),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R (R (R Z7399 u24 24) u28 28) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3327⟩,⟨⟨(R u79 Z658 79),(R Z5095 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R (R (R Z6354 u24 24) u28 28) u88 88),Z1822,Z1822⟩,⟨(R u86 Z2792 86),(R (R Z7553 u24 24) u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3632⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3882,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z5517 u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R Z2133 u106 106),(R (R Z6802 u24 24) u88 88),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3062 127),(R Z7779 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4648,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1236,(R (R (R Z5760 u38 38) u100 100) u102 102),Z1236,Z1236⟩,⟨Z2371,(R (R Z7094 u24 24) u88 88),Z2371,Z2371⟩,Z3227⟩,⟨⟨Z459,(R (R Z4930 u76 76) u106 106),Z459,Z459⟩,⟨(R u86 Z1534 86),Z5999,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2595 49),(R (R Z7494 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3417⟩,⟨⟨Z695,(R Z5154 u100 100),Z695,Z695⟩,⟨Z1912,(R (R Z6395 u24 24) u88 88),Z1912,Z1912⟩,⟨(R u127 Z2850 127),(R Z7634 u28 28),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z965 u81 81),(R (R (R (R Z5552 u38 38) u90 90) u102 102) u106 106),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2214 u44 44),Z6841,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4742 u38 38) u76 76) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1307,(R (R Z5790 u38 38) u102 102),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7133,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4987 u76 76),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6062,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2664,(R (R Z7513 u24 24) u88 88),Z2664,Z2664⟩,Z3467⟩,⟨⟨Z719,Z5191,Z719,Z719⟩,⟨Z2009,(R Z6522 u116 116),Z2009,Z2009⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7656 u28 28),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3739⟩⟩,⟨⟨⟨Z165,(R (R Z4336 u38 38) u102 102),Z165,Z165⟩,⟨(R Z1048 u22 22),(R Z5585 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2300,(R Z6920 u28 28),Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z377 u24 24),(R (R Z4819 u90 90) u106 106),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1429,(R (R Z5807 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2504,(R (R Z7293 u24 24) u88 88),Z2504,Z2504⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R Z587 u44 44),(R (R (R Z5027 u38 38) u76 76) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1783,Z6143,Z1783,Z1783⟩,⟨(R u113 Z2738 113),(R (R Z7532 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3572⟩,⟨⟨(R u79 Z744 79),(R (R Z5280 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2038,Z6615,Z2038,Z2038⟩,⟨Z2961,(R (R Z7686 u28 28) u116 116),Z2961,Z2961⟩,Z3794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27957 ok27957)
