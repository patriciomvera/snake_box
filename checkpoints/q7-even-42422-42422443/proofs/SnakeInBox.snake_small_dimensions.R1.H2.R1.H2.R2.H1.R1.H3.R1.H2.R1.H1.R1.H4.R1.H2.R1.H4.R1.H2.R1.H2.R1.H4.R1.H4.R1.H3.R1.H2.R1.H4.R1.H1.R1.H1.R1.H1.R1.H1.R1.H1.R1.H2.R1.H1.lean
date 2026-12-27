import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 1098979471933243412) (lf 57349)) (node (lf 1564823) (lf 7896017195049270280216) (lf 1564823) (lf 1564823)) (node (lf 178125514752004) (lf 1008918478797406260) (lf 178125514752004) (lf 178125514752004)) (node (lf 131957033582792) (lf 122607492595762) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 84122371432581) (lf 3195235) (lf 1098969576328790054) (lf 84122371432581)) (node (lf 1342130966965346314) (lf 138548935098396) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 13758972100) (lf 113263120416846) (lf 13758972100) (lf 13758972100)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 11678277678) (lf 97863783383090) (lf 1187857)) (node (lf 7852204085) (lf 13690732584) (lf 7852204085) (lf 7852204085)) (node (lf 1108007568553951430) (lf 122604673466376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672658419772) (lf 134153237332076) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107194376) (lf 13691387920) (lf 1098981670956695612) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 1638464) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 14965932052) (lf 942183) (lf 942183)) (node (lf 3178765) (lf 6789149493632830849036) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3342663) (lf 1098989367538040852) (lf 1204363)) (node (lf 10805813401) (lf 927851484602286104) (lf 10805813401) (lf 10805813401)) (node (lf 12027664488512300269574) (lf 112162400829494) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13429788193594314408036) (lf 1004418177973239864) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5033287691) (lf 3457393) (lf 828755797172748330) (lf 5033287691)) (node (lf 16040452267) (lf 963880281889751068) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717255) (lf 138551887888504) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135041812513980596) (lf 111057050501194) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10805715081) (lf 15033983072) (lf 882806687940509752) (lf 10805715081)) (node (lf 31339772796967) (lf 13691191336) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626206978123) (lf 74773166751752) (lf 67626206978123) (lf 67626206978123)) (node (lf 974943) (lf 747672310303211528) (lf 974943) (lf 974943))) (node (node (lf 12550643867) (lf 1008916277358231568) (lf 107758314192964) (lf 12550643867)) (node (lf 9224227824150619963546) (lf 16913072252) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 828739303424589836) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221568645) (lf 3195219) (lf 6936741474914936373286) (lf 13221568645)) (node (lf 160535408967684) (lf 8043744270026546003992) (lf 160535408967684) (lf 160535408967684)) (node (lf 128106595147973) (lf 13691846720) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194287) (lf 122608163684412) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206980094371930122) (lf 3539321) (lf 1044928579018293290) (lf 1206980094371930122)) (node (lf 63225878454323) (lf 8265105201110486532124) (lf 63225878454323) (lf 63225878454323)) (node (lf 1728595) (lf 123158993502304) (lf 1728595) (lf 1728595)) (node (lf 66528305946681) (lf 7248535632) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83417800140907063963435012) (lf 131955086876784) (lf 9002920936257845018680) (lf 83417800140907063963435012)) (node (lf 9076653869361651826838) (lf 117659421818926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555816989) (lf 882782499154460684) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 828737104132898824) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 918820096091324440) (lf 7248478288) (lf 51129237020685)) (node (lf 139100906021045) (lf 138552827412566) (lf 139100906021045) (lf 139100906021045)) (node (lf 134155989721284) (lf 122606687289382) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227941) (lf 76973062357004) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3539291) (lf 828753598149492774) (lf 13355835527)) (node (lf 1035927981061849222) (lf 981870486713860124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291233317385788735498) (lf 113257751363648) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17248952553) (lf 107758515585092) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171471) (lf 1008895936929988632) (lf 9002857882564526833714) (lf 1171471)) (node (lf 6863008549520194945170) (lf 16912449576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443400389) (lf 981902374564741206) (lf 16443400389) (lf 16443400389)) (node (lf 16980599003) (lf 7248535640) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 702640709391581200) (lf 1044936275868319800) (lf 14429642899)) (node (lf 66524279119913) (lf 12214337590) (lf 66524279119913) (lf 66524279119913)) (node (lf 1843297) (lf 105014500835348) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 909801897425715208) (lf 17248952545) (lf 17248952545))) (node (node (lf 778273) (lf 98966247473176) (lf 1099005860212736104) (lf 778273)) (node (lf 1564847) (lf 918836590645035060) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 105014769680426) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 828760191729549332) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 90119) (lf 3547567) (lf 103359462211604) (lf 90119)) (node (lf 8191210140627507527822) (lf 918834389742698520) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13758963909) (lf 8265105214304626065460) (lf 13758963909) (lf 13758963909)) (node (lf 8255283307) (lf 122607492759602) (lf 8255283307) (lf 8255283307))) (node (node (lf 684626317392527492) (lf 3228009) (lf 1044926379995136038) (lf 684626317392527492)) (node (lf 129205167022219) (lf 8264952078723155656732) (lf 129205167022219) (lf 129205167022219)) (node (lf 112713499443340) (lf 1080981571735781462) (lf 112713499443340) (lf 112713499443340)) (node (lf 68727597867061) (lf 1044943972181205062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10035172900632860393480) (lf 12215148598) (lf 7231970454783723536440) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 113263120072744) (lf 64325524299797) (lf 64325524299797)) (node (lf 9076798001593970114710) (lf 860288693024784392) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719037) (lf 6789032397843495747592) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 87971199107208) (lf 131951059927056) (lf 1044938474623008828) (lf 87971199107208)) (node (lf 103916399648923) (lf 14630469696) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 12818546708) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 6936741460621285212172) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7248412692) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 1080973871933161496) (lf 15100813465) (lf 15100813465)) (node (lf 118211393167559) (lf 112162668806202) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441399517284) (lf 1044940129259290680) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10403029131) (lf 3178869) (lf 846770195682263082) (lf 10403029131)) (node (lf 131403384971407) (lf 109961632743452) (lf 131403384971407) (lf 131403384971407)) (node (lf 999912930287337614) (lf 1080977173957705806) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147447) (lf 111057922941002) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 16912769148) (lf 9002893914660080746552) (lf 5570207763)) (node (lf 101717107957911) (lf 981902372551442472) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 1044957718224109576) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 747672312182259720) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 927853683088670736) (lf 107758314258500) (lf 12550627467)) (node (lf 35738222026781) (lf 15034056800) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1004406082137194534) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 846753701128798220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 6936777503711955402790) (lf 1543577607)) (node (lf 30239321546759) (lf 8265123213309972791320) (lf 30239321546759) (lf 30239321546759)) (node (lf 127556839325892) (lf 131954818023488) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040911023) (lf 1044957721713770556) (lf 16040911023) (lf 16040911023))) (node (node (lf 112709673787531) (lf 3391869) (lf 7305739413381651562546) (lf 112709673787531)) (node (lf 11289920813158069854226) (lf 12080021544) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12470512453668972421186) (lf 138552156323960) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 113643749955258445950812216) (lf 122609640079442) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10182836931262867980292) (lf 981902377450422358) (lf 1044936275599687736) (lf 10182836931262867980292)) (node (lf 31339772813353) (lf 100067638165556) (lf 31339772813353) (lf 31339772813353)) (node (lf 1567305453124927516) (lf 945860934504169484) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658067577) (lf 7305757404690416893960) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663781805736280084) (lf 9297861658262689251352) (lf 127550597431376) (lf 85837127663781805736280084)) (node (lf 138551150198964) (lf 138553095848026) (lf 138551150198964) (lf 138551150198964)) (node (lf 7986798663) (lf 1044957720237375526) (lf 7986798663) (lf 7986798663)) (node (lf 3162407) (lf 76973062422540) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3277149) (lf 846767995316830246) (lf 7305658333200028598407)) (node (lf 7046766631) (lf 98966515908636) (lf 7046766631) (lf 7046766631)) (node (lf 129207314784459) (lf 138546787582016) (lf 129207314784459) (lf 129207314784459)) (node (lf 7852679251) (lf 122608700588100) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 837759151358033948) (lf 945853783786258482) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 927840484519739432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16376283332) (lf 8855446081551400173658) (lf 16376283332) (lf 16376283332)) (node (lf 16846250203) (lf 134155384815704) (lf 16846250203) (lf 16846250203))) (node (node (lf 7896026202252887867526) (lf 9664004112) (lf 8560172059089269456956) (lf 7896026202252887867526)) (node (lf 66524816023577) (lf 123157516910646) (lf 66524816023577) (lf 66524816023577)) (node (lf 70925010280529) (lf 122607492284436) (lf 70925010280529) (lf 70925010280529)) (node (lf 3219847) (lf 1044909887320621064) (lf 3219847) (lf 3219847))) (node (node (lf 778263) (lf 13423018008) (lf 778263) (lf 778263)) (node (lf 11806492703664705601568) (lf 1008905279020466228) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 13282196226605860044900) (lf 93465736896554) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 1044932977064558612) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260741) (lf 1044938474622779412) (lf 9518817189505810874372)) (node (lf 4362346525) (lf 819738703118647320) (lf 4362346525) (lf 4362346525)) (node (lf 15369609413) (lf 112162400370742) (lf 15369609413) (lf 15369609413)) (node (lf 8255266891) (lf 882810542673657912) (lf 8255266891) (lf 8255266891))) (node (node (lf 900803498022609030) (lf 3178861) (lf 801734197529428010) (lf 900803498022609030)) (node (lf 1053944578863022218) (lf 837755300651417628) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028331806791) (lf 1080983770759037018) (lf 61028331806791) (lf 61028331806791)) (node (lf 13724918087124272316468) (lf 1098987168514957382) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10035389081661512728584) (lf 1335360) (lf 846777890921480248) (lf 10035389081661512728584)) (node (lf 134702591025331) (lf 131954818023464) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526963769369) (lf 882810539452432392) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754468946108) (lf 630578720796672008) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 101165808427144) (lf 900822189719633936) (lf 103361341521980) (lf 101165808427144)) (node (lf 138001394393243) (lf 16912449600) (lf 138001394393243) (lf 138001394393243)) (node (lf 1876131) (lf 127558314950676) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 801717704855011340) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3539279) (lf 7248478228) (lf 4630585349)) (node (lf 1400995) (lf 981896879154085912) (lf 1400995) (lf 1400995)) (node (lf 118210990497927) (lf 1008916280176803898) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584211047) (lf 1099000916973879352) (lf 7584211047) (lf 7584211047))) (node (node (lf 13624270987) (lf 3309941) (lf 909820588586516522) (lf 13624270987)) (node (lf 1966254) (lf 981896879422521372) (lf 1966254) (lf 1966254)) (node (lf 53331750412305) (lf 1080981572004216918) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577781975) (lf 122609640030288) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 112162669617210) (lf 891813887463702584) (lf 14161207443)) (node (lf 135802102669463) (lf 123153356161064) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 105012755857420) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 765686709349597192) (lf 2056439) (lf 2056439))) (node (node (lf 1286173) (lf 1080976070419546128) (lf 111056580640842) (lf 1286173)) (node (lf 68723570860061) (lf 117661569302606) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 1004411579695415334) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 846753703007846412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3211609) (lf 7231952430489609371686) (lf 4764852231)) (node (lf 10847144907794660253702) (lf 9298167903037351002136) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 127556839325832) (lf 117661435084864) (lf 127556839325832) (lf 127556839325832)) (node (lf 62129856946281) (lf 1004411581708681284) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 112710479126669) (lf 3359103) (lf 8560118010396182773810) (lf 112710479126669)) (node (lf 100617462112403) (lf 1638440) (lf 100617462112403) (lf 100617462112403)) (node (lf 14698602707) (lf 963883578008715342) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 122609640243282) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 1008926176385433690) (lf 8560235107285029503032) (lf 5838675991)) (node (lf 35737953558553) (lf 13691682868) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 76972190007308) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 846751502642413576) (lf 8658034801) (lf 8658034801))) (node (node (lf 846764701413228684) (lf 109961363652632) (lf 1044950569250914386) (lf 846764701413228684)) (node (lf 138551150149788) (lf 16107110512) (lf 138551150149788) (lf 138551150149788)) (node (lf 15638257863) (lf 1098969576328912934) (lf 15638257863) (lf 15638257863)) (node (lf 3522857) (lf 846767993437601812) (lf 3522857) (lf 3522857)))) (node (node (node (lf 79790579942186610048679940) (lf 3375457) (lf 9002857875967457067046) (lf 79790579942186610048679940)) (node (lf 3825541129) (lf 13423050780) (lf 3825541129) (lf 3825541129)) (node (lf 120410416439435) (lf 123158994157664) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 107759388057668) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 548904) (lf 97863783284786) (lf 11745239183)) (node (lf 4094074931) (lf 109963377033256) (lf 4094074931) (lf 4094074931)) (node (lf 48934106587207) (lf 122606687084582) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 7248535644) (lf 2072701) (lf 2072701))) (node (node (lf 31337759285257) (lf 112159850037264) (lf 909830484191166524) (lf 31337759285257)) (node (lf 12416630964) (lf 12482773050) (lf 12416630964) (lf 12416630964)) (node (lf 17181712606) (lf 105015977410580) (lf 17181712606) (lf 17181712606)) (node (lf 3293443) (lf 1044909887320686600) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 119856968712216) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 963880283500363828) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 882810542271004722) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359035) (lf 891813885987192852) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 107758045659156) (lf 1335429)) (node (lf 6509830169) (lf 1008889885857677336) (lf 6509830169) (lf 6509830169)) (node (lf 1630279) (lf 963880283634581558) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 101160438980664) (lf 16846250187) (lf 16846250187))) (node (node (lf 1812045835) (lf 3309933) (lf 7453313361573549899818) (lf 1812045835)) (node (lf 11142328850567594852366) (lf 1008892084880932892) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100948774286038799349235726) (lf 123158725066848) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662517) (lf 1004418179181199434) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956873) (lf 13825761358) (lf 9002857885863061717048) (lf 9731956873)) (node (lf 134152768102578) (lf 117661435084840) (lf 134152768102578) (lf 134152768102578)) (node (lf 1549304248956297240) (lf 1004413776705437704) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 1056863) (lf 74772964868104) (lf 1056863) (lf 1056863))) (node (node (lf 3959644179) (lf 112163608985616) (lf 891820483728162884) (lf 3959644179)) (node (lf 138001260044443) (lf 14631370842) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 134148203995156) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 7305739392490930634764) (lf 3178773) (lf 3178773)))) (node (node (node (lf 172037) (lf 3260753) (lf 134148203970580) (lf 172037)) (node (lf 160532187643908) (lf 1135019266484961304) (lf 160532187643908) (lf 160532187643908)) (node (lf 7896134315035445444742) (lf 8043744288718243676218) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 103360469008444) (lf 7449731119) (lf 7449731119))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 8560199070791429079082) (lf 7453250302387237781643)) (node (lf 1966224) (lf 1135019266753396764) (lf 1966224) (lf 1966224)) (node (lf 1513262256791076880) (lf 1080983771027472474) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 66528440295513) (lf 14966030416) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 945853788618670227) (lf 119860190535770) (lf 909828285704781880) (lf 945853788618670227)) (node (lf 135801968320663) (lf 102266258800686) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967331868826) (lf 1004400582834143244) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2023663) (lf 9002812823478508863496) (lf 2023663) (lf 2023663))) (node (node (lf 18143888187405) (lf 8855401004873196158992) (lf 115454627168336) (lf 18143888187405)) (node (lf 68723570810909) (lf 138552290541646) (lf 68723570810909) (lf 68723570810909)) (node (lf 827461) (lf 122606687223846) (lf 827461) (lf 827461)) (node (lf 3490079) (lf 945832893065330700) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 7748461264554416341030) (lf 10134560903)) (node (lf 127005875364007) (lf 837755296490520604) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175328519692063694914) (lf 13691191360) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323242088) (lf 107758515519556) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 918813498284261508) (lf 3539327) (lf 846774592386596914) (lf 918813498284261508)) (node (lf 102816619585683) (lf 14630469672) (lf 102816619585683) (lf 102816619585683)) (node (lf 14698569875) (lf 981897976518230094) (lf 14698569875) (lf 14698569875)) (node (lf 8255332443) (lf 14966030424) (lf 8255332443) (lf 8255332443))) (node (node (lf 10268893319) (lf 684626312492679184) (lf 101162318233656) (lf 10268893319)) (node (lf 66524279136281) (lf 131953475846196) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 1044957718492545036) (lf 1843423) (lf 1843423)) (node (lf 8657969217) (lf 9002857859474782650376) (lf 8657969217) (lf 8657969217))) (node (node (lf 103364630364300) (lf 1008889885857480728) (lf 127550597431384) (lf 103364630364300)) (node (lf 516151) (lf 981896880630480942) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 882810541734133802) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 846770192460890132) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740061028098951421956) (lf 3490145) (lf 91265371340838) (lf 9740061028098951421956)) (node (lf 10920940896786378440712) (lf 119857237147676) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8634004080183119200394) (lf 963883583377424462) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662515) (lf 1099000917779185732) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 13691543592) (lf 1044932977064869938) (lf 11745222791)) (node (lf 7852171315) (lf 109963645501480) (lf 7852171315) (lf 7852171315)) (node (lf 103367511432038939215052822) (lf 14966030399) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 127550597431391) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84626873552489231146975240) (lf 1134986279256391696) (lf 103359999246396) (lf 84626873552489231146975240)) (node (lf 12416614552) (lf 123157785346106) (lf 12416614552) (lf 12416614552)) (node (lf 843877) (lf 122608700391444) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 846753699786293260) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 138548666662936) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 1135017069340753972) (lf 1663171) (lf 1663171)) (node (lf 1080992019110461640) (lf 97862910869554) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277117) (lf 101160975794196) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 90117) (lf 3473729) (lf 882808885621522452) (lf 90117)) (node (lf 1826967) (lf 8264952076524132401176) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 1080976072835465268) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131957033566408) (lf 105015306584114) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 110510650499205) (lf 3342691) (lf 91265639841830) (lf 110510650499205)) (node (lf 102816082649227) (lf 900818891990007836) (lf 102816082649227) (lf 102816082649227)) (node (lf 112713499443340) (lf 1135020369217814606) (lf 112713499443340) (lf 112713499443340)) (node (lf 16309182643) (lf 108858027212870) (lf 16309182643) (lf 16309182643))) (node (node (lf 44531361898509) (lf 11677491246) (lf 1098976173398655026) (lf 44531361898509)) (node (lf 64325255864341) (lf 8053588008) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 860278797419986952) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 114852675792889672658288700) (lf 134148204101727) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101715094462601) (lf 113259361976336) (lf 945859281747066940) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 1671232) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843843) (lf 122609640030228) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 6936723446222775697420) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335435) (lf 3162443) (lf 5906235412) (lf 1335435)) (node (lf 10805813393) (lf 963880281621315608) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 8265105215404137693238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788193594314408036) (lf 105015709204536) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885902347) (lf 3482023) (lf 846770193803214890) (lf 2885902347)) (node (lf 11745419407) (lf 981894680399265820) (lf 11745419407) (lf 11745419407)) (node (lf 113813078204559) (lf 963883583645859918) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023543) (lf 122609103241290) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 16107462768) (lf 882806688208945208) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 138552156323880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398212635) (lf 122604674023432) (lf 51133398212635) (lf 51133398212635)) (node (lf 909407) (lf 747672310840082440) (lf 909407) (lf 909407))) (node (node (lf 14698127515) (lf 1080973871396290576) (lf 1044942872669454404) (lf 14698127515)) (node (lf 9224227823600260169882) (lf 13826097230) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 860288695038050342) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 8560117989505461846028) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 7453250308979743342630) (lf 13221601413)) (node (lf 1368103) (lf 8265105198911463276568) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 113263120072768) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 122608163717180) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094170578948) (lf 3187075) (lf 1098971775352045610) (lf 1206980094170578948)) (node (lf 32439284424723) (lf 9298167905236374257692) (lf 32439284424723) (lf 32439284424723)) (node (lf 63228026216531) (lf 1135030265090900064) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621024345) (lf 14966161488) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10182728842672787832836) (lf 963883580894396494) (lf 945857082321141816) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 123156980039726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605853) (lf 1004410478438940684) (lf 68725718605853) (lf 68725718605853)) (node (lf 1827007) (lf 8560117987306438590472) (lf 1827007) (lf 1827007))) (node (node (lf 51131384569877) (lf 8043483061248158040088) (lf 134148203937872) (lf 51131384569877)) (node (lf 139100906021021) (lf 123159932829786) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 105014501277734) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 1098955282677628940) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3178845) (lf 7231970444888118886438) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 1008892084880736284) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 981902372551442496) (lf 120410416455883) (lf 120410416455883)) (node (lf 140753663541480) (lf 122608700555332) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154255887) (lf 107212585238552) (lf 882803388868755506) (lf 3154255887)) (node (lf 8929061901273753084066) (lf 98960341893160) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16376283332) (lf 9298140915524447191126) (lf 16376283332) (lf 16376283332)) (node (lf 16980598971) (lf 14966161496) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 85771570872336) (lf 1098979471933669432) (lf 12282159239)) (node (lf 66524279119897) (lf 13423263798) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555800657) (lf 122606686879764) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304157569248) (lf 945830694042075144) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 221207) (lf 100065759117336) (lf 221207) (lf 221207)) (node (lf 11806208975238779568160) (lf 109963242897460) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642343) (lf 122606955757610) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309875) (lf 846774590507466772) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 945859281344233492) (lf 155655)) (node (lf 1318945) (lf 7896026202248525037592) (lf 1318945) (lf 1318945)) (node (lf 112713432342661) (lf 8265123228703135580212) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315742795) (lf 1098983324385181746) (lf 7315742795) (lf 7315742795))) (node (node (lf 7379382255801213173892) (lf 3260777) (lf 1044926380263669798) (lf 7379382255801213173892)) (node (lf 837765199679471754) (lf 900822190524940316) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758922892) (lf 117661166927958) (lf 13758922892) (lf 13758922892)) (node (lf 66528306044981) (lf 1044957722384859206) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 82209907356971112272592904) (lf 12214362166) (lf 7305757431078695960632) (lf 82209907356971112272592904)) (node (lf 7852171285) (lf 117661166649384) (lf 7852171285) (lf 7852171285)) (node (lf 66526963769431) (lf 1004403881100640264) (lf 66526963769431) (lf 66526963769431)) (node (lf 140754468946164) (lf 6936606350433440595976) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 101165808427158) (lf 9664659472) (lf 103361341489212) (lf 101165808427158)) (node (lf 138001394393267) (lf 15033172032) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 6376095764) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 7453250294686092181516) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3359055) (lf 134148203872276) (lf 872488965)) (node (lf 15100813457) (lf 109961364307992) (lf 15100813457) (lf 15100813457)) (node (lf 127007486189767) (lf 1008908577555349562) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868452) (lf 1044957721445335096) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 11476770955) (lf 3195253) (lf 7453367404769078444074) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 1135017067730141212) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998050958) (lf 113263388852302) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 122609103372362) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 112162266177588) (lf 7453376419664914595896) (lf 5570453523)) (node (lf 135802102669491) (lf 1008923970718318632) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 74774039224328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 6936741458422261956616) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 963882480107700240) (lf 1044942872938086468) (lf 14698111115)) (node (lf 68723839311931) (lf 16107798640) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 882810541465698342) (lf 7047258181) (lf 7047258181)) (node (lf 3490073) (lf 846753701665669132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617319431) (lf 3424599) (lf 801731998506172454) (lf 2617319431)) (node (lf 30239724199943) (lf 981868289704280088) (lf 30239724199943) (lf 30239724199943)) (node (lf 110514207752328) (lf 13422755904) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040714415) (lf 105015977803836) (lf 16040714415) (lf 16040714415))) (node (node (lf 112710479093899) (lf 3416479) (lf 828760193340211250) (lf 112710479093899)) (node (lf 11289920815357093109778) (lf 12214255656) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12470404365078690807826) (lf 8043744299713359953998) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643491687329514818043960) (lf 122609640112210) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10182836931263069331460) (lf 981902379597906006) (lf 101162318168120) (lf 10182836931263069331460)) (node (lf 31339772813337) (lf 102266661453876) (lf 31339772813337) (lf 31339772813337)) (node (lf 12839492374438441861148) (lf 945832893937762316) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658067569) (lf 7453331357280361742344) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736280076) (lf 10200875032) (lf 1099005860212703312) (lf 85837127663781805736280076)) (node (lf 1135011022429913244) (lf 131956428636256) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 6912794663) (lf 105014501408806) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 1044912086343974924) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1122313) (lf 3293533) (lf 846767995585265702) (lf 1122313)) (node (lf 31338833174537) (lf 100066027552796) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410282221707) (lf 113263389507662) (lf 120410282221707) (lf 120410282221707)) (node (lf 7852679219) (lf 1044942872669577284) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 89620667170844) (lf 97862441107506) (lf 5301985295)) (node (lf 1482805) (lf 1008905279020367912) (lf 1482805) (lf 1482805)) (node (lf 16376283332) (lf 1008926171352268890) (lf 16376283332) (lf 16376283332)) (node (lf 16846250171) (lf 127556167467100) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253401) (lf 810727101253877776) (lf 891816085681651772) (lf 1253401)) (node (lf 66524279021593) (lf 131953610063926) (lf 66524279021593) (lf 66524279021593)) (node (lf 106390194929471084095537184) (lf 105015708942356) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227907) (lf 74774039101448) (lf 3227907) (lf 3227907))) (node (node (lf 86441664369572614215221262) (lf 13691453464) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11806492703664705568800) (lf 1080962874132135988) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 108807751488355205487820840) (lf 1098983323848310826) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473719) (lf 1098976173398310932) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 103361341259796) (lf 1106053)) (node (lf 6509830173) (lf 9297978751853001097240) (lf 6509830173) (lf 6509830173)) (node (lf 13758931077) (lf 963870381587300406) (lf 13758931077) (lf 13758931077)) (node (lf 7181262891) (lf 1004410481391730744) (lf 7181262891) (lf 7181262891))) (node (node (lf 900803498022609028) (lf 3195245) (lf 9002812842170206535722) (lf 900803498022609028)) (node (lf 8633913991695749628042) (lf 9297996768450533867548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523106831) (lf 119860190183514) (lf 44535523106831) (lf 44535523106831)) (node (lf 13724936101522781798452) (lf 1099000917913403462) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035389081661512712200) (lf 1638563) (lf 846777891189915704) (lf 10035389081661512712200)) (node (lf 134702859460787) (lf 13422755880) (lf 134702859460787) (lf 134702859460787)) (node (lf 1549304248956297302) (lf 882780300131205128) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 139105000128700) (lf 828737101985120264) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1269787) (lf 109960826978320) (lf 1098981670956793916) (lf 1269787)) (node (lf 102816351084699) (lf 1671368) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 7248535572) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 9002812825677532119052) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3178833) (lf 134148203937812) (lf 1409392645)) (node (lf 1466531) (lf 1008918476918358040) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 1135017069743407162) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 882810542942093372) (lf 7584211023) (lf 7584211023))) (node (node (lf 11476885643) (lf 3342709) (lf 7748542331546732412970) (lf 11476885643)) (node (lf 16107552912) (lf 1008918477186793500) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434513) (lf 117661435363414) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577781943) (lf 6376063056) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 1135009371618508858) (lf 8560181064089500958776) (lf 12013756563)) (node (lf 100617327796375) (lf 1135030259721961512) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407790235) (lf 122604941901836) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056431) (lf 6936777487219280986120) (lf 2056431) (lf 2056431))) (node (node (lf 15944730714125) (lf 112159850692624) (lf 1044946171204337738) (lf 15944730714125)) (node (lf 35738221977629) (lf 123159127523406) (lf 35738221977629) (lf 35738221977629)) (node (lf 893029) (lf 909832139229970470) (lf 893029) (lf 893029)) (node (lf 3408159) (lf 9002857861673805905932) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3227993) (lf 7305739406784581795878) (lf 4764917767)) (node (lf 10847144912192706764806) (lf 1134990677303558168) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 127556839309448) (lf 119860458373184) (lf 127556839309448) (lf 127556839309448)) (node (lf 62129856913489) (lf 909834889686761540) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112710479093893) (lf 3383707) (lf 828760195219259442) (lf 112710479093893)) (node (lf 133602945179827) (lf 1671208) (lf 133602945179827) (lf 133602945179827)) (node (lf 16309215443) (lf 9298122896727891165262) (lf 16309215443) (lf 16309215443)) (node (lf 8389615731) (lf 1099000918718709842) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838659603) (lf 5756068777307456864272) (lf 945857084065988664) (lf 5838659603)) (node (lf 66524816023607) (lf 117659824472116) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 122604942458892) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 846751502910849032) (lf 8658034785) (lf 8658034785))) (node (node (lf 87971467575436) (lf 112160386908184) (lf 127550328897624) (lf 87971467575436)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 1099000915765919782) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 91264834125844) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 882796791798988838) (lf 9739988966106397196292)) (node (lf 7046897705) (lf 13691486236) (lf 7046897705) (lf 7046897705)) (node (lf 129207314768011) (lf 131955087179888) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577896691) (lf 122608700719172) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 98966985670696) (lf 1098976173398556722) (lf 13892722831)) (node (lf 33538661834773) (lf 112162400288808) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426915254343) (lf 122607492390962) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727732084845) (lf 14966161500) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 48929945329673) (lf 963849490866176016) (lf 909830484728037436) (lf 48929945329673)) (node (lf 101717040857240) (lf 13423296570) (lf 101717040857240) (lf 101717040857240)) (node (lf 15101313184) (lf 103360468844564) (lf 15101313184) (lf 15101313184)) (node (lf 3318163) (lf 74774039166984) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 123155503644696) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 981894682009878580) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 1004410480989077554) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391803) (lf 909828284765110292) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 1098986069003108372) (lf 1138823)) (node (lf 4362346513) (lf 83570937298968) (lf 4362346513) (lf 4362346513)) (node (lf 56630687948871) (lf 1008916279908368438) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250155) (lf 101161445752888) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3342701) (lf 828755795293700138) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 85769960554524) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929465358) (lf 1135030264822464608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980549861) (lf 111063492919370) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520417976457) (lf 14362632278) (lf 7453367412465659838520) (lf 88520417976457)) (node (lf 134153036538034) (lf 119860458373160) (lf 134153036538034) (lf 134153036538034)) (node (lf 1794139) (lf 74773166686216) (lf 1794139) (lf 1794139)) (node (lf 1007735) (lf 1098953083653881864) (lf 1007735) (lf 1007735))) (node (node (lf 6107389979) (lf 927851484065415184) (lf 909834882237677636) (lf 6107389979)) (node (lf 7010609527555859234970) (lf 15034024032) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 134155384815636) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 7453313345080875483148) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 1099005860212703252) (lf 4630683653)) (node (lf 160535408967720) (lf 7896134288639582126104) (lf 160535408967720) (lf 160535408967720)) (node (lf 8486430125394151096454) (lf 9298140900131284402234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 122608163618876) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 3449251) (lf 909820590465564714) (lf 1155085)) (node (lf 1466419) (lf 7896134290838605381660) (lf 1466419) (lf 1466419)) (node (lf 1513271052884099088) (lf 119860458618970) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 70926621122649) (lf 127550328799295) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 29139004465171) (lf 123158725419104) (lf 909828285973217336) (lf 29139004465171)) (node (lf 7010591510958326464662) (lf 11677466670) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 860288693293219852) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2023647) (lf 6936804508817045258248) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477269) (lf 85772107743256) (lf 1044950569250865232) (lf 33537319477269)) (node (lf 11658630518499585720348) (lf 123159664394326) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16443580645) (lf 945860936248999974) (lf 16443580645) (lf 16443580645)) (node (lf 3522847) (lf 76971720179724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 828753596807315494) (lf 11208302727)) (node (lf 819750800901554310) (lf 85766202261532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 138552156323904) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242064) (lf 945863686705791044) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 918820095555379338) (lf 10939924496) (lf 846774592655032370) (lf 918820095555379338)) (node (lf 133603213631667) (lf 15033172008) (lf 133603213631667) (lf 133603213631667)) (node (lf 16309182611) (lf 9298140911126400680014) (lf 16309182611) (lf 16309182611)) (node (lf 8255135803) (lf 127550328922200) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282175639) (lf 918817896531165200) (lf 1098979471933505592) (lf 12282175639)) (node (lf 35737953542185) (lf 12080578612) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827035) (lf 76973062479884) (lf 1827035) (lf 1827035)) (node (lf 8657838145) (lf 882780299124572168) (lf 8657838145) (lf 8657838145))) (node (node (lf 103364831715468) (lf 83570937102360) (lf 1099005860212703320) (lf 103364831715468)) (node (lf 516143) (lf 819754092523339828) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 1004411579963850794) (lf 16577781927) (lf 16577781927)) (node (lf 3457327) (lf 909820588183601172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 84122371432583) (lf 3514795) (lf 91265639776294) (lf 84122371432583)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 981897981886939214) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880275) (lf 1004413780866187334) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 119857706909736) (lf 97863783350322) (lf 13892706439)) (node (lf 64324987412501) (lf 112162668757032) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 127558314950719) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 127558314983528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210772) (lf 98965710602256) (lf 103360267681852) (lf 84628054252200188107210772)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (node (lf 876645) (lf 122608834625556) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 76971182817292) (lf 3260681) (lf 3260681))) (node (node (lf 1564827) (lf 6715425574329711493144) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 927853685504589876) (lf 1728707) (lf 1728707)) (node (lf 131957033582820) (lf 122607492530226) (lf 131957033582820) (lf 131957033582820)) (node (lf 3350935) (lf 101161244229652) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 891816085010481172) (lf 155653)) (node (lf 1564815) (lf 810731503863889944) (lf 1564815) (lf 1564815)) (node (lf 1459221259480481796) (lf 1135019268364009524) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1925227) (lf 122607492628530) (lf 1925227) (lf 1925227))) (node (node (lf 110511187370117) (lf 3178857) (lf 1044926379995103270) (lf 110511187370117)) (node (lf 129205167055019) (lf 918833290499489820) (lf 129205167055019) (lf 129205167055019)) (node (lf 112713499443340) (lf 981902379933450326) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224480056519836713138) (lf 122608834773062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361882121) (lf 12080930868) (lf 9003056040948131495986) (lf 44531361882121)) (node (lf 4094074901) (lf 138546787123240) (lf 4094074901) (lf 4094074901)) (node (lf 1108007568553951382) (lf 1004393985495842824) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 114852675792889672121417788) (lf 134155384815724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715631349897) (lf 117657408552976) (lf 945859282015502396) (lf 101715631349897)) (node (lf 94905178124558541550600218) (lf 13825065024) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 12818513940) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 747674509326467084) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3195211) (lf 6174670868) (lf 1597579)) (node (lf 15100813469) (lf 981894680130830360) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 8855401025763917086774) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639371844329750628) (lf 122607895248952) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 5033517067) (lf 3506545) (lf 846770194340085802) (lf 5033517067)) (node (lf 16040452263) (lf 1008916278163537948) (lf 16040452263) (lf 16040452263)) (node (lf 131405532717199) (lf 981897982155374670) (lf 131405532717199) (lf 131405532717199)) (node (lf 8121147507) (lf 1044946171204460618) (lf 8121147507) (lf 8121147507))) (node (node (lf 1204243) (lf 1335416) (lf 8560172056890246201400) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 1008919572671741992) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 122604674056200) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138689183988937637950) (lf 747672311108517896) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627475) (lf 109960827437072) (lf 107759387934788) (lf 12550627475)) (node (lf 1548349) (lf 14362968150) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1004403883113906214) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 828739304498331660) (lf 3375385) (lf 3375385)))) (node (node (node (lf 107761535877253) (lf 3277139) (lf 765703201487142950) (lf 107761535877253)) (node (lf 30239724216359) (lf 8855401009271242670104) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 119860189937728) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943791) (lf 1044940129527726140) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206980094371930116) (lf 3219847) (lf 6936804531906789441586) (lf 1206980094371930116)) (node (lf 63225878470707) (lf 1134992876326813724) (lf 63225878470707) (lf 63225878470707)) (node (lf 50033618214931) (lf 131955086524528) (lf 50033618214931) (lf 50033618214931)) (node (lf 66527500640313) (lf 134148203995216) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836931263069331474) (lf 1008919577168183374) (lf 101160975990840) (lf 10182836931263069331474)) (node (lf 1515577) (lf 11677925422) (lf 1515577) (lf 1515577)) (node (lf 68725987057693) (lf 1004411577950584844) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 828737105475076104) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 51131384569869) (lf 8264843990133075312664) (lf 127550328897616) (lf 51131384569869)) (node (lf 139100905971869) (lf 131956025983066) (lf 139100905971869) (lf 139100905971869)) (node (lf 7047274567) (lf 122606687322150) (lf 7047274567) (lf 7047274567)) (node (lf 3309861) (lf 76971988680716) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3195229) (lf 7305757421183091310630) (lf 13355901063)) (node (lf 3825541159) (lf 1134992876326158364) (lf 3825541159) (lf 3825541159)) (node (lf 129206509478091) (lf 1080987063388209216) (lf 129206509478091) (lf 129206509478091)) (node (lf 1990771) (lf 107764958068804) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 89620666974236) (lf 9002893911361545863218) (lf 5301739535)) (node (lf 8929043885775664726162) (lf 109963242799144) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1720516) (lf 8855446079352376918102) (lf 1720516) (lf 1720516)) (node (lf 16846315739) (lf 134153237332056) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 702640711002193936) (lf 882808886426894396) (lf 14429642887)) (node (lf 35737953443865) (lf 13691699254) (lf 35737953443865) (lf 35737953443865)) (node (lf 70925010313305) (lf 122606955347988) (lf 70925010313305) (lf 70925010313305)) (node (lf 3162371) (lf 74772696924168) (lf 3162371) (lf 3162371))) (node (node (lf 778267) (lf 102264782405656) (lf 778267) (lf 778267)) (node (lf 11806492703664705601592) (lf 112162266153012) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66528037642341) (lf 1044928579018416170) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391797) (lf 97861903990804) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3195205) (lf 103359999082516) (lf 548871)) (node (lf 2214830105) (lf 8043600154838469885976) (lf 2214830105) (lf 2214830105)) (node (lf 15369576645) (lf 8855446060660679245876) (lf 15369576645) (lf 15369576645)) (node (lf 7315742763) (lf 1099000916571226162) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 3309929) (lf 6789203553321033809962) (lf 900799099506311300)) (node (lf 1053944579064422562) (lf 918836589034422300) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1695823) (lf 1135024767264325718) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 108858899685446) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035389073414974177288) (lf 12483584058) (lf 7453331383668640809016) (lf 10035389073414974177288)) (node (lf 93091568025198314593337364) (lf 119860189937704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348761) (lf 860290892048072712) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609606975676) (lf 630578719991365640) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 101165338640520) (lf 810727102059282448) (lf 1098981670956761148) (lf 101165338640520)) (node (lf 103916399583387) (lf 16107044928) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990885) (lf 14966030356) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 765688908372852748) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 6174736404) (lf 1409359877)) (node (lf 1008894837687255184) (lf 927853683625541656) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 113812943986823) (lf 102262634971194) (lf 113812943986823) (lf 113812943986823)) (node (lf 1957999) (lf 122607895412792) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 3228021) (lf 882798990822244394) (lf 13624254603)) (node (lf 16174669969) (lf 927853683893977116) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998018190) (lf 981902380201885782) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880279) (lf 1098989367538212938) (lf 16577880279) (lf 16577880279))) (node (node (lf 82814444134824463330082835) (lf 1008906383028650038) (lf 891813886658396216) (lf 82814444134824463330082835)) (node (lf 101717107859607) (lf 1008926169741606952) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825607806998102042) (lf 1098983321566609416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 2105567) (lf 7453250292487068925960) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 981896878617214992) (lf 1044943972181082182) (lf 14698373275)) (node (lf 33539064504349) (lf 1671288) (lf 33539064504349) (lf 33539064504349)) (node (lf 860261) (lf 1004410480183771174) (lf 860261) (lf 860261)) (node (lf 3391773) (lf 846753701934104588) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3490135) (lf 9002812839971183280166) (lf 4764803079)) (node (lf 56628540203047) (lf 9298140881439586730008) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044945627757707400) (lf 138551887888448) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855513644349823500462) (lf 1098983325056270396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321394720901) (lf 3441021) (lf 828760193877082162) (lf 86321394720901)) (node (lf 11289920815357227327506) (lf 12482723880) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 12470512451469747699730) (lf 8265105228598277226574) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445145505848) (lf 1044950569250971730) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1237015) (lf 1008923975214694486) (lf 1098979471933440056) (lf 1237015)) (node (lf 66524279136309) (lf 12080119860) (lf 66524279136309) (lf 66524279136309)) (node (lf 1567320846489067548) (lf 1004418175020449804) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 8658067553) (lf 846751502105542664) (lf 8658067553) (lf 8658067553))) (node (node (lf 103914386186381) (lf 819738698689347608) (lf 134148204101712) (lf 103914386186381)) (node (lf 138551150198940) (lf 15033368672) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040927463) (lf 122606687453222) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 1044912086612508684) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13745036271621) (lf 3342685) (lf 8560136018197622521894) (lf 13745036271621)) (node (lf 57728185999399) (lf 102265050841116) (lf 57728185999399) (lf 57728185999399)) (node (lf 129206375243915) (lf 117661436018774) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255332435) (lf 1044957722250641476) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 97862709542962) (lf 9731956875)) (node (lf 3825639475) (lf 1135006070465789992) (lf 3825639475) (lf 3825639475)) (node (lf 1999044) (lf 105012488036360) (lf 1999044) (lf 1999044)) (node (lf 16846119099) (lf 127550328922204) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759301653) (lf 79169132494864) (lf 891816086218522684) (lf 31337759301653)) (node (lf 101717107974297) (lf 12214796342) (lf 101717107974297) (lf 101717107974297)) (node (lf 106390194929471084095471648) (lf 122607894986772) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3252619) (lf 1098953083654373384) (lf 3252619) (lf 3252619))) (node (node (lf 1319067) (lf 113259898847256) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 98964100087860) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 860288695843356722) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506487) (lf 846777889042399252) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1098981670956531732) (lf 1138821)) (node (lf 2214797329) (lf 112160387104792) (lf 2214797329) (lf 2214797329)) (node (lf 15369543813) (lf 100063611715638) (lf 15369543813) (lf 15369543813)) (node (lf 16040943819) (lf 1004411580903374904) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 3244397) (lf 6936804527508742930474) (lf 1138699)) (node (lf 1433647) (lf 109961632284700) (lf 1433647) (lf 1433647)) (node (lf 61028197556295) (lf 1135026966287581274) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250566708) (lf 111057050402890) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 79724190736521) (lf 1638595) (lf 8560136028093227171896) (lf 79724190736521)) (node (lf 134702859493557) (lf 138551887888424) (lf 134702859493557) (lf 134702859493557)) (node (lf 1549291054346977304) (lf 1004410478170505224) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 140754468896956) (lf 846751500763037704) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 3959660571) (lf 112159850233872) (lf 1044938474891575356) (lf 3959660571)) (node (lf 138001260109995) (lf 13826064462) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990887) (lf 14966161428) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 6936804511016068513804) (lf 3522833) (lf 3522833)))) (node (node (node (lf 106501) (lf 3211601) (lf 127550328897556) (lf 106501)) (node (lf 3557105669) (lf 1080976070956417048) (lf 3557105669) (lf 3557105669)) (node (lf 118211393151111) (lf 1135019268766662714) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 1004410481660166204) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624369291) (lf 3252619) (lf 909820589123387434) (lf 13624369291)) (node (lf 16107552912) (lf 1080976071224852508) (lf 16107552912) (lf 16107552912)) (node (lf 62128917192721) (lf 1135024767532761174) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577650871) (lf 14965997648) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 138549404860480) (lf 891813888537444408) (lf 14161240211)) (node (lf 135801968418983) (lf 98967723868206) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967331868874) (lf 860278797688422412) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056415) (lf 801715505831755784) (lf 2056415) (lf 2056415))) (node (node (lf 33537051025429) (lf 7896134284241535614992) (lf 1044946171204403274) (lf 33537051025429)) (node (lf 68723839311925) (lf 131955220676686) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564549) (lf 1004413778718703654) (lf 7852564549) (lf 7852564549)) (node (lf 3440927) (lf 882782498147827724) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 7453313359374526644262) (lf 4765048839)) (node (lf 10847144912193109417990) (lf 10469310492) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 123158993305664) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 909834883244310596) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 702640716170477700) (lf 3408255) (lf 9002839868166017318962) (lf 702640716170477700)) (node (lf 133603213615283) (lf 13825065000) (lf 133603213615283) (lf 133603213615283)) (node (lf 14430134419) (lf 8265123242996786741326) (lf 14430134419) (lf 14430134419)) (node (lf 8389615707) (lf 12818546776) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 684626310882066448) (lf 101161244491832) (lf 5838921751)) (node (lf 31339772715033) (lf 119858847760436) (lf 31339772715033) (lf 31339772715033)) (node (lf 778327) (lf 122604942491660) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 8560136001704948105224) (lf 8658034753) (lf 8658034753))) (node (node (lf 103364831715482) (lf 963853888912687128) (lf 7248511064) (lf 103364831715482)) (node (lf 532543) (lf 16912449656) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 828755794152849450) (lf 16040911047) (lf 16040911047)) (node (lf 3244331) (lf 1098969576328445972) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3440993) (lf 8560172046994641551398) (lf 9740061023700435124228)) (node (lf 7046766601) (lf 113260167282716) (lf 7046766601) (lf 7046766601)) (node (lf 8634058124478226456770) (lf 13691846776) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846332147) (lf 1098986074036666436) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 10939269160) (lf 945853784188928050) (lf 11745222795)) (node (lf 64325524299827) (lf 100063611633704) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106488855) (lf 105015709261880) (lf 48934106488855) (lf 48934106488855)) (node (lf 70926889558125) (lf 134148203995228) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 48932092846101) (lf 1008885487810969616) (lf 8560199080687033729084) (lf 48932092846101)) (node (lf 101717040857240) (lf 13691732026) (lf 101717040857240) (lf 101717040857240)) (node (lf 140752589668512) (lf 107764957872148) (lf 140752589668512) (lf 140752589668512)) (node (lf 3326211) (lf 1044909887320719368) (lf 3326211) (lf 3326211))) (node (node (lf 1826977) (lf 131951596797976) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 1008916279774150708) (lf 1614019) (lf 1614019)) (node (lf 132506789404873) (lf 1004411580500721714) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 101160438923284) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3260743) (lf 108857020432404) (lf 1204359)) (node (lf 6509830161) (lf 1134990677303099416) (lf 6509830161) (lf 6509830161)) (node (lf 47834057990151) (lf 1080973873946427446) (lf 47834057990151) (lf 47834057990151)) (node (lf 15772246187) (lf 122607895183416) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3285391) (lf 828755795830571050) (lf 5033271307)) (node (lf 11745452199) (lf 112163609083932) (lf 11745452199) (lf 11745452199)) (node (lf 100949364644900102929432590) (lf 131954818089072) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980549813) (lf 111057050468426) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731940489) (lf 14631067738) (lf 882806687403638840) (lf 9731940489)) (node (lf 134153036562613) (lf 123158993305640) (lf 134153036562613) (lf 134153036562613)) (node (lf 51133398278219) (lf 945860934235734024) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 6789149491433807593480) (lf 1007711) (lf 1007711))) (node (node (lf 10537361555) (lf 963880281084444688) (lf 945863679390908484) (lf 10537361555)) (node (lf 9224227824150620029098) (lf 16107765872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925283) (lf 1004396186532397094) (lf 1925283) (lf 1925283)) (node (lf 3227925) (lf 828739302619283468) (lf 3227925) (lf 3227925)))) (node (node (node (lf 565253) (lf 3342673) (lf 134148204101652) (lf 565253)) (node (lf 160535408869380) (lf 8043708241229526974488) (lf 160535408869380) (lf 160535408869380)) (node (lf 8486466154191170060422) (lf 9298167921729048674362) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 1004418178241675324) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3473785) (lf 9002920928561263624234) (lf 9887580933094851559428)) (node (lf 32439284441139) (lf 8043708243428550230044) (lf 32439284441139) (lf 32439284441139)) (node (lf 12396716473473078771728) (lf 1135026966556016730) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 66528306077785) (lf 127550328922192) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 29139004497941) (lf 13423108216) (lf 8560199078488010473528) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 13423198254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956382669815962) (lf 860290892316508172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 7231952413996934955016) (lf 2023615) (lf 2023615))) (node (node (lf 51129505521685) (lf 702645109048705048) (lf 6174736464) (lf 51129505521685)) (node (lf 11658900734477227950108) (lf 131955757547606) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638241477) (lf 1004418176765280294) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 76971988615180) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3440987) (lf 828753597075750950) (lf 13355786375)) (node (lf 1035927981531652258) (lf 109961632088092) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328513094792527882) (lf 963883575726948416) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323209296) (lf 1004418178778546244) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 918820095354028164) (lf 10939990040) (lf 8560136024794692288562) (lf 918820095354028164)) (node (lf 133602945163411) (lf 16107044904) (lf 133602945163411) (lf 133602945163411)) (node (lf 120410953375891) (lf 8265123247394833252438) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980599027) (lf 127558314950744) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429659287) (lf 8264825971336519286800) (lf 1044936275599786040) (lf 14429659287)) (node (lf 35737953542169) (lf 138550545711156) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 1098983321835044876) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 891787498379329544) (lf 17249050865) (lf 17249050865))) (node (node (lf 270359) (lf 1134990677302902808) (lf 134148204101720) (lf 270359)) (node (lf 1564859) (lf 900819993112264756) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 93464864358442) (lf 15503777959) (lf 15503777959)) (node (lf 3506479) (lf 93463857414164) (lf 3506479) (lf 3506479)))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 1044926379995037734) (lf 110510650499207)) (node (lf 1342130966965370923) (lf 131951865233436) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8634058124478159274122) (lf 1008919579651211342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 108858027147334) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 123156241842216) (lf 1098976173398622258) (lf 13892968591)) (node (lf 4094107701) (lf 1135009369000722472) (lf 4094107701) (lf 4094107701)) (node (lf 118211661586583) (lf 105012487421960) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 1099005860212703327) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252196339615170568) (lf 9664200720) (lf 1044938474622943292) (lf 84628054252196339615170568)) (node (lf 33539064487979) (lf 12483231802) (lf 33539064487979) (lf 33539064487979)) (node (lf 942181) (lf 122609103093780) (lf 942181) (lf 942181)) (node (lf 3293449) (lf 76971719688204) (lf 3293449) (lf 3293449))) (node (node (lf 1826971) (lf 810731500105793560) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 963882482523619380) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 1004418177570586674) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 1044936275599491092) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 909830483788398612) (lf 548869)) (node (lf 1826959) (lf 819738699360550936) (lf 1826959) (lf 1826959)) (node (lf 1459221259480481796) (lf 8043744285419708792884) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 1044957721042681906) (lf 7449976939) (lf 7449976939))) (node (node (lf 110511187435657) (lf 3211625) (lf 91266713583654) (lf 110511187435657)) (node (lf 129204361715851) (lf 8043591149838238384156) (lf 129204361715851) (lf 129204361715851)) (node (lf 13758972044) (lf 1008923977697722454) (lf 13758972044) (lf 13758972044)) (node (lf 2007157) (lf 122608834805830) (lf 2007157) (lf 2007157))) (node (node (lf 44532435656717) (lf 12080144436) (lf 1098976173398786098) (lf 44532435656717)) (node (lf 7852236853) (lf 13691846696) (lf 7852236853) (lf 7852236853)) (node (lf 1108007568553853078) (lf 1004400582565707784) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067245757) (lf 630578715964833800) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 828750302635278472) (lf 123154966773776) (lf 103360267747388) (lf 828750302635278472)) (node (lf 103916399648939) (lf 14362001472) (lf 103916399648939) (lf 103916399648939)) (node (lf 13060808272824844976194) (lf 14965997588) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3260685) (lf 747674509863337996) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3244363) (lf 127550328799252) (lf 1335443)) (node (lf 10805780625) (lf 1008916277895102488) (lf 10805780625) (lf 10805780625)) (node (lf 98531217821735768159698950) (lf 109963645550650) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 122607895281720) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9597722763) (lf 3539313) (lf 8560136020396645777450) (lf 9597722763)) (node (lf 16040452239) (lf 1080973872201596956) (lf 16040452239) (lf 16040452239)) (node (lf 1071978770998051014) (lf 1008919579919646798) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 1044957722653294666) (lf 8121147479) (lf 8121147479))) (node (node (lf 3422724115) (lf 1597560) (lf 882806689282687032) (lf 3422724115)) (node (lf 101717107957927) (lf 113257751363624) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626072694811) (lf 1044909887320743944) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105595) (lf 8560036922513145774088) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 1135017066924834832) (lf 1098986069003206724) (lf 14698111123)) (node (lf 35738222026805) (lf 14631403610) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 860290894061338662) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 7231970430594467725324) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3293523) (lf 6789203551122010554406) (lf 1105927)) (node (lf 25841275035655) (lf 963853891194765336) (lf 25841275035655) (lf 25841275035655)) (node (lf 128106595131529) (lf 123158724870208) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911055) (lf 1044938474623066172) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 3375485) (lf 7231952437086679138354) (lf 86321394720907)) (node (lf 11289920815357227335731) (lf 11677319208) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 63227757748243) (lf 1135039061183922288) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950943288) (lf 115461539430482) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182836929063844724740) (lf 1008919579315667022) (lf 101161244426296) (lf 10182836929063844724740)) (node (lf 35737953558581) (lf 138550143057966) (lf 35737953558581) (lf 35737953558581)) (node (lf 1567320846489067610) (lf 76972189941772) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 2105473) (lf 7231970428395444469768) (lf 2105473) (lf 2105473))) (node (node (lf 85835946946058649289785356) (lf 702645112806801432) (lf 7248511056) (lf 85835946946058649289785356)) (node (lf 103916332548252) (lf 14630715482) (lf 103916332548252) (lf 103916332548252)) (node (lf 7047274535) (lf 1044926379995160614) (lf 7047274535) (lf 7047274535)) (node (lf 3326245) (lf 1044912086343942156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3244381) (lf 846767994779959334) (lf 13356032135)) (node (lf 2751782921) (lf 95667980976156) (lf 2751782921) (lf 2751782921)) (node (lf 113813212455051) (lf 1135030259721961536) (lf 113813212455051) (lf 113813212455051)) (node (lf 8255348851) (lf 107758515617860) (lf 8255348851) (lf 8255348851))) (node (node (lf 5301723147) (lf 10940022812) (lf 9002902918560800620594) (lf 5301723147)) (node (lf 8929061900174174208146) (lf 112162266054696) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1999058) (lf 9298167937122211463254) (lf 1999058) (lf 1999058)) (node (lf 16846315707) (lf 134148203995224) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 900805697044971536) (lf 882808886963765308) (lf 14429905047)) (node (lf 66524816023593) (lf 117659958689846) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555800609) (lf 105015306240020) (lf 53332555800609) (lf 53332555800609)) (node (lf 3187075) (lf 74772965359624) (lf 3187075) (lf 3187075))) (node (node (lf 188431) (lf 10201071640) (lf 188431) (lf 188431)) (node (lf 96718788228421268288241696) (lf 927840484519837748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 1044957720505810986) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 97862440861716) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 103360267517972) (lf 155659)) (node (lf 2214830097) (lf 8264961083723387158552) (lf 2214830097) (lf 2214830097)) (node (lf 13490495621) (lf 109963377115190) (lf 13490495621) (lf 13490495621)) (node (lf 7449960523) (lf 860290895269298232) (lf 7449960523) (lf 7449960523))) (node (node (lf 900803497552822404) (lf 3342697) (lf 7453286339975785627690) (lf 900803497552822404)) (node (lf 1053937981793255562) (lf 8264979100320919928860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 44535523139655) (lf 1008926176720978010) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936103172250681396) (lf 122608834936902) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10035389081661512728588) (lf 12482797626) (lf 846777890384609336) (lf 10035389081661512728588)) (node (lf 103916265447603) (lf 123158724870184) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526426882073) (lf 1004406080123928584) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975676) (lf 630578720528236552) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 828750302635278472) (lf 900818891184701456) (lf 1044938474623041596) (lf 828750302635278472)) (node (lf 138001394393259) (lf 983104) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876163) (lf 127550328922132) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 6789203536828359393292) (lf 3440913) (lf 3440913)))) (node (node (node (lf 73733) (lf 3490127) (lf 127550328864788) (lf 73733)) (node (lf 1368227) (lf 963882480644571160) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 927851486883987514) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584211051) (lf 1098983324787834936) (lf 7584211051) (lf 7584211051))) (node (node (lf 11476787339) (lf 3277173) (lf 7453376411968333201450) (lf 11476787339)) (node (lf 1425552) (lf 963882480913006620) (lf 1425552) (lf 1425552)) (node (lf 62128917192783) (lf 1008923977966157910) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577880247) (lf 115455096930384) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 102265520652346) (lf 891813887195267128) (lf 12013723795)) (node (lf 135802102669479) (lf 1135026961187029032) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 1098953083654496264) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 765686708812726280) (lf 2105535) (lf 2105535))) (node (node (lf 8043618171440365453450) (lf 1008918476381487120) (lf 1098987168514834502) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 16913105020) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 891817740720455718) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 8560136003903971360780) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3178841) (lf 6936804525309719674918) (lf 2617368583)) (node (lf 10847144912193109426215) (lf 1008889887468552216) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1044945627757707400) (lf 113263388508224) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1974385) (lf 891820484734795844) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 3506557) (lf 828760194145517618) (lf 112709673787525)) (node (lf 102816619602099) (lf 524328) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512453668770955282) (lf 8855401038958056620110) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955257345633878072) (lf 1044957723190165586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3691192343) (lf 1008926174237950042) (lf 945857082723811384) (lf 3691192343)) (node (lf 35737953558569) (lf 13423247412) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826911) (lf 105012756414476) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 7748479262460251439112) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914654638221) (lf 83567179005976) (lf 115454895652946) (lf 103914654638221)) (node (lf 1135011022429913244) (lf 138553498501216) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577798375) (lf 1098983323579875366) (lf 16577798375) (lf 16577798375)) (node (lf 3457321) (lf 828753594659684372) (lf 3457321) (lf 3457321)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 846767996659007526) (lf 22541666230281)) (node (lf 57727112241161) (lf 10469507100) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 119860459274330) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 107764958199876) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 1335336) (lf 1044932977064804402) (lf 9731956871)) (node (lf 31339638579221) (lf 100059853537320) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 105012756471820) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 127558314950748) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143619751945) (lf 109960826781712) (lf 8560181066288524214332) (lf 18143619751945)) (node (lf 101717040857240) (lf 138550679928886) (lf 101717040857240) (lf 101717040857240)) (node (lf 106390194929471083827036192) (lf 103358321360916) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3285391) (lf 74772965425160) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 117657945423896) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 927851486481334324) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 1004403883919212594) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522871) (lf 882806686598234132) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 107757508788244) (lf 1204357)) (node (lf 4362346521) (lf 981868287690801176) (lf 4362346521) (lf 4362346521)) (node (lf 8412634141899923931268) (lf 927851486615552054) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943787) (lf 909832140437930040) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 3260781) (lf 7231952432688632627242) (lf 1006739467)) (node (lf 61026049810471) (lf 112160655540252) (lf 61026049810471) (lf 61026049810471)) (node (lf 43435743043599) (lf 1080987069293920352) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980549875) (lf 122609103142986) (lf 16980549875) (lf 16980549875))) (node (node (lf 9731956877) (lf 1671331) (lf 846777892263657528) (lf 9731956877)) (node (lf 103366442524850) (lf 113263388508200) (lf 103366442524850) (lf 103366442524850)) (node (lf 1549304248486510616) (lf 1004411577682149384) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1056887) (lf 74772159561736) (lf 1056887) (lf 1056887))) (node (node (lf 6107144219) (lf 1008885487811166224) (lf 9003056046445689634876) (lf 6107144219)) (node (lf 138001260109979) (lf 14362935382) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 134153237331988) (lf 1892547) (lf 1892547)) (node (lf 3424531) (lf 7231952416195958210572) (lf 3424531) (lf 3424531)))) (node (node (node (lf 4630618117) (lf 3244369) (lf 7248510996) (lf 4630618117)) (node (lf 6778429481) (lf 112160387563544) (lf 6778429481) (lf 6778429481)) (node (lf 8486466157489772093634) (lf 8265069188806141919290) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449927727) (lf 1004411581171810364) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624500363) (lf 3375481) (lf 909820589391822890) (lf 13624500363)) (node (lf 16107552912) (lf 112160655999004) (lf 16107552912) (lf 16107552912)) (node (lf 1513271053890756686) (lf 1008926176989413466) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1112522164304265398) (lf 6376095824) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161436819) (lf 117661167280214) (lf 909828285167910968) (lf 14161436819)) (node (lf 135801968418967) (lf 100067235512366) (lf 135801968418967) (lf 135801968418967)) (node (lf 999919527894007962) (lf 1004393985764278284) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2056383) (lf 801715506368626696) (lf 2056383) (lf 2056383))) (node (node (lf 51129237069845) (lf 8265105194513416765456) (lf 111057922883658) (lf 51129237069845)) (node (lf 68723839311901) (lf 13825409102) (lf 68723839311901) (lf 68723839311901)) (node (lf 958565) (lf 105014501179430) (lf 958565) (lf 958565)) (node (lf 3473695) (lf 891789697402585100) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3342681) (lf 828753596270444582) (lf 9597689991)) (node (lf 100617059360903) (lf 810733698323644444) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033081278475) (lf 131955086458944) (lf 50033081278475) (lf 50033081278475)) (node (lf 70926084186193) (lf 107757508788287) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7526974222789667537028) (lf 3506559) (lf 846774591849726002) (lf 7526974222789667537028)) (node (lf 133602810945683) (lf 14362001448) (lf 133602810945683) (lf 133602810945683)) (node (lf 16309248211) (lf 8855419053356566134862) (lf 16309248211) (lf 16309248211)) (node (lf 8389615675) (lf 6376095832) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893331) (lf 83572547584016) (lf 1044936275599753272) (lf 10268893331)) (node (lf 66524279136297) (lf 123157382692916) (lf 66524279136297) (lf 66524279136297)) (node (lf 778319) (lf 1044912086343999500) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 846751503984590856) (lf 8657969249) (lf 8657969249))) (node (node (lf 846764701413228684) (lf 981868287690604568) (lf 134148203970648) (lf 846764701413228684)) (node (lf 516155) (lf 963880283097710638) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 860288695306485802) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 828755793682972692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061028098481635332) (lf 3473761) (lf 909818389563260966) (lf 9740061028098481635332)) (node (lf 57728185999369) (lf 117658213859356) (lf 57728185999369) (lf 57728185999369)) (node (lf 8043708269824413548682) (lf 138552156946556) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662547) (lf 1098986069003329604) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 13423108136) (lf 97862709608498) (lf 13892706443)) (node (lf 3557187605) (lf 102258876825640) (lf 3557187605) (lf 3557187605)) (node (lf 103367511432038939215151126) (lf 107764958093380) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889492573) (lf 134155384815708) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 48932092846089) (lf 79172890591248) (lf 945859281344397372) (lf 48932092846089)) (node (lf 12416630936) (lf 113262180548666) (lf 12416630936) (lf 12416630936)) (node (lf 140752589668512) (lf 107758515421204) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178761) (lf 828739301008375820) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 10201530392) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 1080973873812209716) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 1004413779524010034) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244349) (lf 945857082320945172) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1335431) (lf 3293511) (lf 1098987168514752532) (lf 1335431)) (node (lf 6510092321) (lf 112163609051160) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 109963377573942) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1126030764498567338) (lf 945860937456959544) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 2885804043) (lf 3375473) (lf 8560118005998136262698) (lf 2885804043)) (node (lf 11745452175) (lf 927851484870721564) (lf 11745452175) (lf 11745452175)) (node (lf 100949364644899552838074382) (lf 1135039060915486832) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443547829) (lf 122609103208522) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805715085) (lf 15033720928) (lf 7748515317645549535288) (lf 10805715085)) (node (lf 1499191) (lf 131955086458920) (lf 1499191) (lf 1499191)) (node (lf 67626206978131) (lf 1004418174752014344) (lf 67626206978131) (lf 67626206978131)) (node (lf 974959) (lf 6936723444023752441864) (lf 974959) (lf 974959))) (node (node (lf 10537361547) (lf 981894679593959440) (lf 107758045757508) (lf 10537361547)) (node (lf 9224227824150620029082) (lf 1638520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990851) (lf 860285396503117862) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 828739303156154380) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 6789167522324991524902) (lf 9463472261)) (node (lf 1315106070263562244) (lf 9298086838244058185752) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8486466157489704943750) (lf 1135009369001230394) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 105015977639996) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206973497100812292) (lf 3506553) (lf 93464394596394) (lf 1206973497100812292)) (node (lf 32439150206995) (lf 8043744272225569259548) (lf 32439150206995) (lf 32439150206995)) (node (lf 1513271053890756624) (lf 1080987069562355808) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 66528306077753) (lf 127558314950736) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29138736029701) (lf 117661435715670) (lf 909828287046959160) (lf 29138736029701)) (node (lf 9076653869361651925142) (lf 13691633710) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 882810539720867852) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 828737103596027912) (lf 1958111) (lf 1958111))) (node (node (lf 33537050976269) (lf 900805697581842456) (lf 127550328864848) (lf 33537050976269)) (node (lf 103916399665309) (lf 14362280022) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547845) (lf 105014501244966) (lf 16443547845) (lf 16443547845)) (node (lf 3195173) (lf 1044912086343876620) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3490139) (lf 8560118003799113007142) (lf 11208351879)) (node (lf 1035923583015338118) (lf 112160655343644) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519691862294538) (lf 981897974504865856) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194345) (lf 107764958036036) (lf 16175194345) (lf 16175194345))) (node (node (lf 918820095555379332) (lf 13087473688) (lf 846774593728774194) (lf 918820095555379332)) (node (lf 133603213598867) (lf 983080) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206034056095482002) (lf 8855419057754612645974) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599019) (lf 12818677848) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 9297843639466133225488) (lf 101162318266424) (lf 12282159251)) (node (lf 66524816023605) (lf 102266795671606) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 1098955282677751820) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 909801896888844296) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 95667712540696) (lf 134148204101724) (lf 270351)) (node (lf 1564855) (lf 819754096281436212) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 122606955659306) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 1098971775351734292) (lf 3162419) (lf 3162419)))) (node (node (node (lf 110511187370119) (lf 3162467) (lf 91266713518118) (lf 110511187370119)) (node (lf 1342130966160039946) (lf 10469965852) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 112713566560397) (lf 1080977173689270350) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846315731) (lf 122608834707526) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 138549404860456) (lf 1044932977064902706) (lf 7600842263877932630150)) (node (lf 3825639445) (lf 13422297128) (lf 3825639445) (lf 3825639445)) (node (lf 135804116066455) (lf 74773166194696) (lf 135804116066455) (lf 135804116066455)) (node (lf 68726792364093) (lf 1099005867393450088) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054252200188107210760) (lf 13422952464) (lf 103361341423676) (lf 84628054252200188107210760)) (node (lf 33539064422427) (lf 138550948364346) (lf 33539064422427) (lf 33539064422427)) (node (lf 876647) (lf 6375997460) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 1098955282677137420) (lf 3326217) (lf 3326217))) (node (node (lf 1237135) (lf 918833290231054360) (lf 1237135) (lf 1237135)) (node (lf 178127595151426) (lf 981896881033134132) (lf 178127595151426) (lf 178127595151426)) (node (lf 128108541542600) (lf 105015306551346) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408193) (lf 101162317971476) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p39199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x201443cc87b10f14a5e10f83eaa52b089c0c4529387ba1bac948c63b0e894a3e2ad83dd0dda1d120edc683026e0b920ecc1d903da076a946c2fb024e0522945c36506aa3042944c5ad047d4a1e2e5805508494a1605985990b2e164c14981a500514986133925b847a481e03a87798f7e1dce4628778801b00348ab85bd0b7644848ad803d0ee6496a3e4c30704811dce00691570f8a1dcc40985bd24c11d9e3b387c904a100360068f41005e481a941c10105654a063718744a4cf1d743855207801a3d04903915b0b4a456413a9266a4eb040406c5267a2aa451437c8655047a15ec44ad2650f811f4e1fe84ec8f4b212446987a48edf09d411e42f58df218a2012c02b020a02fa006d20722b616442c7858d0b12388c17a801b0042025400685810b0a19a4335914f219a49d48909159004a44e405b80ad213a3e7c01a925b0f7a1d9c3e487d305021dbc1bd905b05d209a418f825300aa44bc221843d09fa13ec1a0402585ea49d48909159081a00923b6c80f0caa1db444a8624a4bf205c405400d801a45621ffc3ed07fd003617a92070bc216942e0800d07e2182c0128443228a44bc32a85c50c4a24ae2c38891118621fa012c60b0049003690382f522b644e40568f9f006a003482d876f0fa61d9c3de925a8edf0bd489c80b7213a183404a801b0b22162413f829504bd003617a80ad1f3e00d405b909d0c1a178490385c1012a008400d915b0b4a16442c7858d0b12171c134823d0f7a1d9c3e487d310fe0a042c3837b001a0fbc129912f063e110c21d82e908ce433417c831912550bd6903915b05ea16442c7926724ea4484020802925023fe401c91590b4a09043e1876f24bd4a06334866b229e04dc866527f8df21a4a93ec035048149ee32a92798c16189293bc03f023a036293ac03d240e456c2d2840710261dcc3e2803d24b549a60d88148880f0fb420352638c1a189292ac22103150bd692a80351f3e456417a926922210bd6931909d24aa017489785c500b6416c023801d0c1a000c903915b0b4a16442c68269060e08ec3de87670f921f4c3ef825305020bd418f837b05d24332931c05b20b6481c8ad85a504d20c1c931823aa4e70e341045271880649be314926d901e499645a8894a4ab495402d926520b549ae080864f056549a602c80570026388c71292688237073c08d80d4a4d3047406a81cf039a0822933c30b1ff149962d282690479495600e804700ba44bc92a912122b21ef43b3887f0fa61f2402d905b0b8a0fbc009920722b616942c8858d04d2094c18f9263213a18342c3866b219a0ba41bd8281013602947cf9139023a11fc06c52558f8a1dcc40983ef24a9498e2c5859100ba44bc2e2805b20b61ef43b387c9008e09a41288295051d481e93192650b7e448401e91590b4a16442c785891c463894120823d05d609a413a905b1e82016c903826104be42741518ff905ee0c148669111066649a401481330412048493352698c1a0fb42d285910b1a005c01f82e71f3e0dec04d9258a4a7494c3e952678b22163c014808905b2062c11083c6a40f16442c48269240d49962df9121007a0fb42d2840322b2025400d85bf224200f42d285910b12202c40987670ee61f4c3e2823d04d2416c12f829d052a485c84e52638f8a1dcc40985bf24c3448401e83ed24a9497e45786930df2455292ec76f115e1a4a92dd2491ff1496614087d30ece202c20352578d6a059c19f52558b4a101a411c82324a7230c4055207a0b60a7412f4025a2b216f48ab85a50b1202541f891450caa0094312920708b90096012801b091a123c21d912ea4a30704061524f8b6a00ec203524d8d021bb4173524b82520522924c5b706160902923c6b502ce1412922c24124870524920c7c30f3f22743cf523f9046230c3c0523d8086105a91dc1510d4e05fc36692398f5621ec45f523787b2053c35483250d9a1f9c46988b6a46b1b8429c409381560352048c09300260242918c5590aed18ae1fc92308c4f174c196806304c115ee315857b0c4d48ce3058628a463187405b8478a45f1bac1ce522d8afe17b2915c005244d48a6055829d051d487e3ef88c311511c5690f87c88957192c25547138e261c9c38a520d80ca00a2003c00700064832913c66b059148960ad836d030d488e2af84aa903f21bc40f5205a40a1f4a910c7250cba234444fc8d3113d483e4618822902f1d9c40b42f5800a0bd4907521f9186221290ec8c30fa5486e40c8824a433000c90bc60d04fd48560ae8208908b1dbc4225213800e0004443c5c508451da63b48886a42317bc2c0868ca41f0df433582ca90331da440c520d8c161172905c827116a210a904c629240f208c902c8c31121480e46187c88fc31f843eac8b50fa9480643b879191461e428ffc16102ca00a28fec16302be00a28fdc15902ae00a28fcc6e1034614e28fbc06704c147d62ad846309550fa61ea83e8a3e747cc1af834706b62bd28f9d1f3182a0d2458151f3869a0d84577434ba3e60d2c1b1834d140d0d2e8f98c150696286a8f9c35f068e0d7450851f1946e33042868cb2a3df056c0c751ed833e068c23d51eba3da47ac18082ed21c147b617e91eca3d747ac8f6c30705e243528f5d0c505f244628f4d1150caa445a8f3cc71096a2662200c3ed080147960178039006a3c1a8f1c21f07cd) (ReplayFast.packedGroup 6 0x1dc6437877090d721bc435483b90de20ea3c4c86f0f11211e43788469143228c450482d914620b23edc8a30fb51f3e45187ce825b22ec096484b9176212a44ec8cb1191216e465885a8fe7232c3f947e591961f923ddc8d30f751dd6469877490b3234c42c484991a62122415c8d310551fc646987f08fcf234c3f34883913a22ba434c89d10d1215644e88548ff322743fc4867916a219a41bc8b5106d209e45a88268fef22d43fb4785916a1e12428c8c510a120d646288348f73230c3dc476591861d9241fc8c3107d1c9646c872491032354392487f91ae1c923ddc8d10e49161e44085868f7321fc2c347b79106161a0f5c7b903d51ed63db81ea8f631eec0f547978f6a07aa3bac7b103d504b63cb812c80231dd400847718ee200423b5c76b00211d963b28010a693122c23d53478b5e1f221c1c3d707050e161eb83848a5b154c29645298aa614a227bc55509ed13e62aa84f88933155c24c449f8aae127a24ec5570939116e1f8845a88bf0fc422f445987e21162267c3f3099d15ae2a8856aa64b087c992531d87ba4c7291ac55b246915de2ac85768aeb15642ba530d8e664c32985c22f26154bb62ae92ec960708c4581530587ba4c1295dc5dd25754a5e3ad9296a5d3184c97452b787f24ada95cc3f925714b0e34192c2a53f0fe494f524f87da493a9a2c5b324f94d0e1129230a49b08cc92652a987f24aa2943c3ef250d48f61fa923ca53b156c94e522f87ba48ba155c3e105550a2e118828a851f08c4147428d84620a3220bc3f5082d14d62ad853488fb0fe423e447787f211da23ac3f908e912a62af84a8894f157c25344ad8abe12b219ec3df06790d061ef834086870f7c1a143a387ba0e8a1cec3dd07390e6e1ee839a84c308bc130425d845e0972131c22f04c50a46118829085c308cc17042e584660b9226fc3fb09bd096e117825a887b0fdc21e45098aba1422283c55d0a0d14162ae850486770f7c19d433f87be0cfa174c23305d10b8e11982e285cf08cc173429384620a4a21fc3f7087d10ee1fb843a886f0fdc21b443987ee10e223cc3f908f111ee1fc847a8a03157428045038aba140a9a0c63f23e914f62ad853c8a73156c29c45378ab614da29dc55b0a7547b61fc91ec8ae715642b945718ab215c2993c3f7264d4be611892f8a48f157492341db8466076a92bc3df24ad189e1178626a67f05ec99ec8750f5322ec3d4533ba3ee09842e9844ea673056c0c447b38f6607aa99bc03b080d4cd696f8406a66716ec2fd93318b2a1a823e6c8bb0f994c660ae93190311213643d884c8fd322ec3f4532f80764cb63488407102622c2995c12708094ca63d088b0a64f019c2ee843e81f303e407a8028a64b15443ad856aa647057498d5321835603b41044c15843e305298ec6e307393c66142839c8adf15442b74f118ba617fa31dc63d0c76168a577c3df02b60cea503c19d0051273e43a88b9917622e24e6ca0715de273c1a989cc95df0da41ac8aee940f0dac1ab8367140d3c1e98e8f11038607147834f119e3206fc788531f8ba617ea98ecf151e1607047a94a1b8e521cc4385440587da00ec0a392df08090d561aa8a1a95eb2bd453f531b8aba1ac42178506a63315748fb930b0d62141a98bc229031530562a8875b0ad64a641f44b0387f218742d14af5971e0ea45be439f87ba0e7a2bac2290ae90d561aa836506a22bd21aacb0306aa305298ac1f50406061a50dca1113b60d3c50d5313a6124c2a988c01d01114c3e1748029050606a41d0530d8e561c42985c05b04c14c262ed85d70e894c1e1108186a60b1b8c1cf52918eba4a42981c88d0efb21bc3be5301844e063a97fc34102b6058c047489f845e174c12e47d98cba227c3ec52fd81c60a6a1d0c3dd07414bee1ee86e307414be630e80b705214bde3a486890e054bd604d860d017a4bce4fd8beca5e316ac2f752ef8c9219142d1451789e2145a5f6c09b050115de3b0857697bf143c2868c9897b716ac20249fd8c1a026c96a828113f748743c0434b869627ec4fe8bdb06d22f7a4fec35106b22fb24fdc34b140a27ec1a989fca5db05742824403806e100a975c1ed03ee0622974c0a505014b9e33b84e4a4b316c430683ed013600dc92c481390de204a972c12900720c2c92492e3a482051a3d0c86f0f414b86330865f0e894b7e40a87a38ff61e8a96ec5930b2a1bba8fbc5dd23ed4b6e39b87330e6209641a181ff05554b663a783e6a5af0fb4201c5b108054b5604d8024a5a716bc37d8628a5a316cc306809b24fa09fc967d21d0f794b363ef8798a5970fdc2af855d087d4b260b98146a58f029413f47df91861f7a962c0f302450646138826720a106360c681ef03214b0e09b84de86470f6419152c18062100c03987738ee6203294bc3d5252d4afe0188402a57b0fdc03080fd087d4aee19391f685bb00a48fe82dd067d4ae60568476a56f068c0cf8476a56b15748ff8029033a0822959c4b5095e26a2958c7fd255f234c3ec52ad83e6081409147ad91961eb2955c15d031d1b7636f86dd0b4519362a08ba681bf185432640db81b6005406f425f845e097a954c0ad08f147de11791f6a54f186423c847500461b942d152a58b7617ea951c1970a554a8631a865c8957157c07e84aaa53f02b423d529d8dca135c29c529b8aa2087c94b856d2533)) (q (ReplayFast.packedGroup 6 0x3440ebc22303ad525e01782710b6e0c0403b8779047d5256025803100ee1dcc200520d8412518c9065493835a1bb429c549181da03bc014548f833e0674a46c08100f600a2a45c22927ad52269b883eaa90f065436b8382a90b1acc1a15401843a12c4a0041558d560554192548382a21a9c27b5481895e27b2a3fd1fd00520b4419f547d993a12bc640547b895e2a9aa3cc5110a16140451151e186b2053c3548324a2c7458c8b086c123c1458e35e86c522c551de513947597be321a7bec1c3038a3df2a39d4711792150454054718a7e151453c53518bce4d42a37c1670a114f2610c93c8939314fc4e4546d843205faa35d4691916144451154698a16143451554678d4e1b22a32c51123e1518e09a8131041151862688500a8bf06841df81d0a8bb085c1da874f06ba0f9aa2dc3dd03420822a05c0fb0c7e502aa2cc1a10741515e0d184690a75510606984130915294e529853f14954f1e9e394410051506614786432831515632580fd09595146a288bd0a8a71fcc3ff5451979a12d44c552fb87864bea9b7c21f26dd4eb636d93ac934b32644d284b11901180e4d98cc1096a3312300c6010b12180aa27c1550d5607ac3f683228f6b1ed4087544d807e0352a25c4d10a091e5e3cb81798f5205e2a24c04b04a5511e30d8290a88b33042a28ab6a887057c19d482d905a21daa20c19d03a550fe0b38506a643057428347efa6421c0a392c7ef0e4950f626887310a714afe0fb815902ae4e049e392be83cf079c088543b88c650d23d3c7a7038d50e60d38208a86f01ac08854358e4e1caca19c53b286307e4911542f82ba4a8aa16c1f90a7550ae2689246a85300dc20380bf284f1e2c40a54258ee21f5aa11c7691019281e2af84ad041210b4503542181a207629ddd3bb07d54fa61ee93e8a83f4c4c044541d9ea6099c835541b8f5220041f554198c3a488aa0bc4c109d150563b08570a827118c2b9857103da1c9c29d54119eae099c837540fa3ee1142a06c22b0ae5502e21684aca8131d7438854079ed209a47904225844a15daa02c3e90397072ca01c7af10095006072810ea7ff070480453fda782101a9fdc67d0d6d4fe60d081d4a56b033495a53f7833a067c01453f584120ccc15547b58f221ed297dc1a125f54fce39487310e214fc606193ef8c524fb63c5889aa7d71ab43a2449b8c72126a9f4c6e7073e4f9e33e8744853318e414c53e58bde4f8e3b487bea7c3201443c856ea7bf1bac1d053dd89a214e43988504a7b71b8438853d98eca1ef412053d78ebe48c29cbc3b7272d4f5639c82aaa7a715149e8c74d0ad94a8643b88a10f2221c495780e30c6a4a84464826f02210e160ca86d7070948562ae9214a79f1024240470587d21c149e6c89d0ffd4f2e2048452a6d7087c9b553c98ade4cf40bf53c781a6074a9e2c45509354f0e3af9356a7831f1c40a53bfa40215ba9dec3e727771eac0bf53b9a3fa0d029dbc15b067d4ed61f49371021d4ece37381a505be0e8a9d8c6970e154ebe204844aa61f088c98753ad833614aa9b2d36503114eae2048484a75307c40ff8188a74f056c1a053a58ba64e829d1c46309014e8602d825ea73f1d849ab539d8c82198a9cdc5d304bd4e660a8817ea72f1d3c1f45395834614ea9c9c40909d94e462ee843ca71f07e4091538d832e150c36a852aa71709d47b55389844a15ca9c3c5b3270b4d149c1c8950c514e0611081d2a6ff118c255537d835a1bb429d537b885212a29bcc429095a1ce4283537784224dd63ac83e8a6e7102424553718f2620129b7c75b07d14db634d870aa6d71d6c9b183e8a6d3021c94a9367831a4d960ad8370a6c74a642b6536181e64d029afc5bb0bfd4d76450865ca6b702b406e53598dc214ea453c807114d1e9e3d687a6a6af08ac9185355914a15ba3d5c7ab10094d4e989808ca6a318cc32e48a590f222929a7c63905354d362e9930a8f2b04443ca865ca6971b54294533b8c9e0ae2990c89d10e54c660ad818aa627015c02c8208a61f068c06881d2a5ff07ac43f47958f2a229a97ec63f09594b6601f80d52593006c04452c78b6a4cb2960c22103114afe0658028a54f18fc33152a38852141a94dc74d252315142b5528d826e1a0c173527f84664c3a16ec3df05b949c61f69270a42316a49085261845e4cea924c22f263148ee1ef92fea46f08bc989522987da4b028f1c02f24c13c66287923a97b700b496449cd86b248da46cc5af24fd0bd62d782f491af0f5494d48d58ab64c82469c3e11e3123460188bda91971b7c94848c987b64bf21aac9cd06a923161ea92d891870fb495f48bb8c264b1a45ac5532545221e1f78886915f00e4924411b807e046a451c3f9254d21ee01d928c90df08c491443eb87aa0faa14cc3db053111861f884608adb15442b6441f87de107a212c3ef08490c961ec832485370f6c14d445d87e2117242fc3d523c50f9e1ea83e687cb0f541f243e387aa0f8a404c03b080113361f984cc88430fbc210442387de108a213c3ef084d13261f984c889970fcc265452b8aa614aa24dc55709351ec640487b0900f202440347f590121fd23f7c8090fdd1f4640487d08f2b20243ca41eb90f607aa3d7c87b0f5d20be43d882e8ff721ec42f479390f61e4a3d5c87b0f5500463fd80108f8f1fec3e3478b8ff61e2a3bfc7fb0efd) (q (ReplayFast.packedGroup 6 0x13c00852f18ce204ac4488e2f8fbe0b2270fc69d079937ae0b884049abb111421e43d387a616e46a4c5b31cdd0f4e1e9951a9a63005c01080d899fb006c06c4cf5802e008406b4cef880e49b431243d3a5e2340c1e9826519de33f46984cef87a64bc4681803d04ca0bfca894ced802e008406e43d3a5e200f46f594ed19da33d46778d491a6234ec1e98d1d1ab933d667e803d29da0f741ef93fd19ea387c1e98e2f0cf20b8c1759512a7fb53b468e84e887a70c2c1e9823e99fb0404681811d19fa34b6025952499db340c1338ced1a62047467e4ced807a53b46768cef1a9234ec68e8d5d06160f4c4574d1d87ba0f7c6964ced9a06099c68e830b19d9347608e8d1c9a5b19e418882e29a3b0f7c6848d2d06220dc2676cd0304ce00f4a768241023a33b41e98d1ca5e337aca7682bb1a0633dc69f8e5b1aea00e4978951b2a664ff41e9823f04ce54c21e9c66902520fcc68183d30f7a1f143e1883f0f42220c26684cf2496051c34886930a1e1a9c0a886d50a86065c10687490d9a3c6445f804b0ff607ac3b280a10a554ff608080391a7e4ff4681553382020aec97880391a06543c73a83111c224ff6132823f0f8a1df49fe9531823a34429fec04b02e201c2978c2eb24d70c2ca874f018d7e1a426f5d26b1bd634c401e83ed1a06171c13483df1e0233f402588d11016205440692030efe1f1c3b4825300ee4a24978834d02d60bac1b98d6a9e0300f468185c704d2101c40687692a6217b26f5d26b1bd600f4681826927fa4a226f5d26b007a340c2e3826907ba0f7c1f082eb06160b8417180210cca166c33c82931bd608f41f687bd0f721834780526b857649ac175950f061635d2935cd0304d249ac94480391ae949ae69f926b1a220f84a6d55318c9e0f8408e82b4a4d71efc3b487c50efa340c2e3826907c2012c017926a85eb183417a54bf8476225644a86249a071d043978d03297d54be2e2921b8caa17b2464c075260617b23ecc6c50bdd18d604d87bd0f8a1f0490e878924ca09fc05f80250c4a18a431a874b0fb223223f0c37d0fc1484e24780072436484aa96c5c50bd954ae44c87892a195476305951caa531be49384dbb8dfe36eaa93c09b013a3764a858e52aa4b00c4203877300e9548e40b880b080d548613b8031102a20343bf876900ee0d64978551f86b20da45b0551d8c9e1892a8dc3e1055d54660268076aa2f166c3505515807a544e9fe823eaa2301340b8807684c70b8c1708595003a098aa87c3dd07be39d4a6b8df0aa1b026c05f526b80ea49ac2f6550b87ba0f84a84c61d016e0a4aa83d4c311b151969f185ec9b8728cc6579465145d340e6e18d02aa0b004c20b55038c261172a80ca3723e354046104a3389de47c4285850f146554061a8835918b153fe2888cdca9e716a417d94f2a9fb211440e53e58b5a4f949444ceb8a1a33aaa7bc779047953d62ab80eb03d5533609382f7299953ce33594f8a9831ef440b8886a96f211c3e24dcf8ee21f126e5c73703f6138429c4dc387be0f8444f4dbf80720bfc0b894cc9b7716cc12088952465358600d80d69a07340c6b04db38f7a1f143e0920f0f12499422e80bf096618926d1c5b91b4536ae04e87c50f12030a6d3c5ad1b4700f49fe82409b3f171420f4d3580ba10f2681cdc31a06373c4578d031b9e367c2db94f3007252dc17587c50f861e8444194f69a0753cc01c94b705d634d46818da70f8a1e840a48147038605c46d14da780725304a5b82eb0481368e6d383151b4534d601c94b705d634d46d585b91b661f141204db38b7200e440984069a6b52dc100873707ba1cbc0f981fb0e7a16fc34e84e11b7e48c46dd85390a0a34d40d894f49b5f4b8c1204d35808253cc01c94b705d605243cc879d0f3e20fc43387c31b5e105c69a8db30a3a15242658db78a16324a69ad4b705d611fc69a93451b9536be20484431b5e36dc27894fb8ac632baa7bc1490d261bc4a7b54f98d7a1a42a72c1b129c952fe1f094bea9ef06c41ee94f583860f346d354e387622dc26cfc66b29c6367aa79c129024e36eca768d9ea9e30f7c0a3816b06ed53be3a489cca9db0f741ef94eb826e1a0c17454e9888e539e0208416a9cb1bc41e654e387ba0f7c332866905d204dc6dd54e1a4ca188aa6fc23929bb534c05f47e18006001414087e10595536e08e82aea9b30f741f094cea9af19e417154d58136030a5f6c60d17d9534e3c287c0a9a31af45ad54cf81560a2aa66c14724824a22a65c04d0849532601c8147248208faa63c03d080152f6338812b099952ee0ba8146a96f52ec6cf94b72979531612086912987220c3e154bba97652f61ef94bd169153062d98dcaa97f198c15854bda97a0f7c5ad83711b460d4c1ab8ae2a97b52dc6cf94bb85ee3582a5bc3dd07be52daa5cc20103e60622a5bc2e30cf235841858dcea96b0f7c1f094b380b6096aa41c50f290552c61da88c4a95f0f5c36b87ba8fcf1f9c3fe54ad84364ed24d1c9a31337266c63e84b31341266e25a84af1335268e4d18c7f0962325aa55c03d29530ffc9e0823ca7cf1a049f354a79fea0c2c8a642d785ae04e433b8318a94b00e411c54a38b7e48f2a50c6970d364bbaa4fc1f1244550de2f09437089d52760fb853c893703ac24d549b810e4f4e0ae81888fdf14fc36a874d04264f4c1dc87eea933) (ReplayFast.packedGroup 6 0x4a496b880b102a483c41f87a308be55040a18147014a381c0d881c305d6379c51f8e48ab333bec0038e6d0aba156c1fd92c31c0e364401d81272b324b5a521c05d2595270e3d18142800f001c76789c31486080c0fa8edd031213c4ace8e8a8837182c28e8458800f3becacf8eff0b5e0fd41fc8ea70c160fc44e18a43040615740fa855b2586381c6c8866b024e0bec777818911b2567445488b11d16483c3dc87a10836001c0a3559d8aba157cace55a38ac6123c6534bff98022a142a08bfeab434ed4271559f9386290c101855d03ea157c2708ecf1dba06242788e8b2b3b017422184389373204420043f987f236423c3c59b09bd0fe6ace8d5900664f346f3809b0aba156c1fc89b91d9e4b0c70381271dde070406187870f3e050aa37d46f102956762ae855b07f226e476792c31c0e049c2af92b91df611fc73685b12b3700ec2039599902a1e8c528c2f7028d26e6521855b0abe29446ac92b9015a11fc23e85930aba157c76e8ded137129465288d90a8fb0dec1e753cd8ab6157c998c0b70c3a11f2994c67905cd29465288efa94a7198c4e44a5194a200cc09483f31386290c10181f51dba06242788e8b028629343cf84431022100c7364a5183823bba524c58926612816a3e8c9881d3006c06a40e781ce03a43b249f18ab2294a4e1c9f113863bbc2ac8a511dba158c75f49f193e23bba380d3cd0e0127c62ac89f10a7e27ca4f8c55b13e1270e6c889c31486281417b8e07276a3b3c9948a491d154ca67778d911386281417b8e07276a3b3c2ad9329149a3a9cac7c51d14494ed62ae855b2af94ca652184e50ab21024529ca331db929362ae855b0abe10dc21c8593003611f2524c4f11db928fe1c383c6943b15045184a0d84ce52524e1ca0d1385285e093866b0b6e00e40a38a13a6521a4a506c7350e5a1c4418a870a938f07d40fe855b149615044e383c503a9270e50687350e5a1c2c7778559141a3bfc7158a1712be284c527495f8ab2156c4e181f503fa157c29f8a53147e28e43a981d303aa02ec06883a512be2874258821d01ca4ed250bc55b141a3bfc7158a4b14271b0476e4a0d9dde15642ad958f140a283434e89c39386284c52485451499284e2a0854314a12836ac78a051c563bbc0fa81fd03aa080c39d855b078a0c4c19f8a13141a285c1a98a4a942715642ad8a131432283c1a98a4e942714fc50e8a1306a6294a502ca430ab2280c502850b1db9563e71582ff1b2126e62788e8a853303ac14c49b78d3a1c2a4dac55d0abe26dc4da8ccf2b1e12c44dc5597a5be050aacac5152b132144406499d8ab2157c2ae899d190e12c463c4a43ab12290aac9c55d135615742af95910962328aac8c5590aba32ba521ca430ab215746578a432b2215742af8ebf095e328aac8c55d1961563e2ae820703ea048c0438c88ab1b1d64319821b09664d769ae83eaab17229432e4a43ab16290a4dac2070aba07d42af84af096a31e4ac689b4936f081c2ac855d03ea157c6668ce50966321c4db958d810e048aac5cebf0ab215742af958b199a33942598c87136e021c9e5558b9d7e3bbc2b18edc948b15642ae855b0abe337466f84af1995290e2ac855d0abe28ec5219589148a12bc75f55898e7e1cb4331535da6ba200aac3c21f0eb61b5429f83b5296256169e68702ab0753dc03c54758ab215742889474ab0311240474c098a1e3022179c2f3029155fe3d18148aafb0fec961557b863e0b22abcc30b047d55de6a293271a6d55d602e8438aae72ebc5d4853f174d1c163a786d50e0955c6305956f8b6233ba337c66f0dae0b2a9c8c067272151ee1e09304939351ec54f49c3938627244e252818eba4a02ab6c1270cd60bec0a392cd0595508ea1185eca71f07b49c7556b8b5253e2ab4c37b0521211e3d08847028e143c266556780aa0942ab2c5d32a85558e14e825eaac322043f983829b6702743058db2aabf174421d555d82921e7c3c3555b8b360a42aacc7330a69555e39c8662aaab1af42895553860a06fc92255518b26097aaa7c61d08f555362d3952f27c74f8c11e554b813a02faaa4c6550c49551e04e860b08b9133e26794fd110d550e1938260a9e3171ca2454db8b8a17baa37c7a3028d482697193449ccb1ad4a374ded886e10fc02e84528fef0274305920908b90ef612083bd0fee1f026b3c12b05e20b2caa182409a2334441e98da305d6359a6b5c5b9007a09026b3c5b9007a101c40a87c71bda35ac6b34ded85ee37b26a4c3df06e134461e98d3f1be2340c6ba8d110642384417b80391cca35241204e659be235d409382f700721f143d094f09a23340c1f08e6504ce536c6884e6585ee00e472f95471c6608e409387c50f4205240e18e64aa8f00e417b81272a8a39d41ef8d49047e1f143d0814702ea2d2418a8e10aa8b16dc335823f0592550e3ef87bca80b0844a0254e58f8a1f0c3d08883029253943495541825655026b5c5b9007a0f7c12082eb05da0dc46b54ded8b7200f41ef8407102a1f1c12082ff06e237b2aa0c671099d1edea7a887e849b340c1ee83e1049a092c3db87650c0a0254149553f87ba54f65a58b4d075229a2a9dc17300ed54e61d58b4c9877201c4604a93987630f42a08a92aa6f220c44b55358eaa1b24a99c8c1100e0faaa98c75507d5544e1db8b7ea7fb06c41e3409f813e)))) (q (q (ReplayFast.packedGroup 6 0xbac2c185c30aba157c46893272596509c24b8da9008e00743bb8e070eca0b9c04d83871b3923466d88565864e0b9400e9542892f171c2e293b529a204a48f18173005a1f8c17585830b8615742af93272596509c6d48047003a1ddc3bf876505ce20541c388d11b3a125c05292b90ac9291e2ae855f2a51280618087e38b8a171c3f18d58938f0104694486183861bf4430495f84ea08fa471c31f064e37d409382c88fc717142e387e319f6238c523849691c728042e285c70fc633ec35e8eef11c6170c68b855b149615645278ce7138e257a68bc20303ea06241b6959d261636c2500c7e311c617142e385c31a2e369c0b98a0109d2505cace932f9b62392602d95429b4f17842c34a478d7a15e42c08a469a2f15742ad85e107f64b0c2c38a018b8a171c3f18cfb0d7a15e42c0869111521f7c2e18173282e280424b959d1b6237d498581272af5280635e85790b024cba3f1c5c50b8e15e42c085c30aba156c3f194d107f64b0c27086771c92125c26f803b024a007420384052596202c0b98db11a2e37d43ef95768fc755043f1816b14022d6a3f1cda70fc6171c2e294170af217840178275047e1f143d0877d00ee002cacf47e391c617142e385810b861784ace8db12616016caa1831f1bea04ac16487e30f42567e2c395998072051aaa0cda711c617142e385790b02170c18883151c9200e40949541028e1e643cf87df0f8608fc13a94172b3a36c46fa9577aaf64c2aaa0c03902d605cca0b959d008236c471b805b2aa64cb6044811d1c0d369e6d3849691c717844718586948f00f499648e38b8e17146d28d590d8a080c2ae81f50ab6157c0ba818b11c6291c094812729a24b0ca94cdf5264e3682523c20303ea062c2e285c71ab236940ba86c50ab215745238a2b0af2101424b8409146553462ae855f1b7a4c9c7405427a596011c03b54178aba157c68b93271a093bbe2e285c729a2356270ac32706e136962ae855f1c2a4c9c6d24e078aba157cabb4d7d81560a3a604ceb51c0e3a12501c11d011128062ac855d140230245014a018a16144450045878b0e3652699c32705c5161e00385ad1dba34cc77794271b36161c6be92b91af2363401e95288b0f509c00385ad1b023bbc7248d9b282e0fc42c387690caa17a435e8d86a84f3bbca1354fb8ab6157c056847c9ddf182c3068eef1af9509e00385ad29f6360c27094271af153fe14e82aea9f73b7469980070e7e1cb42ac855b29f635e46c692b91afa14743318d810caa33a42b18d86a573156c2af847f257153ee2d69427807a36043b6c76d080d505e2ae855b0cd219ac6c1957d1ad14efe2af8ed11d623a64740865518ff123c63f533f8642093a988c35d249705ec3d583e6a3c7171c2e28d589df706c477d4f198cd21a4276ecedd1b293bfe02591e29dbb001c05d873f0e5a07d40fe8d811b1a074c32a86631dba29f277dc5590ab6150ca388bc29ddf4f346b24edd8ab2156c5e5854117893b3e247887a9d7f171c025826f04a11dbe2d6876e9d4f16b411e4e93959e3a2e10f875b07d64a649924e6da84e101a728c40918fd39262ae855f0b8e17146b193271af538ae55485411931381e2ad855f091e31ea6f3c55d0ab6142c6428409195936466c886bf0d7a38926c8cee90d8a38c2640cd192b3a39ea2b2c55d0abe171c2e28db5264e39ea291c4c5083a1d92290c4b101ca08749df8110892f15742af85c70b8a36b49938e50892b15642ae854f0ab6157c6408c991926322c24b84950ace1594291852109ea13cc97f4d598aba157c6e093271d0934a602d808e99f715742af8dd3264e3a4a675c55d191610246594ce78aba157c2e385c5184737149938e86965716b493e4a45802e4c42509c8150f16030a4f8d4d5284e4b5a003c0071db9115e2ac855d05e7321c04fc4af1911001e777800708ae143c50988150f4627c4736855d0ab63644272803b02ea0fec9618e2b1c0e049c04f8e4903860bca04fc09f000e0c54522813d16b5291609389f11cda00ec17b814888af284c22b880a942727c473683ff0b623bea22bc55b13e213942ae809f0cee137c0108d9107f64b0c70381271cda00ec1f682030ab21cec2af8ebf0ac633346438cdd08924c9c6f68dc90686164c611847d1d4e115c3b28249165527c604f80070e7e1cb42708eef1d9e3b746c881731a52567474584f113e2284c23f8ea70cc63afc28e8a44942727c4204809f09c23b3c76e80071b2205cc694959d1d1613c4777855d03ea07f46ac81d303822a824f8c09f09c23b3c76e80071b2205cc694959d1d1613c477785590aba53ec75f487b80aa172c21148618cd2284c925409f813e39b4003816b0ab23b7443089f108122f7a430ceff1dba1cb439a85590aba3bbc75f8efb0e16158c37c8ce68feb10244d4409f813e00ec6c8409f87fa505c04f466f84321d4c2b58529939e1b321c2c0510ec9027e6758eff0b6a101c408888310161f7c40a800719f615742a7855b1d9e0fec9618e071b2219ac3d185b507da0bec43d81270d261a4410681970cde0b2c16485430a520ec40a7885d10c21fa43fa87b123c2027c1c24ceb800e15642ae855b1dba379c6758ce09bcf15642ae855b0a1e53fa51fc151043214343a6933f0ad50fe61b58f18800f36440038e6d1dde566476783f91d4e147477d860b0076) (q (ReplayFast.packedGroup 6 0x195477149d5892e10642ac85e113aa11245ef49d5892e10642ac855d0bc227542248c8693ab15742f0851119161064224444f91c6125c2d5803b080e20543e387a30832178422789d51a2a13942ae855b07f64b0c6878d231c020bdc4af4d0f8ab619dc2ae84df024a0fec961855902ea05cc6858d0705ee05240e18bdf1a1e0c545f84d1593aa3b640b98d2493ab07d41018189092e10642f0844f11c616ac01d8407102a1e8c2ac855b144a289c4ea81f5040606242ac8a270aba288ca348ed893ab15742ad854109ca050c33b812509bd238e24b8419040615642ae81f50bc2398c6d388e31a2a113c0c48173144651a451348e39b4e15742ad88e31cba19dc26f8017092a016c24b84190bc2165c69b89d51a860474224808c93ab00e409289d49a6f125402d8497083217840b5958091c7369c7318497083215742f084f1025216b401c859711c6554c71a8d3702ea384c18a844917e134de094803913ab482473948e3892a016c6a189d511c6125c20c85e10891345e33c86a09a0b00e4921823e99f70bfc5644cf185ee341a424c849116d33ae17f823e96b300fc5ac4ce7862a0de25acc05b1405125624a8dc094a70e1c1e749db8e7e1cb42ac855f0812294c55244958bc2276c5ac8dad092a161a5acc5e10b0e2d646e24ce58286145c3618197042607ac3ba887f10e212442b64b59807a125c2d58407102a1e8c405881713b6063c2ac855d03ea07f42ad8b59190a321c21285410016011c0268c6d1542050c68281d301a603440b5808a96b3125c2d589db0ab215742ad84f11b7a0fec9618da1024e2f7cacd49db892e10642f089db08912b06010801701a9293e000840693b737145278db513b6125a527c5e1092e10645608d37149e3b72560d2b90891293e24b84190bc211246e2855903ea07f495c8d3703a607045238db8949705cc4e04a478ac6102455944958ab215740fa81fd0ab6371424a8db5257234dc0e981c115422a94551850b1c55125624b8cf10aba07d40fe8dc5092a374c52384e11a6e074c6de81c109e22a8224ac6bd0929291e95c8db50aba156c6e289db09c236f4278851d1909276e2ac855f1b72123c2b18409194d275601f80411a85218645792cf1175165e175830b05fe0bdc2cb8dd31c623854706459785ee0bfc175859710c236b47098e151be5218624b82f705fe21846f793b51c4213c47138e2d0e7e1cb42ac855d0bc2387433185630caa3392430c49705ee0c14175873503fa13844ea867910c236a402d832705c6096c14e83a093ab15642ae81f503fa38146fe84f113aa37dc95c81d31a72070456085631bf527562ae855b0abe1474665848f1bf5218627084970ab215742ad8861064e36f46e284f113aa4ae46da851d19d6379c66e49d59b8a15740fa81fd03a634dc0e08aa108122aba430c679008200e42ad855f05ca0b8c010801d06f60e1c43092b908ee11f42048593011a550c0808dc51b3a34dc6e681c125e9218627084970aba156c2af8e151b7a37146da84f10a3a332c2478db88fc7102406c459785ee0bfc1758e251b8238547004583805a5442184c30910c1125e2f085871ab2125ca0b817304ea07d410181890ab215744ec89d50a16276a24bc5971cfe165c2c1818f0bc2292c24b8e370b5a1f8c17583150b0e369401c827328ca08fa3f1c5971b62292c39f872d0bc2198c6d385590abe2d645e58bb505ee0bfc2588a471b4a2e744c48327010e0dba24bca4f1c0e125c2ca85e10b5a1f8a527c597092e164ca7d8e7b0b5a3a3c93d889b0f8e369c01c83050481292e2cb86551d1d1f8e76e87e3148700e4aa947e38aba156c092812909be53422cbc55f0aba4c9cace8dad0bc2161c2d5803b080e20543d1805d092e165c2ca855b0fc64b0c26f8a471b8a005c09282f7028e05240b581c126591f8e2af855d264e063cace8dad1ab217842c385ab0076101c40687691b72203c9328835101620fca6881290fc604046e686552a9217a425f85850a1613323f1c5e10b0e157c2ae93272b3a36b42d5803b080e36e4407926514864f343f14a438e7e081c15582ae8fc736d493d8dcc8b07125c2cb8cfb0b0615742ad86690cd653449618a468b0717842c38cfb061616a46ac94f911661f1c2f088af0b0d125e5218db10bc2160c24b85868b0717842c38583148e4ed4a6887e31b4a00e413985ad047e1f143d08d59145704a4a5d4583948636c402d82030e760aec2c1833f04c123463ef87b905961814ab44583948636c498593a11b4e16b417b8583052a36c402d829d1bb623447038a01807e238e08e808c91a300e446845839b4e00e417b85ad052a36c42c18e07053a376c468c09b04821ef490e87df04fe16144714583807e0bdc6d8805b0ab2178473f811d01120db46ac84491d0e158c2048c00831f17842e185c70b8a063ca0b8a430b06161a3f1ca43265d160e2e385c5031e505c3f185c31b62125e17b82ff148e39246d2418f84ea171c2e2818f148e1f8c2f082f70b0d063e8f1806b0fc60bac2e285c70b86080c2ae81f50abe178424b8da5031e05dc50086c5145633ec33c8583264e113c2048a368b07080c39d8db106824b2c00e82e4892f478c03585c50b8e080c0fa8da702e6062424b8cfb0d7a276a24bcda70fc619e418285c70b8a4ed4a688da70252478c0b9802d0fc6) (ReplayFast.packedGroup 6 0x56ae00995a4ab53073406a481fa4da4b5a3e5c7cb103e4a1aad3c32d04c14f8610f93e0ab4b02a40e680dcaaa70054aa947e7a3c21f9c1f355a3871a0a42992d3252532217a9f0c75b27c2217a981d30300e9477635f91dcab3f518c26f559b8a5215baac8cadb1396143456b40c58d521b32060c0c500060302ac0c44500ba557a5dac4b11769273e4e7856eaaf706841cf4b7faaf60ed41d38b7eaaf72dc41d78b90aaef2b3c57083ab159955a605580d8aac72ebc5ba83ab1705554e00d808aaa9304bc1725545807e0362aa0c1d714a954be0a893c8aa53017421d55118cd653e609382caa9eb508c20354f1801e030aa74c127244d53465708a55076e2b3aa66c01b051d52fe2c68589064e550c00e82e8a97b16cca5f4d678ce2359a904c035241137ae2d58deaa89f1554a2754bb8c2a4d2216ec59f05b949c62d892709e0316a47805487806a553290dc5a7243551e617c9544a8d300e4a664dbf84ee36fa98cc36d26314afe0f792bea46f52d491b4cf3842633ca4afc5ad12bd50fe08e944ca87300d411e4ceb807233aa99bc5ab266d4a061ee9280a84f00dc20354178b4e54ba93dc5a724f54e5e1ed94f48edf00bc3b751f984de53c26e4c3b1290d24d6108939691a71bac469440387da100a42fc75b10bd24ce07992fc91db156c8fc48eb892a3722474c8eb11d224cc1d488ec91d30eac1db88e891d724bc49a83b111d54efe119823107920f440d083a2a6b716ac461532f808611fc9ad532d962e12c458e52f58136485a965c5b5080d4b0e23380f70951490e35a943ea3c717342e787449ddf174cab14edd8b7a53a273dc5bd24790c8e3548322905b15b4416849c9c93323c4cf84b118f539060d185389c6f11f42404e2d80ca10e2713c61508f9381e2ea843a9bcf0184104449981ca12c424c4ddb860a0bc47f34dd3844603bc10446358c1a18d26dacf2f1e1a4b447b54db1824e3412128c5c704a136966d282f7061643ca6d2d02b05f23f926cecd9d220a0c2c7f44d9d85f20bdc81d4d599a0609a41328e289a874f9c1734d398abe03cc1044d0f842e05ea679c5410ad5254e108821b042e254a519ca33195e144451745978a16165a674c6430b45235e3ad88d699cb0394259863309393026055829094971cac399870a9447089c46a948d0ab650e24edc22301a24b12471c2130391165e3a994668a4721f4403929688af123c654444f8ab2156c6478aa30a8a3252073c49707de07d40fe855b0abe178407384e1089e115c6a98ec91dba00cc0e98ed90382165c4df88e31d3e11dc04a80c315622ab4291878091c7147455845978bc23b7476c81c10bc2276c75a445781ce138422b8ecb0bc2125c2788587025217842c380e7089e115c47183fd092a3554511805b0082165c525816b0812023a525c03324123bca511c2030aba07d40c48d2502e6102451148e3ab2215742af8ca30e7e1cb475c84af0cc632c222bc497089e039c2ac855d03ea07f422b84f111c6074c4df8caf148f15742ad8541195926fe2ae8aae91c713c42ae81f503fa26fc0e988e2937f13c42ac855d0ab610246428541190d238e2048aa088af113c07384e10b7e12542ac81f503fa17846a68edd0382074c47189bf00b60104523816b08ae023a523c44f0bc2039c2708d4d1dba070401983fd092a343c3cf87c30b2e4d1476849bf840607d40c48d1f02e610244df48e38382080c0fa88e30312292c68f48e38ab2539c22bca471d61113e07384e1092e15642af85e12572113c22b94a31812238c74c95a31d6128e629f8a3891c71384a518c090b0e4ae42ae855b09e233a44718ce51d2d33a6101855d03ea06246748d1902e628ba674c55d0ab6339628e8cac98133b2c278841908a23ae4471c11d2b25115e95c873f0e5a15742af85e10cc6115c75c8ecb1d463bcc32a848f09e2333a22bc8e308121cfc39685e10cc610642ae855f277e13c428e8c7908ae3a5a471c55d0ab6238c27889d588123212471c73f0e5a178433185590ab63b4475886550ac633a2227c0e71db24ae474f84e11d92147424b841911c6113c75a48e3a5723a7c2048c08889f156c2af848f1949039e2f080e70b0d04ee27894bc81cf238c2d58497092a10642f0803b080e20543d187c713aa356422480e7276a19e422781250252343c09d928904e63884193851786220b92227d3b50b5600ec203880d0ed2204442a8495092e10640c7840505d6113c28b85190bd23ac42af86d9895e2e52227d3b5040615640fa873b1a85039e24b84190bc2356422489d5089e238c2d5803b080e204442a88150f46202c36c84050db2125402d849705ee039c6fd46d9824a322c69b40e799e620fc40b83ef031e15742a7855b028634e46fe84f10a2e107c2128515190a133435c80e700a6158c36c8ce49a73322c70280170382023408e8d389ab3275447185ab1ab234547004d5993aa125447185ab276a3b24094840505d60bfc70a8e249a8738540c59479144d34de09481271bf93456093959a9a1f052c0a182eb024a049c6458dfd0cf20b9417f83271c41322e2ae855b17bf19dc26f49d5892a113c24b84190aba156c2f0816b13aa19dc26f801700b656024eac44f11c616ac01d8407101a1da424a89d51d9204a45ef816b031e17a42f6836b1c4a2d646738d532aa639025efc9d51d6a))) (q (ReplayFast.packedGroup 6 0xc403c52c780764b1aa6fc09b29bd5ae62d9823ea7df183404d93ef017d59c6b5c8b80938b2714b38558b8eae562ab5ed2af05315aee1138c3f030d5ae653883a916e55ade0ca9404ad6b45b48bc91892316521c7d551e9a3d2443ab3dcbad0a2227aab38d67b2ce15ace1d48b748d971d5436583eaad631cac9ab4c498d4e57025bdcb7b14f9310e6238c4318915abe2d695daad5b150449c56ab8eb20faab54c5b929555a9e2578c6aad4b0d4c1b48a08988712bc6215299843e1d6c2b7929926dd5a8eb518a7aa6eb118c25448a78eb21964453937496f70ea45bd56a387522de2b50c0c9019e47f2b22d31d2c8a4c1261fc1ef03fe048a61ec511143d2b0e5cd851113d12716b3d821704222712547cac307560edc5474ac3987a0ea45614ac5826e13a2548cac507560edc5484ac5958a0ea461f569f84525a763959230ac6b1b3cb1a49cf8ea6142c4e78596ad37068c9c056998962310a365cc3b0d955a5e61d95b882f301ac0bc569580aa094a948c7490a224a42633c3630a221eb23f5c75518cd1f6e3ed87eaad271c5ca355691807e035ab47cc3b28cd5a36182902a92cb085c1068964ad17452435e914cad1345148e186bf237d43167f682f7218915b610f856e8217042c2b6559b8ea61a9c285959aac6f1aa41a995c0884f015421355f7807e022aa7bd4f700ed56fe39c963719d14ec694684e49ac3004c6b050ff8e661cac9d84c678e92319a510ca21144d40d63a0873f0e720d0c10495bf0e821cfc09795f6985740d417b90fe87cf1d541f34a99953230ac1d88c66ad0f15046294c35986a2ae41d58a8c986b582c1d48c34a88b51146644a8b87562a2ab42c5d5087d1aae2aa86aaad0719e4172568181e612a2294c5290ad531963a9875518c957063aa95c0acff03bc034525b805e496aae1c7552b8559f601792070471309635386a9184959ee10f8213043226f2609c6a7182559e65fc8bf50a7e2fcab3bc1c12bb959d6abe84e6ace7490ca35547781de058c03441c7827a071a3f2c7e50ffd51aea3594768e2f58bc38b56719432083454c565b8cf2596ab37c35f183d2f5e2858bd6ac97142c63655258d36292aa01c5b12a49071e10883b32c96500c0e341cb84220ecc0e5964aacdb185423c566b8152029c104532da65a25c2b34c04301a949ce3a0873f2cae5884939566782660e24170566580c210eab31c3cd062d598630b828e993b02cc1044c89993a142c644565f87f60fd4271565d8026006c06e565bac5a13a2b00c69d2c0159660fc83a2acaf185c1465655909a2012510c4af144155ee1df957a9417142c505557b85aa55ea191c14f0d520c8a294c6a70a5137b66f68448922b245448985a2aca74bec5665651848a0552b27c3a7159959362e685fcac9708441d983e6ac530db4b14564986ba2d6ab23c33f067a058c12f564583520a3a3d6c74d027a15143d6563d8e661ce416d963d0685590e45c8596ac83134c28248738e9221cab1fc1f7246921ce1098872a67b4cf42b5563d83ee0e8ab1dc4d708c614d2aecc1a1077e0b3c1cf52f78d3a292a440c22f04660cf2439c3b911011eb6106856b10ea21cc3d487ad2bb205ea440c5450d124bdc2b5485b90b62202b1cc5cd0bf558de214962499d3191c6745635ac5e168a925c35d249558ce1dc8a6ea497085c09e83b3249558c65c7850b170d58be1fd83f70a0158b611983fb0d06168a46fc8dd11be168a493c925124e168a490c91f1242168ab15c353018958a616993b6ac4f01941a14717a3fe141a367c4d325d91b2e36787170d9558962698500ac4708a42bb52f790ea21cc45c889d0d921c6c97b5621815e0a3a3d2c7a528d9587e0a893bcac3b58741b4835f13c158764f383631699586e0948d04ac330edc53d46ab8dae1aaab0bc7530add58561679256ac27059c1a15611848a2732996c5612659260e25a84af13051e9e0a887a6ac1f01742544725815206ba355c3d90d561c940aa560d83da14e2b05c545076e4c92b04c2cf28f5581e0fb8342a6c71d6c9b1885e8f4f04f43d356058d4e13e2b01c7570add1e9e10687a702f558061e2870eabff17149f25303809a4c0ca9655fd8d520d6436655fb881a170634f85c0ab0700bcac155f98d3e10442e055f782660822213c5cb084d57d6288875302fe48e436455f382ce0d023b3c7670f7957c600e808aabdf0f0c38855eda9c21f02af5c891113648743e392190479042e900810aaacf172cab355e983de48c2ad6d5ad177d579e81782f721f1579609995beabc708441db88c4abc3216c3ff55df895e2b6aaedc0352bb65432aeec0350182576ea69823c83bb0e1c18c4181807208f20bec18103ba05f2aecc1e30391575e1858da2abab287c620836918e9574e3aa93bcaba30efc06e55cf80c609829dec2172779573605495a8ab974a341a155c9998a142c65855c7835a0e8a3b9c06704bd01e63b98078ab4f018cad355c58b8e3afc38ac7150bd91f9e3aa82170fcd570e10b95c187ce30ec36655bf87120b9aaddc2190a221aa40a787532b7556f626884e2ab7715bc43a83238f521fa445c832302f60bec36455b98e921a2436455b78a222f2aadac28f2b67005400d808eab63016c02c8342ab5f1d4c10c85110add03a600980e893df27cc28589eeab5b14442878bba977f27dc5e6850d177d) (q (ReplayFast.packedGroup 6 0x202ca90920328914d8e10f9362aa9f266463884b118d50fe610a806f07f134e605b954e89fb13f469c578380ce5e0aa4fd49f0ae55e1e1148572af0b1cac25657838bba10eabc0d2cf04815dfe5d08b4f0d122e7abbec6b10a0d511e1c79446aef7164c2c585feaef34f9c17154c58b6e531233fc67f0cf61d12bbbd4c72c7612dabbac5d304c15a3e25f963b906e203a339c6750ce61d129a7c21b0eaa5a3c1f54e258dca58ea711c6e307451eae075934e8ca738947118208899f1d6c10f83eb100222e435386cd100a21e42b781510f560da4353875b043e15441ea84af0ca63a2c1f588010ffa1ea442587bb1a1e54cca41866d0a3e04a402684ce8f570da43d5560586ca581232dc6330966196abb6c21b2ed95dce353850f0d995dc621492a32a9707fc256523faa9648fcaa3576f843601bcbb6d4890221581603787aba8da1eac94b553382a2143cb024a078eae281a2cbc75306be54cc2cb51ed88525152503c21d096a15ba293c369252d13de31c83db0aa6200440287fd10964e5c3dd852709ed23b63ae863f1266281c47691ed0cc6122c2e885bd0bfd47b631f875d0cc603cc4768933140e18fc911875d0ba24d7c11181d30e161b7c8f6576986162d42476c11d140e03cc31f92231266157c111812313b623b42af863f2ede1d743318e7b2ed923b639e85d92ee247b494f82092ed223b2bb8c75d0b1617fc3314a0781e624cc1fb863f2446157c3ae939f044610a421586630bee111422082ad0ee6048c4ed80c7019a5db4bb797710b36167435b91fd140d5dc68f6929f041223b433d920d11de1adc198815b12425bacb68576f8eba232c3a286e1253d5db605d8d10aed7433417c915aaed313f4032843caecf2e041b38b9eaecb17643a25763a5d6074abb0c22f05555d7e97c82aaaebb4f541a14bdf89da2f7c272575b84360fa2bacd489021d5d5e01c823f248349040a0459f84361b2a16bc59f0b420b5c014406180c2129abaacb4f17020ed45d0575387f61392ba8c08d00ae0174256574f85220aaa030c43d00c2488aa9ccb4b2a722d72ba6c05d01195b561b396d4ae971ccc3938662ae9317d42fb86dcab97059c92192470ee6572aba3c69d0e251f760ad837889370a6424d882f0fb95ce607380069b9f174c02d844700824c2c694808d02b6052e113818a828b052c00281449667373c11c4a598756296257bc3f72e712a6652d8b0507622bda547ca8f1531298e599854314c55d16113948f03a15d0e0ae818aae8300b420357078b56509a3f5c7530fd5259610a8964ac831ab4b204c658ea23192b12c6ad2c49257e017895eac5316cca1c56038d5e58a2abdc6e72af51b3e35686ceabe71ad4af947738bba1dcaa2bc6e928ad50de32a9436a41b0fdc90648478252211a9fac3e127e92bce325863f05610d5e579960306ae3162b01c34f06ce30821abc3571821562eac59602983f5c1c60f835706ce303ab9fd15704d2416a60fcc1f069e312aaeec26515a132462f38aa7992e32442a08aa6ab5b3eec8119179037e57725dfc27304ca42124f7cbbf2b5a27bab9cc5d50b455baeb75973f2e723162b9fc36706d62852b9ed14904d2415a2b5c7530ad55cee0d19498a9bf00d413494dea0bb4174134915cae730d9451b5737802e0074047564bac9631d2b9ac5a31243237c490850d12355cce5d18ba9095e2eaa3e6c2790f9a200223ac61508e95ace5c196b314e55cc61348fbea0df41bc1349194ae5f1a7418d564bac9631c2b96c019003e023ab95d1672e425c42703c05d1c0d5ca683c8269237d5c9e0c18208ae4b41e47dd90bf237e16b413495daae4710a49215721a31209a4834571fa0ce09a48be571d8a823112b8dc17f0f560f8ab8cc05b2dc55c5e0fb8538ae2b02d4b89c531035d5c462dc9514abbf577c56e570fa32e09a48385063a0c609a48b4425580aa0952b86d07304d2468ab85cadb1396144456f4f259e4a09d413390888baf175c12e5709a0d2099c7a8570795fe2c4c1a98af08db32e7436c8b9aa40f16b40269206ae0b0c441a15703959e2b7c1a98aca95e72c84580835315e55c0656789cb06d22b7a794d70104e2099479457019e8a099c83056ff9ee209a479156fda5a23cc2b7dd07f04ce3daab7ccf7304ce421ab7bd6f5163d577eaef8ad4adeb2c742578b1693f74b544fd92f4ade72c2458784af16215a8eb518b8aad4f07045384a21944228a2a81d6a718e53dd6052950296f72dec5c64f259e4a09a47ba56f194fa12bc53a56efa3f64c02793cf2706ed5bb658c850d13a55bae4e98b2106d22c02b74c6bd17595b9e1b3835716c15b9618e8f27864e0c6a3bcc02f00e61de41204f1dadca3c7413982651e4d3c7678e8f42adcb09c413a826720bd46ae2d685b30b7246aab71c5d704bd5b862eb82a504bd3c761348f1cadbf09a49f256c384ce5b0ab6ec66b0d255b6e3348692adb35b647aa82691e3d5b66133827520d95b5e411845cad83099cb6056d58bce1b2ab69c5ad1dfd5b467a0826720b55ade1d496b6ad9f3d941339078ad9b2c4cb65cb0f0a162c2ab64d6cb04e25b22b65d05704ce3cfab62c377061e584a321c643253e5a02a03d6c5280d5b261328f20987b30f463a56c796262c3c28889d0ad8b09d4133907cad87012c90356c180965afe2d99207805e481c11f40799186) (ReplayFast.packedGroup 6 0x332c730c42b0c8e12b272ace4f097a398472a85710ae61ca439581ef07f6155c2a98555190a31ec49c84d30a0e488c2198de89cc307c42b94e558aa631ba727c5530aa2323c2a88553129e155c66a855519ba0fec25e85a52b7e391e25681ff196e5df495187390d5a129c6f4c4650b4537960ff85089b27129c25487332859362e29a85370e6650c2374cdb326891b9637286e90b45356e31f92229aa316dc37e83072db534ae07984ac9a4353f42104cf78aaa15446434cd18f8e58a2429c73909421422419c5cf0d5a168a3fbc29d0ee5118632c84610caa155c2a88d211dae1964a8c84618cb211842d487f71ce1118677088330cb2155c2a9855119ee213c429920f106e219c25c810119a2356c021847f1d523bc423085491bd206c40494cd18aa6154477885490382364a5e4c0fb005121962ab855519a120f641b881a90673b8441984bd0cb215542a886bd0a26213c40b8d9f1d1a20f469588578886539a41ec6590aaa154435e851310ae1f1c77e8d92906739c432c85a90fef364c01d8ef51dc111862ab8553014a184c23045a58aae154c2aa855119ba10a466a454b86063c0222cc4592f36151a25ecbc90cb2152c41e85a50fee219432a8de51aa220cc02185570aa23a840568d8b0f8a20ec93a84bc9b17257c1858d8a9bcb155c2a88459096e355e41a88249aa319542ab85510df212dc41a883b11262234310857f04ea486a419c6550aae154423f84b7106620e4907886908b2151c750483d8a9619645e488650caa155c2a8883d1a4312dc41c885519ed20f62de87f710ca19546908d510aae154425b883d1066110c40b8d9f1d0535462ab855108fe12dc74e8833241e11626a5c05d0886023a432c7f71dc233dc4278857102e1f1c6cf8e8d1b26010c185895f1a560474432483d8aae1544bcc47f78fee154c2aa840d082220f441f8ead1a9631b42688c6e907b15542a8884f2aaa35423fbc5a50fee155c2a8883d0f7a1f1440b883b1b3e12e47468101020a34ac6a0c04110cb110cba6483d8b4a1fdc2d2927d0616364a3fbc5570aa2195425b883d106a20ec3e38893111a4d14312857b0afe1a242f4454b979216f42d2865910ca355c208854b1dda10346c781c11539152e77c8eed036200d42ab85530aa21be43fb854b1d4a21b43c587c729aa4d1c6f28e4725f20f0c5d74865979216f477c85a50cb2219423f8eed1d4a1be422c920f112248ca432cbc9008616f477c86590aa615446a081b11dda1be4432854b012a02b44318ea51aef483c22f48658aae154c2a886f90a96219441a9275097135065e480430b7a3be42ab85530aa2037404a80ad1d4a182c2308825106a35dc25c4d13885224ca67bc5550aa255525e4cee70cb2399cbbb8e6b1ce22f246a08cf71ce21be42d285570aa215ec314864f0afe344c78184b89a27155c2aa81051a2618042228e4f083e151c433881a97933b9c32c8e711cce1be42ab85530aa22f2472a848108b220a44128869106a152c25c81b11aef040406d4bc9815a3b9c32c8e611792344a67bd78b11312f2608e803f1cce39c437c8cf70b22163c2a9854f0aa249dc5e4944d2b52046c0d893130a9635dc014886d00720c2c092957eaf1721ac2a34bc98aae154c2a88713179e2ee4a098bc89cc319647738e671ce215542a88e610a8e2194428851502e635dabbbcee70cb2399ca8c8e70ab1302b406c55198aae154432a84b71e0720e443485469deb15542a886bd1dea101a77ec30b12bd3bd6ac485129dcf3b9c99d97769dcf04042d285570aa212e4b1d83fe9d5b19a42a9855509913a4602d8eee8a8f154c2a885469cef02b401445478df2151a6e8c515009a213c40b84209b3315542a881730a2a5e7441f884e9abf215440e4d2f814e02b491146598cb239dc6cc978b1a5e374477e8ee7106620e440b920f1d223bd46af4e919b3e3a4478184591d5a11fc13a85570aaa2c1c58b8429163111662ab85530c161162773cdd12f1a3bf26e8c6591cee16f46cc978b1a5e00b42ab85512f1e208440d877f106e12dc3278601263e11046e88ee71d2205cc1339518af1f5e2c69786591cee155c2aa97950cb239dc2de85551e2217fc6e885d1250e3a42bc5c6591cee15542a880412f1620cc41c881710aa5e3cbd28efd088e5e42bd2d78b1066205cbc7883910aa196473b80410aaa15446cf8e9108865e46bc8808e9b3f155c2aa8d9eaf3f0104223808caf17196473b85570aa212dc327978d1dfa1f4622386008cb336642ab85550aa25e7cbd28ee71012202c40a8811101a205c3e38855106a145428984b7097205ac0b9978b1a5e5e3c08087230e421c642aa85e1088a1b1c0448e91118222f401f92870fa222846af865904f258a2bd2cd991dce15542a8880902ea5652bd1c8550a295e7ebcf8ee6af4309cc675579f9b32155c2aa8551101220444068855106a145425c816b02e604040488d2eaf175e2c77e520ba4165e7277ac5530aa221a477a81c10a915e762a985550252132abcdd20f10c55e562209794af1b155c2a8978caf3331cc6358c712f2f1d8495357959d225e4e0268420af2305ac28a8ee6af1f155c2aa804700ba108474857778aae1544bbb578d896e5e2e32a8f029a5b099c6964199a43a028c14081990ec95e2633882c8aa4301ec980445f8c16117aa24c5c70096))))) (q (q (q (ReplayFast.packedGroup 6 0x214e08e82b88e4304a409387208f6b001c13497391dee1d9c6c6830b298a1af476c47678cd619a4390ce05276a3b2a06bc47f0086035a38ec1a702711c6690e827e8b1f1d9c11e44dda8ca08f21fdc7690bd90fde07187b487cf0f84324874483d30c540c541e18626495a0e3c5d1086d05e60e383f703c205e42b981ed09c21c820f0c1e902f3155c0bc8553038e317c1fb86870e3a078438c9787271215c451e8abd0ec21d7c66c8cd707ce336a0f4c1c707f613740f6822903d21c8226ec573038d0fee0e38573038e07b43908555038e4e240bc8557157613741fb83fb0b7605e42ab81c727122a7c224845300ba16442c785710e4e2ab429d850909150fee0e3938902f2155c2aa83fb0ae6214c0f7822903d22aec98d8a9e83d313440e38e8302f20fdc343871d0aae078438c855518ba334c51d83b70ae221943b0836903d2333a1fdc1c707ee0fec33a86772c1a15ca1fdc1c702f2155c2aa885307f613444a143fb8aaa155c0bc81c710a60fec2b981ed0dca168c268853b08d2328a429c57303da1c8629c87270ae11c060d58e708a1300fc73b44a582ba4b020f2c4d10a6d071e0bc85570aa22eca0bcc4a503ca19640e381790aa214242318c708a131294a1a817883cb05e4252943b0aaa154465781c782f2504c252875f0ec215540e381e51962314465a83f70d0e1c740f087190aaa5e1c9c48a2f155e0f9e1b483b703d31c8438083e683cb071c0bc94130aaa32ca0e3c179127e12920bcc4a50aa607a40bc81c703ca5e1c66641e5868a142432c8a2506d231120e3c5510aa6129464785530aa2155432c8cdc82f312942a985550aa205e466e8659191d05e62a98555038e32140f48555094a1d842a981c719be318c39083f702f216ec77c85e7165105e62aa85531292252c25281790e56393c2b98e671bd2527a0e3c4a507ee154c0f287190cb2311442981c718dd1c861fb86870e42078438c8655128d071e2df869f17e64e24bc3848b1546289405d81c690a7129432c855312721ca4b1781790e56214ca4f857308ca07c421785a290a712942a9865918dd14260ae931683d307a42a9855519c107a625285530cb2324a0bcc4a50a121d7c4a288532f0e15542a98ce118c6338c1fb86870e42078438c8a41199a229c0bc85e10d8e2304403945d118a301c1db83ab157e55ec61c41798aaa154c67183f703c207a434c8e4f2712301c2048abf28ba114c09e81791001229e2aa85531909214e252850907ee19dc39488a68a1325141fb8677094a1cac39485530aaa154466e850910a525161fb8677094a1cac393894508c614e40f681f70ae615542a89641195d251625389d52445214e6f284ac894b39542b885530aa212942848e5507ee214c33b85a490a715c425285530aa2323c2a985710aa212944a8894f1caa214c6748e4690a70fdc2a985510b7e16ec2248c8e8a1310a464744a59caa12942688d8a894b39542b8846310a607e4252943d0a11214e2318e550ae2214c39989450959214e2318e550ae21544268853903ee214c256842918e139562b885510aaa154c66e83f71caa118c6c584e1090139562b885550aa232ba67bc6e50b4611bc29d4cd5a94a00e409392e2999b154c2aa8c6306d2290261dc1ad0dda0e7a5e4c5d11a6925362dd8662928f0fac61d86c68a1308140ff854f0e8a14244a2c42919a91426284852f094d10be323843309590fde1fb842f0ae112f621492fc885f12f41fb842f127f1ca4391944a8cb31cac3949770897b155c2aa84bd18f24e4c65144bd8cb20fdc21784bd0aaa504cb2f85710ae650d40f681f108de4a74256893f0b4610ac636465987ee1186395857087ef13b44a283f7085e12f42aa855107ea118432c8429085a253426c84d7081e00a4674847101ee488a32cc3f50aaa1544268894d09b2135c2078ce91b2612b42388bc888c315542a8894507ee118432c89471d1a11042d28409195d251e2ab85550886111ca2a8e891d9a3ab44208819083e4a1c2e193a11b8d251672a8cf70aae15444a389450aaa33341fb842f08c212f4268840f0a7a1104746cedb1a4e3b346cc8d8e9ce3069c0144e55885e15442ab85552b7a333267bc5570aa2155466683f7085e12f4ade85570aa2251c4a28555199a110c020853d89a25894a3085030e621ac40fb91ff0b4611cc29e43f78aae154463e842f07ee134467b44a18c7e59321fbc5550aa2321c21785a507ee1ce439984a1293a14121fbc3f7085e07fc911846319ab154463843f78b4a10cc1fb842f097a154428287310d5a2754911846f1276168a4eac1f9094614f22d2c5030a0207fc39c84ac885f15442a989d5129e155c66a855519ba254421784bd1caa1694adf954b0a0539564ea85530aa2323a665c223258927562aa8553199610bc72789d509c5393e2aa85531959332e665842f114f1414391c1ef0ae510be2a985551c9e39c42178e8319c510be72785550aa639c463184610cb21c8c0f085710ec2337c9c48abf076e10bc37c88a6885f393c72a85710ec212f421784610bf63bb2741c75f0ae139c62ab8e551c9e39ac214855327263292735c57303de141c665c7290ae110be73392310e56155c2a9939319964c6c21781ff095a3292665c5950b26155c2a985551996137c215802108f6129a733c5570aa615540f781f12636) (ReplayFast.packedGroup 6 0xb0e1f087610c821d12126c2d10675092e2de85d1088217fa124d3f703a1091e134946884730f7c2a782471a22549c01a8d75049237c4a87830b04722d22124cd0307be0bdc1248b4905860af4122824b120e2cca124c3df07c22cd415e8b36848f34441758247268a39ba123c3d31be2091c0938d74848f1ef401a952707be092448583e1166e340c3b28247159509261e98df105d6153c68183e105860c84708824d1c660c546ba8d111cea00e4a9388af0f7a0924481824511e1092668183e10eca092c1248ac6849b153c16282c307ba0f841be8dd925f253641468e531cde34fc30283f10b664d1401a93850f7a1f1c1d5824d16750f4e6ba82eb04720f7c1ee94eb1cb604a41e982010e7a0f8415782b11cbe4e7c2828b690c1e2d9a11cc3df07ba53ac72d812907a6340c100873d07c208e412282af0562397c9cf850516862d04307ce6f0a1a482211cc3df07ba53ac72d83f31a060f4c01a952702520f8411c87bd0eca092c563454f9a060f741ef83e10a9e35d468880392a4e2ce448782450496183c17582390f7a1d9409381291be253ac72d460f9aea0f745a582f724d517261228acc8a9f0f741ef8b5e8a5700cc0df80c2899b16cc44a96288907171c2f64457842e086c4ae412d8c1a18a2081c09b0ec9014675c812d000e040c73484571d0e5674692876f0f82499402892b91d4649ec7794457825a120c0038051020639a495c8ea31de63ae4909954c825b04b402881031cd215642af8eb9098a3a1c22b8d25088e131e08e89a2898b15742af8441038d115e02881031cd24ae47518eb9091e04b42af84c51ca2115a262c051020639a495c8ea31d72123c2ac855f098e13142048c7c898b131c0818e691d7213142de812d096a3bfc6e285d3081217f2263ceb9025a15642af9732825b04b4262c5b31de504b63278051020639a495c8ea3025a1314692802f047a1f0493292791de513160818e6900a2193c09684c5000e3ae495c8ea30abe56742238e87091e2c22262c051020639a495c8ea3031e17b4442888f102e1f1c11e876f00023494ace8e87110e123c75c412d825a120e3da80391b1904b60818e6900a23ae432792b91d46010c779860b0c4a224444c8817241e20ec0968d252b3a111c08e8e87011a123c02d887b1b8904b60818e6900a23ae495c8ea30aba157c1338dc5264e3a1c24784bb1eea0404a7f8de2820701442dc81031a4a04b432788c32956203c13392651b8a3bcc93186251bc61814437412d820634942dc803d118652ac40a87b504ce1f1c6e28d6b0ba64a9477b830b1b19040e2dc803d02061ed4a5441038b7200f402881031d464f34a7d8de30b26162c7798407101e4994931864f0bf5041e2598bb282073ae42af9581114e3a1a028ccf90ab2153c2ad855f1aaa00d42e48d2500a21ed4ac08e87025a39a42dc84071d723b6440a878b098a04040838103098e3a8c241809d091e564c0618865194a329c27984f50c1e18440cb856925fd131e6aa8035025a39a42dc8407102a1e2c262880f24ca4f346f181011d7215642af8ef30916498c95984b3194d131605f950d013a378c9e68ea282a74994931412d8b9234946aa803500a21ed476e84870b9234946aa803500a21ed422380410abe560474383ef0ab2156c22a93cd1bc63bcc75c809b0b6618342669345098e193c9318891113248743c48281017e030c0808195133a023472480470db61d942958721057e054c262812d10b9131e9e68de31de618342d98d5501361724692803500a21ed475c85bd088e157cac08e8707de15642ae855b0bfa268c2c985950b86174c080847d1b8a02fc01095b300aa1e0426f89b50eca1ee42638eca899b026c2ac855f0f8a1f043c49265017e498c080899a80a335540288ea31de658a43e09265279a378c30685b30ab2157c31295db1d7212cc25a8b2480a3172469286351cd25674743855d0abe01442db85ad1dee001c27084471d723b2c76c841d891e13c463c40519aaa02742e48d250c6a39a4ace8e87006a08f46c686371dee1d9c01a823d0f86220c3e287a10f7a20fc90e809d07de33e42ac854f0abe1c841858771148653240a48693298a015402980511c8608340d987750f6607ac43887f30fda4a448f094791c0a37249da92e91d96378c2668387083a30da31bc7bd107e1f14ace8e8707de13847658ed909e236343908771099a011c02a86712e72371470285d32a86373a31acd55006a16e411e87c51026100c77945c99aaa231477b85b70fea3a8c2e48035047a1f143c493cd1bc64b5475c45c9a79a378c04d87670b6e24fc01a8cf90aba153c2af826704ea37149938e8707de23043b580bf1de63ae43c0860d27de18d44fe89fb03321ee437d86f50de64d1415f86370b9255823fac8c51dee16dc6aa80350aba157c04e894304ce37149938e870fea24e473447f588aa01ac6aa820703ea157c46089451d72048c24787f4928b081c0fa8123090e26624a1c93f006a08f43e2877d118201d2462c8c5127f15742af804b009a308a462cd5512863a8c9e68de3013624fc73484e11d960fcc46249439aaa0fc404e88c58ed61c846c6476b806a1dac3c288c4927f00d42dc8939918620543c588c5817e23060828eb8914f123ca63880b102e483c43d8dc50ba6016c12f8f75053a378a432d6d7298d)) (q (ReplayFast.packedGroup 6 0x52b405d93809dcf0e9464e4ee5ae623e12770c9011dc20f4a76cc90107a63b64770c2ad11b53b7e1e28c9c9db324047518e891db2247a711ce23078d3b6625889189daf1d7433143d387a6245a766c0e52ed93a96204844887a70ae476683d3124624047528ea31d124c3c48c891111ce24a448f84af0a8a4daa752c3a52e763a9276ad06104d245821e9cecd120203c41e992f71bb21ccc3958711261e0f1a766c9011d9a008c2ce8e8908fa12040688ea5023a03c41e982330b2208bc2cc8231081217f478e96d91daa4bdc1e383711d52388a76ac7330e7216841198027045e08c41e883cd062a0e8c27392eb2d8a137a766c90100461674744847d090a10244894ecbae6a5c82751c9011d4603c4b5883d29d4b0e947528ec792223ae647383a912193ab610d96aa9d5308cc117823103ee07e4bae4ea392023a8c15c4ea5846608c41cd839d03f21ccc1e94ea3845e08c4320876105563a860f892309d3b3e041338f089d3707fc1554e8d86ca5dba744c0fd0c960f4a743cdd9079939de8c982f921b539d611983189ce341c41338f589bb306b46ec4e6f88c650ca736c645055539a63aa976c9c9f179c7274e67842615142b54e5f85b20e8a72dc3f5271e03349fb4e558ea60312729c3f5023a5d12728c39f0736186c6be4e4f843e12bc3198d8c90935dcc42495329aab14346aa4e47853a0ac2721cc9b154a150c6474e3f976a4e9a719c5c70b5a09a42f74e118076565c2034e05808202326ffc74f2b0a0f926f8c75b2ed937a61da8ab89bcb151446b4de3ad5a24ea6f0cfa927fe45ea6ecc23304621bb41d14dcf81fa03cc1574dc58cb24a9a6c6c75926b9148e3ad85228f6f0f6c3db4d8b8d520d4c364456d842e5aaa291c5230ad9361610f835f139d35d63a98cf29aab05446874d5186ce582a6a7c3bf27f134fe2f397728f6f18e43db4d2586925942690c3b70fe934760fb818a9a231d3cbb6440582ea101267cd2df0801338e0fe874499c3047492a944c99bf204ca634823a406242a1c2c48f284e208caa340a181420e1266ed24d0a69336e01785b3112a08f219ec2cf067a0cec398883a99b3099c842490b8b965a52311c90b0c451e563a880e5096618cc2f3879499af0cbc1304cd385ee440a1fac3f52ea5333e0ae8502999b07dc0f781d4996718fc2534c9d84420752637d329251a04cc91a4c67a06e440417d91de9847308c58e41dd83ba0c72631c22128b5317e0078146988b368c88e4c39ac7612ea61bd60b14b9308e52f960b1645301e1678378976b176435a8d3496eb12bc5844b67816a11f25afc63f1c0d2d06288814f06b251b24b0d60b12c12ce61dc8c66966f40cc17c8fe6966b0c0417e918c8d0b1c9c3424b3393962b6c5678a5515be2b84288960a931326245da8bca965359ec5d44b258b16545a55fc94b026e491a55ec4d509c92aee40792650af502c605780b10c3d29068ee91d8947b56dc4fa4a3b87c203d405a8208946f13542744a2f887e164c23e4a2598aa142c62849ff81e603b423c49d58b8e53d23d2c50b06d605443d29532936b03cc6ad499d8ba625724cdc00d0bf6455a4ccc21d2c2d25760ad95ce92a34cd40a2494f95a225fc03789e892971ad4b094949885234aa4a3c2692acd251605b861d051d2076bd1881c92870dec1e6493f809a13c469084ca92730c2c904490b85f20c1c1858fe28c47188c17b830521c1188e80a82f11fd517260ff81f1010a0622102d371021907ce97386a0817b3b7c49c8e3f017a353ca6c8de10b66172410083dd040a07cc0fd83df1b0a00e41e486f1025a226c3e3824123e6251a05ec3e1128a378404d80351dbe250c4a487c50f1202f408083dd0b9224e471f893f0b661f0493282b50c9e242c31149499dbe17246818201040a07cc0fd83df2c5209944a3c3710ca5251676f80350b6624fc4a189391c7e17241ee83e12a123a6c1e4809d0de24fc24a1c9391c7e17241ee93fc927f0f741f0860d0c163784a848e9a927307cc0fd83a503aa24e42e4953e92730c146c245c99b0a17246ff94ed1d8e3b5449c8e3f038604a41758d03040208140f981fb007205243cf87a10f8622c46a88ee51a3a194c13294a4927317246ff94ed0626139a487d4c3048117264878e3f05d60f741f085c91bc25424a6c8edf1d36353c01a8dbb1da917264878e3f1a060f741ef83e106fa2ce42e48b5e921f3614093803905d60f7448783151dca19ac45785b729c9243e100820503e607ec1ef865303160d52485c6f10791241e2ca858d0bfd240e402882f096618cc07293c501ca12cc4028793021e02ec24348c58aba4faa460d3e705d1229e1bc9256834f069c26c853690cb0a8c12f44ff89fe10fa3e4c5b70f91217611181d483bf03cc9bc8429187e112c23f968082270a74aa8886e821b04340ef8112907707dc1cf47f58e9e065c2a1940485a71abc1a0834305a60de23f9c26b04de1b323f6c25d04b6164ca6647b5851602bc64e47b386ce4a5a3b8c7330e7e1cac8f192a48c2316cc30842798bce09e23b5c76b2c9228da3b5c35f06d227fa0bec17d0ecf085ca0d472182565e2237ac7392e320d02379cbaf0dd30eac5ba46db8b7216b48924637806a0904a6980bc8c6b39b40604611806a1ba2307c5930b1617ea2a7c5990b2217ea1e9c2312ec10b1692187732be5) (q (ReplayFast.packedGroup 6 0x1ebe1fa91fa8e0b0fd48ff402987ea00a22d1c3f50b451676a6288e1061635a21a4c0391b5d0cee01c88e0839300f46b593c125ad00661e98295055e0cec00c834f122105562318380803300641a4810103920cec14b83a507a624444748ef111ce4bdc10883e310021ff43f492af02aa1eac48d89191292244a0e4c297074a0f4c1df83c11bb2239c494891d1222084449a85431a421c140cb88050ffa1ebc3fd92af03924e343d58033247d0d2619d8019052e0e941e98295120a0d2415882af122223a4473821107c620043fe87e9255e34943d5891b123224cc2148912867724243fa822f046624244a5891b0b3a249428786a702a20a5c1d289111d8e09d475c40199dda237400c83d3048a0a5c1d28233045e16743ff890920922444490833b124a053461f806b1d7116762d085910b3a1664484904511bd3bc614b88e9079924f62859298927709a48e44937927a24ec2858936923f09a47fe48dd87a6091448487f58fea3c0c47483c7052d1fd614b83a507a60a541a282b1055e244449288e90eaa0f1c47383e51bb20844402891d10f24e7c48f87f50a8215aa00cc3d3048a0a5c1d282950b4208cc11789091296246c8428019068a0de415882af1222056c49288e9044e045c77890350d4e239ca458ed704221fd42f095c0803308bc119894b12360f4c14a80230b320064577964711ba2494351850f20e223a406a5085845e08cc1e982451212252c48d82950b32411446e90492c8e2494351850f055e41c614b8925074a08bc08e8f1d0bc23b1c4885049845e08cc1e982451212252c48d904511ba054414b83a5052a0d1415882af1222249449082171d721a9c13795c0a08b08cc117836d15dd41062d8922892434e7c4904f0387a60a54119822f0b3208c47814fe7a5ee3b5a784c2172e353c0e19d964703ee1cc41d14efd810e539a27ec4fd2abd3be69b9808e9def252c1bb4ef59f0209a47d14ce383f6338a778c233045e0dc448a8ef09db3163476c4e4f86ce393a1c2c5b107091dc63a0877084d709aca244ef38dc21c2a778d3bf052d0b762d082dc9cbf069472f44ff8bb213fa3e4c0350f913b862d697a09aff0564a904457843e115a06bc0ad01ad0b0e2ac82c2849b057c126417982f235fa72cc1791cb1346e0bc8d1a9d7b05e475e4eb782f23ada70dc1791c3537760bc8ddc9a8f05e46a34ec182f23b0274ac1791d293abe0bc8eae9d8b05e47624e7d82f239f2759c1791d6503e61fa829507a603e2085c21d02153b662ca965a86470d3419146438c8634aa765c61724e53b1e1b495c28f5b0ee43d64eb986d2574a71cc5b32bd537e61ec944e85bb1abc16e4dc984ea481a6aec20d25211f9e1a887e698931d54b1549db86c656ea497c0d1124f4e3c9c04917987e062248ac7310685243682282671e5d23a63ff8913122e236e06893728feb08cc117894b1236247c2d085910b3a166428589268ebf11fc22084a6852f0a5c3ff875f01a2245a3afc1d9052d0e060799222852f239c1c087f511b61d7c48888e90702065c2a9820f052e2434119822f125e24244a5891b02a22452497c14f122b522c46e475f87020a5c3af891c921b0f4c07183db0eea1ff4bad875512491d7e3af93da91d323a41d4891091d308cc1188297263a3ae449748b582f237e244ed36f25620a6a1c0c381046608c414b931d1d8d0e0648f88e7042608cc1188297263a243444e822f0ffe23a4824838111ce0f4c488936f100a1ff43fd92af0f5624640798eed136a115445a891d2682245a45ac541116923a61e988e9046608bc4a5891b122223bc1328269124a142c62448e99de22422470c2f90cd6531244ec23304620a5c98e83d3052a08bc488891f11de0abc1588eb90eb6410444e8ee1048a1ff47958909255e252c14c88e112662462471c1791c711ffe1e98295055d0a5e77a82968feb0f4c14a939f05610a5e3ff87f507a60a542d085910b3a1664488892911de239c486891f0e9e0eac9b787fd255e3bb415782970f56246449988e308522452471c8e113b6245a470c3f5003e166421e85a10b2216741178445010e3b2a14bd2af07a608cc00f822f0b3208c4122890912960a5c770829904d23cac48c90a71aba24ca14bc233045e0f4c12289091296246c48f85510b4216442ce8599052e52bc3538926913b08cc11783e907ca4dbc10b834511fa3b6447047ff8fea06c447489291dea08cc488890d123e1d3c49a86d7032a151440287fd0ffe1ebc3f8889d11c63bcc6e44ef587a60a54776939f055d3bce38182fb0d0e0c6c4824eed87a60a5415847f5925208cc118839b0342239c3fa83b712211f8633887e11acd1fd61e98eed0fea3bc612288ee9ddb3bb448447f5845e08cc824823120820e6c0d0839d0da237641bd891111de2474473834f0a8608443fa8dff0e0a00d417c85b72f022fb2776c233045e08c41ce839b0e62581a773c1510e9a0dac35395f528da1bf499e4ee1845e08c413390409db30d3c577892c9d472efcb9f49218b4208cc2c8859d045e16644a58e8d06da2482746c233045e252c2d085910b3a1664577892087a70f4c477490182020ae21e9cea3123e3b8476c890107a6244415685a10b22008c2ce859900323a3406a891726e62452746c22f04621904155875b01c23a340fc85a10b2216742cc88df1dce) (ReplayFast.packedGroup 6 0x34141f980550f7a378c3b28095005110e66d382cb01ce2ab41a2855d0ab6157c5ec84e517be4ed4092801d0872221c73194751635221e01c85ad04d20ffcb88880b102a0bdc5fd881724061e8c6fa9475028601544859567110e4a1c0db81bd01d637e25ffce2b19252f66719888d1026531c0c7885b09ca0bdc5234a618a7e29824a8c03b12a12e9e17b95149637091c6f94ab1807633e40a44aad8e76080c0bd840909ca4ed41a183710aba05ec204855b17be049416582eb062a368c6bc8e350072070c0a4879f0f8609042d98e7294bf13c49434a3999a22082227c5590ab6390c22785410a7e2aaa518c55b0aba300cabe8cb91b0528762ac855d143a123c74f8e990ac613c46434a1d8ab2156c2af8c7d18f6158c519490f9a3e147468c48eb8b6e0be4b6e42cb859613b46ca872d0e6a1c2c6cd86f90d27361c0bd855925d2158c6c044c599421574262850b191913162ac8c9a85970b2c2d985b71e090b2e39687350e160b2c27393b518064ed47068127007205ec6d182411cf21f1420487a102923bec5d042cb85960c2626084e685970c2c01c872d0e6a1c2c1848dbd1b9a4ed46d081270cd6236445488b111661f7c3d087c7059605249a3837b03620f346d4430982f64e4c276830b00720c2426286f90d2623642c286010c9e1676310859d11351a4e1858039121d16763e38240898b0c2c01c8ed115164ed4093866b0b3a3b8c0bd855d0ab6157ca3a89072ef6051c26f87990042205c23e8487098a3a3c23f8eab1d9e3b0a184c7350e5a001c47585ad04d2161c01c870b1462287452f8a3906121bf43498a8a943b05ec2048a1c947305ec204803904d20c2c11f87c30f82220c9328a5f147216143348a8b0df2188432a8bf91c760c3c6fd4a8b8aba156c704957d1da128e6ab58a3894bf00e4134830b047e1f0c441866b29e628e646c8ee2946313ac9da8c032a2a08fc73c8e731be61f0c37c866b24b91a4e183823b0f861f0444192650d2616149694a1d8ab21574b668ee893832a2c55549bf9a0e4d6c6f949ad804238da49ec6531a4605c46c3489d82e605d4685426b800e5ce4135935a90b700e4b6f476b842e4afa284c21f0a161a9c284470f81d618e444e452d89e2123c279849110b614b227bcdfd09e237d20bdc5591752156c27b89bf147227040bd8bff143a0544286875b249629ca0bdc4f7137e156c51c89c102a214346528aad127a1cd439685590d3a271438783a5143a1dac42f93e11002201425887a902f628c455889ad036e4e5c1568bd8946313dc2a08a72943b5a1c54b49c1943a27023b5c55b06ca2c6c2a08a5e89ef28e42ad84f70ed628c4629836519791dae27b8a391b0a0d8e3b58c59142a0d8c5f24a339d3e147476444f7975a2b4c49e8a391706087c2ae855914661d4c2ad855f174a2e8c5d389eb0d4e0544b028981055a2cfc27b92969b0b1cd4396960099871a5c2d144978096125a51cccc3147133f601f8cfd0119330e0fe9381127a1cfc101872d0aba07d42ad8189023a34c45ef8edd0cc5314e629853f18b532f6591853f163532de00d808c947329cc2a0855b174d28c651c8a30994b15642ad8ab39572330c65b854315652ae665e8ab90a7e2ac249ec55917523b4c49e8d85175524f649e855b155a32946c04d858e6a1cb4388870b0d0e15742af83c5174a2e8c5c18b51095e36145d64cbd8a82151465e4bfb85ee380249ec7350e5a15642ae855f1da61c2c3438711074a1a749ae8bfd18022f945fd893d16b54d762ac82ff175215742af8ba517462e0c5d58bad043e12bc4e74bff8ab2156c5ff4ed38ab2156cab94cb986163b4a601cc031b360be46b44c0386160bdc7064bfb980612bc5fd4ca5895e2ad42a08cb8955b15642ad855f194a329c2a08aac9c7b070c71e53418efa3bb299ec01319f9291e9da8df2937f291c4df533586820d0c1b682e69c8b340c1348e4495172a2c54a41e1862a078298ec015003602cc04481852e4d4c6e01f941ea6231dcc92152ef839e024a974c40919354b9e2dd8d1698172a242a18c0aa5c71d3cb5b47dd8fba0d0a96fc30b1fc14afe0a89310a56f143cb0f52b5844234749c0465d8eae1972948c543032d23e600c88f8a4ff13442815275829e05442f948ef803223ba47ec01911f923ce00c88f2a4e71ebc0c44de780ca379a935c22301a2493667481d2922b576416787f51229484e9b392c0a40f21f44038526a3ff090c98485d32e7147f607d8028a3f7095cbae51df844207dc0e891dd818e03343d750e183463272842c4d12c7e512a0cbc19726965784af150718ee612acbc150498b7a010c23f8441082d411623f80ad00864cbc06c92b710b90006000800b028d3c0e2d98815101e1f1c9328d6b025a0bac3788b249de33bcc0d747cba46207bca2545f38f96242a2f8c5f30af217c2776c02d2a7517562ea97649b5f136c33c81388a130d7cb4b94b087eb0fd42844cf787ea33da372c3f50dc914f61fa853c90670fd4419470187ea1c02124c3f5049134961fa92b499d30fd49fb4a2387ea4ee2494c3f52e9124961fa96ee92430fd4b50491d87ea33a248dc3f5144524661fa94a092270fd4a46491187ea523a484c3f5292124161fa947e91d30fd49e348e187ea4bba46fc3f5257d18ee1fa863a91bb0fd493f46dd87ea1b723fac3f523f9)))) (q (q (ReplayFast.packedGroup 6 0xffc40888832b4237bc17c866b1b221a42073c17b03ea07f4204814701ce09ac008817b0812063c39f872d0ab2157c70e8663098d039e0c78587000e0bfc77087c50f4205140d880e6828f00440a393150ab21574a358d2281cf05ec20480e684d7074c073418785f64caa0a3c18f0b0e061c3f0826b276a063c003801102f610240a38e131bde16ac68a414782f610243f0826b276a00b4035818f000e09dc3bd877f0f3e20544df812705de051a13bc277005a01dc2c18496830f1f8413593b503ea080c0358011030e00b40c78007040e15642ae81fd28d63804329812705de051c6f587a11cc622c42708ee90cd63c02135c1f5040601ac0088187031e05ec2ac855d09ce38841358e5d081251ac76447e18fc2063c00380110982139cb9c826f02f6102440494951c2520260c78007025236fa3f0c1f5040601ac0088187031e001c39f872d0ab21574a358ee30cc63ad432a8a288e87302c2a2853f150d1016acc81251a6e0c4c1724401ab3205140948e3c831f1d0c0bd818f08120044101855d03ea1cec2ad87e1276a0cfc0c58bdf003a10042028d791be605d441083212eea36b2202c4010aba05ec0c784090ab62f7c09287e1276a1d0c2028d6905fe2022202c74305da1012410c5590aba283c5058a10901305d401d946f10111016200855d02f6063c204855b17be049410180110e761f849da833f0e8616e4b88826504e210146b1934d1a0110062ae817b031e10242ad8bdf003a049400b801103ea080c0c587e1276a1d0c7318e011b0e0bbc01d8ab10802070440a8d530f46051c50184c48fc305ec0c7840909c91e1e2e8843e8e87063c008817b0812384c10181f51ada202440a87a309ca4ed46f7855d0ab62f7c00e8125002e00ec0c587431406122a3a1c01103fa081c10181f50ca62274528418f802215742ac81fd040e080c0fa818f089f113c329418f831e004410185590aba07d4227c18b28d5063e227818f1d0a37047718d8705fe00e4132805507de00442ae855b0b665ae43de87c524061e8448583211c0255f476481291a0a051c3b281b10382131404a943f1aa51cd641187bc898b081c10181f503fa24f2227cf11059716ec3c34011889e0de400887350e861cb43f091ff04865ce42ae855f264e13140bd84090b764c7c225930b063e016caa1864f089e08bc10181fd0ab605ac0438bdf03e604940108daf0de2122c2d18481289a18149e681b1059620842dc83ff1c2236547818d64904337cc17b8d7885970b2c0a28ab110421e74739857d29c120860a28ab10f3238bc6f947e182f64e4c26247878b7a13b2262c44f0022090c0bd87350e5a15642ad84c52e72139c2608a310e1659e2262c4c509da16ec78844c588223c42227c011045e05ec26286f10f0e1f844108413110e016c702926b089d221e10185590aba07d40c4946b1dd21be47714821802213b43f0c2430e861cd439691ff2e721a7c2ff47878aba157c008932702f61d0c39a872d0ab610242768bdf23fe0074130836d08962d6424544c58e6a1cb43c383150e161312349c5d30bf913160bd8787062a13b4208841327260c3c17580110d263c4426280071dd238044758127116222cc3d087c72b32257c0b58d291a451e1e2ae855f00224c9c121817b03ea07f42ad81d50f0e5ce434f8f1108122f7c225848b023a0084a2647878aba156cb3a831a89ef10242ff443986fa1f82165cda31af1071ea74921f11d505be3c3847c81cf1cd4396870b089d00460088439155a039c00382cb1cc613846c3818f1d0a07d40fe8eb5143a4ae46a981d32d4d004655680e7000e063c16585590aba156ca3584f7038e5dec30084e1002205bc740851d191e36dc64240118ab207d40fe80111b063ac42b18a1d2572074c6a681c11549004632785590aba156c2788c85190e14742b1801089ef080c0fa81888873039c0038aad07fa071e0bd855d0ab6157cbbd89ad17bd063e2ae855f038d00466c0803907de156c2af8eb11d2e36e409493cd08fa01546ef8ec3012a00442d9860d113618920b7c06b0ab207d40fe8d7b19024ae40e98d451cfe07042b18a7a81cf0b2c21c8da7155a0d140bd85590aba07d40fe855b0abe05bc188818f01ce2fcc6478c85027a143455181d301a2392475a40e782d6138401c80e704d215642ae84f728d6130a27bd59d149a28cc0b9890e831f0b2c556843901ce09a410181f509ee063cace818913a113de2ad8b0c831f0b2c1a28aad1b4e10e40b782bb09c200e40738269031e3a04545954d1d61130e7428ee32a9a3ad20c7c3f305960d145568da7087205bc33c817b082208cc39f85e10e76177c2d18605007216b40738269031e13dc26187b90f7a08f227bc55d161505be270803901ce15642ae855b1a6e05bc1238e011bfa221c27b8df5190a321c943854113862082443c20303ea156cace8a4d0312563c6fb416f89c205ec208841301ce063c34388872b3a29340b7947502e633c442d416f8b5a063c2ac855d0ab6157c5fd8d231466216c0b796c3191e31ec64284b1139d221e69b80390b5a039c134818f0bc21cfc39d85df16362fec7648e01110e4a2468283f30ce2007c3de81b10f72113c3028cc29637063ca3a8e3310b6221417b88171bfa297c6fa48879a6e080c0fe8139007216b413485590ab62fec7648e852512) (q (ReplayFast.packedGroup 6 0xe4abc441d891e107222fc4f10a3a117a6a6d40d18f935162d985b72079117e907883f08be003c265441d883a158c7358c7c9a871c142814d3d9abe144a69bc0c90051348e30584cc9a3f4a7423e4d19aa1a040c3c04d15806655740604d0ba68a52dc09d4d0786164022680c48f1729330e40485fe8fa3470c81191b91f761f448e04a518e8a0b921ccd3a70b9e17fa098c131003e006cac0844700820e6403d812114a218dc39e872f26ae5a4c05e45338a6633c2528c5bd088e33e466185cf14a133e632f964c9987111c66186610c01330e0fd8399023a04c400d8edd0aba330c2438cf18c3211f2661c1fb0aba14cc24343998262111c0488cc3030a0ae432f86610b7a01042ff977b0b9e0e641574ce1862a0dc2668c6ff0af530be34e83709323264461784b118610e6602d805700360f8415583e710460e641484cc3888e04c402d80410b7a17fc2e7923b2ef6241c15c865f0cc2016400e801b1dba546c404809119c24ad4243847d19861b8494786a105d2598a661c47d0a5e139a3e6c7cd07d532e6b4c89929817269c64184b125d12fee9be957c9273123c91f47d1825224e2098cedd088e38143e8804114a216649358c0b17f6173c2e68cb9088e3814020808f17f6089c09883df04020dc40c54c5396ba29a45a68b571aa22b22098c0411dba111c702808f14a21f4415685991816173c2e685950b26560499081310306314a098c4e7044e062c09881570e4e137c660928f05193306484802909be0324380846b01712cde59b830b05ee43f2284cb9f17422e5c5c08509173532e63bd83c70e2532961e3877b07a104c6273818b0262137c0fb87af08d614ea605cbfb14a216642238e050082023c76e85bd24d6302c3004c8d991a0bfc1768fe4991b3fd417b90ca991711ac29b4c81a0460bdc8754c7b97ee2fbc2578bf49817173cac093210b9a16542c9822702024e7c350875d0ef6047408c8487078e1c44370847d012a008405a9329174e0dc463183c72ce243647d5918b22220bb41774bfb888e38140208bfb14a21a7408e8601273e174c2e7808f2b024c842cc8c0b0306314c63180bc981718049cf822726420bac080818b0f5e02546318c0318160bbcaee8f86981757748434c039f3e0bbc8ac4bfb888e18042238e050082023c6018a510b9e5604990836d03063b742cc926b0b9a1654113816b17f6302c6294c63973e2e5c2858b9a9547151429f8aa298a7173c2cc822702321f84104891b25ba30860d48c19834a00a2605c75d1de6139c08c855a97f7111c3978737023a1c2c1ee83cd06362fec1744c03888e38140208a51011e173c2e98595044e48ec0c5820102ae1f8418c831d07160ba25fdc1252ce2393469e8d711272392a5f9c5bd088e12840208ab897e30d441b48c2097b344740ba901697af057c09c411584422444104811503a52e9e1ef815b04112dd690395ae96373d640829180957f089c0788208957334acba84ab1962225bc5878d2b16e92ab6419871695170db49834a8796061212528c5bd088e17fa526c3872519291e07c82aa94770a744a24a3380c6017c1044a3189c25b92164c03925962044441880b0fbe049c3358a1d11d653bc1644a298242082250ec5b91a29284617d94e8941f2ae47454a0b81fa4bf24e8c5110ea657f491c8b40938711e423b86190a7126fe35a81672b962afc0148909035208224d6c7390bb20e0421d465d8962039410e8791114250dc32e4007800e379a4afc007283d24f6003931a8bab001c2ea490f800e4c72465c0072ef123060038a3a9167001c63147b5800e1ed2454c00711810f9e00383e6913b001c6a14887800e59aa33fc0070cfd19ce00386729047001c9a94821800e374a404c00723c51f8600392e08ef7001c9404745800e4f9a39fc00724191cee003945a8e5b001ca314691800e4fd2329c00727d118de00393128b6b001c4654587800e4c222c1c007246d157e00392928abb001c3a24209800e08222adc0070cfe567a2acc03f1405152e2559418899f003c00280be898f15fc22e44c58b0a160422e80090845130e32a9262892f0c541e8449586d2133a227d2f524a6100a202ccab136612c46604401a9ba2caa190c1bf0c6d0bbe9a2803529b909de2858bd7048a3062000c001292d09b65a6932516ad09ae3df87692a59081e22585d10bf5080e193837683fb2fc45fa81f58a162d6a0c3c5b5030d063e2048dc282f71bc41e84147a63e0d0a073c05b2ac90146017804b04ce01da008c0210521001e02880e702d6063c003801102f6161c0a3817503ea139c9da84ed1dd213149c98e0108260c0c093866b0a9622a43ef82c9064234a424a41f58022039c0c78587028e05d42629739000e09b42d6803905fe5454731959d0985051e0c78587000e00440a38e130b56139427693b52e7237bc1348ba6828f05ec20480e702d6004410382030ab215740fa81fd04d5039e008817b040e080c2ac855d03ea07f40a380e70812113a135d46b0ca5039e0088147031e001c073973904d209aca348def0ab61574abe84e4828f063c2c380110e76080c0c780e72e72090c1a0800704d216b467582ff29921f1409287a1191634dc20086790809039e0c780070b5a039c0a3827304d60bfca3484eb2a2a291a135c18f0b0d051e073818f000e16b40088e131c62) (ReplayFast.packedGroup 6 0x2b6c5dd8b6916f21d3c12286aaa92352341bc837126bb021c9a340ed987e0ddc7318731271e4d74771822301da048aa47c7311c79523618a84eca8ff2ebc60a8ba90a8a29caa0cc11f11de38f4a1e83cc82c71dcc1bb8e6303fe30fc0b193c11afa02ac2c99419087d51e64f58ba502a23c22956c0b500513c264f58f09170530565d48c15170523262d488c89d2f090c681811f1b4224847474e43a71e4ab40918e971d1d32567218aa31556150464a547584be006c6c1546f962a2c3c2a28a5ca8c708ac0915461a09e09a488a545d8d5e301a6b2c7010a6d07ee0fd8d64a8b73d4c13a918ea89f07dc05c87f4a8930a5c72d81d4a87b031c066943787be1fd4014820902660d0aa1ac29700f602041244925924a5aea474c0d104464ab461f938f02462084474543381a24e3c7425431829e3c220b4c63702d150b612287aaa8470f441e68e5d859e3972a0fc921187d506e12f80131466504ead2938e9a9701046a551c38d62177a0b0c16123854ffe828826922494ff66368c75143e31040a88eb88e1f091438753f98c825c62611cc2316014fde9da8ba6a7eb0f741044bd785a22f5a9f8c75d0cc61ccc38853eb823a06323a0c0ab1afa3824a0c859300c91cbe39787410cc50196032815d087d1c5613785c70e2a47e29f4c7292aad4f9e12287e6a7b730fc94a8376a79b164c21f53c7879a0f4416783a2980f0d046038342a78b5a3ca134dbd807a171c1348dbca78307dc77180c7019a4efe3fa87af06ed232613788c8a7730c4c68b531b9a524c6a9dac07b12224e1661083cca6e3307c0438354a6cf02d4380847c987330e496b4e7b88fe39ea9aec3771da2398a696c5b91a59355e24784bb1aae3dd29adc30b1fb54d4e021840901b94cae330865f055a08c4a6c80ab1afa533c2cd8e3d26563684b3f8c18a6571c14995534782b64a52995c7f524b94c9610f86caa63b033c95452c7886200a2337c5110cdd20f6767848f10794aa606487af12420dda661d77b255202b423e80d11d923bcc38385bb19853b261e883cd061e3b220c3c187258d4c6ead987f51cc50b2602582672805061e0c3817305914c563d7818aa627490c0c740ed81da242423b84d917ad4c26098824b17e54c1e1ef85a30d5e1d14b2352f3844e245a974c5f70bea08c4330865f1dde0cbc00d8e3d05154b8624795471aae12ea755c2311d560de414682cf1c7a1cc4357839f05123062969d77b2b694b2e2df8416a57f02cc01452b9963a4a645804eab851a0f7c1c7838d1d553a7e4a5978324851ed6a3596732f06252a146c3df051a1ed430d8e9ea527097412d85892a094a064e98b1d16422dd45805035ac7a40d292ec5cf0d6d492e12b8028a3e31d743864bf1aa022fc4b528a1497e32fc48f8523f85fe0c04815523983fe07c40c552378c4e062290fc0b32b454836351866ea40f0e1c171859b181147fe30f85a29dc70f4477183cca3e7088c1e651e381660a428e1c4d50a05463640492a49d033a0472f51199e225212843c7510d99249606780c9124930461d186e718213f362dd86730d413c9e1c381db1386187a782c6730cfe13a2781c2cf07993c0605595d1299d23a607688e89df71744bbe4e3d87ba15742af8e3c9dd3187c4194ed18e623b42704ce090f693b8e18783a29da7031c692438f8c360e3a768c61f0d5d3b2637695c69d8700fcae6893c8f5b14343d64eb5910e0372758c1a5041204bc1d14eab84123a7e198855c871f0e3c1464e9988ce488a74bc2d91211001e003843c9d1f28cc12d4e858446074a740c73107160d0a73fc6af0ab939e6398838b067d39ce1e692f7078d398e1a08343061e0de261bd6cd15fe2c5461b8b0e9bfb0a541e981cd019a37f2708ce111ffd28fe2a28a3e9cbb0db49db4e4d8b0e0982725c32f0ab908b61168377065a08220f0d1f703c24c9a71ec6e70b45231646286b10b450b5e3d782d6989f12c46274e3b84322562608c6eb0b4529068b18a4097e32fc41ac8c109c6f51549984e35871a07341e646af8d661abc2d14e31852a0f4c1f08283071a1ebc1044e2f8dca38ae380853a8fc7010c3f14e218522166c1744e1d8c321572709c2850b45384617b90d29c1b15741d187450d6d38261c68208981f303c1a68c4a9bfb0f843d78abe9bef05dc6fb46bf9bfa1afc8cb86c123111afe35f86c52319380611081d09bfb446488a86bd2221234604a88d09bf702a406a4df9852e1d74494870c99af176c66b4df782e240326fac26119d21fd41044df399d221726f7d77b052137ae0fc81f103a9131640b920f098a1ee26f3c0ab0c3a4be4a49847c9bc73c9c1bc4ddfae3a2a5241ec83d0975374e17f94c882d305a41044dcd844248526e0d11906163fb2683cd07230136fe3d788b285a70b4c1bb4dbd8b5653d26dcc1850306221a6dbc1851b5b060c1044da98b56508ca1348c98096171c4644da799d208226d0c11f022e08226cdc0572c1d36562d685b31f993646979950c883b3fe47fb8ffb1fe210747f94d8783f207fc09c4d858dba1c2a6c1c6e519e136063d792549af70b641448028969347cc5a48b4d06a62d6a6b1cd6312fd35e605a82089ae31c0429c4d6da642318a5fdcbfb29d50a4e2c982929ac7358c5ca4d698bfe0de41bb85cf2e09359639b853a9ac712c45cd4d5f9f420bbc8af4d538b6e))) (q (ReplayFast.packedGroup 6 0x16cc44a824089ff065c0768b6509fe1f9c0c685f511de197c15686610bee4c1c3028e8523e64e6c07786ad055a23bc763941f260e166c30283df063e0bac32788e9079a0b3c73c93b5023e368470481ad0ab64c946849097218e447c2d992f124c54c966d19126a3e7193c79481911a1316c43128cdf11311f9e27f8b6501da1f9c60ac22723dd1f9e0cb85f511de197c07682ad0cc217dc27f930707be17843f385b5051b1a8c35a949705191f9e27f83df16ca065c2fa80ed055a1f9caf9961523e6506a3f3c4ff07be2d940cb85f50cc203b41569497182a506c11587e6982b3a142f093571e522ebc5c18bad1752305437c932489ff2d94076818d032e198447784ff0d5b24a44db44ff9a12065c5b280ed26ba112c218865f12923a142fa85f70cc223bc60188e9079a38f439884ff0d5a13ec9c293b5019e13e46d053b5a71e2a1c1d15385862613a29aece85055a227c791d4972da134261568b6501da063459f4c039a06099c684419183223cf25b2c19705d603b447782ad020204749d2808700fa020c7428b65049a57cc0149497012a300a5b2c197055a4c445b241979e46065c5684ec7ac2a23a41e641979e46065c7f380ed26ba3b1c0c68e85273e4dc65619363a2ae09d47a0535da6ba3c8c7f380ed11de4d8c9cf818d15862e045cf8ba1173635444748a70a6c7065c7f388ef024204649498e85273e3c8c47781971fce048408c929301da0bac5618b549d8f23bc090811900824a4c763535d9e462e4a949c08127ed3c8e9498f23263b10245694f239e4603b498e8f1c8b0f0ab411587610b0e506a98ec2ad0ee61142949c4531e47065c1ef82eb01da23bc080806b0242047408c808700fa020c7f384f9041205340b387f5292e02547918e8522ae3e7c81ac03508013c8e5678adf1d72272a765c51115b53a167428b8f06ca27da742c36706d6279a5dfcb450f562eda5becf1d1ab2096c747801328251f9e111947e8e5f2e045b1943113d113e66749384832f03b4156939f16fa065c397818d09f20d5456191571e8209d4568472f9fce4e7c17588ef055a193c090811d023252cc02084090fce4ed43978c631d0a2efcb8147e7855a52cc08e939f0c9e0d545618e84832f2df49cf80ed055a065c27c92931e3a2b4227cc10108a210643b98f1d15b62b3c56f8acb26de1aa440087a9109622e43f389cb044e4aac9808ad7029a142c27c47e78eb61444afe87e72da62d020cbc2eb1726010415694b3023a4e7c477864f010e01f422193711d0a27bc0cb9625081a18ea742d1571f3e416c2d68b2b0b8e09a4a324197a73e23bc4f796252386103429e85a30c0a3b5c4778161005202549cf864f02024fa4283850103ee13042708e85032e458ca5e8bc785de3bd20cbcb8f17aa29fc5e39445032d2df69cf80ed16fa3b2c229818d06aa2b0c7a0915717022b445cf8b6313d209bc3f34ecb9e460ab4a59811902423f9c9cf88ef0c9e40d404093b50e5e318c60f8eca8e5f1cbc90a5035855a52cc9cf864f06aa2b0c7654f23823a4dca765d15720b636f48904b7d96fa114c5c94b7d855a2e4c5b2c08715a62cfe59f8b83175a2d949f389ea95872b0c5cf4b559b4644825a9c27104ca3c8a237c46f13691f6e3ed87aa871f54941c7492f9a06161a136cb5716aa29a42a0826c83972e3c53f8bc70eb615040e541f596ae07d45a94741a6da0e3e87f863a81db0e3c0768741125e0dc41e386e307ba1d745be880926ba17fc2dd870a96fb0e3c0768741125e0dc40ad83c7044e1d7415686631d96062408c9719206924be477838f044e24bc5be931103124c7461f5311823a4c242454b7d81da24bc18a8b7d1725477639e94b9017a56046b64cc397524d8c5c14b7d8eba23bc494870a8ad315a49b196308ad315a45be850b17492df65c78a7f2d6e2df2497cfe701d90e3e076875d11de0ab41bc837719ce4bdc18783df02c6198c385873112520e3c4978933172647742408cc3091547761bb93090b7a507c7888e62925f1dcc2e8962708791d0607683c5125e0de2076c0ed044e477447783cd07ba36b40c48c3f263a1d026d6c227023202049da8dac9bff1b546ff52a9839a36828eec0ed125f23bc376822711de047403d808124991bb696091dd187d03b69cf8377125e0f4418780ed068a0ab40b194970dda4a5664a8f0197023a2c5cd46ed879a3b240d686ed128a14ea497c741286603b44778377125e01049848ec7a7d24c6a497c11d09161d065c980eda92252543a080ec8d572d0c5d986390d551d0611388ef0e82102c49783d106da062495493da8e8323bc15687410cbe19842fb85f5268e0dc49ed8ec70086569478083cd291e3b8a763c22727b647740c44741844e23bc156872f2e96114494a81ff187e1d049e040eda92210240764e5ba71e396c24340ed86f20c3c1bb82ad01da058e988894a81db5254a4888ef292e058c2f0865f0cc217dc2fa824b01da0f3471e86a30519396e4a283a2851b27ac5c18ec7175903b61bb83df06f25254a4888ef055a088c1df943d051a506ca3b8e5b01da045ca0c83311b4103b61bc830f081e03b20b1c8ef055a4fa4ba5816308a150f611188ef055a502c07989b51266332c824877327d250f2a4bd39f13dd5256a48806b010e0ddc6a59243273e10244f7834528f11aae5e78b8b1686) (q (ReplayFast.packedGroup 6 0x24cc2fb85f50486340c44f832f0fc251d497480ed0c9e04049cf846f22f245b48528d5722e51d0678a82671fa11a2e3aa83e48ad303b40c8868b00ca04fc9cf970908de089c99c939f08de112c49985f50bee197c1a280ed11de0dc49ed8043208a4cac2b493210d571cc4774456981da411402180bb273e17d42fb86610cbe23bc156840925d61bb4b2e8ced0e820c6c728869d1c5e1aacab985688e831d1445485a324ba157a237c377248627ba032c13f055a1dcc0c880ed0d165c2432f86610bee17d41258741044e23bc78293d30312168c0ab806508de2f7a3a0d39f055a1dcc1bb837913de14264a5831109d904fe0c880ed055a04fa27ecc5316b5064628484fd12661dacbbd93090232047409080ed11de0ab4080939f0e82060c8ee891b04122d9c0c84741a5a61d0227ec5090ed617442ff85bb055a56044da894500ba2f2498493a5023a048407688ef02024e7c3a0808109fa0dc41ef89be89fb0c6c274805d179253b427e81351d8d1d061bc8ac305d61d023b5c6610cbe046408e812101da0ab408085f70bea021c03e8083088a0ddc1bc92431d560baca4b8741a14a3eac8c5809b05dd1cbe5cf8b81167a2e543aa87ab25620f92284c72f1266047407682ad02024e7c3a08345032e490c63197211f565c641938ed7201a43645c08b9b0a122e84093960b1a291d06397811d01da021c224837706f20c7c92182eb292e4624b908fab16560c9c3de90d90fbe1c8451891828e5f01741568773024203b4477939f0e5e0de41b8808701020f7cb9089bf18c51cbe397939f055a1dcc08c812101da23bc72297211586318c1b69215032e26d405a8913026a4fa4976472f88860bac156877301da368c831470f97524a645c1468b9a06099c6864323834a244a0cbcb81167a2d8c5cd870f172906462428b92827f11443b996d881db03b40cb8191159e2b2409f8adf0eaa0d7c1f288010ffa22e4957826d051a0c8c2f080c50d9a2b2c35193a6864703b40c8813f15be0a34567819715920d7c3aa83e50ffa4abc136832315964fa49d34323959e0d7c3aa83e5100222e43548d8b2b721a1c57082db94963b5a146c227273e2b6c2858ad715a2021c955413f832e06445648acf01da193c08089cb042e0d741f188010ffa4abc1368adf0eaa072c191813f25e109b61569325158d04fe3aa835d042e0f8c40088b910961daca3395332ee64adc09f868b2605072e288939f15b506460c880ed0e5e06320c8c72f05b6197c2f0819701da23bc1568e85051a0644492874101763a5c068819307a20f1c9e1877b035a271435186b5292e09b43d395c103962f323d3cb8713ce1e9c5374741855a0b6c07681970e5e0a340c88925273623bca0f8c030cbe4e3c41083d1078e1dec37183351cb5064614680ed032e0b6c397865f055a064406883d1078e4f0c3bd8741158627bc20484e509f6112a3a0c89f1d0a5b420c8c2db032e1cbc07682ad113e3ca41468e850cbe193c0808e9d0e821bc42bd88990f12204c06081b1078e1dec2e781910b7a13da0c8ce9d1e52100c0c84741832e1cbc9ae828d81da065c16d872f1806197c2f082ad0e8224942e9941b04460f441e3828d0ef5249674295f31e451d061568b3e8e5f0b6c397808726222e4a397c2db055a4e9403580ed26221bd67428b83175a27ac59f8755256e57cc5d242db81da23bc16d86f5124a089c15691ef16f91bd616d819701da0ab404386f5169252cc3978ed727861ce45af8d6d2e7d1bd608c822711de0ab40ad92930dea3b5a397c2ad29662d246ac808100f6021c08c822711de13e490a939f18c65cfa16dc1970e5e0b6c477935d0b0f1d7476b87330e810b6e397819701da23bc1568d591e3a1dcc77c85870eba198cba593e90c7a591ca0d8223247639cc16d863b0b7e1c2a2c3c2ad01da065c3978ef91e3a35641e883c904460684ba5941b0b0e164c7218d7d25520ccc1d14e43855a3c743b993e904463a144778c3f067e390c91d840f26e148ee2268b929df33c7412d825d16fa006c00e85930b2a07b4111828f05ca388e71183d08e5f03b4156811d276a1cbc77c8ed70e725c642458041081248ea77cc11d0242065c1e883c90342074a397d3b5023a01ac7428ef92786122c2048ac30e5d3be60cb80ed023a4ed46ac812107a20f240d086370916010477c53b580d63a1407682ad277a1d7459f8663276a1bd29dec197023204840358e85055a0f441e4873b167e4ed60b3949728f14e1613490609807340c1328c02a6bb23bc47483d09c134e041e844ffa3de2b2a0cbc0ed032e13fc70485e10cbe49d40c689caa4eb2b7c567875506d20f9440087fd11724abc93a8ad0a64b090c3b987ab12662b5293acadf159e0da43aa977315ae0ab4563939f12922b6c56a85110f56395412192749c1338245685307890a2b4a978cad724eb57cc5654e09855a4e940358adf159e1d549cf8087088a2b6c4e583690a224ef482d9275225d13fe0768e0909fe063474244ff9c12065c27f80ed031a4e7c56192f1001a3c42978d39f15865b42704ce092622065a8f9cba71d8f02d44894e79adce2e3c1a78b6c9c1313fc5c94b658d4e2e9227fc4ff0812065c27f930901da06340cb84ff261217d42fb86610cbe0bac07688ef055a193c7428b3f260e0b14302949722b23d043f3c02f0d5b) (ReplayFast.packedGroup 6 0x4d8494a47ab836a2492379c28d06ca1e9c94b880510f251ac5d0929b14e106561d28195034252644f541b5a73e05f403283a51d0a1bcc5c789e717161f6c53781b527e22e420dac511055a2cec0328b391cce0ec40da8b4d10ea2dc45c387e92c2a1eac8f08b608fb71bcc3d847b780ca0e949f847b180ca0e94a108b828f57090c12295f316c11bce0be8065074a13fc07586f327e21cbe74292970ffa4abc40088b90f523a2c3ad8065055a0a3414d87f11a2618e61628431886218e45a38bb9285a2dba31cc3b70dfa362c535429b8eb635540e18a7f15021bf4a3340eb9d0a0ab45e68b4313e61b343aa82171a260fac5d987fd0c7203ac957829b04860914af98b688de73a140be8065074a076408e93628d1701941d288ef03b2047437944ff9d0a0ab44f782c51a2603b45e68b4313e62da45d982450fb64782076d2970ffa4abc218851101da277a218cb4516da09145df417d82fa2e040be868b02fa279c5c7837706f20d142188a6f0f622e1c35a81670e5e0ab459d89e7171e01946ae83b110e22dc49578c0704861dcc3d584fe8f631cbc0dac151043215441568b3b07b601946ae8a3f10ea21f40da884b0f6254cc075841909ff24cc5c2443182fa279c1bc8431170e13fc397cfe7172113fe5c786a702a2088c10c85110ea615441568b3b00ca0e94773806b2892353c42e940b16e2064c5c286d70f6d05f69cf817c832b27e41d589e482fb1cbc09f819506f2019415689b51fce0d140be84fe8f4f58645e744ff91d20dda0bec28d0ed601ac090811d02fa13fc3d38e8a936b1cbc492c06510430e94410826d172523a638d924290430e9408e81d889ff13fc5e7472fa73e0de47f3819508620ddc1bc8065055a0a343f988210e5e1142410c2ad00ca0ddc1bc828d0fe623bc090811d023201f4041924306ee059c1ef82090e021ad41a287731a96301ca1b96a3016a121450747f382c60b3cb51851115e910c61bb816707be01941d288ef04461fcc0ec8117018e349421884508fe7088c08c807d0106369a3f8ca77076e2f020cad39f03291dae3aa874f17a90656a4b8379068a01941d281950d9a4a5c745876b10021ea45c989e9172e09b46aa87a7838629c2366d497055a2f345a189f317761b343aa82170d4e0fac40087fd109622e495795330fe610643d5893317651dae1a28379032a11441a28379032a525c397c2ad0e371dcc37a46f3844623a46a786f28deb5bfc13a8cd8832b525c03283a500d6047436681d9032a3f9c14646cd979a27cc5dd8755042e05449dd4195a52e20043d48e8b0eb605f40ca946c8d174e7c5c544ff876a0edc1d58b5714f6517c5bc43e987522a02146c9f9076e26ea136d49901a24e3a0f1cba1076e29c20e5c3b507662a020cbd74b0e1906560a881c314ed03b64f6942d13c501960ca806515be03b42f0865f24ea272c1468227159e065c9cf8adb043e58dc27f40ed832a019456f81cb13960a34567819701da04049cf8adb26de1ff4957826d03c5072e0328acf15be1d540ca819701da040410b836907d23cec88a87fd255e09b4b69904e832b01945688195044e0d140328acf15be1a2c40088b90eaa1bd4330865f0bc2065c47782ad273e17dc2fa8adb03961b3472a86a30d4e2b2c71e8ad706da572a0e5c72f15bd06560328345159e2b7c34587fd255e09b43f8880111721d5437a85e101da272c1bb977303960f7c56b86cd02ce1ad44a5871b180e0aec5668383032606546d095408deb01941a28acf15be1a2c3fe92af04da1bd40cb80ed02024e7c56d81e315be089c397c50b27a62b5a37ac06513960d1456f81cb159e085c1f187fd255e09b40cb80ed0202078e7a891892da641a20cbc06503c601944e58adf032e01ac0328acf06d2072c3aa868b256e50c43fe8ad715964abc13695f2832f01940cb81e3810e2b420cbc06b00ca2b3c1a289cb042e0f8c3fe92af04da1fc40768adf06ee0de40e587551d724adc0a681e315ae1ad44a58c0705760c4456683830da21b5c8f88ae080cb01940cb872f0dea305473c46f580ca065c39786f501da0ab479d8267209e35fc9cd472f832e019407682ad0c9e3a1479d86f5222e1cbc1258267209e208444f472f9e76442401885b125ae203c932926324f21daa37ac72f032f1bd4043976700ca03b43d39309221200f488b85b1023a3e5488782ad274a1bd40438119024223bc327810118722e4c9e2848d090a15840cb91f3174e04cc57747a78dea021cbb386f5010e0464090806501da23bc1568e0f03221dccb8c93a129661acc0ad8ba712362444bc38ed7192a35b478046f5823a01ac03280ed055a193c0808e851f2a1e9c9d29309222e1bd488485b1090a00f44a290952a56498a3d3c11d01da01947428f95055a040488a87a72212352c0c894b31043490ca4b91108f4f00dc2d59427102a1e2c05f950d013a1dae84a894522191cbe07680650c6b18d413982711ea918d688a82751e7515a601b863483235184139826520d901961a282ad00ca1cbc2b48065032203b4113939f2e124f4c631456980ca0d1415685690e5f090c3b989330e5d15a6032813f032203b4b84413fa73e2b0a032c19111de0ab409f865f0cc217dc2fa80650ad2090c44f86272736340c197801b003a03bc3f08e3d0dca1dac1138ba7258206ba3b5c8ef055a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26045c18ba30962148a4fccecb15bd216e2e3885a93cb0c14183900093c7005496449df975a2ea44c08ba517460874258959a938b257492a9422937f3a14b8049b5a246158c88e46ed80ca1ffc376490f944a3162057c0af121d24ce1b693a6924b48fca5348ed802a32da1a7d28b069d23a6ad89436918b316c2a28a968e9b1fac3a68c6890bb44642ff4821904221741af835b16412176580836118b12086573835b17c91fce4408a22868f303c1a3966e8fe304cc104468b8d162a3a3edd121225e3e7c8ac91450f630e1489c434f942a0d3c504468b986a1a2a3d5c7ab15320edc1d48afc8f57299452c8a5a8f4f376c80682f721b11dae34d863a8e5f0e5418d471b8b36186c92e855c8dfb1c1428246f3875230ca376c63b23fd1a2e6148a970762316a31cc4e50e5a2f7a27fca8317c60edc5fc44fdac3a27dcb248b8e89c723142ae4431921248520dacb5d036a2d321f4cb7f2a710dfe73d84e28397072cb198b9086bb29c45d08b9b2c162e0219ec95d044e28cc55f825e855b419c1338f4c85330d841ad8b8e851b02d423b427b8bee168a136cd1f0b45091637d8f6c832b031c066802882fb368c8b3413f975a2ea45c18baf1aa229ca075cba917062ebcb058a7280cb01941d280eb159e04fc122817d15c206541ef83a511de09b41468ac90342593a122c0eb159e01941d289cb048a2b840ca80eb048a2b8456782ad158e01949cf88ed15b62b5413d8ac9074e0d74566929725f610c43fe427b81d609145708065074a5d1a122c13f01d62b3c1568065074a0ed41db83ab15922954566822303420b3c72881d0827f03ac0328acf027e05f457083a5032a01941f4813e82fb089c1d288ef076a0edc1d58ac914aa2b341ee81a123be1bb209fd39f01d62b2c4e5814f159e0d4410b8065074a2b6c94b88050ffa4abc09f817d032b29541d48acd0dc60ecc3d58ac882fb0ab40758ac700ca23b456a8299272e09ec1bf9652827f03ac567806515c20ed41db8ac90d162952075d39f055a0194075813f02fa065419e875d169a0e9447780bd048a13f453783ad16e21b8c38844fd851a24449754245971e2d341b08b3b16c20dc41228d7f04b6416a19ecb8f169a0d8459d8227074a2e445bf83b907ba29bc0d0828d16c20dc4747824520b50a360ad8da11c01065609f8065074a0654ba38b9084db056c7298a8a832b04fc5c58b8f0ea605f40758065074a23bc1568195051a29bc2f0821325360ec443a8b71117209b40ad836d067a4e94980428d827e05f438d8b8084db2e3c73c80c516c105f609f8b8b01d6089c5c7850b1702526c5c3413f80ca0e94477813f0bc219840be863906b613f427f89290dc61bcc136828c8de72d5c1d38b7889ff0e9438844fd8c7205f403284ff039613f231cc17d027e19842f08065074a0ab431c977b0de609b41d28b9b051a39e41b38af5059e5912146c21f05191bce03284ff03c518e631c8065074a04fc47787b08c7305f409f85e101d6089c032876b09fe1e9c379821f06ce0fac3658e8b10021bf498c88b918922dba0bec13f01d601941d288ef0e5e4da4631815d1df617fc2dd863902fa47c437196708e5f04fc075822700ca0e94477872f18c6057477d85ff263206242de85bb023213a418d84d529d653b448987b783524852397c13f00ca0e94477872f0f6324a43d5c69d23e11cbe075808711de01941d28195044e1e9c379850b27a61fc209fc7b7027d1c6e07582ad010e1c6c228443184f65af209fc065027e13fc3d381cb09fa078c3b580650de60d9c10f83eb0ffa4abc40088b91d1603ac11388ef055a021c9e5922508a64bac2288a0f0862103494e842b19ed0d6e1ad836716b51bb66d0945e827f019409f87a70dda078a379ca7f076e2f52376c0eb055a021c2288773280e158c79246cd8752544a09fc0eb00ca0e94477813f18c6057431cce53258104fe09f80ea89ff03ac03283e9874a23bc0ca41b5876e29a20cac19523be4b020cac227023a50d20becba1076a2d3a09fc08701db23bc37640eba73e05f43308065074a23bc075813f172203b45c0413f81d62e2c0be86610cbe0194477813f14de15141d88b711702279c2f085f70bea3a145c78e3d0a22483209fc7b101d705f433085e100ca03ac0da8e85032a271409f828c85371b8c8f8428d874a1c4438986e30d0e1b2c57a426d97264c4413641b581d601940f1819580ca2084075c17d0cc201941d288ef01d603b6494871081d705f474285f50bee198432f806511de1dac07589c50f4e0fac40087a911720654076872f1d160ddc1ef86b51c7a1f84372947107d22a4a076ce8501d601943d3876b138a0fac40087a91172065414681b5055a13fc07687f306f10656032828d292e1fc414d8e8a81d705f474285e100ca065431c80eb11b61b32075c17d0bea17dc330865f00ca23bc0758bcf06ee0eac35a8e3d16f11b363b5821707d6201443c8bad0a221b2c2b586fd175d18e60be876b1d0a065410b83eb100222e42f08065074a07640688bad2ee62e920cac19500c906d60be8e850cbe01941568933129211143b986cd292e4a5cb688e8b10020de43d488b90d160a3414d87f082fb06d45c0939f00ca0e949f887ab138a06d409f8e8502fa0194156876b0f4e1bcc1f58e8b10021ff445c92af0c7206d409f8e851726) (ReplayFast.packedGroup 6 0x2d3a237caf31c0d100663b8c75143e31046368ac718ee31041db8a9c84930ed41d98aaa827f1a2c21e40eb827e03ac032837706f20c44124850901d60ddc1bc84490bea17dc3308401282a0194157834506ee490ca2a848b175d100603282af0c82291401f80f912290926984804127d256c404440eb827e142415c811d0232048403e808306ee0de4673831118b603ac1588e47129609242df846f281a1002308c2691f0510069848e4705d604740358afd080111be14b88d3050611ba200d2f90c22100459c424986ee0de41888e4712960ac46738297010601f40908119023a0d1403584490c1e16ec95286af290a50dc0a680b70506121465593c316ce0922308d1bf23b23f1c30891b48803040420085b30caa5ca4ad64401a36e3f24818809d080111be35788e881d70ae4a0682b9023204fc673829706f2142415880eb05561dc422485bf0d322382075c5090572047409f8ce7024201f41bb837918b60ac4237834504b24a9422484090d3a03aa607d03105ee43ea599cc0f286d285686b82f7201124ee49d907e827f04fc1bc49df860e5a3209fc509027e490c1bb42c3807e2d64523413f827e0ddc50a82c3088e17d42fb86610cbe277c2ac8057122b2d643ff82af18aa2454baf49df827e0abc50a82c30cc215c428494550586111c2f0813f068a122c4ef4915859e38f439886af050a596473642c3827e0abc1bb813f142a29144f187ff0c820b0c01f8b5918a6513407c82ab122a4be43f1848085872854ba593e905861904284945506ee04fc52289e30ffe0d14599804101121fd407c805b180e0aac97c93ab175f370c5044b338a12112257dc3ab15f5216e42d9066942b0ae409fc13f06f11f3e8e2826920f51c061d18e5f255904fe1bb813f0f9e020c03e812102320474032850905620a54a2a83d3272618ac3808209065a0aac39992f703a63b8a380c701051922f650a8c508f9f14241bb9243027e0e9408e834500d6121ca068dc328f109e613c85e70f9e22f48434a15942a143c62c46e9a10209a48e5413f827e0de2124cbaf17061ba4a3c413f8242046409f808300fa0a5c1bb8cc5063504fe041807d02420474124837900ca0ac408c8377027e4bdc599413f8a120ddc03282b1024204649c9813f24621cac599d6e5055504fe1a2846f027e2cca655d6b31b863c22651ccab1946143c5164cb79fa609a48134ca984d2463a602cca905712a6e54d8be5150a0edc6024c5b8106092262bc0650561303e0108c0f041123763f888dc95372a6c62d83b9152d2a6e1d98de88a972a4454d45098a12152c5b4d40d05711a2e96e85d48a1314242a582b9023a32da284cb6918ae152c15882b90106048408c811d06f20ddc2228d4b00ba142414a83d325ee0aac662972e8a130924158829507a60de41758377068a142466382ab198a34343fa82830d15343614a83d3041252143808ded19b334e42554b698a960ac415c812102320ddc6a5832d0412020c02e829507a61c0409081190c722da42149732998f2bccb424c5799ce315a662c3290fe24afc104483b859e20ec6034cb79a96122a658c0651951152e2a5876100ca1114654d39d055d322e21584650b451a2e6e1868a8a9701740328a4513c60de41bb84451a960abc62b8311062a322c4a5864117be30ec9f4834303fe152a645cc8b18ae019415782a3045a1774157829d06f20c541888a4513c61ffc1bb8d4b0d3e1a642d184e5245e06bcb89942b09564c9a577c1f715dd322e02e8065011200fc1bc8c57062a0762345c68b2e55152e15592f90a964f341484c579a9613b262ac48118a700fc4f180d8989f073c0e6820898931ce47684c3580521fc609787f0986718f42ef4c2795a22e7c2f38b9c982b3ff417b90d0981f0d0c0d4932898074df49464bf9826604bc9fa82e297ef2d6c57285e717ed2fce5b7847a946b28d4658850f19892dbe30a8e1c936326c45b74b1f8c1a36424d8d2b3136212c46544971962e2c7c259897097ab38cc2d693e29793352c5414bc1adda2c724f4cb9713d2143c5cf4b7996f225120f1c1e317012efe1ef8e7e977745ec7de81bf20492ee67e281bf20592dfe3b9844896732dec59c4a878b26162c2cd8a8696fb278c38b4b79a8aa18aa5b8c31d1e060c62397c61b288e1cbc1484b6f935e329c2598cbe96db1ccc97b8ee296d32eb44f58b8316ea2ea25b3cbad13d6143c5d24b639d4a2ca2563c749158d2d7ea818c7096732e345e889f516722ef24e4c9c915492d1e1db8c26968b368c8d44b439b46467a59fc91d09592cf658f8971096a2c7255acab518ae32fcb058cc696770b3c1cf8731180d1006019840096731d5456349d39642274c2878b18956f332462c83b7156d256e4ad89b30a1e26aa595ca3d17a12bf6221931295eb2bd418282f11fd12bd686e82f720212bbe0f781d0959b08c46bd44c38b4e130a190c30506412b1e1b492b6957f056c99a40a187de0282124c29704912a660638dfc952716cc0964a8f852e477a4f8c03713e12a2e2cd8ed895072fcc09845178cf2145a0d5c1ab191529a61f08abe94b30c449734a4b888a2f22497c243125d28fe3a893508ad316ac2b444958a1e1252518c6b52b95165e10f8596920b0884bb1426f84de5712440c881120928962558772944726546278c54941f4cb458e4a099752)) (q (ReplayFast.packedGroup 6 0x311a57dcb011646516457d4b1383fe513a584c10512d12b2e929942693032ea45d184b1130129862a28a608d2f1a5c34d85a2847708ec57f8ae506be2c4a548c46524452746b54910888df2a4423749cda27a1af48a048e98ec23012452ce792e05178ea0a8b6880db01b4a0685e300d922560789462886f5e0c21b47e78fe20b92347c0ab0d1d1cd611282b88bcb1d849ce45e3a82a0ae224fcb3511d10d8666389b485330574921977d04c10a1e4b78b0909622c3a036c18d00d9001e2e8800684770d6c625836117c508de1ad82991699054e14382aa80db054c036849f046e26fc54a8adf15ba455c2f285e305d608ec3df8769228a486c8ac45f39b46449224fc23700da2a540328237137e3d044a782af00da2b6c24f8968846f01b42f98ac280db01b4300823700da01944a789bf1e8119fe6b18f648bb72e8cad788a5147d05962048baa80db08dc2f0806d0ba619fc0a9806d13e608dc175864f137e3d048ac909d005e03162d982410c1a2252036c0c5046e054c5a98adf15b6272c56b806d15ba1254567406d96a6272c56f87530bc20bac032896902ca106403684b115aa0b2ea2a82ae80db2d4c8a28f65238241e41ac806d0b661cd4120416593962b7c4df8848818b08dc2f0815305d603142e981650bb60a94165867f937e266a165c8ef017a193c33085f70cfe26fc2d18f4122b218143f340c5846e17840a982eb16a657cc56f8adb13962b2c3a9951f018a27344e89159117e5b0443c8a0705962b7260cc4ad01f64e6a603c0cf1a6d08de11b8ac293c3452c84d92d11f3908de11b89e10c022ece22585d10bf616ec27649e1958627849c98b2893c32b0c22589ef0bea17dc33088ef0802054c34c85a313c22ca22f8c6550be12d4e5a996d0975f16f498f4437abe610dc71685d906812ce620496f6953b16cc78796c31f0d28963258a24952b4d8c1398c18944b03f41554a1f8812036a4fcd3df0b4527de61e8c7093e70a7415749ed89560aba4f0c48109ca13ec5b747ed853a1fb24dac2af057203c415549a19a561d7ea2a82b28d2b16ac2d891608d1f0abc15c8117055517b63f882e881bb02ac06e42358d2a15f434741df944a4c9a0a9c9a103be193c03284fd046a3d0401785ed26c65b4432f9159228a16cc4da89e100de04142588f9f13da27ac3af815293c313f48ac85b32da23d0401780650c9e26042048153a242112c20387f7101e054c84e49b593e601bc4c345ed89fa08d47a081df00ca193c4d08adb12d20b2c8ab876f0b5a1efc3b4952d0bda44bc2e3905b0ee6127e7a08453228a04142588f9f15aa2b4c23f84aa859701944b49145020a12c47cf8ad515a65aa432f875f224108d611a85f3134108de2048b28846b077c032823512ae27cc4d085f50bee5c2c4f784fd0ffe193c16589ed09625b242ed84d30b46452c3028b291a1210244da4235ae1627842888b5709fa077c032898700de08dc11a8215134227bc32782cb17660394594840908963cf420c94c7101e49945c5875507d620147a2882f0c4a55c4303849e93c35c2c4f784fd03be01944d089f7179a262c037806513160b2c79f84b1176d276e8a482751e7d1e562048b1c859701943ff940b0c7e10a42568161089603dc207802883bf13f40ef89cb13ee27d42f382cb001a2ce48ab42cb93420b2c2f9d3cb16510b2e4f781df13ea27844f989cb13420b2c2f9931f0b7616f449284af089610a44f645f393de27cc54a8b28859717cc165931e8be7077c4e589f512ae301c4f941df89fa077c2f98b2b26c62b722f9c1df09fa26842f99363153917ce0ef84fd134227e42f9851127962eb22f9ca1f1799077e27e81df16562ebc56e41df89fa17cc5d789ef134213f42f9860f0f2a14444ed81df1759276e27e898b28a201bc79f479593de2684307879503be2ca23cacbcd13de268427e85f3130e01bc10a8795056647b45d945f38bc22b7c5648adb04321444006899b2c724c7c2e8905b225e30b44ed959b0be530b656d95df096a34ac4b44c1984e23dc2603c4b52d912ebe0068b39a63e5b420efc40903be13949b9848109a2032423e4afd8caa4562563c4e108952aae1509660953b2b4cb54840922412a560ef94812d91289e07882ae943f179c7a181731ff9263e032898e93432b0c27e89a115a1176e92391f70a02140c2ed95ce858b0a541574165858a096c3b9825d02ca5df24d0c00d26c63c44b684915944e01bc4d045fd8ba217f2474d111060e456a345c7f105cd170648e84a68a970e741cf8283183111be2a58c2d076231a2124c249189a0ee454a442f824e04a487a40eb81d610061f082af98ae0aba1aec9cf170d0ac687b82f7205903ae07580912e5a019408c82b10c020ddc1bc835d02ce490cb208d4b08de12ac21785c10b4611945c9435d86f20ddc075809102420474b9b95b32e5a01ac1ae83a519ce0c3c2008e83078a0f04a3588e9008200a498d86370e523bc2200c3a501220474345806b091623a4a35938908011a2e04880650562048408c811d2e6e56ccb968041005234a43fa86372eba1a2c2c5861d090e539a474c48b27f90d761bc974701d60d14048940d01220474a3581d906b91dc697c84aa8d1734a4048806505620464b96931b243e4f52237c46f176a024403282b1023256cca9497830b26301cba745098c46) (q (ReplayFast.packedGroup 6 0x14dc209842e8a2f1eac5ff442f844e05ac0328e8f030601ec984837118a60c7c557851717ee07f481791d121f210bcacc92cd0e41145e1a28917056230acb668c890a2e2ad62f3865511ae312a557c371154308cc50cc327065604641ef8b32922f1a1c5ff87ab2bce377c2cb8c9116151eae2858aa10a82321229bc5bf044e48f4a73891688df5e1c23784091751145e81b82f7220111be1138087031205640ab92eb08de4e04477819488df30bc3d5808725d6103c20484e1155e524c29b8561010e4ea411392eb174e06240ab8517297205aca228a1905d60c5414b846f24e6464486d9185201e02b409592091f592abe61787ab0812158455983450d0e316465d8cc9156e37fa50cc08700ca2924999833d1e4a2c82462c73313691eae2b08227010e06240ac92eb27a6103c204834509c216fc3438065185e1eac4628315193a0a5c9398c9b052e142c50c8d6508e22ec45c38e4f15ad286628585611566314465a8aaf195a0edc6ff48c58b7e13840438409081e30bc3d5850b0ac24bac11393d3297201943508a490b424a749398b5715664ccc19e8f2516311eae2b092eb068a01943d58e8f062a327455a47ab8ac24ea411392eb174e06240ab851702b20d14343816b00ca3a3c1758315193a0a5c9398a191566231461d8d65043e11c4b6a96f70f56391250cc06502022862747d3a9044e4bac5d38370985f021c9d4822725d62e9c6174b57818e4e0250cd02d1ede475421796c10b66420ca64931f0bce474a22bc45716ad265e22b8a19042a265a742cae10a8a2b6a73fc1ff027203da3f2c7e507c539de494974a9ccf4a3c1958c3a9cb7176421f4bfd97fa2d6a504cba9175a2e942858a089ca719845b74a1988ae2d5c50c4ad995b22b6c29f8ae09ca3164c12c948505223a6a722d3e11705390e03f83f49c7700e43564cc79f8240a40df917e8dfb008426a86fc829304940a44cbf9f860c2c7bd4b57843a38ea574c7ff005232fc06a4a51998e29424b5c96b15d212c457546b3969a3a2c5ab43e78d660f9a4dec8b306ed254e4a989bc935f01fc93949ab935e142c4d54e33862a4cca641c5f5190538b688982f1219d177e39485de821703940854e1d843652240844e0f8f0e112a706cf1504ea4042654cca920d5284e509942693b7276c13882731ed1361e1558d87148d37d694485ad28c901de3be800b00ed32fe674813898ef1cf4b1a46479ac232fa30bc64718ed054e07a81528553185c1544533816a14ca4a0c7ff00ca2502491c7ff00ca248a6b6c3891e4d1976319865c87bb0f7470642d78b420b5a6b4c22f1be914b62ab852c9817302caa74bcf8b7635a2355c7390d551c6e30b871a978735b45614a41844e47ca21cc2f10871063e0c7946a93130d44a184631868a2902317c62f0c621ee24c1cbcf1786150c53d442d885a338a083c9891306041c4c34c6983ee07fc63441c59bd207140e18f769c0f3c3413a8fbe9bfb5c448b24c9f955615725ddcc9f177537b60ea819d0346137a6f4cfed222607047ca40118022157266cccd91449270632580fd13810aa615496209b830a9c15a4d7d948e0ad24f2cd7d13ca37026f0c0851bb701fc014473d8e521cf2509c03714251b06b44968b0d821b148e54207840e114a6c5cda3221135f617f82fd060240524e6c9cd22710b863f882e09803129c254872b1d412c6e58d8fb297fb30042858bfc9af7488c254864708791a0e34181371a6d334e66990389aaf016c7024d55a2f245f435e91809aa3008409c84d908f503ee255877301f534de07b8d29923a488a692d5e503a5347e26092909a2b140428187292bd1344e01c80351ef5327e64f8de09a1b08a40c448f7803223da614cc2906e1342600b95f09a0f04d40144cf586560e2c2ae4ce381ee12b2663c3dd05c131d601480f71d3131ae2ec93fa988331c46398c7518822c1c7278c6a997f1ffc67a83f480e300bc038483390664c82344c6891ce1327e0e181c51ef5326eae48cbe80d301a40144a15942a0c141788fe48f4b01bc3d24c8388561132364c7530d91098e193826298531abc3ee40fb8952129c07d96e2968f07e40f881d093830e5c67182088de727043798b4706f60ec44e04be5993e326c2578c8296232bac2a28a5693bb076c272496f92de2c4425a8b0e93b310cc92149d793ba275c29f89d881ef03dc8fe4a97a98608d21d6cbe5152e0eb46144cc5a3ce31ca65cc50b163132ae35e82349827370c37a45df8e56177a3eec7dd06e11aa63548c1298ef10cc8e14c6d8e7a1412634c0b90e09316e2e3858e872f08241cb868a98af1fd41a14c55837e3f2a626d6552a651bce3798c4c828f1abc0a34c53a48e0dc2271c7290e621ce42714307860e39da61ec1352e290fde1ed83f6985b45bc1349064860f0c1c17891028e7b1cc439c873d09c52fe65fc82e497bb51548fb8a2493bf0db4075439593be341a1afd34d23ee112211bc23706bd004630d8395002222a20cbc75d032d2a7e55284b1153d2e8e3ae8cb096e711cc014435f959e2b7c1af8ac88e1b1b7438640698f5e01a240fc81f0af50d1e1a38b5b17ba0d4c5f149f98ca627e25b4c0d301961eba1d5cb8116e60eac5d049798d3a499a4bacc83134e12c464d496194f6258c2588a7489ff25b44ba896112f1092612484fe96a71834ab74b359972) (ReplayFast.packedGroup 6 0x4932237c401041110e6477926a87c304ac1f0822703122a3c54c82ae885f100462743e1924e04aa1cfc5b724b50d862d483e084ef100475a41638c1a10e20acd1cb23764b948134123944e048a095c12b09aa010c0ac85bd085d05660b180df044e04ac97593a9174e062426a8297008649cc055827702b24f4c1b08227052e010c93980c927524bac5d394b9082e16343f3850884ef089c14b804324e602ac064818927524bac9e9831b02b2089c5d3827706c248f213bc15700ca16242c6895d05d223141d042478c460e7ca9e416380ca058c123822702560624975846f09aa010c5b684d7019209dc3d744d780ca48f42c4895d1369135609592f288df089c11892f3008602ac9394247825610342078247085f089c0c480650a9e4c7cb1c8c3f0d1e49ca123c227031205649d492eb174e4f4c123836180ca11448fb8360848f103c11393a90462091c93943e18d7a1a320fac1f50d65091e055812282c7089c0959364822b16f408a412b8102060c06f822709ce058c1b6812b052e091c26a890912260c6ca7687b729d5091e06f84e7063607eea76842e8257019404381630c020db406f84e709820d14113830f0256134426a92492f0e07ec97b88f7080202044848913044e0194190921483f70f840438c9502d6091c0fd43e18032239447a88fb252223fa123cd031c0636241238eea83f70204484807b044e13e490a412b82c601941b680df09ce060cbc381fb25ee1004095823104ef08bc4da412b825609da158d6cd205a474ca3490f684ef020403d822702320abc39682091226137c059859504c2291a0fdc16300ca021c300836d01be139c040807b05620f8468180bd2d9a24dc2fc8c9503f6135c26c950b1982511413b8c708563058c187808701be060c1588dad003251ba158c08702d611bc49b82b088df40b487b91d70072250cab642b1810201ec27c8a69055d071e15887430861058e0b1829701be139c0c1834506e2352418f8517038e11ba28bc0870102089c26a89091226485452081a9251a28c42558e9e88df037c27382970256021c2179787192a11ba218cb3717ee476c8178a1721f1058e1e880df09ce02040c1834506e2352418f81c709a613542188163129629a4117891303520f1a218c22704660b9c1c48430838f089c9eb86f12612037c273808700ca10bc237851717ee07f48ed902f038e43e228bc42f010e019459b8d9d126e1664095851688df4c2403282b103fa5b34615859919122ad4633442f846604acabe4321816626d2095c22709b2235448940df8b7e037c0c68efd0256034495a412b80ca16fc06f818d010e045477e940d09c204ac217869d0b7e063477e8065010e04540c68081044e062c14b87af0356032404a815b010e32540808c1f222645747fd8fa10b5a0c82217c18d0102089c0c582970f5e06aca06815b02ba055c04380652d062d242178c151c5a1e9c19ec5170b3108061329088825701942df80df031a021c08a940d09c2080434e811d044e062c0c680810b7e3bf40438065022a08041758313067a11bc0ad816b183e3e7c8a790cd1ff204ac904915888df057449b8c9503561eba19ec2270316056c0c68087010205ac19e822f0f5e02540648101183e357a19ecc1f06450806113818b02b605740ab820103ee06340438d7f02d60194b418b4907a248d438487071c9a0c8c19e842f97ee07f48ab433d80ca30547088c8d0caa2a9a191d0cf22ba3fec82e9468822b17f454140df88de0454217811501be11bc1a285bf0d0e089ca73807b01020344a06930f03b2493418a88fd003223cc47f88fb2b0e23d20ded473130504fe0d48322822b5e1c0de8315052e0194237860106da1a6418880df09c216fc3b1811529ce060c29b85a1067a0474b668c95027e17e668182691dd504fe08c94e700ca1d8c1138209023201ec14b8065090e02d448981a5027e2cfc2998e27266239344da433d89c2372c19e45a1852e02f419e8c95205a473c8e99187025216b4521811d1f8914de9768ccf0a6e31b219ec22711aa1c744894115837a0c5414b846f022906f606f85bf0d421b3c237940d00ca16fc52485f90d4219d42d08b251a2e1a1c113876306e230a41ef815b177e0cf40c481f92e32246c32581bd03fa5b3464a8c2b0b3232242f38ca119262aa450287ee837b32541584115844e4ea40de40df88de1384113869d27ae045406f442f920a0344a514115844e0dc4629815b031210bc1ef8937022910be05e88ef022906f609182272946010c064927281bf037c217822727ae1a7423784e100ca18040de837118a6056c0c4807b01021c0449b81fd0b322864615470186e2019455082b08b335b3464b85e719310ac630082b117ee474a0dec06508de037c217822727ae1a7427085bf06e2314c0ad818929ce01ec04081bd126e5b342cc8a1906e207f4032860115ea1c1c38083c6837b0dc43438065037a2a840328601192e303caf3865519011c06040807b02b60f7c113811d02320abc10484871c623aa438041bd8c022fdc5ad8c0d15d62a245f4902f037a5b522cccc91193114de358952900ba11944d640df844e4f5c23784e10b7e01940808dcb0dc248d429a81f703f24bac48d94e7261208c42cc822f07a6118c23f82952a52037c6678019126e2ac4b92442f844e4f5c34e846f09c2)))) (q (q (ReplayFast.packedGroup 6 0x29c42b8940d0cb2258c4818a7487b729c453f846107b601ec24e8a7d2c46258453d8a750912258a24ec4610e5612742ba8a7a893b29fc23083db14ea01ec4b184b30913039410e849d0912043a1edc739285e0f6a230c9bb08c229fc53d85110a3e29f431f852114e9147e2888a710a3e258c50384b510ee15ac3c884892801147e10c806514fa29fc52a85110a3e2bcc53a451f8eae12bc9aa8a3e87b729dc2aa862d091a18fc3258a7d14ce0f6c30a8a7b0eae1a3c25a8a7312c601ec07989bb14fe295435385e706d65dcc3378849117e22dc20c884d0f764dd4a41851f14f11a3e53e8a7f0d4e142c2b5896300f626ecad7887514aa22e42f3836b210d1856395861526ae258a30ac63f0c964a0a2b5c615042a29d43258a670c7e29f43a8856b2b5d18564dd969f14f626ec53a864b14ce18fc53e87510e720874538942f14ee142c4cc856ba5422952244c21d017603942b58511091226ea2b5c99910fa201c53787b314a912263a987330e5618b439c88e70a1629dc97693210d9e134420c882d28e629cc204936d0912185457b449d81ca18b439c878d0f2220ac43b849d133256bc20c850b13764c8453b452180ca258c3a9852100de2952294c3450e850fe62048a72817b29ec0328a7112c20fe44dd863f00ca258c10e8a73017a15ac2f08a7f0a52111496184a708aa118c232868f14f115ae224842914aa29fc53b806512c60874285856b10fa201c3d98a6e8d1f18fc0328963043a239c2f085f50bee29fc2d18529010a11146718aad095a282c53b96210a164ecc2b58a6d0d1e21c2294c753089601b4214834514ee142c29440bd8c7e0194473856326e602f4697944d2752320c22991f51ab617dca3984650b461d743398d8487f301944b08a7114f629541fc8a7723da10a4b918a7f14ce112453587530a221784b0843f994aa01944b187a50892178453f875307f11e9652a806512c610643d28a7e8ee318fc0808d2f289a0354205844b083210a453f8a550f4a29da3a1c06b00d91c8653e806512c51c767078452851f0a3c2ae47018e0211140d447018e02178403d80650e3a162439080eb13351c86988812100f61c8238ed311024201ec38e87218ae62ca238ec065263e58e438e45db80f601945d68bab13d62b4c5d497330bb51c76380931100f62f2408e806501d626d48ac91451f3e44848978b790f611c06988807b2dd51acea238c9e8d6301ec075468f90b24eb2346c5b70b7244a2342ce87052d19d654b8d528c37480408645f9812201b22d0c4d10f9648c4398960c8b33157419588ca8b2300bca7b42fb85f654422a7cb9d12fe12d45cd4537802e0074046453183f239fa219c43318ed0976197825c8a2f1be411a9537246513a65678adf13962dd456d44d78b1611e226ac7290d090bce1798c78827f2dec09f96a2851f186c147447188e23df45dc4471a01a3eac0e0918688d7409c18591ca88632aa46258c931a4232821f0c3e11759105603d80652e6610a44f743e180f601945d48bab13d62e0c24a8ba4808b1054022438983823f1a09fc4af027d03be07780f3279a27fa19ec68b06850c8ea718b908643171c12942e989f6176433d86b685ab055c0c542b1a3c60aaa123c5d50879089e4a59485087d07f6937840283971dc45ee41b597ba0aba09fcb8514ea0ea45bb40b381661fc41c98e2081db0a9472540df81660e4caad868a80f7037c08e807b256a037c0c1807b044e04642008209055e04fc48840df81da01ee03d811d268e01ec08e80de83130c146d1414b839606d206fc0df0296114c0328bb28297089c0c4807b02960a5c5c980c9019e1eba0a5c07b023a07f4036408789162e4a03dd78700f502065b883d080f70204043807b0296037c1138065023210041578ba7242a082414a815707a6244c123848b1881091e6bd80b717b90206040806c83f7099483a414b810207dc0a5413f852a0f4a040c247052e02041b683df25e6060c08c891b07be037c11384e50a2e18e2040c40106e24bcc1238081052e1a7c34c92f3055e23840c181191236089c10480df00ca139431c872d0561020614b80810306037c113831b09d22a2c56282e903f653b4484813f24290ac692483211225091e97980810306089c0fe836d07be046415782091d5204aa0fec0df291a0dc20eec5411731071e59092b919722c720d4c0650c0105be2388bde822b04d408a412b878e0e340d281a90712492cbae4115816a14c40b740df82564fac09592b507c204741f08087038e07f409580df0632539c2c6858900ca0454113931903164c2c0ab82e903ba0abc4da8bdd0e564d5c5af86c1175907f61f08087038e539c2c8858d00ca0454040812b01be089c98a802103fa4f5c91883d10e4e27940c58b5b03ee056c35f82e5048d07f6095822707c2020404381c729ce164498a858d01be00840c5815d02b60b945a7964b166d071ebc3806507c2021c08a808100f604ac06f82270316139c0ab815d02b6071c73a831929d60b540ee8cc0838f056c0ae816b03b60ac400c87af038e11ac24341c782b6076c0ae815702d6137c2ca895d064607f40e34323966e0c8c19e8d9c85635b341588b37162210c2100c20120b910e6aba95290d624bb21f0c12b00d90c8e6698301064504ae1f0811d07c20204113812b00f6021c21c94e70b22) (q (ReplayFast.packedGroup 6 0x16e403a8f8b284e20543e381771e5a0d2c85c8187213209c46758fda869705dc796825384ea5aa20bbc07b02ee03ac84c41778e0242e413996a880f3061c85c407584a642e403a8f2d0b7201c48218187213209c40bb807884a701d479682750b723f6c03c8173216901e6080807880eb01c4821807b16b101c603a86b100e101d6038874f21561c0485c85ad2132094c40a87c700e9094e08e94271f1501d60388701217216b432d8fda80e33cb4133804b069a42e4038825300ea42f2129c101073d01d6017804b0202099c03a8777240601ec03292a50b86094c18f85ef06e901c6017804b0202099c121834d217201d43bb920300f6019484c8071217a16ec2fd85c304a60c7c1a585ef85d65afc85d434d84ce00bc025807b0202171c2d696c300ea0bac3bb877f2406223c8fc85ef063e0d341ba90988e9f1c0485c8269216201ec6a596810242019485a8573216e5bdc2b18409161d1cee0df80bc860758e44da41878bc201945d780652172174c95290bd048642ac3808f2d26b6080c847866b030e3f6a101c07b04050c061a2806c80031e7c0b88303000101c684c8271020208fc3e2877d2086012c038817782ee42d211fc5b7005e0c04138823e8d1f277c98541c9839200e47f544dd80ba110c04541c98392413434791050b8e09a42d690f3220e195426e47218e021114ba6468f8e421cec79c868f0496439239dc74f0e421c04222873b1a825d3401f84848e9f1c847f581c9209a1d3c79c8701088a292c6a0974d1296439401f85b9298e3e4c40a87c70cb64354883934505d60dc23a7c7211fd643cc0e4904d04ce1a3c87285bd088204b47c99107220604142d996768d1f07248268feb0d1e283239dc721088a2e4a390c1c9209a439c02a8feb0e423ce4133873b0f8a1df477690fc8e77441c2d981811fd51c8654184ec8cbb1c0415c465b84ca33aa30ac48d0835164602d8a008393164488282af053a424c15182951c16185488385b303923ce402d87012f3e1c7c8728f9315964bd20e4c591220a441c32d8baf21ca0ae403d865d05d6072232dc2af0b2244142e98615220e196c7c9802f00d60a74849860d0c4e193c032956f21ca16f412585ff21fa1a9c921941513de4b0450f46a78c4e5dd41bb92c101d1185630a8f3921aa09c47f5831919f5185630a8f930b22441402d803f0d4e02342238da321c918562c89105055e0a7484982950cb63ce49a6925714962a0c872844f220d164630a8f3904ea0abc14e9093052a1dbc3de921d0b5a441c306827f001216447f5868f82e643f230ac2af053a424c15182951c16441c347871f0c2a3e4a38fc05b045e00fc5ac811d030606143258ae91a0e0822347c6a706321a3a353d0d505fe3faa347d0d50d1e43f230ad2f5243a224430a426b8b5a09ac0c0468f8d8a2d6a337c6231b4519761bc84fd21a9196e1579107052a0a7484989fb21e5023e3c48024811b023403d808e8cb33274075464b9b72278a316c8b301d5185626190f287630464514412d88fe48f2061c09b0faa1e149328bed01860ec409645e7807e5734476811b10450ede2f383b9076e2b8a2f3ca57076a296a2b7c7290fb915ae51997748acb00ec01b8f7e8a473e6c89b86551576509a290c7170dfa4b1a28fc3792c120dda25ec21b021112be37195ee893b34940ec44619812118224cca931fad118690f81d287f3238415a436b806a36aca1c4201a0ba09cc10042b183f20684158433d8b1a16242b2421983b211c405e41e78e760cf20a8c07b057102f60a889bb00f60ae405e81e714a902f60a889bb2c4602f20f3c1e714de0dac0a889bb00f6258ca0a8a7b0eb637c476680e114ea29fc53d821914e212f453b41e783ce29ba1edc1610b9203da1b5c15113760dacbc38a7a86d70f6c53b836b043229fa1b5c56102a226ec03d836b12c50866285821887b705444dd83f926421cc40ae927f24860f6c53e962314f602f4035818d06e229bc1a288d712f251ca1fcca7102a226ec1ed8a7d2c4629ec53f807b12c610642148a7514de29543d988050f2620bca008499017611542438a7287b729fc5388151137601ac1ed86b514d64f4c3a881511376057403d896303e208a45378a7b06a63ab44028803105e0fe49bc8a7487f322840a889bb00f6258c672865b08320fe432e43db94e205444dd815d00d601ec4b192a3264229d420c8ce51062201c0c683451d5a29ba1b5c0bd096a29f210cca6f14aa148c0f3c36714fd02f603283db11ce29c405e896114e6102ca058c7515824dca0a8ca7102a229ec1ed8a7f08c229dc0f3849d00ca2524b7841e794fe29541b5815114f61d4c28f82190ade21d445c81e714fa179c843871f2b15079e0a88a7b14fe1d4c28f82190ade21dc3c88a5506d601944b1806f03ce4f22230ca5506d6054453d87530a3e0864230959b2a5e179c037872088c329541b5815114f61d4c1ed849d00ca29f42f384af08c1147e0a88a7b0a2229fa24ec96302a229ec53884b512c229cc53e877126e5122610b850f0d4e0da4a9a4461909229d420c8d2a82a312244b18a5500de29bc1b2821708c229dc0a8849d02fe1ea440083eb0e9e3a0c540449d88c229dc2878a7e891329bc2308a7700ca29f43ac8a5506ca15b440088b91a7e29fa230ca7f08c2505453e446194e629bc1b4856d042e) (ReplayFast.packedGroup 6 0x40400080bf0006025404e8099012e084c34a8407102a1e2c0608239010601f408e84e300e208c40d88701029a0c5c0b48c21260a052c8f44169a5f212141a5910c829b138c14187010d2a04ac0388083046201f4014944300f6047470d8121023201ac0b486f1029a4be489f8523227905361d28c2128f6082416e82e1029a07ac40283e313ce2d3409e879682d30e94041807d023204842718231050606c470d83cd184205a410483d526ee1ff4108814d0ee905a6271812b0e020f441758c450be605a456742e1841a08444f342dd87b20f545b042398e02047405f800302021a5420388150f1603044079265101a1da43e3823d1b463b542bd8cef0afe08e2141d50b1c2d08e603d80650202323460a93c50bd2158451e8872842704ac03880830e0201f408c8121023a138c0008231017e02540148003224e431c892905104721cb47f7911f0ce24ffc17b9629075e2d5442387c4817f0404170911d067e084c05f8783106a12ec25f848d0ac2122c2ed400182020004170911d224e425c89284c311321e2405f821380663fba000ce1b00ca04040018095013a026404b809b1bae426c84f903f1baa000484b90a10b56171c20385690caa1db46d4880d278a30e430286090c0e00643b48213091a4d9c01485e90412510c3a9814d0e0a309497f40718256138c03d811d0242046403e80830e02040411980711a960a0c2f782dd012a00a43f88d3b0136375a16ec2dd067e0b847d18f9d0caa3e9219fd11d224e195489242e18d2a50a216ed1ab05ba3e8c7c08dbd1f2d0b76a1493ff07c10a0e03884e3025601f404182e113da08cc03d8119024210043f88029012a352c08e84850e02152c21f81f70b2a02e4141868b05d6040419f82dc85c3020c119807d00f6046409084e308021fc401480711a960474242812b2be610a42a58c69012a100408e812102321c04569828305c20bac19f8ed485070a0c157454b84660824610854b2be6396c1a0454b8bda53ac2ca867d0a0a10fa038c0710256138c08e8121023201f404187010202152c2c68f9c8a97046409085ef023a1c0408085c32292417c8999161227a3b3c2a58a388b87046409085ef2d02047438081010b8644d48a5913f091e152c2438b168b87046409085ef0e0204042e19137013a1a46b9e803529ba58a22e1c119024217bc08e87010202152c2e145ef8466542c05b8c348b87169c01a9629290e36cc895458d84663e8c7cc8d3b1f4a3e0432a87f1107a00a405b8f9a8a9708cc6ac8ef50fe200a404a80b71daa00d405f87810f16205c44d854b20be44cc767913c8a9709a493d905488cf0bac52989e487c34494b579096875f00d41348bd4867327945ad40718256138c08e8701020201c4b9e8f9d22925abc84d41698caa4e12038c07b010601f408c8121023a04ac19c83af05d608cc20087f1005201c41f08bf92c4a05a21f0c12b2be60f840328bab09c61c0403d8b6715fa455a1f0c7011d4901c61199667016a57942c68070875f0bac119806508021fc446283e118420eba1f0c2eb07420ebe99489e48673138c08e82330256048408c807d01061c0408083390fe200a404a82dd1d4a0cfe0808bc715a50ce66818e291a76537c6eb42dda2c240d47d242799dea09ac7bb412b80ca391c095807b023a01f409096e1296a138c08c80830e02040419c940d04f20b746a58b63222242747cf915722b2026c01a85b30c1a40d46c883af27dd0b76242833f24ae27bc16e932708910cfe11787f1066635e401442dd845e12b423384650bba0b7400685a284f301ec271940d00fa5b84121806b00ca176c5698bab175a2ca44a48b6504f10ce61af811d0256138c041807d0232048411794b504b609845ee83390812176a19cc595052a48c49e1872711ba152c18b83e91f2a425488b90c525a104aea5a822f00f6048408c807d010604ac3f691f706724e247419357079a13e43938eb11cd605a219cc701025601f412d91f70fda2f7475285da825752d41178121023201f40418065055e391c19c812b03ee0ccc0b38e23271204749b983e086730abc12c80651c8e047403e81212dc208bc041870106721ca439388810b864f5c9b985ef03ee02d419f83e10c3e57ecb1692468bdf0474032808300fa08bc72383390b860484a5a937327ae0464104816707c1170e39384f90ec64e249e34339855e0964117870106721a74afd8d8486730abc12c80651c8e047403e81212dc252d4117811901061c0427c82090d222c4c19c8b6f2bf6168c34c831882570824674812a8a5309842ca85ec89c701ec4df43ada6e65baa1c1d45307050e9e2d188e102a50e7e2b9959086eb01ec39a425d8e621ca4497825c869b1ca41958a5086970eb41a58a8d074e2a121a5c3a907662f820bbc4e30a0101e62028a2306ce283a03ac021002a0a0c5234071962631241a04001800201c479640018d620002038c177281a01c482180fb216201e403a90ab00ca2ce20bbc071208605dc83890ae80f30004038904304ea01e20bbc17705d600040c3c07b06f105de0008071208604046e480788003426400090b90e0214a47964001a1323f6c17f803900ea42ac03d85ad04e63b843e287bf0f421da40c38f2d000205dc85e41879a9642bc2e287d9216905de27090b5145642ca000cee100021f0a03ac0712086))) (q (ReplayFast.packedGroup 6 0x11a437643b7806a1ab21d9cbf517de31ec258898e841f0834107821112b10bce1db8b0515da0ecc53241c5838a37a47d081bf1ff505fe03d80eb05e600040bf8437248505fe000806b00ca281403d8a2118860d54632821707d620043d4843b029e2b0c0bf443b95e2307460d8e4f182d0d9628285030bb210ea179c00100ca310c032800105e601ec51083652de50bce000807b00ca310c0358a21042e0bcca3593990f5220042b69297192d027e04f8c788bdf08849264569805e00e478b454b8caa336a25dc4bb0ea61d5462344bb99321d6c62542838b5a16e48d1408b80825e1c04540338066101c40a87a30506284a24dc0330a5606fc141c00f028501c624d901b2d5201c481d84e30a963c6a038c49b20365aa4038827504e609a478d90011faa12ec14180ea8977126c80d8569207a16c42f78f7f080e202c90e84ba8bdf126c80d85ef09c63c6c2a596a88bdf40ec03885ef10a63c6a2f7c49b04a6406a2b4c49b007a406a2a5c26704e23f542f790008937152c24d84e31e3615a4220901f009a01c46a2890124b5152e24d84e300da126c271854a8ad3126c0388600898b4a7467b449b8ad2126c78d8041207640f48158655098a0234810902b00e201746cd8c7f203d131681d84c51efe15a481e847f0caa01c46394569893615a478d458da71226c22b2c655091e49ec25b8892898b40f481d849b1e36010426282691faa016c2b4808c898b40ec81583fb8caa16b4b1484cd0f7e15fc1fd449ba076131424d902a898b40ec038827515b901c60388f1b0aca406c018903d25ae20543e385b1098a08f22b2c4c500e23c6c03285651efe2c24815456580ca16347ef80432ad240f4262847f2042182c2b2458d898a40f4306856580e23c6c3278cda898b01c478d84c504e24002262c4c5207601c42a5cf1b0bde099c7ea44c580e209d478d407180ca138c81d854b00ba016c80f8fd500e209a4262454b8ad2152c80f858d00e1152e2a580650aca406c262c4c520551596b54854b89c640ec2d680650c9e365c13982691a8240047ea901b257617743fb88651fbe1c7c2a5903c80e3406c271903b0b5a193c03885652a5901c6271903b203609a47ea805b298e2054407878b24ca15a404685f3007e1234815848f00e240822f9d01b09c640eca63880d0c9e16b481984b7205517be2718f1b045e174c1578295053a0a942f98fdf0c9e0194330902b207a18344fd8f7f005e17bcab7864d203616f471e832f0d4d17ce338837b0c4e138c78d8d97052a0a741528fdf0be607241be9015207a0ae40178d450cfa0bac96885ef1efd19f60808d97078e0f2495486f127de3dfa338d03d055e138c78d8295053a3f7c306802f1a8a09f490e87bd04820bac0c382b88c9b0a747ef82a3054a189c14a8d970be6193414e8fdf1efe138c78d903d13fa40aa326c64d0636188c5a5464d89c63c6c0178d97189e0f1c81e8d4505d6183412092cf04f917be30686271b2e0dec15782a5054617cc0e4837d0bdd17ce1939565297e00744548661263d17be2d98d97202a313c1e383cd05d61bc49c182408bb7394c30744b78b8a20643b48835083e17a428584b680a30144b88816b05d60de22e1c05b01191636020808c898b138c81d85ad0b1a350480f83ef0b8a170c7bf847f207a40843059417091e131444245c389c640ec80f94872079163681e858d1a82407a2c6c56909c640eca438cfd1efd15a63e9901b088640cc815800109c640ec2b4900104e61b1415c8977055e515459384b1282a2cc22b4c001057215a444292030fa6406c221901f09c640ec15782950b1a251c7ea458d8fa6406c1a2858c8ad3138c81d87d3203600042b4827304d240047ea82b90b1b0104000805b0112110c66b93212c460abc2049455141115a6271903b0fa6406c221901f000216b499d952c8acb337c446454b8c1a15946774071a07a406c2dc902b1efe148c7ef9263096601c2291c48b0c55138e98484ec898f00fcac444bb853a0a5497a8fde8937195481e43e18b8e37d21cfc3f500d90d2e05e864d17510cfe7ce81c11fe90b869078817009a123c263842285bb1bf439887390c3e1cf2154cc49276d0a0e03d82b684f30ae415786410555074660491e303a108e6110807b0ffe07540ec92eb0152067401f8dda842701ec3ff803f16d255a2104c29f055d053665e8b1c8257129c15484a8817f09cc9ff408380da0006358800080fb2eec05e4071806a5432000c12b09c601ec08e81210e0200046a58071226a45648308fa522c23b542d694390f7a205c94384ef073d01c603d80011a9601c409584e3023a048408c807d01061c0405f814d2196434482381692191053605f8101029a040410983ef0412026c11c905f0caa169c2e29035006a000c1608b1e8473026c1f78055006a0bbc68c82bf163d084e89990530caa169c2e3826928ca58a2104c1010412340c82f903f20b6195411892e120aa02dc014872d1f9e416417b8d0a841304040b4909f22ae08c460a8e2905de4d1404a87bd0052205c3968a5f22a105a61349486829b415c8a4912d0b4e0154b9e8691006a576c62d9629013a126ca6040bf9f3a3e647d1865504f1000609584e3023a1c040008fa31f3a3e947c08f97013319546de40038c1a24ac9314001823a138c038812b0242046403e80830e02) (q (ReplayFast.packedGroup 6 0x1246200864b2d210fb6200918d0e0e38ca1dec4012eea56ac2b543978b5a316a1b0c4010442369a1a6c03716a50bc620085e685db01042f542cd991634a2138cce903a909761bd94f880670704019423f860a00e41de412b85e249f2073d455128a04aa037c63f28aa3062012c0512006039c80885bd04ba3c4402890030812039c808805120060094166825d2012404c80384471e2a03ec2209005091e010c2d9823f162e26a4ab4827100de3f647f68a2d1eea189c686920f13622244a8e42cd80a2400c0128043047e0a3a12ec05120060094021823f04ba0a3e23f958884bb401c028900301ce404480790092026182c7e893091e2a012c01787410b6608f466d87bd0f82483c93292330df201c4270900b083612cc92d402581ce404402890031ef200949848f14804b4024073901100a2400c012824b200900960829013004a58a41388fed00d61d049a2803500a2400c07390110b7a0a3c7ec825d1272401a12ec5d304ba2c0a147c04d07de041480980252c5209c47f6934505d601ac3a080350c1a27f44fd82bf06f60a541318fe284bb10042e9829d113e542412e83270dce188c3f092a4804b01ac809803500a2400c07390110b7a16cc3de87c50fbe1e2480481051b66009496a84cf200e00247ec925b0e821a4c2e9829d1606227ca848665063e0c9c1bd82cd1fc506660338eee81cf40240738f150ede17840738e0d202619542d987c10f7e49943b49263282e120c3c240e780a2400c0cc840901cd06660289003047e066407390130b660144801900f051e3de423f90070c16402432a82ed00e21be431088930ed2225c441836120190bb6807900900a2400c80684e12016039c1478f7908fe401c80986550b6608fc2b29279200a224426e8439241e1852147d00900a2400c11f90131a82355c80281691fa106661348d571fa1039e0289003047e3504804900d202619540289003008216cc11f90050b8a039ca0b85e904d21af47e8807100b6022414c900f2f0e13842b1900b022b13c465740e7a02619542d9888924ca039c9318fd881cf1004444926500a2400c02080e71fda08fc8098297022a09a40578fd1053a016c9d094b3005249ec2c99285064e0cb46a89006822b08fc80994872ad23de2073c23f202609cca438f7901ce55a47ec40e7a02609cca0b888924ca130a06ac5b324c5014680980d501ce404480480511ef25c1c4079265098627cc7ec405181ce404480990090caa014478a80d500b616c4a63880f24ca498c0898fd881cf404c0288f1501aa016c7778fd90c1a00f46d1956f24e20bac32786f126662794073866e81ab3f4414790050b96015401e90130b620fb411f8d6f1ae6531c405880f102e4994212887b091a402476784910926401c80680d509e613d43158fd90c1a498c54987b90332193c32b86d325fe26c4105857281ab0a3c8028fd10b960154a63880b102e109427780511e2a40247679007201a297c805887b091a0454408886907fa08fc14b900f0916158c06a81372afa0fd428d8549036203a206ac28f200a3f44a63880b102e014478a90091d9e401c056803f047e3f8c6d182ed1fda03ac0c281d501a90a3e804803d1fa2404c96b828f01324042147c8150f8e202c9078fd100a23c5411f9013149617442229581012214dcba6815d091a00fc7bc96a92a8e4d14132900705d63fb42518185051e4d7c337428f88020e5c1a687e10c010146028806b1c1a5aa2028c051047e0ae2028c03100d6404c2d8864f0cbe198403692d7102a203c3bf926524c63f641478fd10e820142147c4011dde0a7400d825d051d0a6e6fc829b1bdd1a4e035823f1fda06341388df712a908fe804823f00021a4c2298101047e000478a8693200634b47e885d3000201ec032806d254a378a349c101047e000478a90130b663bfc7e880650d264044706865515b91a4e0328bae847f08fc03290130f2e1e9432a90110b7a1a4c3a08ad08f4b01945ce479780ca404c380878d202108fe8018797202616c43808f15118620543e38065020234b47e886930b7601c411f8fed1b46080c3114797a0220194809878d8caa2e723c2cfd1200a1fdc7ec474f88021d3a3c1c15508c655623b3c7671a1d1e062db8077861601da107c20f12ca254a15fcd91057e34620a0c12702811dde48f8fce8eeb268c20489b08ee353c40a1476d86f64be23acc759038607047d7475998aa463a3a9c1cb055d16be283818e8a2f16bc28b41bf9f6a06fc8b24211842254c22b2c5a70ac91d3e93b811d0c951cde00080888e6b1ac415c471181d60614918470d849613b237ed2f9128a30ec71b4073820a00ac3bf878b00e6002401246eb9a7230ec97c45eb80ba110c04643df87be1ad42da45958b2a580c13045c38082170a1b0c6bd06c216042f546dd8dba1c42353c5af074e22ba0b1c5b302c51a56b99806513011a46189932880ef00e46a994c900ee1f12334c12727b10e9e3e188830f8a00e41858669108e3c62011c023074d1a0e2d892788d03005c37e442d803e10b21cbc737072d19f600093ae8ce300049e5434d8e720d3226ec04109b9193602f886488af265c2b084568c8b1c0404841538c8a054a2f9c6eb1ad9176614b89f88adb088c769442d802610b2282c2330d050e5e34083968a070a5c386443b939601ec4b444378b46) (ReplayFast.packedGroup 6 0xa9c31d8ed719c20e7e984806c867f0cfc8a342a7873e107c33c83132bca0b9409b923505b204bc00e8021002e16fc15383a501fe08cc74183f9082e11ec0b0873d085217ca23dcc6b0d6e164c23d84a70eea2d241a58cc287f308cc243937307f231ac35b8593134211f21fcc73d08ca0d921cfc6790b7e08cc1fc42e58cf20c4c17285bf0e121c1c119839f093a18ec331866f09ed127633c85bf04660fe433c831305ca0e7c1c3841f066a104c6be439f873e0c4c1c385bf0cf257943848707046612742a982b507ce289428a85a30c3e13844e145538b7e1c2433c82330c761ecc76b84af9dba01b21cfc5bf073e127619383350666154a1cfc6790b7e1c1c38482af07ce008a153c2b9054e1c24119839f083e157c31e869687872a7c4b3439f81fe1c1c38482a701d22b049f4867906260b941c382330b76197c33287b3073e3122153c679062603fc56082e681ff19e42578707078a1c241e182e705c6008400e815f054e10bc07f859900da48e42ac42a7895e0f0c15392f90cf20f14173802105c631bc24e81f10aaa107c19a82788aab19e411994bb1c4e16fc48e42a7895e0f141e187090e0e15542cc82b90cf208cc3b540ff854e03fc6e045558cf212bc1e283c305c60b9c0af8555083e0d0415282ae8aab12bc1e18679078a0b9c01082e302be1554217828b04661a6c624428b853e0a2a2aac4af078619e41e282e7002e007411985ef148a01b22a9c6790466107c1a0863b0fa912be34d84ae81ff18fc07f44f3803a1b4a257c2b90eba12bc279974729ad13ce15c875d095e37ac666867904664fcc36e85530d1608841bc84f28aa70c44279c4f306810bd617a82ae8aa3045c2b6454980f607646668239267a2804960454780ca1ffc31d4515852a0f4c47043f78542595a002c00507ed144e002922083d700140f544c9800a21fa213c0050f75107e38487070ab9106e9a6923687ff056c1b042f581da0dda0bccd6300ca1b6201dc5bb0ce6168a002ceb3000a346c0bc82f502e600ea002c00500ba152401f82f5007605ac5014005800a39f217ac0051cfa39640bc82f507fe110c41e43ff85ea152475b85bf0aae04b420f8ec11d2a482c20d403b8aaa1544aca94c6800b109c002803b07fe1f2440b880b080e16ac76d8d8f0a2a349a213c179000a0ffc21385471db5109e002854707fe15242dc94c70a26202c0b58817084e2d646e34005800a39621ffc0050a92155c2aa8e591d663b042d884c9007e1c041ff8513101605ac40b8421008e0222264c0051cb2346c2d88831102e202cba08178883f207417a400585ea207475980051cb2107c42088191086209c2a481790a2a346c264847f1dba367c75e44c99d6e155c74a841b1d81107ebce8178800b155c2a98555083e132c26480050e4d107e2ab85551082211440c8811083e10842bc8a4e8e4f002c2be9523084116862d087290e4d15260bc8d47108e00dc2a985511d6e07042a488691371211e72c8d4702f23adc0e085530aa2152417a884710c51c9e39385e6907b20f468d4847907e5e7440e483d9b3220762708eae8f93367c4188d268a8f20f499b45158aaa15440b9881d106100ee018803b19fd144e2ab85550aa214544278855102e20444234459823a191a17acec51d823adc17a8e590a8e21a4408924f02f10bd675b8ec11d8a0bd46a3817908b2144c2de8ebd06161be42a3886b116232ac759445988fe1162289d23d0f923af428984431d66212473e45139a363af437c85131d651f262ab85550aa23b742208eb31a3639f40b98dd088b3116474a45138d7a15542a882750a262154428888b1156484217acec51d823adc4268eaf0a8e21b4434886b0f8e225c45893450f920bd441782eb11c6377452688b4909b3acc3538178884f155c2aa8426909315542a886bd1a7a367a423ca4f084120f692f8d9e874f16dc1d348318aae1554bc943ed9c661c241f6482f8df223aa416d3a9095920ae29482789047004c00d89ae9013409c8e485b30fe300e492082408fdf086cbac47e7881216f474185ff0c02092c31e85cf0eba15743838bc304311f861c385988fbb0bdc66a47d98b664e0c11e47d5854a0ad2385c70b0e250be617c807105ee072217cc2f925bd1c2e1e386e30e151f2e09e802483f71f2cb9e40bfa7fe02fc0fd47cb84ca09cc83e47b784ca09cc8454401880236da2f6c4010bd914a620085288bb710042ed464b8802192a1d8c4010761079e20081e682ef10040bb471f88021c7a2b5c4010ad51ace20086b28b3310042cc42478802091a059c4010165037e20080de81db100407647b3880233d23d8c4011381004620080108d17100434540078802001a3d5c40117e51e9620087f08adb10042b6479788022dba31cc4010c711c6e200871a8f0b10047e6422d880208b23bfc4011d851d162008dcc8e8310046b4473f880236822adc4010ab51cb6200895e8dcf100449e45d588021752057c401015d1b4e20088a88d9b100444e46938802221a339c4010ce519be20088088ccb10043f0465788021d12329c4010e7d18de200872c8c2b100431b45b5880216d22aec4010ab917ae15297188bcf512c268971689eb100403287ff24ce16d434b44f384b20aba191c0bd0d9a0c8a267d6eb12660d5a251c6410ca617dc2fa8e130bb1124e5af80652a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x28d465184b312b506ce0888a1f03661ffc088844700860abc07c842f057217d403695a7277e02ac13c41b3822200843f141a980860a3a0b4cbc11845044608881039cf616f41258102822307cc0d481b9022216f4788804302d206cc15741f3826201b20dcc1110b7a48f402186010bfe0abc33080650ba619bc0d980cb1bd61cbc13c41b39582024c5234169877e0ae433093090b7a17fcbbd866f18120c3c15792db04f24ea41bb41118b7a33e2081c4a1094d030e3c487a103821dc2024c12907e618342d9809b006a090496893870d5a0bbc3de87c50f82038c3a5921d02061e240618bed29aa1b5c0e081b903661c0c467879303d60124088412b8b660daa04ec6bd29b5002ea6487c500164d0201bcff5006e3fbc04e8f77025605a47f990491cf611fc7f884471ff23c4c0268ffb0ac607f40f9828b045e08cc3ff8e8d125a37647e78fe1020224c413382bd2cf90a2e01b8fef013a3ddc0b48ff3025639ec0fe81f32092111c0c68ff90b7a010c29e818e83fb07f404e8f7702d23fcc05680371fde11fc09590490086190c06c41fd806e3fbc04e8f7702d23fcc23f869503e750349c480d682d300dc7f781fd025616f40b481f3091e17f47f841f3806e3fbc0f98ff709c201c47fd809d1eee3ffc37c8ff90ac6010c1458829104a483c43488351122153425c81b10202024c24c428b806e3fbc0f98ff709c201c47fd809d1eee07f47ff86f90c163fe42b184551eea11747eb8095051620e4434854d03622aacb3483811a990a2e01b8fef013a3ddc7fd812b03e63fe42b181fd1ffe3fdc27080710df2182c22e8095051622b42de8455008612e40809669105e4e247f0850518f90a2e41b88670972153408081b12cd107f67fd80371fde04ac7fc8563013a3ddc0218447088210240c68ff1091e07f440d8837104e12e47ba840283fb04ac01b8fef08823fc424784471e26013422a8ecf08423f3c27780fb194507ce7fd812b006e3fbc28e8ff903e6111c2208f131fe2013424784f1127e1084007881b104e116a0f9cffb006e3fbc095851d098216f40b485fd1ff63fe42b18455083a30046c98c8e82d33fec7fc8563025600dc7f78065282a4c24789818d122a2c3a095cffd1ffe169c32a809d1eee00dc7f7812b0b1616fc038816908fe4f3c7f98ffb0c161be431088930ed207cc4378fd70a963c4c08e8d5683e73ff47ff85a70caa3f3c3bb848282d33ff401b8fef025616fc1458070825702747bb80371fde04ac01b8fef013a3ddc23f93cf00da00dc7f7809d1eee11fc08e8591140202443bb8d9b2f0e0a1a095c4672479027604e8ffd0e863c4c7ff80371fde01041768ff102d23f3c02d82f9011902763a18f13006e4c247f740379ffe01b401b86551ffa193c32e40379ffe00dc7bb809d1fae0ff42a88ffd007a4b5c6d1880f05d607f493285bb0af61bc40f9409d807a2d4c7ff403780da3ffc1fe8037013a368a01bcfff0b6215e47fe803701760ff42cc8fcf284e368cab7880b102a203c175857f0c0a182c30688170f8e49947f98fd70af61bc409584451fe20154211848d0a4504ae2dd87010176024429b83992d063f840958fed243e38222cccfff00b64e947778295089e3f5a2bccfff2e0e203c93284c31fae0ff44f98fef01323f3a2a8cfff1fde19542d38099298e3f3c407926524c627cc7eb42f98bc2119c7ff82f91e2612dc7bb847f279d0be62f0840905f112de13a83fa88cf0be40364403820255a47eb42f9888600047fc8ff11ffa3fd47ff86550b4e15945d58ff316f23f5c2618893096e1234a0a898085175ba47fc41fd93ca0be4175815e813b3fbc03885b713ca0be40fe8fd7070e4be47f98403013a182c4078a1324ca06c431486f108cd07f67f780710b6e279430681fd05d61bc44f89259036251f20afc387181202ac903859b05160b9caf2868b002e057c39f92ee8a97184c13a854a80cf1774033874081df11fc02180ad00ce1774117932f01b2154408f80ef0e81023e08285b32872496c3e28009011d0a262cd81f703fe1c142f68289074115b603287ff0d321a7c31d455f81ca1fba2aec1ed1a39155e03d87ff18ee174441940778b5209d403b45558d7a00e41858d5327ca1f0c2c088832ad5154e1878a5084ab172c12a44f7a1c21eaa24ec61b133111ee3068e3a886f1b4c18d43f983b20c5427343e7861e3bda1d8c5b31aa61be4af643379fea45348a586a722850c3652887b30d990b96aa9803f2bee573408d861485b302aca2642a7a4da2a4a107c07b06220de209ec13d041e01ec673420f827a0c4c153820f13b904f609e806c841f04f434d82e5062619e4119832b06f2107c03d863b054e081a09ec31305ca000415389dd27620b641c3869b01fe1c2438383a50cf20aec1198687055e0f9c28a8697083e1ad419a8e6d148e172410784fd136a2f7c21b813c85cb19e418982e52a9257944ee82a700f60dcc1d842e5861a19e4189841f066e0cacaf282e507630ec403642e586260c3420f832b05ca1a1c2fc948b047625fc5cb8b81173e318c9a7430d855e08cc48c42e58626491c33c87090e0e490c2ea86b5083e08cc0b395e50d36246427084f5123a0ad41d2807b26ae1cfc24589f709261c3a09ec0bd13d62d445c1813d0fca0c32153c313054e03fc1e342a78b7e19e411982e505b2) (q (ReplayFast.packedGroup 6 0xbf402844678196360222ed0731216466213dc5f504f5113e2628bde8843197c01d4403807a00d47da40b581ee00a405a922287af34ac0bf43af8b7e19e42a3407980ca178403c86cb08090e5603282f100da0e549af974b27d213d418a83d1062a484c673439580ca06a4276430d85d60c346d2436ba7365b8c33140b5816a11ba08dc01b0026046c08e95cd0c290d965c6806512f90ce63aa875117190a263b985d7095904c6233813102ee00941b581d90d620bb41448d57093e108419c82871952158c55287590382184219cc33909c205dc176846706d61ac41448091199e355c098849f08420d94b8f96ca85130dac0ec807d02ee0a2420484670d290dae08e833909c205dc233813100820a5c0d4874f05da192c2048d432cd2355c04882891bd643846df840103260dac9f88395050e3924605906f185a5c84654853f0daa1bdc63e8c8718620f5c2964395a2ee45ec8b8971f0a3a2c321b5c73502ed0d96833917d075e3ea219cc1770d6205dc23381310672355c1b28289050e1c4c837970f18161be46544365804a0e546aa840286770c9c2274339881205dc01284670262010414b8289130246041ca8d550676100c86b805b064e113c17242898e221d8439a417785da05dc233813100820a2420b85bf06710a261b2802508ce04c4000836b08ba0ce427081d9051239aca0a978703710a2600084670262010414b89b105125d2c03f94091ae212421b2c02508ce04c4020836500020dac19c84e108e226c4507974b27e2064415e8b59047212465598079222511c600093892f0e35840444365a9460ce2144c9b11b864fa4280417788ce04c4012817706d610242338131023a164424f8191050d05de020846702620ce42df84e1081205dc046805900b6064414496cd281a4c5c0484289804a462c006918308e216cc2484177852e350c00d82971cca0d94280817703de1cc49f98b2505120c5a24fd787281a024224cc1f903e248e4396446788ce110c165449185fe586a233c29708ce126424f84a1082216f4395873900820ce4046811d0c9612446cd84f701211286020812d123a366c27384db09a603dc6bd449f88ce010424f94e70b160bb414b84a71a56338c94f864721c2342224fc47f13d9126623385bf025a366c500447783e25e12233c46708222e4a23ac0650515119e020841708ce118c14b930905da023455c805900b61cac986891d2c8215c423a81d9192911d68c38ca92d99119e0208d9b01191176006918904e65ad222dc5c1095219dc33c853086d745e41b5845a86730c7419c445ba2fa45ac887841d05fe00e4aff444f80fe061412d82a3080205942944421ae425ad220ed17d04e6443a19cc6bf0671100e42d917c847708ec2238fa7007a16e432e864f1f624b5c40a880f0f8e49949318f891d223e547c1865b004908ee201823b1f29100e17593091b463e9a1f9d74318c50e660d38cdc86d7443c362917c866705d46e942e58e6e0232130c40906bd07de0ec8f070179059603f80851841022e512966480af369418c8b5a801b45141309157001a0dac890400d81161d0c7a08041066600340fb80d9289a44e41729158801b003402b87431e820104199826122ae45147cf91590732110c89794872e7e016c0b24399a82a358a0b2c1650111022e19987431e82278c00d808b02cb102402b9623228a003434a408b8e863d041998e04801b015c3a18f4100820ccc3ff800d0c7e0594045801b004231d442b8ce282cb1d0c7a080570c7e010419987ff09ba2914671408b8e863d0419980570c7e01043ff808b095a07c498a408b8e860bb47a040578e863d0419981651aae015c0458a250569022e3a18f4100ae0594199914501ce0174045854e80af00343a18f4102ca0ccc3ff8261228a268c045801b00ae017402d85710ae644bc39585df03da340415a9139055618741364165a28a09848ab91590caa0592172d1550e863d0402087ff081236041728037040644421b5c7431e820ff42d591590caa531c04c880f20b6499402d9263213a1fdc51d81130fb50cce3a18f41000201941309157228a1e348ac42618e863d041309309224109863a18f410e020ae401e91590c9e0ccc7cf82610cbe1984327803d0b620ff4a13956f16aa203c30582eb24ca44e42bd92f90de21e1424f83872ed50cce32f86610c9e1d0c7a0803d22b216c43809145007e1c8496b880f24ca498c84e82d901ce4e2496b880f24ca193c3a18f410e021ffc006956f0d0605e430291390bea30245818de70cf638f2130cb53213907de00681a9010604b2031c26100ca2674031862703de07dc036839f0aee1b9c2458b2916a90986313865d00d9018e2e9806304c20ccc9cd829512ba189c14e806d16b2191422380371c220bdc863908d089e3e3a146c8a3051a11dc23a80b108dd0c0e0ae93dc85f3541c6a942bd8a6a390406b428f818e1fd4217428b8c7e5d42101c039060a36ea0f9d4e70b1234d2088c1731ef5037608880dd03e6045c08f8447088207f414b831b063a080c3d2819528ee09de03d837683fb03740f980c7022e010c21783bf09ce07f418c8233855e0a541e993be83fb08cc3fa94ea81bb0444204804303e6047c13b80dd00ca111c2de806d0c4e0c0a0f9c1110812010cab481b3088e1f8c99e806d014e0c6cab282788373) (ReplayFast.packedGroup 6 0x33349604325823a00fc9908b7c859b047416c400b8b6605cc00596b8856f1aac624925c851748e459f426f842e3134a98421186a6093a106c1f9289906de03d849f035f25bc1458286829f06bc39f41078b5a0d22016cbab17a22e340168bbd02a227d45ce84890d0e4e4a071c2cd167d00b615b8b9d005a0ae446d8baa805b02f40168bd3171a053c5b58351020e2f2c0db80e2820f151408341b7926a20143fd8d21271a02ec22a84871755053e5e8802d17a602f45c68935100a21e46ae8369179616849238d1f1789038e2d08bc4805b00b47418bca805b2f4401680bd01c62dac0a7887d100e149c5c6414f8a2235d4a158bc481c70d648428bc50a820d5a016c0bd041a05ac35186b516d62f441ec814f06b22e3419c8211100220143d487e911720c947418bcb1656041c5a08e550d921d9c0db802d0b5209bc0f580e311910d5e5c681079d16041c5de850d056f05444fa41079d1615844918b2b00f605745ce88d7020e10a41ed937881db38544f98e23078e0ae41c8866101da0dc2038c9f300e20c2c45780390f7a1f7c1ab8373056e385487843739c2a3e4215bc9f306e60adc44f864f064e03148484373852a4b4470a909086af284418f837080e30dcc0388665065e0dc2038c3730cc2197c398835700e2430a1abc94d0ce6107c35040719f8611c48e6809b006a01c41ab889f27361dcc1938047235e07246d283ef0cd10dce1f690c307da47347e182b706af385414a8da525a10c6652289e30082016c0144243926a57849c642398746387c711421386ea2e2a0f4c7291809071e1b68880828f183c0a3413b9892315a072c8a706e5022620d807b0ffe088426d84a50bde353c98c80890d0e04ec20d822101c9022620d822101120396268818a81130224072841b00f61ffc11084db094a17bc6a79319027707fc0c1821310560c62072c239083601ec3ff84a50442136c2f783a519d23b7c98c837503620bac0b581e9062a07fc0ab815d04262da41ab8037001a05143cd8851027603940e385631639039603d83a501760d5c3ff83f502d6039428c84670ace01ac13c82430f9a243a09dc13b22b903963f5806b0ffe12cc487869f0d320ef470e856301ca34dc65343bd821a1e3c3c888b910061b1cbad86a882770ef413c40898952022409d44ef8d8a2b7a09dc07b0ffe088426d841b094a17bc11c81e916d2084c0ff8313062a4c640d882eb02d60d5c01b81450f3220fc006827923ee0d7c89a84e122a604ec869408980f61ffc2528221047207a43d7809509b6106c2f7815707ea2da40ae81ff062a4c641ba81b105d605ac15c80890b4e18e428d8357006e05144a887991aee446a254c41b00f61ffc252822109b617bc25484d11b0112a611093190d2607e4056815d06322fec273441b84424c640c684a90836503a254c07b0ffe129411084db0bde49cc05584a8894b088426d931900f6021425293a91a9e2414021926104f20fdc97c92230e39136e03d87ff10451346042807f00f61ffc11c85ef062a07e43f184ec8607068c18144af8b3649743cb4499a2c618c400644918c82291a233c75b0e990bc60e7846705e201b21efd32307be31dc34b840d09d911ee18a84ea88c3047496c442d802a12420f9c44303e50ebe09e93b883f3047432540b383f202ca06fc1f901bd009e0138680803b007421642dd802e0b720e8c46103a10e5e3db8ed4871709a41cb43098c923942178c11d0efd091e08e82f0816707b405940df83da037a0f2c3d1079a0e2c18c41a784e6409a0bfc46301f5018623191f500c207e40f2409f88c6069c7128d370826120200fc09f172605fc231943b1c4a05543c18d93034e1ccc26882470026007c69b8411090105fe0328b930ac205fc5f285452866272204fc6e117261a74933856108f601ec97b81551442310c1d78369252e200442589b70e52179c04f8309290511ee37087ff134650ec7128e6f26da24721d7d2f702aa28121a0c0f3000210a49bd937908964cbc61f417782ee022424c96231cd65bac4e9800c82ef01b498480890ec20d04331939d2e3207ea044c4af075e0d0424c93e92e963b5c0448b21163a4a04360932109c22c640a6850b2379022624c93e90682276c03281fb1aae010402d8089264210341d78ed702ee20840068bfd191a345c49241778682276c020806503f6016c04492390c9e25046ab83af1dae5d2c175817713e6136c1ff8357229600dc23d909a89b727cc032805b01124fa41e682eb1cba0abc06d8357052a27820bbc55d02ee0c7418b84e10a7208e455996b3228e0b3c1ab43af8682197c1d789db075e0d0432f86410c7a4e840fd43af8682197c59086c10ada0ebc6468ae6829b2c74591814d0a8a390405e4341895e019447493e909de01941a084db031a27dc54a44ef893213bc26d8b0689df1d84b1192312dd607bc006850713a5136e24c84da899f133c41044db80ca0e7c262c34108a1126603284c4868335040208341167a283c24c92fc8683350402084db27d20d0434a834fa4724bf21a0c7ff13c60b9438b805900b6370c1a0834f0019136e4d88d410ebd134e270914284530de41b88229267113166a0806c896726ac4d944a9a75209e2253c04105c912860559668892300840558a4688e316dc2d991cc88df029c054840085fb047406d405185fe))) (q (ReplayFast.packedGroup 6 0x8c00b85d10bfd008e00b85bb1e22005c009818d261200ec0b5802320e63e1482b8fd30b720bfc4a881c120f500ee009806d0026005c2dd8cf900d201ec476930900461ffcbbd86011066588c01d4069a47212b201dc64f2ef6004c24584792c9600347dd91b1238209946914023802616ec011930919f248e425686012c46122c2494023802601b200bc013031a0214222844700fe157491c807b0ffe16ec00b86610cbe17d4b1192fd0ce600ec011895d2eea3bbc14c836100d200a403c86ed0dca2f7a03cceef0026186419a847308da08e41a58695062e08dc64681f480d3197c03d87ff0cc200ec33980130aba16ec0108ac100d2360c19a8239062e02f411b81c480d301ec3ff80130b760aa415b82d10b6a1a82011c65f00f61ffc330803b0ce6004c0c685bb00d22c0c0118d810052024c0b084850e36510c566824d075e5acc410823b2216443c8869109070a445a011c023055d01a6009923900f609e200bc0130cba0632009c01302a2004c03d87ff002e0db405880690bea19841a4840909ca122c24084af0f2e2af41748e43089501a603c85bb0bfe17342e88f110026588c070801706220c54175864f00f605ac034810901fe43dc81690830fba368c13391a926123dba084c02521b2462c09385b3241253247d583b92e1103fe03d816b1b4603fc818901920461bfc984882d181503fe0e18039028a1e643ce879f0fbe49943e18cd1048243ec2be825d0de501a600996230b7601e4bbd85572d9a17fc2e789071e2203840588017062a01ec33281e300d21394240852f09be325429b941c80d3004cb1185bb00f25dec2ab96cd0bfe174478880e10162005c18883152612138420992eb2752507403481ab192901a603d87ff00d21ebc09c40e18026088400b83150b7632740448ccd1bd64bac0d185ff26120382058c017062a004c2a480b081c33bec31c40b18026588c00b831500f616ec05885ff0ba20abc06d945503bd02c600b80132c460db4188831500f61ffc34c827b055e036c46981cb03bd01e634e8017802601ec3ff85bb06e201e433c832714b203fc19585470b6a1dec13d8abf2762005c01084172cd21f9a03cc01306e2056c03d87ff0b7621742fa8079164a0d2203cc01306e2056c05892c125d601e42dd885d0bea01ec3ff8697055e0f1c1428e228163004c1b880790b76056c42e85f500f61ffc49484f5065e1a5c1ef838f0eba0e94b1183450d0e01ac03f8447088a061404284e503de156c0708209016204ec0f8841b26e602eca1f810f0416084c4be821d096204246308c5d2c861e3a105c20f07c620143c984bd1316261c4bd85971309043e03d820b021e083e10d821f130d043e1f188050f26043c4c58987139e2612105c07b042625f410e820786ba2e3a0f8c28d14160aba0f7ce2f09b22dca03cc0130b760dc40ad885d00f61ffc10589292811004e00994150026339c14b85bb06f20ddc1888723028d004e00981630b760194b1c931f041e1c04673829700f20abc1bb814703de048c032842d26a6081a009c07919ce058c0098379057217d414b834904e20bac1f08409090211a40f8427180f2036c6738013043107c60de8b4483bf1a5403e41998b661672009c0130c1e09c2009cce706f20c4400981630bea0abc14b88d30691004e1bc81f102c6339c14b80790b76004c2e9868f263e01941bb832f08121a64a0a844b04f6066432686650bb608b437281df27560b74392401384e207c40b184090b260de40f892a501d6166c2c9831102c6339c14b80790b76019422582af06ee252c95e80e304f21e1c5438013012509c61bc81f102c6339c14b85bb01d6102434c827b040d082e5928a49084107c60f885d10b762ca4a0a85fa83e3058c0f884e1041507c61a285e11652505468a940d0ae615c451a88bd12b607c4395958d095a328a105c0eb0895058e32281630c0201944a79415158619fa0b1c5bb0bfe1744165407986f201e42dd8f11062a33345e74079862a076418883150b76102c18a807902c610dc2148ac70b49058e11282f51652058a0f6c297008609c20b1c079044a0bd403282eb0d0e17841bb8457248611041ed4079862a089403282f506221a1c22d820b03da07c432c83ed08964bf427080432ad2370c03c90eb217e46e48e0816322f10fb62dd85f5062a0194220844f267a1c721edc065068a2d0c1f683db0809113e03282971a62113a22dc5f5062a0a5c1a4859b00ca33346f686930fc61392205c297199a051c1bb42f5862a076406580d10812102c18a86991bd6120422d933108fa33c4307866105ea09e222dc0d1052e515c13d82b888430a5c1a4440b862a0a5c2dd846708421104205845b08fe0762233c3150e021114a2a82b3086f1114a0592fd0ab22d1a210c315052e16ec22585d1040e106e1a4846509010cd630c86610cca0cd425741719eb605c480b43ed93661b2c4ca43e1a7e616d21edc34500ca167c511407980f2288a1ecc43706e1022e2e88065055e022c13c43cb862a107c1e543bd9f8e0f847c343b981d257dc237944c87473d34833917d005e012c1c54391a6fa4e541e34373a34641cc75f8f5a86d330841d0435983c65b645684357a8ba0dda1a9c275236501f60ec807c86931984210428987721f2a12dc6cd1a660084a23827880bf096c02f82888673) (q (ReplayFast.packedGroup 6 0x4b443de8e07243a22ec13f80a306a503fe17582f706de0c9c87740b381660bac17b836f064e3cd2059c29d052a09046da87bd243a22ec13f8f5f0147025423f80ef28aa135c05140718ad201f4a03829d021e01a42d982950166046c7b685bf00e209046da87bd0352487445d8f5e816715a403e8069280e0a74087829504ea02cc175830505ee45f4877846b067a04f468b40b38b66090496887bd1c0e48740d488bb06a501f678b8275204d01c618282f71e9a0ebc79a4069a7164722031c005055e018cb7d8109002e0a5407f806500d2243403e826700e101f6840830b10c24b4483b81a91f0901a614a801700c603fc03286610c8204242b4829f00d23c84840830b115e1f143d0807d0166412c0938bdb2d9d01f684096fb055a01f437d80dd01560a6c5ae40b38cae0c3c1c3825b0fc101a6125847104ce3db47ae830b115e0fbc2e580550f7a480c12a831f06ee0dc406e812b1e6a0c3c0598e0100d104ae093866b11a21d9207fc24b0b7a17ec15c96cf0b9e03c40c380dd01fd018e2de8063263d02c619384f32a8501c608d8f6c80c70a74152834500c619842e985bd002e3c440388de30a0604bc9608323004a4604099917880e3092c14e82a50cc2019432780170ad20a5407680711e2e3f7480e90291ef60fbc02692d101620494186407180e211c42b482eb061e09046da87bd0f8a1f0490e87a124ca04ac0938bdb23823eec97a90be81db01941a280630546037421780ec82670a54032811b061616f4788864f115e1f143e087a124ca2f6c092812702560c9c3698553025f0a541e98de325d6128a095d0f101aa424208dc30b1e5e36d443081a91ebd043e86082751e5d042678b82671fa503fe03d8c3f28c616ba057c39f13b5028e228923c809f43bc134904a80171fc42d68808800b00148568049001627ccb86400b80164c1c07f91a500163ed4b1487bd2406013c00290ad128a4be4051838721c602bc39a911c81ff46940058fb52c521f143c487bd240601248d18005215a459480b81bf0256466c4a28a3b052a41cc12880090a5502be8d2800b1f6a58a43de92030092468c00290ad128a28ec14a90730b8e4cfa051c049000a028c856400b800a42b400582eb015e45940af90e305ee405a057c305202d002e8d280af1eb600bc80b800b233d02be00290ad0156047416c95450362405c0579165090246940248283000a42b497c91a106f61bfc11f40af800a42b408e901705b206c4055803f00920a0c118811b01fe00a2027c2af0092468c0278f5b04ea00bc1418005215a0a5414e90730b8e012c2c7404f80ca193c00290ad009e4be4057810901561204aa240af8092468c00290ad04e65c3488e829d274202bc149404f80d601249f48065000a42b411882af052a0a74150829f00ea41ccb868adf009e00fc16c8dbf01d644743f98354809f01248d185c7234a3ed42019629159e25a41c587bd009e480c1088e68821346948cd860b099a3ed2051c295053a0dca024c01709d900168d290170146468c0028f5b04ea1dbc3e2877d009218343de921d05020024776919e814701243068017234e22bc3de921d058a09f2002c0a3000903865bf859081470124075807b0c1a0ae4157864f052a09f490280d4800b405c01c80490c1a16cc88e82ff04821ef43e2921d0f422fb4140827d1f6a00240078095014604740708017234609cc0879165287e04240d8897b2eae08540b68004821f405c0b18273202e00e417f82410f861fe43de92032eae0eec0b08351064241ca084d11d202e0bfc01c8313287e438c0d881090281038608e87ff007e405c01c911d05fe09043de87df2406469c07082fb233a438c09b802900ba016c839826508ba0c7c0ed811b0639012602484ec81c3469c80b80e1115d012608780491f6a0dec2d980170cf2468c80b8039027644741888d3305ce0b8c839970d025e04cc18f85c7047a1cfc3de87bf24061da41278295027104ee08790170b6604ec0a28163838646820a2d017002e468c77087c50f420bfc1a28109028905860b58b5902e104ee1bd9017002e468c13982ff22ca1a44189813d026e0f3c8ce81b12c35043e1bd90e306fa459480b82f7024e043c00b91a30276447413981090fb904ee01c85b304821f143d0831524d20f1a087d0e3202e00e42d982f704821f0c44191a70cd623648d040ff824a3412024c0ff234e026c00b91a3009244741399629021e1f12024c0ff234e0dec72b813b22ca0df48718311251a405c8ce8305009104ee04d813b052a4bd43eb810f8f12043c80b413ba34e0c5404d80350b66405c0b0826321c60bdc09d824082c3005c04d970d2c5204ee3e28789021d04e6159864f0905043e01a9251234103fe07f901682132f648cf40ff86160b1496840e1874e467a058c09b284a4bd2041c6cf0866247454840798ae211dc2b940699e9a3c5c39d8f0c80230a84008401b8c3a39b200ac01b002a0b92011c04301b1005e011801700260194330865f0ffe19cc034827b00f201b404184810c3a291415782c30915020e0098017010650545f88b290019020e034801300da11149218013002e26fc5b3800c80f3004c1cf406980ca005c00985f88047004c0118083057100ee7b996fd1e1d008e0b1801780f61ffc00980170046063401f808d11da360407440238b76) (ReplayFast.packedGroup 6 0x26fc17593a7053a430430680c5297a00f40054063a38a011e032864f0bc25d2c157864100664e742f28ed701761d1c031804700fa025c5c58adb130e083c1f582750409025e46b809680fb09cc11b88a529a25764abb404780c6178415786411dae011c32786ff15c2002c01e881e80c701f42f082af00660a5404e806b04ea1dbc1d196a90f820a74002926500c5027632785e1055e190476b8033017601942f2939d0e8e038404e807d004a00e40238f4d02620014b548273016503865e68b8b15b60d9c13a80e0813b4dac04bcacf06ca2e4413a810d043a48049e8407d8bc20abc9ce8747006602ec3208ed70bca011cba580650c9e0e9404b8005007a5aa413a827301c202cc04e87cf00fa3d9ca2a80fd25761c7a070cb8b130e08141f240b38c9e02cc5c783651722127410e86f90a8a14fc2888207017a2e2418189e68167019432783d510be4a6440287fd0f2655bc08686090c0e262c35c8426813b4dac1b2810b1709025e1d283fd008606a40058069159e2b6c56c936a80c717849f880470b5a5d2c032864f00c6035406b847f15f6428a034c7ff1c564e540744063a4f203548584047808e01a4031800b15be17848e0974b00ca1ffc35e91cd0b0e00148e394151ed6470400580650ffe1384814814d057a05cc02789d716d24b02034d1c100c6002c00285e127d25d2c03287ff05da0c9456f86bd239a50548e396cd09c210242c3814c80c7018c13984ef2381018e8a5803d0b5a1784327806320fe24ec4ea4063808e0ff42f080650ffe018c0708b590b220cec151871e80c717841fe806908a62b42023c2af0067018c04e804900c6190403280470bca3b5c059806b01ea0d1404e8005235600cc4b48acf15c22b6c6888de5012e284a019c0630bca190476b80f5068a011c059809d23560014075816b1a26101c4058815243a1e8c3c58111196e00cc24d937319850446075808500fe011c0c1829500ca1ffc151829d06be0d844ef80bd07a2052c66392f5214503d6031864f008e03d48a58035013a0014046956f03f6183414e909a81eb02cc3208ed727d2018c03287ff137e08dc452807f010a056c0e38e5d05d603d41b09423064604c420e8dfc8167018c229809d87fa002c98e406395a2002c1fe8086808f018c7d480b3008d018e0928fc3013a011c08880631f7e3b941398f9d062a38547bd8a1d1f21018e0318125808e575c7bd4111ad52011a04ec09d1f7502ce0c48f7a813b02747ce81751ef502760b5811101d63c32023cfb500163eec7bd80471f8616dc6a987bf0ed202cc0b5817502e63e74786930902563efc04e8fb681673eec7bd80471f86002c7da80b30d7a3efc98487811e1902ce7e08f7b008e3f0c0058d53197e1f0c44182350df23ef2023cf7b008e3dec17b83051f223ea40598fb4808f011c0928fb4808f3ed4689800b025e05ac0998f0d1f7605d47ce801302563f047df8d951f6e5ae4aff87bd0a1e205c0234133801604bc0b98fba825f53242d680171f7d011e7df800b1f6a01047dd83331f3a04ac7db85c5084a011c172412b8d621372092c12909c23ee206fc0fd144a037c5d3411b848e01b2087d76715a1042646f818a820f34bcaa240ff80da17744e2930a8187259c4c989a70486267a02fd45500bd001e1108745000d02e62088c76811b5aa40024063802e3f0a02bd46b0019015628d8a6314c21504532404f9566102464a400f9ed609147a6400b855e00140319309052a0f4c00786b1001601543e7804f1b4a015c50a4055a612003c00587cf0d624c2414a83d30632013c0b591c5204a43b409381068017003c358804126120a541e9800b196e40a414e85eb0546016c18c8d57009e3f74200978719d201549688f7b00e307e4a1f40559b4a01c450a400b801e1ac4984829507a6002c02a830b1b4a013c3744055801e002c23880390d62010414a83d300aa016c18c804f02d609043e287a1007256640618125024e3e440fc802880ab002c23882ed261224ec37497290df200e412087bd0f86205c44188d9046a16142c086a50cce1af435d81991d7646b483e851300aa18cc211400b8072003c3589309052a0f4c04680b90262070c0058311009e24ec2d986ff048208fc3e2837b0f420524994404f86320cec6ab400b8d620a541e9804f063205ac07f800a809f00e449d804f0b66049c92240ff824e04a427090e881731ac4984831500ae02cc15c856f273902ce2df83ae811b16fc3589309060a0bdc0988057075e013a038c6b1261207a420f83cb09c2524c038405781d6060c020829507a617ac151805b1aae100466b836102ca0f2a007c04126120a540fd829d00b60b940b580570b7e023400780af860a3234051c3af0261003e01c800f04e6472486085b30c1a09043de87c5243a1e8462f827e801f00e484d914b229218342d98241020e1ef40078718811b069c01b407da38a09cc8a3407188122aca02bc041261207ec02d82e5124a02343608b5b0b2a015c17682990aba01ec0b582a3053a5154035829507a601c403e81372afa00a420680b908e614bc2d1892f04b21d1c5db898b171e39e4766407d82b21f44139833680e32494020805b011a4c243608b5b05ca022420482fc80c700140578569055e0a540028063280e0a7408780690b66183403e807100f602cc13a80ff0482)))) (q (q (ReplayFast.packedGroup 6 0x30fc004938f1676013404683f725f20a441c08695090a01cc2de85fa811b01940008123045601ec61f82d3055e01344da8a250a2a1a54208848a801300049c781d7009a0194080808d23ee006c19387f7073600b40528009002e5b92004c2eb00124dccb594009801219548548fb1013640d2052c6012ce2309c00440958caa00b2046c001055e22541579455009a05e433e869480fb00049c7807b187e0ddc59d81d72db2121cb594073812a17342e88d2b000230fc03d82eb090a5df4039818f2df2000408082ef153901ce026806502022b7455893ab2de901ae61e865280b301340008451092501460c3801a809b01ec000806d06f20bac0268da30015013603d940d09d1006e03680018d620002007c2f90b0a0ec2000c00f023a122c0008b92801f003c000810e801f04741fe806b00360134007401b855e01ec9e1812100820b9430a81190002271c0288b9326861cac243801b056101460f18131079a0e34b4e82aa801f002c007404d80f60104172805905da00041eb873900f9003e026806d1e2e01ec0078f4d00a2339c7b640519aa61ef43ef830b001e3d347b585b3068a011c08088f1159e10ec5648217061e3cd409392270cd6262431785551b19003e04683a5159e0144007871315c101467b580390b660c1456483111e6a13847b18d670752586a026c00115a1011e032802c805f00bc1a689f31e5500be129802b805e04c48b48da30012014488a400980563ebc02681b1005e04c48b485b91426026c8538da305d600240188aef168e2bd431691970cf24ca40238a44809b00ac05e87590049011e0c2840107261a2a015c02f007e04c48b4803d001200ac32791952ade368c3068051214e4454ab48047012500be017802a809711fc2c680d6805f3d54017917d0c9e46542d9804b22d2230cb54880b102a203440783012db2205c3c587c7106a49946b5956f0af6498c2bf8605214e21bc3fb8faf22de041403980c129961eb425f404ba32a002402680a50c1645d40d48a3b1f5e5b6402540a5a32a01343278f5519b6023e4f996d8809b01348ca864f1eaa00bc8538af501890136004917d232a193c7aa804d22ea06a47d7804b2db228ec85392d527da0352026d1950b66193c7aa917d0c1649e466d88910c6a5b6408492bb214e45bc05282e0809702ec0854031abae0092015c2b9001300240158faf0262012cb6c8025009a1024018404d801204c47aa807b022227aa018d17d001211fc8ba80fb00622e52025d195004a16cc00481311eaa04040889582805700240988f5522fa4654047802b214e00248ca85b302623d5403d81010c6a5b643fb916f009a009402581110ef1012e17580e0805700248ca85b302623d54015917d0202026caed860d163e27ec17786352db20dec14a82eb0ee6098c8b790dd07de013415f400980f600240258f5500021ac4aea911481c30dbc1938af48097002403d812513d500268b48101001241b40708f55009646548208125804a04460b9918881c31ac4004916903225aa2018c48d091e5e0c8b74009806200040048f54806346548b480311eaa1ac488a80511b4500268ca91690b62230c4079265102a1f1c3c5880b243a01ac0808031089a1dcc14a80e102221fdc91490a70012485a070d17d1f5e4b543fb90a6806301ac01880e1231d00c68b48f55020245bc02694032db23d548b4917d00624b5c40a878b024a3ebc24292d51476429a092d16902023d54026904100624b5c4079265102a1f1c088c0d122d2120451d90a7152602f41448d6a81c35e0c24580d1090245f48b48f5500624b5c406883502021234231846509722a8c07082c9214e21bc836410ba32a3ebc085917d0262023c7aa410bad5245a2084c3270fd9038615392d681b31ffc01f809306d1025e06c8097044201943ff810881b3505403280e1007e036426380a71ab603d634a803281c32e4c032809704421ffc03f80852499025e070800d012e505459440e1812e03841b14097855e025c204848128824dcc03287ff0c82291417282f10586017437e861d08924e4c33c827a81c3505401980f5012e042c34a96eb01c204368f682ae821703d404b810b002e4e4a085c0f5012e041e9f480650ffe4dcca2084092726032c34f8521021503d603287ff01ea088408440f5821a0214110803301ea505403287ff0d2a18fc083945f0222111416a8ce282234fa415793a703950436a0a822107e6043c006410b80ca1ffc9c980cb08921204272869900ba322c51784d907e903d607a92b50112164207acb5903b203d403287ff063213b207ac017012e01943ff831916b2505422481e108520eb4070c9ef001902ce6ad809c80df0a4413c4007800e122c04e400780de03f400381a3269102762498032812f0194048407d8a0e27a4006406393e6057c2b74047855e00fc05580650ffe0a7c04e4033808e005c01987d3001500ce019941515b500ce031800500ca011c4b48017055e2b3c019875b017606a406e84ab046e157c56a4063808e0ff4024404780c60abc3208ed70bca00cc14a80472e9601f404b90c1053a0a7c0598e8515b22b4cb5480bd272a11fc00240b3815601943ff800b280e0ff401f874f041a027607584811b7e4be204bc0472392193c06a88991c72204ca63800a80fb0abc02391c927d2193c8a48237114a) (q (ReplayFast.packedGroup 6 0x499e410180020a1a079c001080903c60008a0e81d3000407440e1800225c206dc0011489035e00088ec819f23bc13640cd91de13e2064c0010459031e47786ae818300046fd40bd800255a2055c001129d027e0009750813723bc38b40998002392204ac0010c05024e0008092811f23bc3fa407d91de1eba03dc00101b501ce00082b880d7000415a406780022632014c8ef00510196000897280b300044b6404d8002255a00fc0011315006e47785a2803300044aa4009930a00060049389003e000446d80088003013434a801f11f200241118001258a031c00d80cd01e601ec1578af30956515400e8067032a023c51287a506de072c1df86ea8013002400d807b06f20064028c01301ba13b2023c2cf0635006600c805101e20024023873f055e006414b807b00360ddc1bc940d009a01640358695059e234c0d28c0704ae57e41ab405980122bcc1c0932f01c1011e1578019052e01ec00d8377001250340268921065a0ca40238a250d29011e00c940d009a1bac25586948033006c03d837706f2002418780590032011c15740198012016406480cf003601ec1bc8315061e0ddc0288001055e0064a0f873f1436315c12b8c07026a139a02cc01b00f60de403983c125ee0c3c1bb800900ca016403e873f065a26d497c935880fb006c03d8379062a0024ad2804309d90166004811f19da0164349814e80b30abc004965d003601ec1bb940d00ca0cb40b389b5085a33641488309087e183c02c4073803601ec1bc831506ee0144004940d000201f4559807300860374ad28f25065a1cfa03ec3cd281a01943b1801b00f60ddc055800880e7006c03d948d06f101aea06809a80a35034026806500e60144b7b8b0716462c7456f807b13d6019456e801b16020de424a92f712922c62028d40d00fa01ac04a8009055e0a541e980c9019e006c028840909021a74275871307824efc04c406b801201f407980c9019e047c157945509563a2402880c12e8e0f04035407d95c201ce03e940d0de201cc02a8065009a1a14aef809f08224e8a03ec6f100fa2c1a039c01b068a503456d80731d2501f6032940d00360d14026807b2dee0d040b44073a81a01ca004c01b001201f4a068345159e2b6c57080732c1602f2004c0d7003204042de801b000230fc03d806506f20ddc0a3830f0011040600d80d7002613b2078c00101a103860008453003d035e000801b00a20024187807d271e035c11789f3003e11442ee83cd2bf6304206bc01f00360144004807b07ce01f4a0683450ce205a4000807b182503460018275005501f603e800900a101f600d807d13e603441e38315061e000461f801b00f6286c1a1837680fb006c15780d1078e0c540788e73281a013403282ab09da2ebc016807d017a035c32a91d3071240ba06bd0311f9207048ea40d180024e3c00d807b0a3d011e14a83d3022e0004067941f0e7e13e471a91fa803f007c02340ab9d9206b405586b306621cfa00fd40d009a05e45cd8001003e332c157801b068a01ec5c980bd17022b0c9bf81dd1d15007e00f80d11725007e5c08b9300360d145cd9297100a21e43ab804d017a035c7458cf32c162e645d0801f08c6055437083912619035e03d8ac28183006c97b974708f64cbc1c0409b809a019409f4099987a1cfa02ac055165e29845964095809a0194b794091a27a195489f408f822e03341478df280630004048402f8c0219841b889070c8a06144a587b1055d000e001802f1e8e0c0479d801300623d62017c1f71eae000c00b8f5901ba00bcbb48024805f16cc23f8f531e961be4919889b0f8e22bc01240038006023c0178f0b1e9a026c7ab402f9e9a000c0178095013200ac7ab86550b5a128404681a903623d2c0128f530c16023c1d88f590b7e13847a7961b05d60bdc68b8f32812b00ac7a680951ead026e1fd802a813300ac7a68f570caa011a017cf571e9a3d1c01e802b01323c7c32a80032ade1814437802f1e15000e0158f4d1e56000c7a3803d1eae19545a940039eae3cac01585ad1e9a1954306862501ae224444d921d0f8e030404d86350b7e00ac7a68f5101c23d2422880030aca3c2c0968f4a81c300ac2d6877325760a54799921904820bdc012409b805616b432a862511361f1c04d40c1805616b4795860d1e9a195431288930ed23d6407085f1005616b47958f4d0caa035c30686251122224c3b48f5901c204042e28f490fbe18d48fb92bb063e3ccc060922b018904060158f4d0caa17a2070c6bd1ea1035e01585ad0c1a189444d87c72db2026e0c080248007026c1f785c5000503067ac830b0049000e32a84b7006a16b430684c3018a000c44882eb243a09fc5f6829506f60b041318f32814b005c9f4408d811a0b6c0608345014a01943ff808d24ce1c4c1d286e30dbe1b443ae8ef3055e00cc06b8e830b7a03b40d981031c9212ec59a8c291322066c1f282bb0705035e04684ec81830294046811b0e25029603287ff1cee499c046c0171745001e3ae8575254e005cbbd870b055e088425580fd28aa079c460842f0496001a004c009003501f6026800100f62b0c228867108290026004827680e70194026807b2bbe56441a08ad0801300240008c3f271e013403d806502462cec1158073011a0fdc97c807d0702577a039c0650c1e0004091822b00f6) (ReplayFast.packedGroup 6 0x164221912d0b8a09ac3dc8651107e205c01c860b025213c433680a1099610943ec84c90a4a014c02681bb03d5016689b800d00b21384896914308be451a033d309229200dc01c91371d4e1efc3b485a729b644b42218059229a249428b914680cb003403280372612452403385552299019e01b8039261245242d380750301019601b93092292169c36085bf228e080c09883af219632346d84063a61245242d3800b00c645348a3806700c901d603a812909a501d698491490f8a1efc3d087690286536c0b58d4b2259019601b85bf015e16fc6d890cb00ca028a033c1b1265e0cfa032c1c3060a586c2694063a292002c00686bd228e1be43438037124a19d202fd05504d244f202ec06d22964c2400682ed00ba017c0a3839722be158c2048b1d02ee01e4070405f80da452c02e930900be12648a597870812025400480f280bf452c02e807f05da0034984915f2f0e017c2b183970532102489a800d09c204548a9405f801a452c8af97870ac61e5202ec041261200c42e18397036d01666a5805d008213842df92cb247210e40418d7a80ab010c05e404d8e921b542a18703119a231c45c84270ca21b1a024c073282a2fa45f1803300ce12c425a8be700122faa01dd1f700bd001e0a88007003e4f2c003800906ea03d200fc073000e00cc004801306ea4e4c34a400780e600061ba804d000e076464e808d003e00ec0cf81a303b202346f5977b120e1bbc332832f0001007e1578007193a06740ec808d009a0dd4320803b002619841ec4007800e0dd40248ba3003d01261ba83c5009201bc12381092581001e02683750442004c003836d078a5dec02481d100de07340fe80cb01a615ac240977b061e0db4157865f0ea6361c24884d908f9001e009804d06ea08841e4890706e202349338a1b02b6001c0e98533090e0272026c2210342353c0ea81d300de032c069810902660dc4157820905463a0407c4049806601240ec822103a606841e484bb06da5a6c0268b8103b20e940c9834507ca2e8440287fb269613041fc404d8ea60262024c1d90442074c0d083c906da5a6c5d0803317362e4c29f848701324be40da403b803e08846a7836d00660abc0e58178803f088400f83c90342074c0378109085e034c1e4802986e25d2c65882af00c6397c07c401f83b20ce401f803308ea05e200ec05518060e6200cc01900120e7c036941500661a5404b8015287e122a00cc5f7073e01b403f844505324c8408d80a5055e054c51b8158801300640868008803318fc76b811d0cca005c50d4009801200a400e818d003e00a400e80092c46114c22893a91ab604ec8f293e90066193c157803b0032086201dd3a925d608849098ba728be072a00cc34507a2508c17591f70031007e014801d0012007c00993a90e1a4bf200fc18d001100760048049003a11141a7401d801201241578a0b001a03f49f4863f012e007c042801d043203fc1e683d1099e01d401d40498012021431f801d030a060c05a8049055e282c07e844308021e9409b80cd0f4e0c8c0be404983060162014c0090c7e007402480850052045c0ab804d00b3373c096404d859618fc024801f0052110c24540298012012402680592472356c014816f02b100a601080490012016491c92fd088a0abc31f866327d239846ad855d009a0214b11801d09da1a1c03281c72bf600a45ee4065921e2ff45d68ba90b2e2e9202cc049009a18fc0048085003a06140c180b51b9e18dc272404d83e60b2a024c04908120132024c04908a50136004818d27524bf4125974b0c7e00746ad804d25d63984207840d0cc600a477183a1064603445694029816e4be469c8b03005201f416f84d91b5e1352026c40f02764ea4b4d812f1a7247dc092403b8aba0b5cafd80e280331bd41de8059021500260048019137e003200fcd2f287d006605997971b8a27ba004c0b301d61144215841908a60d14bcb8dc50c7e0074019864f06f20ddc17580ef23ca102400c825f0fee0a546e1803b01f6007c026800904de0d9200ccdc30dea2b7c1de801900b304147b883fb1ee5006600c805904de019207dc1051f9203147c640efa7d218fc69780430052023c168834301de03ea059c017055e1c3450540898eba4e741b5406f8e9e01ec03982af0c82057c044837906ee0efc03793e9020610bc1968125085a4be401184530165040e0ff82a31cc501be0448073055e057c1bc830f06ee339c081874f00f6198406e806f03fe0a8c07e809d044e112a044c07302be0abc3a7807b039a073c0b08ba724260efc04481cb013905860ff92c080df01cc1578641085e0cb4198806e82bf01cc112807a80df049421686b280030004037415991de3782025c0010095036600080d88187000406140b991de02e20aac001078501a60008068829f23bc290408391de020a011c001004505360008974829723bc1454149800206ba0a3c00111de0c620a2c0011349050600084c4816b23bc05a413f8002128209dc001035104e600081b8826f23bc0b2413580021d7a099c8ef1b7d04be47783fe825b23bc1b040e391de038a095c0011669049e0008774824b000413c4123800259a2090c0010bf1047e000896a823b23bc73b411b91de20ca08cc0011989045e4778c7481ef23bc07b4111800225ba085c00109fd04264778b688207))) (q (ReplayFast.packedGroup 6 0xd1c31f8ed70076004404f8249008206444e8400f86e2005c4f28b4e8017001c3278f731e1e3d8430583b68013002c0048b92800f001c00780d7287e001c00780118062000404b400f800e003c04b84610026001c00880330bea17dc984800f012e5054004803f011a197c00b8661012615744f2831d0bb2012408f83e906b6362a009c011001e023400380190bea025c01f865f002e1984a1f80930152079404083dd07990046003800f012e004404693e908c250fc053807b007e024c092942304c10046003800f012e1184007800700fe025c046974b01b20bf4a1f8323015a04c4240400f8022003c00381f90026041c93b401380e2001a008c00f27d2001c0fc8009007e023400880131492053c010807f030a10fc224813103da102454d402181d6001a009c00703f24e4c93b4011800e07e401f808d01d60f441e480290265003e003801309c5001e003806d002613b4003806d002603741bc801f00f6001c036800f00264e4a007c2af00da0044003800f002603b42764011801e0abc320806d000e004c008831b0a11004603680070ba619343308627064e550c05889bd01d1003e007801100da02341e8801d80020de2008c06d00a2001a007c06d000e023405d9415001e007c0088ba1003a2bfc52e946f25c62be200ec06d000e0234007801f00221bcca0880131ce21be4a0e401180da001c007801f0022197c33083711cce0234124806d000e004c05d8ba108622b443448b4e80235054007806d000e007c009801d0066198432f890706da02ec9d4831b055e0494074801124ba05740108d5b095a13ec1bf402182560554aaf8d2124fe026200ec08d1741003e036837906ee001c00980470049001eba5806d004227cc00e8327000e003c2298023073a009604683ab0156000a011c9f3065a5d2c9f48033011a02ec1d282af020610bc7648cb10bca09647718c950e8e0e540c98d5b025650140aa4021803a01b400793e908a6001c1a2808d06f2008403782af07ce398c32085e5085a51ac04786f501a630da010c06d000e0de400e831f001e46acba593e908a6023441d864f19620eac3b0802b2db25b1c016401d80da001c1bb400f80da00940378021001200741128007004601540538125001e0344036802301520154037808d06ee0c9c1cd9562804b1024010c01d044a01b40038021008600dc23f8033004a05e201bc01d044a01b40038021008601bc965809d1bc603dc02a812480430674010804306ee0de411982d117ae138418d842f27d2040c157402581ee356a00ec043012601b400381230182029c65881250ec20322007c0f10065001e036800f000e01ea007d6232796003c036808d000200cc00e81010c7e0db4080803b01760d1458a8aff14ba30dc690861700c22c3200ec08d00da0004ba5801d004a010c997813f00d2030464a8ee328b5009600e80d100da5234007401d811a01b400081e2801f01b4114921325d600dc0b5808d09da4cbc01c83d1004a000c015827528d2003c03b9192801f0094327801d0392188c00790de80734cbc1d282f307d24df40278f2513e638541cd4037a42600dc9e5807a806f01b41149213011a0d1424b93e90492000c0158037264209d461b4037811a01b424b824914920dc4074843d28563254a2d8ad0805b000c38a90688017505407a4005802a002c0368073224e001484b860d002e1a34894864f0c4a226c3e388af006d001600282cd012e01ca002c0050bc6021c22280e726e61a5200ac06d001600b400a8005224a1e34893402d802a00b405f8ad0805b4fa404b94150062001402d859101123e5c01b81790e7600eca119108802b449c00a80bf005a3e5c01c90970fee112201cc005224a195406a8891243a4bd414a8b7e805b016c00291250caa044c84b80d511361f1c01b8039115e031489482eb060a0bdc88490c7027a00b404b83d0802b449489386db000a195401b81810f821efc9328769245a1892005c06d00ba002c0258073002a013423f82ed001a4c24a0a974b012e023402c805300be013c2ae853a80bf45742b2913080a7273489d84e10a6a013a026c17700e500560298177009a0054029840905da4c249f48097282a01042e180d7029230cc1008ba3082211d464a84690aba033a029c04d002a017c1769309024e48e4a2a84ad2e32014c204841108c64ad4088814b040243fc64a405faf0e0056176800d008200c40a3801501b60164035945526e6018a02cd30900b101360069309009a017c02cd41527d2016202fc4a71b36049c2538d9b05da00342438e6b02710136bc3804d05da4c24243805382820462026c48702ed012e02e806d26120134176804b00a6024489e912b1f3616cc1fd85c500be17a4444926524c627cc84c40538082014c032800908e90196a0a8145081203ca02cc2ed0082005404d818e80a7010402980590062051c00a80db0812018e315966d148e01aa02cd787024d014e176813480970bb4029847f08b2025c09a804a80a70bb40269309012244f489585b30b8a17a4444926500a62b7402f8e4724c64262029d309227a16cc048912b0b8a17a444492650082025c04980d521310136176845500e650540bb8cb308120512005c00b00c644dc30583f1261245242d38e19001a00dc01c80651d4e1ef403386bd0d721b0c36084e12286) (q (ReplayFast.packedGroup 4 0x3ca0a806d00224fe41e883c7046e1d74371877b001a160c35a8c62800b004c00794150c9e005c00e801115a20e5c7518c632be62d24002803d02f6207a00ec01300d9005e009839f0031004e007941506e2004c012801f003a0f1c00b86e30cc9007600f83d0802f1d7400983712ef61cc49b680c68027003c00e8ba307a1003e01080170c7e3b5ca0a800f0046009400993e902b60d0c9d382af01be06141ac402586f257cc27e80568047005c0048007004600a40cb848b004205fc015802503b20922012c02515c900ae00b8197282a47ac183837900023252010c021006500a60118017001e002400393f114922c9432680290c7e12b49c8925701ca02e42454029802e4fc401994150012001c1d98101029a04ac1da848b004b170c0684023802e00cca0a80230cf205e400480070c7e3b5c35085bf0915008e5a7800f064e279200bc0170ba24d7c0118b4f0c464aec4f24023802e17440078023006234d4a948bb51c7e056c0174023802e092c03680230012001c2e8935f090a1154330865f001e022cbaa837925f2007c73380c32efe2c6a011c009002e092c00384850cbe4fcc3bd92f901150086a0a817880330024003848a802f00cca0a82af28aa05e2009c00703b1003e01994150026003c0bc401386e201b2007c371001e) (ReplayFast.packedGroup 3 0xe60024000800726e500060018001000e01b498480868007043c000801907fa0052000c2af00661904004800306ee000400c941502f22b4401d937f28aa0bb41258ed7037a3c92001c00506da02ac00289df00060c7c17580070c9e002c7878f73001a00d406282cf25f23cc2006c0070c9e002c7878f731e6e4d1401a86ad018a1ef42c28f310fbe1db41634003800a0db44ef94150012001cb39946b0d6a059c0139641090e000c3da863f13b2119421a8117008a006a001c00513be001c188830f059e1c4c00181d90de50016002837902410016006800106e20014197800f055e1904652400d800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39199 : (runProg 6 (evenMask 217) (s39199,get4 s39199 0) p39199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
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
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h36 h38 h74 h82 h84 h86 h88 h96 h104 h106 h108 h110 h118 h124
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s39199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,(R Z7117 u74 74),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),Z4973,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5555 u38 38),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6432 u108 108),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨Z178,Z3767,(R Z7382 u104 104),Z178⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z5087 u22 22) u86 86),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R Z5766 u36 36) u124 124),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,(R (R Z4254 u22 22) u86 86),(R (R Z7628 u110 110) u118 118),Z353⟩,⟨(R u18 Z1303 18),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z2236 u108 108),(R Z5960 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3199,(R Z6710 u118 118),Z3199,Z3199⟩⟩,⟨⟨Z591,(R (R (R Z4790 u22 22) u38 38) u86 86),(R Z7717 u104 104),Z591⟩,⟨Z1465,(R (R (R (R Z5363 u22 22) u36 36) u86 86) u96 96),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R (R Z6144 u74 74) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3372,Z6920,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3651,(R Z7151 u74 74),(R u65 Z28 65)⟩,⟨(R u79 Z785 79),(R Z5013 u36 36),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1787 u36 36),(R (R Z5623 u38 38) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2774 u38 38),Z6472,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3829,(R Z7432 u118 118),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),(R Z5151 u36 36),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2015,(R (R Z5788 u36 36) u124 124),Z2015,Z2015⟩,⟨(R Z3013 u124 124),(R Z6615 u110 110),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4300 u22 22) u86 86),(R Z7647 u108 108),(R u88 Z396 88)⟩,⟨Z1343,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1343,Z1343⟩,⟨Z2303,(R Z6011 u108 108),Z2303,Z2303⟩,⟨(R u63 Z3242 63),(R Z6772 u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4864 u36 36),(R (R Z7750 u104 104) u110 110),(R u79 Z647 79)⟩,⟨Z1497,(R (R (R Z5381 u22 22) u36 36) u86 86),Z1497,Z1497⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,(R Z6978 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3699,Z7296,(R u65 Z65 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5042,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1847,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1847,Z1847⟩,⟨(R u127 Z2841 127),(R Z6516 u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3864,(R Z7471 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1242,Z5179,Z1242,Z1242⟩,⟨Z2083,(R (R Z5812 u38 38) u124 124),Z2083,Z2083⟩,⟨Z3087,(R (R Z6647 u104 104) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z480,(R Z4610 u38 38),Z7666,Z480⟩,⟨Z1392,(R (R Z5321 u22 22) u86 86),Z1392,Z1392⟩,⟨Z2352,Z6063,Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z6824 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,(R Z4912 u38 38),(R (R (R Z7825 u104 104) u108 108) u118 118),Z689⟩,⟨Z1533,(R (R Z5407 u22 22) u86 86),Z1533,Z1533⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6276 u108 108),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3491,(R (R Z7020 u104 104) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3741,(R Z7341 u118 118),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),(R Z5068 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1897,(R (R Z5730 u96 96) u124 124),Z1897,Z1897⟩,⟨(R u88 Z2903 88),(R Z6551 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z300,Z4106,Z7587,Z300⟩,⟨Z1282,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1282,Z1282⟩,⟨(R u106 Z2170 106),(R Z5855 u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3153 127),(R (R Z6683 u108 108) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4751 u84 84),(R Z7685 u118 118),(R u79 Z551 79)⟩,⟨Z1409,(R (R (R Z5341 u22 22) u86 86) u96 96),Z1409,Z1409⟩,⟨Z2454,(R Z6106 u74 74),Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R Z6858 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4938 u22 22) u86 86),(R Z7852 u118 118),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5523 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z6330 u108 108),Z2647,Z2647⟩,⟨Z3557,(R Z7095 u74 74),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R Z7121 u74 74) u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z757 79),(R Z4982 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z1749 106),Z5573,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2705 49),(R Z6444 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3795,(R Z7392 u110 110),(R Z188 u84 84)⟩,⟨Z1069,Z5111,Z1069,Z1069⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5776 u36 36),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2978,Z6591,Z2978,Z2978⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4262 u22 22) u86 86),Z7633,(R Z374 u24 24)⟩,⟨Z1307,(R (R Z5269 u36 36) u84 84),Z1307,Z1307⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨Z3216,Z6719,Z3216,Z3216⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R (R Z4796 u22 22) u86 86),(R Z7724 u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1479,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R (R Z6154 u74 74) u110 110),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,Z6935,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R (R (R Z7156 u74 74) u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R u79 Z791 79),(R Z5018 u36 36),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1796,(R (R Z5654 u38 38) u96 96),Z1796,Z1796⟩,⟨(R (R Z2778 u22 22) u38 38),Z6482,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3842,(R Z7442 u118 118),(R u65 Z225 65)⟩,⟨Z1171,(R (R Z5155 u36 36) u124 124),Z1171,Z1171⟩,⟨(R Z2025 u104 104),(R Z5793 u38 38),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3025 63),(R Z6623 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4310 u22 22) u86 86),Z7651,(R u1 Z415 1)⟩,⟨Z1370,(R Z5298 u84 84),Z1370,Z1370⟩,⟨Z2318,Z6020,Z2318,Z2318⟩,⟨(R u127 Z3249 127),(R Z6777 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4868 u38 38),(R (R Z7759 u108 108) u110 110),(R u79 Z658 79)⟩,⟨Z1503,(R (R (R Z5386 u22 22) u38 38) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2543 49),Z6252,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R Z6985 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,Z7321,(R u1 Z90 1)⟩,⟨Z925,Z5047,Z925,Z925⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5714 u36 36) u96 96),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),Z6524,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z277,Z3874,Z7569,Z277⟩,⟨(R Z1259 u17 17),(R (R (R Z5194 u22 22) u84 84) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2104 u42 42),(R (R Z5816 u38 38) u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3094,(R Z6656 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R Z484 u42 42),Z4674,(R Z7670 u104 104),(R Z484 u42 42)⟩,⟨Z1396,(R (R Z5327 u22 22) u86 86),Z1396,Z1396⟩,⟨(R (R Z2370 u38 38) u42 42),Z6078,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),Z6830,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z694,Z4920,(R (R Z7830 u104 104) u118 118),Z694⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5411 u22 22) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2608 49),Z6284,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3498,(R (R Z7029 u108 108) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3746,(R Z7348 u108 108),Z139⟩,⟨(R u18 Z974 18),(R (R Z5074 u22 22) u86 86),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1905,(R (R Z5752 u96 96) u124 124),Z1905,Z1905⟩,⟨(R u49 Z2920 49),(R Z6556 u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4142,(R Z7612 u104 104),(R u15 Z318 15)⟩,⟨Z1287,(R Z5227 u84 84),Z1287,Z1287⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5863,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u127 Z3164 127),(R Z6688 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z562,(R (R (R Z4768 u22 22) u84 84) u86 86),Z7694,Z562⟩,⟨Z1413,(R (R Z5348 u22 22) u86 86),Z1413,Z1413⟩,⟨Z2471,(R Z6120 u74 74),Z2471,Z2471⟩,⟨Z3320,(R Z6866 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4942 u22 22) u36 36) u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1630 u24 24),(R Z5538 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2668 u36 36),(R Z6343 u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3575,(R Z7104 u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3637,(R Z7125 u74 74),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z761 15),(R Z4989 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u106 Z1755 106),(R (R Z5599 u38 38) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2717 49),Z6454,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3810,(R Z7416 u104 104),(R Z192 u84 84)⟩,⟨(R Z1074 u86 86),(R Z5136 u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1983,(R Z5780 u36 36),Z1983,Z1983⟩,⟨(R Z2989 u42 42),Z6599,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z378 u24 24),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7638 u108 108),(R Z378 u24 24)⟩,⟨Z1318,(R (R Z5274 u36 36) u84 84),Z1318,Z1318⟩,⟨Z2261,Z5990,Z2261,Z2261⟩,⟨(R (R Z3227 u110 110) u118 118),(R Z6727 u110 110),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4839 u36 36),(R (R Z7728 u110 110) u118 118),(R (R Z617 u74 74) u108 108)⟩,⟨Z1483,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1483,Z1483⟩,⟨(R u113 Z2529 113),(R Z6160 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z6964 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3688,(R (R (R Z7165 u74 74) u108 108) u118 118),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5024 u38 38),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1800,(R Z5668 u36 36),Z1800,Z1800⟩,⟨(R u63 Z2811 63),Z6492,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R Z7461 u104 104),(R u65 Z233 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5160 u38 38),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2039,(R Z5804 u38 38),Z2039,Z2039⟩,⟨(R u127 Z3061 127),(R Z6632 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4478 u38 38),(R Z7656 u110 110),(R u65 Z447 65)⟩,⟨Z1377,(R (R Z5308 u84 84) u124 124),Z1377,Z1377⟩,⟨Z2339,(R Z6030 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z6788 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z671,(R Z4873 u38 38),(R (R Z7798 u104 104) u108 108),Z671⟩,⟨Z1510,(R (R Z5391 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6260,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,(R Z6990 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3726,Z7333,(R u1 Z101 1)⟩,⟨(R Z940 u17 17),Z5053,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5719 u38 38) u96 96),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2860,Z6536,Z2860,Z2860⟩⟩,⟨⟨Z288,Z3880,Z7575,Z288⟩,⟨Z1264,(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),Z1264,Z1264⟩,⟨(R u106 Z2110 106),(R Z5826 u124 124),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3124,(R Z6668 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),Z4696,Z7675,(R u15 Z519 15)⟩,⟨Z1400,(R (R (R Z5331 u22 22) u38 38) u86 86),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6083 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),(R Z6834 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4927 u36 36) u84 84),(R Z7834 u108 108),(R Z718 u74 74)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5415 u22 22) u86 86) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2623 113),Z6291,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3515,(R Z7057 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z162,Z3758,Z7352,Z162⟩,⟨(R u18 Z984 18),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1912,(R (R Z5757 u36 36) u38 38),Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R Z6563 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4191 u22 22) u84 84) u86 86),(R (R Z7616 u104 104) u118 118),(R u79 Z334 79)⟩,⟨(R u18 Z1293 18),(R (R Z5237 u36 36) u84 84),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2191,Z5890,Z2191,Z2191⟩,⟨Z3177,(R (R Z6695 u110 110) u118 118),Z3177,Z3177⟩⟩,⟨⟨Z579,(R (R Z4775 u38 38) u84 84),(R Z7705 u104 104),Z579⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z5352 u22 22) u86 86) u96 96),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z6126 u74 74),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3325,(R Z6875 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4947 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5545 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),Z6410,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3589,(R Z7109 u74 74),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R (R Z7132 u74 74) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z5008 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1765,(R Z5611 u36 36),Z1765,Z1765⟩,⟨(R u113 Z2743 113),(R Z6465 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3816,Z7426,(R u1 Z199 1)⟩,⟨(R Z1153 u24 24),(R Z5144 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1999,(R (R Z5784 u36 36) u124 124),Z1999,Z1999⟩,⟨(R u106 Z3001 106),Z6608,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4282 u22 22) u86 86),Z7642,(R u88 Z385 88)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z5279 u38 38) u84 84),(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6000,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u63 Z3235 63),(R (R Z6744 u74 74) u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4859 u36 36) u38 38),(R Z7734 u104 104),(R u15 Z630 15)⟩,⟨Z1493,(R (R (R Z5377 u22 22) u36 36) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2533 113),(R Z6167 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,Z6973,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3692,(R (R Z7169 u74 74) u110 110),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u22 22),(R Z5028 u38 38),(R (R u18 (R Z885 u17 17) 18) u22 22),(R (R u18 (R Z885 u17 17) 18) u22 22)⟩,⟨Z1813,Z5693,Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R Z6507 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z244,Z3860,Z7465,Z244⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5164 u38 38),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5808 u38 38),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z3079,(R (R Z6640 u104 104) u110 110),Z3079,Z3079⟩⟩,⟨⟨(R Z455 u74 74),(R Z4570 u36 36),(R Z7662 u108 108),(R Z455 u74 74)⟩,⟨Z1387,(R (R Z5315 u22 22) u86 86),Z1387,Z1387⟩,⟨(R Z2344 u110 110),Z6052,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3257 127),Z6817,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z682,Z4891,(R (R Z7818 u104 104) u108 108),Z682⟩,⟨Z1519,(R (R Z5396 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6268 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3465,(R Z7016 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,Z7337,(R u65 Z116 65)⟩,⟨Z961,(R Z5061 u84 84),Z961,Z961⟩,⟨(R Z1892 u38 38),(R (R (R Z5723 u38 38) u96 96) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2881 u24 24),(R Z6543 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z296 u86 86),Z3886,(R Z7583 u108 108),(R Z296 u86 86)⟩,⟨Z1273,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1273,Z1273⟩,⟨(R u106 Z2116 106),(R Z5830 u124 124),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3136 63),(R (R Z6676 u108 108) u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4740 u96 96),(R (R Z7680 u108 108) u118 118),(R u79 Z543 79)⟩,⟨Z1404,(R (R Z5337 u22 22) u86 86),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6092,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3273 63),Z6838,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4933 u84 84),(R (R Z7846 u108 108) u118 118),(R (R Z722 u74 74) u110 110)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5476 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6310,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,(R Z7071 u74 74),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3762,(R (R Z7378 u104 104) u108 108),(R Z167 u36 36)⟩,⟨(R Z995 u24 24),(R (R Z5083 u22 22) u86 86),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1920,(R Z5762 u36 36),Z1920,Z1920⟩,⟨(R u113 Z2947 113),Z6568,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4218 u38 38) u84 84),(R Z7624 u108 108),(R u79 Z343 79)⟩,⟨(R u18 Z1297 18),(R (R Z5248 u36 36) u84 84),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2214,(R Z5938 u110 110),Z2214,Z2214⟩,⟨Z3194,(R Z6703 u118 118),Z3194,Z3194⟩⟩,⟨⟨Z586,(R Z4783 u84 84),(R (R Z7713 u104 104) u108 108),Z586⟩,⟨(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R Z5359 u22 22) u86 86),(R (R (R Z1446 u84 84) u96 96) u124 124),(R (R (R Z1446 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2509 49),(R Z6132 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,(R Z6890 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4951 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5550 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2694 u124 124),(R Z6423 u104 104),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3602,(R (R Z7113 u74 74) u108 108),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R Z7118 u74 74),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),Z4975,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5556 u38 38),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6434 u110 110),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨Z180,Z3774,(R (R Z7388 u108 108) u110 110),Z180⟩,⟨Z1063,(R Z5105 u36 36),Z1063,Z1063⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5767 u36 36),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2958 113),(R Z6583 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z357,(R (R Z4255 u22 22) u86 86),(R Z7629 u110 110),Z357⟩,⟨Z1304,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1304,Z1304⟩,⟨(R Z2237 u108 108),Z5966,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3200,(R Z6711 u118 118),Z3200,Z3200⟩⟩,⟨⟨Z599,(R (R Z4791 u22 22) u86 86),(R Z7718 u108 108),Z599⟩,⟨Z1470,(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),Z1470,Z1470⟩,⟨(R u49 Z2516 49),(R Z6148 u74 74),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3373,Z6921,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R (R (R Z7153 u74 74) u104 104) u108 108),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R Z5015 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1788 u36 36),Z5639,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2775 u22 22),(R Z6474 u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3830,(R Z7437 u104 104),(R u1 Z211 1)⟩,⟨(R u88 Z1161 88),(R Z5152 u36 36),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2016,(R Z5790 u38 38),Z2016,Z2016⟩,⟨Z3018,(R Z6616 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4302 u22 22) u86 86),(R Z7648 u110 110),(R Z401 u104 104)⟩,⟨Z1364,(R (R Z5284 u38 38) u84 84),Z1364,Z1364⟩,⟨Z2304,(R Z6012 u108 108),Z2304,Z2304⟩,⟨(R u63 Z3244 63),(R Z6774 u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4865 u36 36),(R Z7751 u104 104),(R u79 Z648 79)⟩,⟨Z1499,(R (R (R Z5382 u22 22) u38 38) u86 86),Z1499,Z1499⟩,⟨(R u113 Z2540 113),Z6246,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,Z6979,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,Z7299,(R u65 Z68 65)⟩,⟨Z917,Z5043,Z917,Z917⟩,⟨Z1848,(R (R Z5709 u36 36) u96 96),Z1848,Z1848⟩,⟨(R u127 Z2846 127),(R Z6520 u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3866,(R Z7473 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1247,Z5189,Z1247,Z1247⟩,⟨Z2095,(R Z5813 u38 38),Z2095,Z2095⟩,⟨Z3088,(R (R Z6648 u104 104) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R Z481 u42 42),Z4626,(R Z7667 u104 104),(R Z481 u42 42)⟩,⟨Z1393,(R (R Z5323 u22 22) u86 86),Z1393,Z1393⟩,⟨Z2358,Z6064,Z2358,Z2358⟩,⟨(R u127 Z3262 127),Z6826,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z690,Z4916,(R (R Z7826 u104 104) u108 108),Z690⟩,⟨Z1536,(R (R Z5408 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2594,(R Z6278 u110 110),Z2594,Z2594⟩,⟨Z3493,(R Z7021 u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3742,Z7343,(R u65 Z128 65)⟩,⟨Z969,(R Z5069 u84 84),Z969,Z969⟩,⟨Z1899,(R Z5738 u96 96),Z1899,Z1899⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6552 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4116 u124 124),(R Z7590 u104 104),(R u15 Z308 15)⟩,⟨Z1283,(R (R Z5224 u84 84) u96 96),Z1283,Z1283⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5856,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3154 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4752 u22 22) u86 86),(R Z7687 u118 118),(R u79 Z555 79)⟩,⟨Z1410,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1410,Z1410⟩,⟨Z2465,(R Z6108 u74 74),Z2465,Z2465⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z6863 u104 104),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4939 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1627 u24 24),(R (R Z5532 u36 36) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2652,(R Z6336 u110 110),Z2652,Z2652⟩,⟨Z3560,(R Z7096 u74 74),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R Z7122 u74 74),(R u1 Z9 1)⟩,⟨Z758,Z4985,Z758,Z758⟩,⟨Z1751,Z5577,Z1751,Z1751⟩,⟨(R u49 Z2706 49),Z6446,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z189,Z3797,(R Z7395 u118 118),Z189⟩,⟨(R Z1070 u86 86),(R Z5128 u36 36),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R Z5777 u36 36) u124 124),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z2980,Z6592,Z2980,Z2980⟩⟩,⟨⟨Z375,(R (R Z4263 u22 22) u86 86),Z7634,Z375⟩,⟨(R u18 Z1308 18),(R (R Z5271 u36 36) u84 84),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2248,Z5984,Z2248,Z2248⟩,⟨(R (R Z3224 u110 110) u118 118),Z6720,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R (R (R Z4797 u22 22) u86 86) u124 124),(R (R Z7725 u108 108) u118 118),(R (R Z614 u74 74) u108 108)⟩,⟨Z1480,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R (R Z6155 u74 74) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,Z6938,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R (R Z7157 u74 74) u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z793 79),(R (R Z5019 u36 36) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1797,(R Z5659 u96 96),Z1797,Z1797⟩,⟨(R (R Z2779 u22 22) u38 38),Z6484,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3843,Z7445,(R u65 Z226 65)⟩,⟨Z1181,(R Z5156 u36 36),Z1181,Z1181⟩,⟨(R Z2027 u104 104),(R (R Z5794 u38 38) u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6624 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4387 u38 38),Z7652,(R u1 Z426 1)⟩,⟨Z1371,(R Z5299 u84 84),Z1371,Z1371⟩,⟨Z2319,(R Z6023 u118 118),Z2319,Z2319⟩,⟨(R u127 Z3250 127),Z6782,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4870 u38 38),(R Z7766 u118 118),(R u79 Z659 79)⟩,⟨Z1504,(R (R (R Z5387 u22 22) u38 38) u86 86),Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z6254,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3437,(R Z6987 u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3719,(R Z7325 u104 104),(R u1 Z91 1)⟩,⟨Z934,(R Z5049 u124 124),Z934,Z934⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R Z5715 u36 36) u96 96) u124 124),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2852 127),(R Z6526 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z282,Z3875,(R Z7571 u104 104),Z282⟩,⟨(R Z1260 u17 17),(R (R (R Z5195 u22 22) u84 84) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2105 u42 42),Z5823,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3095,(R Z6660 u110 110),Z3095,Z3095⟩⟩,⟨⟨(R Z485 u42 42),Z4676,(R (R Z7671 u104 104) u118 118),(R Z485 u42 42)⟩,⟨Z1397,(R (R Z5328 u22 22) u86 86),Z1397,Z1397⟩,⟨(R Z2372 u38 38),Z6079,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3266 63),Z6831,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z695,(R (R (R Z4921 u22 22) u84 84) u86 86),(R Z7831 u104 104),Z695⟩,⟨(R Z1549 u96 96),(R (R Z5412 u22 22) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2610 49),(R Z6286 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,(R Z7031 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z141,Z3747,(R Z7349 u110 110),Z141⟩,⟨Z978,(R (R Z5075 u22 22) u86 86),Z978,Z978⟩,⟨Z1906,(R (R Z5753 u36 36) u38 38),Z1906,Z1906⟩,⟨(R u49 Z2921 49),Z6559,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4146 u96 96),(R (R Z7613 u104 104) u108 108),(R u15 Z320 15)⟩,⟨Z1288,(R Z5231 u84 84),Z1288,Z1288⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z5864 u124 124),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u127 Z3165 127),(R Z6690 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z565,(R Z4770 u84 84),(R Z7698 u104 104),Z565⟩,⟨Z1414,(R (R Z5349 u22 22) u86 86),Z1414,Z1414⟩,⟨Z2477,(R Z6122 u74 74),Z2477,Z2477⟩,⟨Z3321,(R (R Z6867 u104 104) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4943 u22 22) u38 38) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1631 u24 24),(R Z5539 u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2669,Z6346,Z2669,Z2669⟩,⟨Z3577,(R Z7106 u74 74),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R (R Z7126 u74 74) u118 118),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),Z4990,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z1756 106),(R Z5602 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2719 49),Z6456,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z193 u84 84),Z3811,Z7422,(R Z193 u84 84)⟩,⟨Z1075,Z5137,Z1075,Z1075⟩,⟨Z1984,(R (R Z5781 u36 36) u124 124),Z1984,Z1984⟩,⟨(R Z2990 u42 42),Z6600,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z379 u24 24),(R (R (R Z4274 u22 22) u36 36) u86 86),(R Z7639 u110 110),(R Z379 u24 24)⟩,⟨Z1321,(R (R (R Z5275 u36 36) u84 84) u124 124),Z1321,Z1321⟩,⟨(R (R Z2263 u36 36) u42 42),Z5991,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R (R Z3228 u110 110) u118 118),(R Z6736 u74 74),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨Z618,(R (R Z4849 u36 36) u96 96),(R Z7729 u110 110),Z618⟩,⟨Z1490,(R (R (R (R Z5373 u22 22) u36 36) u38 38) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2530 113),(R (R Z6163 u74 74) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,Z6970,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R (R Z7166 u74 74) u108 108),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5025 u38 38),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R Z5671 u36 36),Z1808,Z1808⟩,⟨(R u63 Z2814 63),Z6494,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3849,Z7462,(R u65 Z237 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5161 u38 38),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2040,(R (R Z5805 u38 38) u124 124),Z2040,Z2040⟩,⟨(R u127 Z3062 127),(R (R Z6635 u104 104) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4510,Z7657,(R u65 Z449 65)⟩,⟨Z1381,(R Z5309 u84 84),Z1381,Z1381⟩,⟨Z2341,(R Z6032 u74 74),Z2341,Z2341⟩,⟨(R u127 Z3254 127),Z6807,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z676,(R (R Z4874 u38 38) u124 124),(R Z7800 u104 104),Z676⟩,⟨Z1512,(R (R Z5393 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6262,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3462,Z6991,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3727,Z7334,(R u1 Z103 1)⟩,⟨(R Z941 u17 17),(R Z5056 u124 124),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5720 u38 38) u96 96),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2865,Z6538,Z2865,Z2865⟩⟩,⟨⟨Z291,Z3881,(R Z7576 u118 118),Z291⟩,⟨Z1265,(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),Z1265,Z1265⟩,⟨(R u106 Z2112 106),Z5827,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3125 63),Z6672,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4733,(R Z7676 u118 118),(R u15 Z525 15)⟩,⟨Z1401,(R (R Z5334 u22 22) u86 86),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6084 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),(R Z6835 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),(R (R Z4928 u38 38) u84 84),(R (R Z7843 u108 108) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1553,(R (R Z5416 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u113 Z2624 113),Z6292,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3517,(R (R Z7061 u74 74) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3759,(R Z7355 u104 104),(R Z163 u36 36)⟩,⟨(R u18 Z985 18),(R (R (R Z5079 u22 22) u38 38) u86 86),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1917,(R (R Z5758 u36 36) u38 38),Z1917,Z1917⟩,⟨(R u113 Z2940 113),(R Z6564 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4198 u84 84),(R Z7617 u104 104),(R u79 Z335 79)⟩,⟨Z1294,(R (R Z5238 u38 38) u84 84),Z1294,Z1294⟩,⟨Z2197,Z5902,Z2197,Z2197⟩,⟨Z3182,(R (R Z6696 u110 110) u118 118),Z3182,Z3182⟩⟩,⟨⟨Z580,(R Z4778 u84 84),(R Z7707 u108 108),Z580⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R (R Z5353 u22 22) u36 36) u86 86),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6127 u74 74),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3326,(R (R Z6876 u108 108) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4948 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5546 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),Z6412,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3591,(R Z7110 u74 74),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R Z7136 u74 74),(R u65 Z24 65)⟩,⟨(R u15 Z766 15),(R (R Z5010 u96 96) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1782,(R Z5613 u36 36),Z1782,Z1782⟩,⟨(R u113 Z2744 113),(R Z6467 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3817,(R Z7427 u104 104),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R (R Z5146 u96 96) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2001,(R Z5785 u36 36),Z2001,Z2001⟩,⟨(R u106 Z3008 106),(R Z6610 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z390,(R (R Z4290 u22 22) u86 86),Z7644,Z390⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z5280 u38 38) u84 84),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2295,(R Z6003 u104 104),Z2295,Z2295⟩,⟨(R u63 Z3237 63),(R Z6747 u74 74),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4860 u36 36),(R Z7741 u104 104),(R u15 Z634 15)⟩,⟨Z1494,(R (R (R Z5378 u22 22) u36 36) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z6168 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,Z6974,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,(R Z7171 u74 74),(R u1 Z44 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),Z5030,(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1814,Z5701,Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R Z6508 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,Z3861,(R Z7466 u118 118),Z247⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5809 u38 38) u124 124),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3083,(R Z6641 u104 104),Z3083,Z3083⟩⟩,⟨⟨Z465,(R Z4574 u36 36),(R Z7663 u110 110),Z465⟩,⟨Z1388,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1388,Z1388⟩,⟨(R Z2345 u110 110),Z6054,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3258 127),Z6818,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z683,(R (R Z4905 u22 22) u86 86),(R Z7820 u104 104),Z683⟩,⟨(R Z1521 u22 22),(R (R Z5404 u22 22) u86 86),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2569 113),Z6270,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3467,(R (R Z7017 u104 104) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7338 u108 108),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),(R (R Z5062 u84 84) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),(R (R Z5724 u38 38) u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2883 u24 24),Z6546,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z3986 u22 22) u86 86),(R Z7584 u110 110),(R Z297 u86 86)⟩,⟨Z1274,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1274,Z1274⟩,⟨(R u106 Z2119 106),Z5831,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3140 63),(R Z6679 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4742 u38 38),(R Z7681 u108 108),(R u79 Z544 79)⟩,⟨Z1405,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1405,Z1405⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6095 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3274 63),(R Z6841 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),(R (R Z4935 u84 84) u124 124),(R Z7847 u108 108),(R (R Z723 u74 74) u110 110)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5510 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6316,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3540,(R Z7074 u74 74),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z172,Z3763,(R (R Z7379 u104 104) u110 110),Z172⟩,⟨Z1023,(R (R Z5084 u22 22) u86 86),Z1023,Z1023⟩,⟨Z1922,(R Z5763 u36 36),Z1922,Z1922⟩,⟨(R u113 Z2952 113),Z6572,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4234 u84 84),(R (R Z7625 u108 108) u118 118),(R u79 Z344 79)⟩,⟨Z1298,(R (R Z5249 u38 38) u84 84),Z1298,Z1298⟩,⟨Z2229,Z5942,Z2229,Z2229⟩,⟨Z3195,(R Z6704 u118 118),Z3195,Z3195⟩⟩,⟨⟨Z588,(R (R Z4785 u22 22) u86 86),(R (R Z7714 u104 104) u110 110),Z588⟩,⟨Z1447,(R (R Z5360 u22 22) u86 86),Z1447,Z1447⟩,⟨(R u49 Z2510 49),(R Z6136 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,(R (R Z6894 u74 74) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z749 79),Z4966,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5551 u38 38),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6424 u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3613,(R (R Z7114 u74 74) u110 110),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,(R Z7119 u74 74),(R u1 Z5 1)⟩,⟨(R u79 Z754 79),(R Z4977 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5558 u38 38),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2700,(R Z6436 u110 110),Z2700,Z2700⟩⟩,⟨⟨Z182,Z3793,(R Z7389 u108 108),Z182⟩,⟨Z1064,(R Z5106 u38 38),Z1064,Z1064⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5774 u36 36),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2961,(R Z6584 u108 108),Z2961,Z2961⟩⟩,⟨⟨Z366,(R (R Z4258 u22 22) u86 86),Z7631,Z366⟩,⟨(R u18 Z1305 18),(R (R Z5267 u84 84) u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z2238 u108 108),Z5968,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3201,(R Z6712 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z608,(R (R Z4793 u22 22) u86 86),(R Z7719 u110 110),Z608⟩,⟨Z1471,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R (R Z6150 u74 74) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,(R Z6925 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3663,(R (R (R Z7154 u74 74) u104 104) u110 110),(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R Z5016 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),Z5640,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6476 u108 108),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3831,(R Z7439 u108 108),(R u1 Z213 1)⟩,⟨(R u88 Z1162 88),(R Z5153 u36 36),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2019,(R Z5791 u38 38),Z2019,Z2019⟩,⟨(R u63 Z3019 63),Z6619,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z406,(R (R (R Z4306 u22 22) u86 86) u124 124),Z7649,Z406⟩,⟨Z1366,(R Z5288 u84 84),Z1366,Z1366⟩,⟨Z2313,(R Z6016 u110 110),Z2313,Z2313⟩,⟨(R u63 Z3247 63),(R Z6775 u110 110),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4866 u36 36) u124 124),(R (R Z7752 u104 104) u118 118),(R u79 Z656 79)⟩,⟨Z1500,(R (R (R Z5384 u22 22) u38 38) u86 86),Z1500,Z1500⟩,⟨Z2541,Z6248,Z2541,Z2541⟩,⟨Z3432,(R Z6980 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3703,(R Z7300 u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨Z922,Z5044,Z922,Z922⟩,⟨Z1854,(R (R Z5712 u36 36) u96 96),Z1854,Z1854⟩,⟨(R u127 Z2847 127),Z6522,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3868,Z7567,(R (R Z273 u22 22) u38 38)⟩,⟨Z1248,(R Z5192 u124 124),Z1248,Z1248⟩,⟨Z2096,(R (R Z5814 u38 38) u124 124),Z2096,Z2096⟩,⟨Z3091,(R Z6651 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R Z482 u42 42),Z4634,(R (R Z7668 u104 104) u108 108),(R Z482 u42 42)⟩,⟨Z1394,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1394,Z1394⟩,⟨Z2364,Z6068,Z2364,Z2364⟩,⟨(R u127 Z3263 127),(R Z6827 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z691,Z4917,(R (R Z7827 u104 104) u110 110),Z691⟩,⟨Z1545,(R (R Z5409 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2597 49),(R Z6280 u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3495,(R (R Z7027 u108 108) u110 110),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3743,Z7344,(R u65 Z129 65)⟩,⟨(R u18 Z972 18),(R Z5072 u84 84),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1900,(R Z5747 u96 96),Z1900,Z1900⟩,⟨Z2912,(R Z6554 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),(R Z4122 u84 84),Z7596,(R u15 Z309 15)⟩,⟨Z1285,(R (R Z5225 u36 36) u84 84),Z1285,Z1285⟩,⟨(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),Z5857,(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2184 u74 74) 106) u108 108) u110 110)⟩,⟨(R u127 Z3162 127),(R Z6686 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4757 u96 96),(R Z7690 u104 104),(R u79 Z556 79)⟩,⟨Z1411,(R (R (R Z5343 u22 22) u38 38) u86 86),Z1411,Z1411⟩,⟨Z2466,(R Z6112 u74 74),Z2466,Z2466⟩,⟨Z3317,(R (R Z6864 u104 104) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4940 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1628 u24 24),(R (R Z5533 u38 38) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2658,Z6339,Z2658,Z2658⟩,⟨Z3564,(R (R Z7100 u74 74) u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3633,(R (R Z7123 u74 74) u108 108),(R u1 Z11 1)⟩,⟨(R u15 Z759 15),Z4986,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u106 Z1752 106),Z5581,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2707 49),Z6448,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3799,Z7411,(R Z190 u84 84)⟩,⟨(R Z1071 u86 86),(R Z5129 u38 38),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1977,(R Z5778 u36 36),Z1977,Z1977⟩,⟨(R Z2986 u42 42),(R Z6595 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R Z376 u24 24),(R (R Z4266 u22 22) u86 86),Z7635,(R Z376 u24 24)⟩,⟨Z1311,(R (R Z5272 u36 36) u84 84),Z1311,Z1311⟩,⟨Z2249,Z5986,Z2249,Z2249⟩,⟨(R Z3225 u118 118),(R Z6724 u104 104),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4815 u96 96),(R Z7726 u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1481,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1481,Z1481⟩,⟨(R u113 Z2527 113),(R (R Z6156 u74 74) u110 110),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R Z6941 u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R (R (R Z7163 u74 74) u108 108) u110 110),(R u1 Z37 1)⟩,⟨(R Z810 u96 96),(R Z5021 u38 38),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1798,(R (R Z5661 u96 96) u124 124),Z1798,Z1798⟩,⟨Z2806,(R Z6488 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z227 65),Z3845,(R Z7446 u104 104),(R u65 Z227 65)⟩,⟨(R u88 Z1218 88),(R Z5157 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2028 u104 104),(R Z5802 u38 38),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3056 127),Z6627,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z429,Z4454,(R Z7653 u104 104),Z429⟩,⟨Z1375,(R Z5303 u84 84),Z1375,Z1375⟩,⟨Z2321,Z6026,Z2321,Z2321⟩,⟨(R u127 Z3251 127),Z6785,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4871 u38 38),(R Z7779 u104 104),(R u79 Z660 79)⟩,⟨Z1506,(R (R (R (R Z5388 u22 22) u38 38) u86 86) u124 124),Z1506,Z1506⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6256,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3452,(R Z6988 u110 110),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3722,Z7331,(R u1 Z92 1)⟩,⟨Z935,Z5050,Z935,Z935⟩,⟨(R Z1867 u104 104),(R (R Z5716 u36 36) u96 96),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2855,Z6530,Z2855,Z2855⟩⟩,⟨⟨Z284,Z3876,(R Z7573 u108 108),Z284⟩,⟨(R Z1261 u17 17),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨(R Z2107 u42 42),Z5824,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3096,Z6663,Z3096,Z3096⟩⟩,⟨⟨Z512,Z4678,(R Z7672 u104 104),Z512⟩,⟨Z1398,(R (R (R Z5329 u22 22) u86 86) u96 96),Z1398,Z1398⟩,⟨(R (R Z2374 u38 38) u42 42),Z6080,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u63 Z3267 63),(R Z6832 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z705,(R Z4924 u84 84),(R (R Z7832 u104 104) u118 118),Z705⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R (R Z5413 u22 22) u86 86) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2621 113),(R Z6288 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3510,(R Z7034 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z152,Z3749,Z7350,Z152⟩,⟨Z979,(R (R Z5076 u22 22) u86 86),Z979,Z979⟩,⟨Z1907,(R (R Z5755 u36 36) u38 38),Z1907,Z1907⟩,⟨(R u49 Z2929 49),Z6560,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4186,(R (R Z7614 u104 104) u110 110),(R u79 Z328 79)⟩,⟨(R u18 Z1290 18),(R Z5234 u84 84),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),Z5875,(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110)⟩,⟨(R u127 Z3166 127),(R Z6691 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z568,(R (R Z4773 u84 84) u96 96),(R Z7700 u108 108),Z568⟩,⟨Z1423,(R (R (R Z5350 u22 22) u86 86) u124 124),Z1423,Z1423⟩,⟨Z2478,(R Z6124 u74 74),Z2478,Z2478⟩,⟨Z3322,(R Z6868 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4944 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5540 u96 96) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),Z6402,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3578,(R Z7107 u74 74),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R Z7127 u74 74),(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R (R Z5003 u38 38) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z1758 106),(R (R Z5606 u96 96) u124 124),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2738 113),Z6460,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z194,Z3813,Z7423,Z194⟩,⟨Z1129,(R (R Z5138 u36 36) u96 96),Z1129,Z1129⟩,⟨Z1989,(R Z5782 u36 36),Z1989,Z1989⟩,⟨(R Z2991 u42 42),(R Z6603 u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z380,(R (R (R Z4276 u22 22) u36 36) u86 86),Z7640,Z380⟩,⟨Z1327,(R (R Z5276 u36 36) u84 84),Z1327,Z1327⟩,⟨(R (R Z2264 u36 36) u42 42),Z5992,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6737 u74 74),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4850 u38 38) u96 96),(R Z7730 u118 118),(R u15 Z621 15)⟩,⟨Z1491,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2531 113),(R (R Z6164 u74 74) u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,Z6971,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3690,(R (R Z7167 u74 74) u110 110),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z878 18),(R Z5026 u38 38),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1809,(R Z5679 u38 38),Z1809,Z1809⟩,⟨(R u63 Z2815 63),Z6496,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3854,(R Z7463 u108 108),(R u65 Z238 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5162 u38 38),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2050,(R Z5806 u38 38),Z2050,Z2050⟩,⟨(R u127 Z3063 127),(R (R Z6636 u104 104) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4550 u96 96),(R Z7658 u118 118),(R u65 Z450 65)⟩,⟨Z1382,(R (R Z5313 u22 22) u86 86),Z1382,Z1382⟩,⟨(R Z2342 u110 110),Z6038,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3255 127),(R Z6811 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z677,Z4877,(R Z7809 u108 108),Z677⟩,⟨Z1513,(R (R Z5394 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2549 49),Z6264,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3463,(R Z6994 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,Z7335,(R u1 Z104 1)⟩,⟨(R Z943 u17 17),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z1871,(R (R Z5721 u38 38) u96 96),Z1871,Z1871⟩,⟨Z2871,Z6539,Z2871,Z2871⟩⟩,⟨⟨(R Z294 u86 86),Z3882,Z7577,(R Z294 u86 86)⟩,⟨Z1268,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1268,Z1268⟩,⟨(R u106 Z2113 106),Z5828,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3127 63),(R (R Z6674 u108 108) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4734 u84 84),(R (R Z7678 u108 108) u110 110),(R u15 Z531 15)⟩,⟨Z1402,(R (R Z5335 u22 22) u86 86),Z1402,Z1402⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6088 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z6836,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),(R Z4931 u84 84),(R (R (R Z7844 u108 108) u110 110) u118 118),(R (R Z720 u74 74) u110 110)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6301,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3521,(R Z7067 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3760,Z7359,(R Z164 u36 36)⟩,⟨(R u18 Z986 18),(R (R Z5080 u22 22) u86 86),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1918,(R (R (R Z5759 u36 36) u38 38) u124 124),Z1918,Z1918⟩,⟨(R u113 Z2943 113),Z6566,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4210 u84 84) u96 96),(R Z7618 u108 108),(R u79 Z340 79)⟩,⟨Z1295,(R (R Z5245 u84 84) u124 124),Z1295,Z1295⟩,⟨Z2198,Z5907,Z2198,Z2198⟩,⟨Z3188,(R Z6699 u110 110),Z3188,Z3188⟩⟩,⟨⟨Z581,(R Z4780 u84 84),Z7709,Z581⟩,⟨(R (R Z1444 u84 84) u124 124),(R (R (R Z5354 u22 22) u38 38) u86 86),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6130 u74 74),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3327,(R Z6878 u110 110),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4949 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5547 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2679,Z6416,Z2679,Z2679⟩,⟨Z3596,(R (R Z7111 u74 74) u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3647,(R (R Z7138 u74 74) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z5011 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1783,(R Z5614 u36 36),Z1783,Z1783⟩,⟨(R u113 Z2745 113),(R Z6468 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R Z7429 u108 108),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),(R (R Z5148 u36 36) u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2002,(R (R Z5786 u36 36) u124 124),Z2002,Z2002⟩,⟨(R u106 Z3010 106),(R Z6611 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4294 u22 22) u86 86),(R Z7645 u104 104),(R u88 Z391 88)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R Z5281 u38 38) u84 84),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2300,Z6006,Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z6767,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4862 u36 36),(R Z7748 u104 104),(R u79 Z645 79)⟩,⟨Z1495,(R (R (R Z5379 u22 22) u36 36) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2536 113),Z6236,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3415,(R Z6975 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3696,(R (R Z7172 u74 74) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z5031,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1815,Z5704,Z1815,Z1815⟩,⟨(R u127 Z2837 127),Z6512,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3862,Z7467,(R Z268 u22 22)⟩,⟨Z1236,Z5167,Z1236,Z1236⟩,⟨(R Z2055 u36 36),(R Z5810 u38 38),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3085,(R Z6643 u104 104),Z3085,Z3085⟩⟩,⟨⟨Z471,(R (R Z4582 u36 36) u124 124),Z7664,Z471⟩,⟨Z1389,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1389,Z1389⟩,⟨Z2347,Z6058,Z2347,Z2347⟩,⟨(R u127 Z3259 127),Z6819,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z684,(R Z4910 u96 96),(R (R (R Z7823 u104 104) u108 108) u110 110),Z684⟩,⟨(R Z1525 u22 22),(R (R Z5405 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2570 113),Z6272,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R (R Z7018 u104 104) u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3737,(R Z7339 u110 110),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),(R (R Z5063 u36 36) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1894 u38 38),(R Z5726 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2884 u24 24),Z6548,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z4058 u22 22) u86 86),Z7585,(R Z298 u86 86)⟩,⟨Z1277,(R (R (R Z5205 u22 22) u84 84) u86 86),Z1277,Z1277⟩,⟨Z2122,Z5853,Z2122,Z2122⟩,⟨(R u127 Z3151 127),(R Z6680 u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4747,(R Z7682 u110 110),(R u79 Z545 79)⟩,⟨Z1406,(R (R Z5339 u22 22) u86 86),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6098,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6849 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4936 u84 84),(R (R Z7848 u108 108) u118 118),(R u15 Z727 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5511 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6323 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3542,(R (R Z7075 u74 74) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z174,Z3764,(R Z7380 u104 104),Z174⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R Z5085 u22 22) u86 86),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z1923,(R Z5764 u36 36),Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z6575 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4238 u84 84),(R Z7626 u108 108),(R u79 Z346 79)⟩,⟨(R u18 Z1299 18),(R Z5257 u84 84),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2230,(R Z5958 u74 74),Z2230,Z2230⟩,⟨Z3196,Z6707,Z3196,Z3196⟩⟩,⟨⟨Z589,(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z7715 u104 104),Z589⟩,⟨Z1452,(R (R (R Z5361 u22 22) u86 86) u124 124),Z1452,Z1452⟩,⟨(R u49 Z2511 49),(R Z6140 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3357,(R (R Z6896 u74 74) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z750 79),(R Z4968 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,(R Z5553 u38 38),Z1712,Z1712⟩,⟨(R Z2696 u84 84),Z6428,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3614,(R Z7115 u74 74),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,(R Z7120 u74 74),(R u1 Z7 1)⟩,⟨(R u79 Z755 79),(R Z4980 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5572,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2701 49),Z6440,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z185,Z3794,(R (R Z7390 u108 108) u118 118),Z185⟩,⟨Z1065,Z5110,Z1065,Z1065⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5775 u36 36),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z2965,(R Z6588 u110 110),Z2965,Z2965⟩⟩,⟨⟨Z368,(R (R Z4259 u22 22) u86 86),(R Z7632 u118 118),Z368⟩,⟨(R u18 Z1306 18),(R (R (R Z5268 u36 36) u38 38) u84 84),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z2240 u108 108),Z5980,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3210,(R Z6713 u74 74),Z3210,Z3210⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4795 u22 22) u86 86),(R (R Z7723 u108 108) u110 110),(R Z612 u74 74)⟩,⟨Z1478,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1478,Z1478⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z6152 u74 74) u108 108),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3376,(R Z6927 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3665,(R (R Z7155 u74 74) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z789 79),(R Z5017 u36 36),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1791,(R (R Z5653 u36 36) u96 96),Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6480 u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,Z7441,(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),(R Z5154 u36 36),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2024 u104 104),(R Z5792 u38 38),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3024 63),Z6620,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4308 u22 22) u86 86) u124 124),(R Z7650 u118 118),(R u1 Z414 1)⟩,⟨Z1369,(R (R Z5290 u84 84) u124 124),Z1369,Z1369⟩,⟨Z2314,Z6019,Z2314,Z2314⟩,⟨(R u127 Z3248 127),Z6776,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4867 u36 36),(R Z7753 u104 104),(R u79 Z657 79)⟩,⟨Z1501,(R (R (R Z5385 u22 22) u38 38) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2542 49),Z6250,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,Z6982,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3704,Z7320,Z88⟩,⟨Z923,(R Z5045 u124 124),Z923,Z923⟩,⟨Z1860,(R (R Z5713 u36 36) u96 96),Z1860,Z1860⟩,⟨(R u127 Z2849 127),Z6523,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,Z3873,Z7568,Z275⟩,⟨(R Z1257 u17 17),(R (R (R Z5193 u22 22) u84 84) u86 86),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2099,(R Z5815 u38 38),Z2099,Z2099⟩,⟨Z3093,(R Z6654 u108 108),Z3093,Z3093⟩⟩,⟨⟨(R Z483 u42 42),Z4636,(R (R Z7669 u104 104) u110 110),(R Z483 u42 42)⟩,⟨Z1395,(R (R Z5326 u22 22) u86 86),Z1395,Z1395⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6075 u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3264,Z6829,Z3264,Z3264⟩⟩,⟨⟨Z692,(R Z4919 u124 124),(R (R (R Z7828 u104 104) u110 110) u118 118),Z692⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R (R Z5410 u22 22) u86 86) u124 124),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2598 49),Z6283,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3496,(R Z7028 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3745,(R Z7346 u104 104),(R u65 Z130 65)⟩,⟨(R u18 Z973 18),(R (R Z5073 u22 22) u86 86),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1901,(R Z5749 u96 96),Z1901,Z1901⟩,⟨(R u49 Z2917 49),(R Z6555 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4126 u22 22) u86 86),Z7604,(R u15 Z315 15)⟩,⟨Z1286,(R (R Z5226 u38 38) u84 84),Z1286,Z1286⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),Z5859,(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110),(R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110)⟩,⟨(R u127 Z3163 127),(R Z6687 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4758 u36 36),(R Z7692 u108 108),(R u79 Z557 79)⟩,⟨Z1412,(R (R Z5346 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2467,(R Z6118 u74 74),Z2467,Z2467⟩,⟨Z3318,(R (R Z6865 u104 104) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z4941 u22 22) u86 86) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1629,(R Z5534 u96 96),Z1629,Z1629⟩,⟨Z2665,Z6340,Z2665,Z2665⟩,⟨Z3572,(R (R Z7102 u74 74) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R (R Z7124 u74 74) u110 110),(R u1 Z12 1)⟩,⟨(R u15 Z760 15),Z4987,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u106 Z1753 106),(R (R Z5598 u36 36) u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2712 49),Z6450,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3800,Z7415,(R Z191 u84 84)⟩,⟨(R Z1072 u86 86),Z5134,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1978,(R Z5779 u36 36),Z1978,Z1978⟩,⟨(R Z2988 u42 42),(R Z6596 u118 118),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4267 u22 22) u86 86),(R Z7636 u104 104),(R Z377 u24 24)⟩,⟨Z1315,(R (R Z5273 u36 36) u84 84),Z1315,Z1315⟩,⟨Z2252,Z5988,Z2252,Z2252⟩,⟨(R Z3226 u110 110),(R Z6726 u108 108),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4816 u36 36),(R Z7727 u110 110),(R Z616 u108 108)⟩,⟨Z1482,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z1482,Z1482⟩,⟨(R u113 Z2528 113),(R Z6159 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,Z6959,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3686,(R (R Z7164 u74 74) u108 108),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5023 u38 38),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1799,(R Z5664 u36 36),Z1799,Z1799⟩,⟨(R u63 Z2808 63),Z6490,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,Z7453,(R u65 Z232 65)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5159 u38 38),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2038,(R Z5803 u38 38),Z2038,Z2038⟩,⟨(R u127 Z3057 127),(R Z6631 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4470 u96 96),(R Z7655 u108 108),(R u65 Z446 65)⟩,⟨Z1376,(R Z5306 u84 84),Z1376,Z1376⟩,⟨Z2338,Z6027,Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z6786 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z669,(R Z4872 u38 38),(R Z7781 u104 104),Z669⟩,⟨Z1507,(R (R (R Z5389 u22 22) u38 38) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2546 49),Z6258,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,Z6989,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3725,Z7332,(R u1 Z100 1)⟩,⟨(R Z939 u17 17),(R Z5052 u124 124),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R Z1868 u108 108),(R (R Z5717 u38 38) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2859,Z6535,Z2859,Z2859⟩⟩,⟨⟨Z286,Z3878,(R Z7574 u110 110),Z286⟩,⟨Z1262,(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),Z1262,Z1262⟩,⟨(R Z2108 u42 42),Z5825,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3097,Z6664,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z518 15),Z4694,(R Z7673 u108 108),(R u15 Z518 15)⟩,⟨Z1399,(R (R (R Z5330 u22 22) u36 36) u86 86),Z1399,Z1399⟩,⟨Z2401,(R Z6082 u108 108),Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z6833,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z711,(R (R Z4926 u84 84) u96 96),(R (R Z7833 u108 108) u110 110),Z711⟩,⟨(R Z1551 u86 86),(R (R Z5414 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2622 113),Z6290,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3512,(R Z7056 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z158,Z3756,(R Z7351 u118 118),Z158⟩,⟨Z980,(R (R (R Z5077 u22 22) u86 86) u96 96),Z980,Z980⟩,⟨Z1911,(R (R Z5756 u36 36) u38 38),Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R Z6562 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4190 u22 22) u84 84) u86 86),(R Z7615 u104 104),(R u79 Z331 79)⟩,⟨Z1291,(R (R Z5236 u84 84) u96 96),Z1291,Z1291⟩,⟨Z2189,Z5879,Z2189,Z2189⟩,⟨Z3175,(R Z6692 u110 110),Z3175,Z3175⟩⟩,⟨⟨Z576,(R (R Z4774 u36 36) u84 84),Z7702,Z576⟩,⟨(R (R Z1441 u84 84) u96 96),(R (R Z5351 u22 22) u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2479,(R Z6125 u74 74),Z2479,Z2479⟩,⟨Z3324,(R (R Z6874 u108 108) u110 110),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4946 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5543 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),Z6404,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3579,(R Z7108 u74 74),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7130 u74 74) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z764 15),(R Z5007 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1761,(R Z5609 u36 36),Z1761,Z1761⟩,⟨(R u113 Z2739 113),Z6462,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3814,Z7424,(R u1 Z195 1)⟩,⟨Z1142,(R (R Z5139 u38 38) u96 96),Z1142,Z1142⟩,⟨Z1990,(R Z5783 u36 36),Z1990,Z1990⟩,⟨(R u106 Z2997 106),(R Z6604 u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4278 u22 22) u38 38) u86 86),(R Z7641 u118 118),(R u88 Z382 88)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z5277 u38 38) u84 84),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨(R (R Z2266 u36 36) u42 42),Z5996,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u63 Z3233 63),(R (R Z6741 u74 74) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4855 u96 96),Z7731,(R u15 Z622 15)⟩,⟨Z1492,(R (R (R Z5376 u22 22) u36 36) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2532 113),(R Z6166 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3405,Z6972,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3691,(R (R (R Z7168 u74 74) u110 110) u118 118),(R u1 Z42 1)⟩,⟨(R u18 Z879 18),(R (R Z5027 u38 38) u124 124),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z1812,Z5683,Z1812,Z1812⟩,⟨(R u63 Z2824 63),Z6500,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3858,(R Z7464 u110 110),(R u65 Z239 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5163 u38 38) u124 124),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5807 u38 38),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z3068 u124 124),(R (R Z6639 u104 104) u110 110),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4566 u36 36),(R Z7660 u104 104),(R u65 Z452 65)⟩,⟨Z1383,(R (R Z5314 u22 22) u86 86),Z1383,Z1383⟩,⟨(R Z2343 u110 110),Z6040,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3256 127),(R Z6813 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z678,Z4890,(R (R Z7810 u108 108) u118 118),Z678⟩,⟨Z1516,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1516,Z1516⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6266 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3464,(R Z7002 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3732,(R Z7336 u104 104),(R u65 Z115 65)⟩,⟨Z960,(R Z5059 u84 84),Z960,Z960⟩,⟨Z1886,(R (R Z5722 u38 38) u96 96),Z1886,Z1886⟩,⟨Z2873,(R Z6541 u104 104),Z2873,Z2873⟩⟩,⟨⟨Z295,Z3885,(R Z7581 u104 104),Z295⟩,⟨Z1271,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1271,Z1271⟩,⟨(R u106 Z2115 106),Z5829,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3128 63),(R (R Z6675 u108 108) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4735 u22 22) u86 86),(R Z7679 u108 108),(R u79 Z539 79)⟩,⟨Z1403,(R (R Z5336 u22 22) u86 86),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6091,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z6837 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4932 u84 84),(R (R Z7845 u108 108) u110 110),(R Z721 u110 110)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5467 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6302,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R Z7070 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3761,(R Z7370 u104 104),(R Z165 u36 36)⟩,⟨Z990,(R (R Z5082 u22 22) u86 86),Z990,Z990⟩,⟨Z1919,(R (R Z5760 u36 36) u38 38),Z1919,Z1919⟩,⟨(R u113 Z2946 113),Z6567,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4214 u36 36) u84 84),(R (R Z7623 u108 108) u110 110),(R u79 Z341 79)⟩,⟨(R u18 Z1296 18),(R (R Z5247 u84 84) u96 96),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2212,Z5915,Z2212,Z2212⟩,⟨Z3191,(R Z6700 u110 110),Z3191,Z3191⟩⟩,⟨⟨Z585,(R (R Z4782 u84 84) u124 124),(R Z7712 u104 104),Z585⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R Z5355 u22 22) u86 86),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6131 u74 74),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3351,(R Z6889 u74 74),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4950 u22 22) u86 86) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5548 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2685,Z6420,Z2685,Z2685⟩,⟨Z3601,(R Z7112 u74 74),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3649,(R Z7144 u74 74),(R u65 Z26 65)⟩,⟨(R u15 Z768 15),(R (R Z5012 u36 36) u38 38),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),(R (R Z5615 u36 36) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2750 u118 118),Z6470,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,Z7431,(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),(R Z5149 u36 36),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2003,(R Z5787 u36 36),Z2003,Z2003⟩,⟨(R u106 Z3011 106),(R Z6612 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4298 u22 22) u86 86),Z7646,(R u88 Z393 88)⟩,⟨Z1341,(R (R Z5282 u38 38) u84 84),Z1341,Z1341⟩,⟨Z2301,Z6008,Z2301,Z2301⟩,⟨(R u63 Z3241 63),Z6768,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4863 u36 36),(R (R Z7749 u104 104) u108 108),(R u79 Z646 79)⟩,⟨Z1496,(R (R (R (R Z5380 u22 22) u36 36) u86 86) u124 124),Z1496,Z1496⟩,⟨(R u113 Z2537 113),Z6242,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z6977 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,Z7295,(R u65 Z62 65)⟩,⟨(R u18 (R Z888 u17 17) 18),Z5035,(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1817,(R Z5707 u124 124),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6514 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3863,(R (R Z7469 u104 104) u108 108),(R (R Z270 u22 22) u38 38)⟩,⟨Z1241,Z5178,Z1241,Z1241⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5811 u38 38),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z3086,(R Z6644 u104 104),Z3086,Z3086⟩⟩,⟨⟨Z473,(R Z4598 u38 38),(R Z7665 u118 118),Z473⟩,⟨Z1390,(R (R (R Z5318 u22 22) u38 38) u86 86),Z1390,Z1390⟩,⟨Z2351,Z6062,Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z6822 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z688,(R Z4911 u36 36),(R (R Z7824 u104 104) u108 108),Z688⟩,⟨Z1532,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1532,Z1532⟩,⟨(R u113 Z2575 113),(R Z6274 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3489,(R Z7019 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3739,Z7340,(R u65 Z126 65)⟩,⟨(R Z966 u84 84),(R (R Z5064 u38 38) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1896 u38 38),(R Z5727 u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2892 88),(R Z6550 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z299 u86 86),(R (R Z4060 u22 22) u86 86),(R Z7586 u118 118),(R Z299 u86 86)⟩,⟨Z1280,(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),Z1280,Z1280⟩,⟨Z2135,Z5854,Z2135,Z2135⟩,⟨(R u127 Z3152 127),(R (R Z6682 u108 108) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4750,(R (R Z7683 u110 110) u118 118),(R u79 Z550 79)⟩,⟨Z1407,(R (R Z5340 u22 22) u86 86),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6099,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6856 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4937 u22 22) u86 86),(R (R Z7851 u110 110) u118 118),(R u15 Z728 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5519 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z6324 u104 104),Z2645,Z2645⟩,⟨Z3553,(R Z7081 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z176,Z3765,(R (R Z7381 u104 104) u118 118),Z176⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z1957,(R Z5765 u36 36),Z1957,Z1957⟩,⟨(R u113 Z2955 113),(R Z6576 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,(R Z4250 u84 84),(R Z7627 u110 110),Z349⟩,⟨(R u18 Z1302 18),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2235,(R Z5959 u74 74),Z2235,Z2235⟩,⟨Z3197,Z6708,Z3197,Z3197⟩⟩,⟨⟨Z590,(R (R (R Z4789 u22 22) u36 36) u86 86),(R (R Z7716 u104 104) u118 118),Z590⟩,⟨Z1455,(R (R Z5362 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u49 Z2514 49),(R (R Z6143 u74 74) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,(R Z6900 u74 74),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z751 79),(R Z4970 u38 38),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5554 u38 38),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6430 u108 108),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3615,(R (R Z7116 u74 74) u118 118),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39199 ok39199)
