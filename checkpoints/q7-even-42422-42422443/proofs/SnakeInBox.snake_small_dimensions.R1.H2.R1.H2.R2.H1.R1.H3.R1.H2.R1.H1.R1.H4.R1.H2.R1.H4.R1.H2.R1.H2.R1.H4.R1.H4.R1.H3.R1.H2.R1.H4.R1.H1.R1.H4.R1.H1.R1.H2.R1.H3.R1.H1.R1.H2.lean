import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s18786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043744272225569259548) (lf 57349) (lf 57349)) (node (lf 16308986035) (lf 129755191083028) (lf 16308986035) (lf 16308986035)) (node (lf 16040911047) (lf 1099008062859935786) (lf 16040911047) (lf 16040911047)) (lf 3227993)) (node (node (lf 11745222791) (lf 9150548926545760272430) (lf 11745222791) (lf 11745222791)) (node (lf 11806208975238779568160) (lf 134155384815672) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712114419) (lf 1062970471895236682) (lf 16712114419) (lf 16712114419)) (lf 981891934036115520)) (node (node (lf 1269787) (lf 9298276011418640646208) (lf 1269787) (lf 1269787)) (node (lf 999912930287337614) (lf 120959097700444) (lf 999912930287337614) (lf 999912930287337614)) (lf 141304224719085) (lf 8043708236831480463376)) (node (node (lf 6509830173) (lf 115461539381256) (lf 6509830173) (lf 6509830173)) (node (lf 121510733439179) (lf 846753702739410956) (lf 121510733439179) (lf 121510733439179)) (lf 3244301) (lf 927851484602286104))) (node (node (node (lf 4630618117) (lf 1080963973643681836) (lf 4630618117) (lf 4630618117)) (node (lf 135252682399894) (lf 122610311200806) (lf 135252682399894) (lf 135252682399894)) (node (lf 16846250155) (lf 103359999082552) (lf 16846250155) (lf 16846250155)) (lf 3211625)) (node (node (lf 5570453523) (lf 1080973873946427446) (lf 5570453523) (lf 5570453523)) (node (lf 13423386818) (lf 1004413780731969604) (lf 13423386818) (lf 13423386818)) (lf 16577880247) (lf 1008926176385433690)) (node (node (lf 51129237020685) (lf 1135030264822464608) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033618214931) (lf 76971719622664) (lf 50033618214931) (lf 50033618214931)) (lf 115457138689183988937637950) (lf 6862891440528599253016)) (node (node (lf 319523) (lf 134155384815624) (lf 319523) (lf 319523)) (node (lf 8389402717) (lf 129751768170508) (lf 8389402717) (lf 8389402717)) (lf 3260711) (lf 9150566928849641881624))) (node (node (node (lf 5033271307) (lf 113263120072748) (lf 5033271307) (lf 5033271307)) (node (lf 9224227824150619963546) (lf 105014769811498) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16175194319) (lf 120952453791800) (lf 16175194319) (lf 16175194319)) (lf 3539321)) (node (node (lf 10537312403) (lf 1080973874214862906) (lf 10537312403) (lf 10537312403)) (node (lf 13490503876) (lf 111063492919370) (lf 13490503876) (lf 13490503876)) (lf 140754200477940) (lf 7895909104260166680592)) (node (node (lf 121508719730829) (lf 8855419057754612645974) (lf 121508719730829) (lf 121508719730829)) (node (lf 16443482309) (lf 103361072824328) (lf 16443482309) (lf 16443482309)) (lf 2105473) (lf 1080947480969183256)) (node (node (lf 128654538793098) (lf 76972190007308) (lf 128654538793098) (lf 128654538793098)) (node (lf 794719) (lf 81370840236052) (lf 794719) (lf 794719)) (lf 3326265) (lf 1008892084880769052))) (node (node (node (lf 3020136461) (lf 1117015860944044076) (lf 3020136461) (lf 3020136461)) (node (lf 12685107357) (lf 122608163455032) (lf 12685107357) (lf 12685107357)) (node (lf 16577896691) (lf 990895279094595644) (lf 16577896691) (lf 16577896691)) (lf 109964250185744)) (node (node (lf 7896026202252887867526) (lf 1135017070146060352) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8634058124478159274122) (lf 129756465717330) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846315707) (lf 7084387473004291375120)) (node (node (lf 1564833) (lf 15839256671) (lf 1564833) (lf 1564833)) (node (lf 135804116066455) (lf 6936777489418304241676) (lf 135804116066455) (lf 135804116066455)) (lf 17249018049) (lf 8855256894083166552088)) (node (node (lf 12953444497) (lf 122605479067668) (lf 12953444497) (lf 12953444497)) (node (lf 843877) (lf 129754317864998) (lf 843877) (lf 843877)) (lf 3260741) (lf 9297996768450533867548)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298140883638609985564) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466517) (lf 1098959680724262932) (lf 1466517) (lf 1466517)) (node (lf 1621357445551800420) (lf 8117414167024857743410) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391835)) (node (node (lf 1140973577) (lf 7084387493895012302902) (lf 1140973577) (lf 1140973577)) (node (lf 11806492703664705568800) (lf 945860937725395004) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16980582645) (lf 113263121031246)) (node (node (lf 10537361555) (lf 1117005970708299854) (lf 10537361555) (lf 10537361555)) (node (lf 794703) (lf 1098999268176199772) (lf 794703) (lf 794703)) (lf 139104664527069) (lf 8043744265628499492880)) (node (node (lf 4362346513) (lf 6376062984) (lf 4362346513) (lf 4362346513)) (node (lf 9224371956933029675210) (lf 1062957273594757132) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277077) (lf 1080973871933161496))) (node (node (node (lf 4764803079) (lf 109963645501484) (lf 4764803079) (lf 4764803079)) (node (lf 66524816023577) (lf 15838470182) (lf 66524816023577) (lf 66524816023577)) (node (lf 138554573168874) (lf 1098981670956531768) (lf 138554573168874) (lf 138554573168874)) (lf 3285391)) (node (node (lf 14161207443) (lf 9150566945342316298294) (lf 14161207443) (lf 14161207443)) (node (lf 118211393167559) (lf 990899676537126980) (lf 118211393167559) (lf 118211393167559)) (lf 9150697582724241866934) (lf 6715299469142098378768)) (node (node (lf 85837127663781805736280076) (lf 8043744299713359953998) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12470512453668770955282) (lf 129752304353288) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2105567) (lf 8264843990133075312664)) (node (node (lf 10847144907794593103878) (lf 801717705861644300) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101305051) (lf 846758097832951828) (lf 15101305051) (lf 15101305051)) (lf 3457325) (lf 9298167903037351002136))) (node (node (node (lf 11476770955) (lf 131954818023468) (lf 11476770955) (lf 11476770955)) (node (lf 35738222026781) (lf 122607492333618) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911023) (lf 15838543928) (lf 16040911023) (lf 16040911023)) (lf 3391869)) (node (node (lf 10537345173) (lf 8855446063959214129210) (lf 10537345173) (lf 10537345173)) (node (lf 1646788) (lf 122609103339594) (lf 1646788) (lf 1646788)) (lf 17181909236) (lf 864770297587662864)) (node (node (lf 8117414155484147122316) (lf 9298167937122211463254) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 134155184259268) (lf 129756465610760) (lf 134155184259268) (lf 134155184259268)) (lf 8658067521) (lf 6862972505321892069400)) (node (node (lf 1351112876580225036) (lf 1004423672578670604) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1843423) (lf 7453331363877431509012) (lf 1843423) (lf 1843423)) (lf 3473723) (lf 8264925057125391384604))) (node (node (node (lf 85771571798154) (lf 1135043453861691436) (lf 85771571798154) (lf 85771571798154)) (node (lf 16980123837) (lf 122609640030264) (lf 16980123837) (lf 16980123837)) (node (lf 16577880275) (lf 1099008064067895356) (lf 16577880275) (lf 16577880275)) (lf 1008913529116033048)) (node (node (lf 31337759285257) (lf 8855365002464456196160) (lf 31337759285257) (lf 31337759285257)) (node (lf 6241738821) (lf 120959097602136) (lf 6241738821) (lf 6241738821)) (lf 2072701) (lf 7600923328666862616592)) (node (node (lf 1564827) (lf 122605478772744) (lf 1564827) (lf 1564827)) (node (lf 1108007568553853078) (lf 882782497342423052) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162371) (lf 8264979098121896673304)) (node (node (lf 1974417) (lf 1004410478975811604) (lf 1974417) (lf 1974417)) (node (lf 1925351) (lf 15838150694) (lf 1925351) (lf 1925351)) (lf 3211591) (lf 8855301932278463594524)))) (node (node (node (node (lf 1204363) (lf 9150666010240467468316) (lf 1204363) (lf 1204363)) (node (lf 2007189) (lf 122607492284454) (lf 2007189) (lf 2007189)) (node (lf 1925227) (lf 9002893911361545863218) (lf 1925227) (lf 1925227)) (lf 3408225)) (node (node (lf 9731956877) (lf 900825490804703286) (lf 9731956877) (lf 9731956877)) (node (lf 614467) (lf 990895278490615868) (lf 614467) (lf 614467)) (lf 8121147479) (lf 131954818023459)) (node (node (lf 12550627475) (lf 1117010368754810966) (lf 12550627475) (lf 12550627475)) (node (lf 6510206993) (lf 15838543967) (lf 6510206993) (lf 6510206993)) (lf 9445872513900345131196) (lf 8265123208911926280208)) (node (node (lf 10805813393) (lf 12818645000) (lf 10805813393) (lf 10805813393)) (node (lf 9224371956382669815962) (lf 909804096448970764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3391773) (lf 8043708241229526974488))) (node (node (node (lf 108861718642823) (lf 1116994970222805036) (lf 108861718642823) (lf 108861718642823)) (node (lf 94902964506261946789871642) (lf 105014769418282) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16913400045) (lf 129755525972024) (lf 16913400045) (lf 16913400045)) (lf 3539313)) (node (node (lf 1220629) (lf 900825491073138746) (lf 1220629) (lf 1220629)) (node (lf 118210990497927) (lf 129755526193220) (lf 118210990497927) (lf 118210990497927)) (lf 66528306077785) (lf 8043465042451602014224)) (node (node (lf 121506572230805) (lf 9298122896727891165262) (lf 121506572230805) (lf 121506572230805)) (node (lf 16309248211) (lf 846774590507466760) (lf 16309248211) (lf 16309248211)) (lf 2056415) (lf 783709901133545496)) (node (node (lf 25841543503883) (lf 882810539720867852) (lf 25841543503883) (lf 25841543503883)) (node (lf 14832853149) (lf 1062947378526830612) (lf 14832853149) (lf 14832853149)) (lf 3162419) (lf 783712100156801052))) (node (node (node (lf 13624369291) (lf 1080977167783411756) (lf 13624369291) (lf 13624369291)) (node (lf 68723570860061) (lf 990896933328093234) (lf 68723570860061) (lf 68723570860061)) (node (lf 1657395039200723048) (lf 8117450201319434911804) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539325)) (node (node (lf 5838675991) (lf 9298239979323086733370) (lf 5838675991) (lf 5838675991)) (node (lf 129207314800843) (lf 1098989367538212938) (lf 129207314800843) (lf 129207314800843)) (lf 8389615707) (lf 1080943082922672144)) (node (node (lf 778273) (lf 9298167939321234718810) (lf 778273) (lf 778273)) (node (lf 1098999269451923604) (lf 666609714423037964) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 8657969217) (lf 8264925054926368129048)) (node (node (lf 1433647) (lf 129757338501132) (lf 1433647) (lf 1433647)) (node (lf 1843297) (lf 846758100785922068) (lf 1843297) (lf 1843297)) (lf 3408193) (lf 9150404801462079504412))) (node (node (node (lf 1171471) (lf 900825490267832366) (lf 1171471) (lf 1171471)) (node (lf 516155) (lf 14965997624) (lf 516155) (lf 516155)) (node (lf 16309182643) (lf 129755526135876) (lf 16309182643) (lf 16309182643)) (lf 100060054863916)) (node (node (lf 84628054252200188107210772) (lf 9150548936441364922432) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565261) (lf 6980100184) (lf 565261) (lf 565261)) (lf 114852675792889672658288700) (lf 927851484065415184)) (node (node (lf 1826967) (lf 105015306240008) (lf 1826967) (lf 1826967)) (node (lf 66526426882073) (lf 76972793724940) (lf 66526426882073) (lf 66526426882073)) (lf 3293443) (lf 900825488791437336)) (node (node (lf 11289668611578869858322) (lf 945837291984273428) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 133056612319426) (lf 129755525972006) (lf 133056612319426) (lf 133056612319426)) (lf 3162451) (lf 981894680399265820)))) (node (node (node (node (lf 872488965) (lf 864786790262095916) (lf 872488965) (lf 872488965)) (node (lf 93696104730989123407855638) (lf 122608700391462) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15906726091) (lf 129754318307378) (lf 15906726091) (lf 15906726091)) (lf 3539297)) (node (node (lf 1543675923) (lf 8855301946572114755638) (lf 1543675923) (lf 1543675923)) (node (lf 1663171) (lf 1099000917242314812) (lf 1663171) (lf 1663171)) (lf 16712130791) (lf 138551888470140)) (node (node (lf 14698373275) (lf 1117012567778066522) (lf 14698373275) (lf 14698373275)) (node (lf 925713) (lf 134156258107508) (lf 925713) (lf 925713)) (lf 1056891) (lf 9150666003643397701648)) (node (node (lf 15100813465) (lf 15838470152) (lf 15100813465) (lf 15100813465)) (node (lf 53332555816989) (lf 76972793987084) (lf 53332555816989) (lf 53332555816989)) (lf 3440927) (lf 8855401009271242670104))) (node (node (node (lf 1188963496839159814) (lf 1008911876090232876) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 103916399583387) (lf 909832139498405930) (lf 103916399583387) (lf 103916399583387)) (node (lf 7449960527) (lf 129755928674360) (lf 7449960527) (lf 7449960527)) (lf 3309941)) (node (node (lf 1243006692703223812) (lf 9150449853951027707962) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 7896134315035445444742) (lf 1099000917779185732) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 66527500640313) (lf 9297843639466133225488)) (node (node (lf 121506840682645) (lf 8855446074954330406990) (lf 121506840682645) (lf 121506840682645)) (node (lf 16443482323) (lf 5906038792) (lf 16443482323) (lf 16443482323)) (lf 2023615) (lf 109961363685400)) (node (node (lf 129204361715851) (lf 909804096918732812) (lf 129204361715851) (lf 129204361715851)) (node (lf 139103322218653) (lf 909808493555810324) (lf 139103322218653) (lf 139103322218653)) (lf 3424567) (lf 109961632120860))) (node (node (node (lf 24740957888523) (lf 1008926169741606956) (lf 24740957888523) (lf 24740957888523)) (node (lf 68723570745373) (lf 129757338812466) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990771) (lf 909830485801779260) (lf 1990771) (lf 1990771)) (lf 3539327)) (node (node (lf 14429642899) (lf 981894682815184960) (lf 14429642899) (lf 14429642899)) (node (lf 1053962173398212802) (lf 1004423677276291154) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16980599019) (lf 8855220860888101011472)) (node (node (lf 86441664369572614215221262) (lf 9298276029010826690656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 103367511432038939215151126) (lf 9002677717688710758412) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 17249050849) (lf 900819991233216536)) (node (node (lf 1071961176664260750) (lf 122605478920212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123709958095008) (lf 129752304910356) (lf 123709958095008) (lf 123709958095008)) (lf 3522881) (lf 7600896313666168111132))) (node (node (node (lf 9731956871) (lf 1008916279371497518) (lf 9731956871) (lf 9731956871)) (node (lf 1564859) (lf 15839256632) (lf 1564859) (lf 1564859)) (node (lf 13724936103172250681444) (lf 1062960576022003782) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 837769590745808950)) (node (node (lf 87971199107220) (lf 8855446067257749012544) (lf 87971199107220) (lf 87971199107220)) (node (lf 131405532717255) (lf 15839518808) (lf 131405532717255) (lf 131405532717255)) (lf 139105067245805) (lf 1080973871396290576)) (node (node (lf 1318945) (lf 105015977410568) (lf 1318945) (lf 1318945)) (node (lf 1794139) (lf 7453331359479384997900) (lf 1794139) (lf 1794139)) (lf 3227913) (lf 8265006119719660945432)) (node (node (lf 12550856883) (lf 1004423673115541524) (lf 12550856883) (lf 12550856883)) (node (lf 1892455) (lf 134156257230886) (lf 1892455) (lf 1892455)) (lf 3424599) (lf 1135017067730141212))))) (node (node (node (node (node (lf 155653) (lf 8265105201110486532124) (lf 155653) (lf 155653)) (node (lf 102816619585683) (lf 129752304967700) (lf 102816619585683) (lf 102816619585683)) (node (lf 16577781959) (lf 97862440910898) (lf 16577781959) (lf 16577781959)) (lf 3277145)) (node (node (lf 13892706439) (lf 8855446057362144362542) (lf 13892706439) (lf 13892706439)) (node (lf 11806492703664705601592) (lf 882810542942093372) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980549875) (lf 15838543960) (lf 16980549875) (lf 16980549875)) (lf 1008913531800387648)) (node (node (lf 3959660571) (lf 981897981886939214) (lf 3959660571) (lf 3959660571)) (node (lf 1071978770998050958) (lf 122610311299164) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 141304224653533) (lf 8265069165716397735952)) (node (node (lf 2214797329) (lf 115455096930312) (lf 2214797329) (lf 2214797329)) (node (lf 138003542139083) (lf 1062952875548180492) (lf 138003542139083) (lf 138003542139083)) (lf 3490065) (lf 963880281621315608))) (node (node (node (lf 4630683653) (lf 1116992771199516716) (lf 4630683653) (lf 4630683653)) (node (lf 35737953558553) (lf 12818645030) (lf 35737953558553) (lf 35737953558553)) (node (lf 15772246187) (lf 990895278289027128) (lf 15772246187) (lf 15772246187)) (lf 3260777)) (node (node (lf 10134659219) (lf 1117002670965456950) (lf 10134659219) (lf 10134659219)) (node (lf 1630279) (lf 945863686705791044) (lf 1630279) (lf 1630279)) (lf 16577781975) (lf 1117015865977405536)) (node (node (lf 51131384569877) (lf 1117024662405972080) (lf 51131384569877) (lf 51131384569877)) (node (lf 12470512453668972421186) (lf 129751767416840) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105595) (lf 7084252369413516525592)) (node (node (lf 352291) (lf 1004384090159480844) (lf 352291) (lf 352291)) (node (lf 6510321693) (lf 1098955282677825548) (lf 6510321693) (lf 6510321693)) (lf 3309863) (lf 9298140881439586730008))) (node (node (node (lf 5033517067) (lf 117661166649388) (lf 5033517067) (lf 5033517067)) (node (lf 9224227823600260169882) (lf 129755191263274) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040943823) (lf 6980042808) (lf 16040943823) (lf 16040943823)) (lf 3187075)) (node (node (lf 10537312403) (lf 1117002671233892410) (lf 10537312403) (lf 10537312403)) (node (lf 13490503876) (lf 111057050468426) (lf 13490503876) (lf 13490503876)) (lf 140754200477940) (lf 9150287701274697891856)) (node (node (lf 6936696433977169445004) (lf 9150566962934502342742) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14832672917) (lf 129754989035528) (lf 14832672917) (lf 14832672917)) (lf 8658067577) (lf 1116976278525018136)) (node (node (lf 128655344099466) (lf 122604942458892) (lf 128655344099466) (lf 128655344099466)) (node (lf 778331) (lf 129752304648212) (lf 778331) (lf 778331)) (lf 3359035) (lf 1080949679992438812))) (node (node (node (lf 80999653353768227677749252) (lf 1135030259721961516) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16980091067) (lf 107764957872184) (lf 16980091067) (lf 16980091067)) (node (lf 16846332147) (lf 9003002003250161090620) (lf 16846332147) (lf 16846332147)) (lf 83567380365336)) (node (node (lf 1253401) (lf 7896134310629814681664) (lf 1253401) (lf 1253401)) (node (lf 614469) (lf 129757339074642) (lf 614469) (lf 614469)) (lf 16846250203) (lf 9150422809263519252496)) (node (node (lf 1826977) (lf 105012755791880) (lf 1826977) (lf 1826977)) (node (lf 1108007568553951430) (lf 1062947377989959692) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17248952545) (lf 9297978751853001097240)) (node (node (lf 16174669969) (lf 860290892853379092) (lf 16174669969) (lf 16174669969)) (node (lf 827459) (lf 1098976173398310950) (lf 827459) (lf 827459)) (lf 3293509) (lf 900825489059872796)))) (node (node (node (node (lf 1138823) (lf 8855446047466539712540) (lf 1138823) (lf 1138823)) (node (lf 2007219) (lf 1099000914557960212) (lf 2007219) (lf 2007219)) (node (lf 1621361843598311524) (lf 1062952878098317362) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3490139)) (node (node (lf 1140957193) (lf 8264979114614571089974) (lf 1140957193) (lf 1140957193)) (node (lf 1153027620231151776) (lf 1004418178241675324) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16980582645) (lf 117661167542358)) (node (node (lf 10537361547) (lf 981902379933450326) (lf 10537361547) (lf 10537361547)) (node (lf 925775) (lf 1098999263142862940) (lf 925775) (lf 925775)) (lf 139104664527037) (lf 8265105194513416765456)) (node (node (lf 6509830161) (lf 14965997576) (lf 6509830161) (lf 6509830161)) (node (lf 8191345281055680184474) (lf 7453376395475658784780) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293461) (lf 1117002668952191000))) (node (node (node (lf 4765048839) (lf 927843783054671916) (lf 4765048839) (lf 4765048839)) (node (lf 1405189058262908952) (lf 15839518758) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 138554573168874) (lf 909834881834975288) (lf 138554573168874) (lf 138554573168874)) (lf 3375473)) (node (node (lf 12013756563) (lf 9150593966940080570422) (lf 12013756563) (lf 12013756563)) (node (lf 127007486189767) (lf 1004423676336767044) (lf 127007486189767) (lf 127007486189767)) (lf 2039929) (lf 7084234350616960499728)) (node (node (lf 85837127663780156267462668) (lf 8265105228598277226574) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14698602707) (lf 1098959680723648520) (lf 14698602707) (lf 14698602707)) (lf 2105535) (lf 8855139800492854706200)) (node (node (lf 10847144912192639614982) (lf 105012756152332) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 139103322218715) (lf 129752304500756) (lf 139103322218715) (lf 139103322218715)) (lf 3359023) (lf 9150666008041444212760))) (node (node (node (lf 13624254603) (lf 136352864600108) (lf 13624254603) (lf 13624254603)) (node (lf 68723839311931) (lf 882810542271004722) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040714415) (lf 134156257230904) (lf 16040714415) (lf 16040714415)) (lf 3416479)) (node (node (lf 1253525) (lf 9150593969139103825978) (lf 1253525) (lf 1253525)) (node (lf 1663051) (lf 129755929632842) (lf 1663051) (lf 1663051)) (lf 2056315) (lf 109960826814480)) (node (node (lf 8117414157133615890572) (lf 9150666042126304673878) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 120960373522580) (lf 15838412808) (lf 120960373522580) (lf 120960373522580)) (lf 8658034801) (lf 7084333434206809341976)) (node (node (lf 164930771066922) (lf 105012756545548) (lf 164930771066922) (lf 164930771066922)) (node (lf 1827035) (lf 7748479269057321205780) (lf 1827035) (lf 1827035)) (lf 3506491) (lf 6863008536317934354460))) (node (node (node (lf 9664831626) (lf 6863008546213539004462) (lf 9664831626) (lf 9664831626)) (node (lf 16980091037) (lf 5906096184) (lf 16980091037) (lf 16980091037)) (node (lf 16577880243) (lf 1062958376864497732) (lf 16577880243) (lf 16577880243)) (lf 1116999920173121560)) (node (node (lf 48929945329673) (lf 9150512907644345892928) (lf 48929945329673) (lf 48929945329673)) (node (lf 5033730061) (lf 120952655151192) (lf 5033730061) (lf 5033730061)) (lf 68727329235005) (lf 8265006115321614434320)) (node (node (lf 1826971) (lf 12818104328) (lf 1826971) (lf 1826971)) (node (lf 9076798001593970114710) (lf 909804095509299212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075) (lf 8855274908481676066840)) (node (node (lf 131954281660560) (lf 909808494965243924) (lf 131954281660560) (lf 131954281660560)) (node (lf 1990887) (lf 103359999082534) (lf 1990887) (lf 1990887)) (lf 3293511) (lf 9150449837458353291292)))) (node (node (node (node (lf 1597579) (lf 9298239962830412316700) (lf 1597579) (lf 1597579)) (node (lf 134153036513428) (lf 12818251814) (lf 134153036513428) (lf 134153036513428)) (node (lf 7181262891) (lf 9002920932959310135346) (lf 7181262891) (lf 7181262891)) (lf 3440993)) (node (node (lf 10805715085) (lf 7600923349557583544374) (lf 10805715085) (lf 10805715085)) (node (lf 680003) (lf 105015977771068) (lf 680003) (lf 680003)) (lf 8121147447) (lf 131954818023491)) (node (node (lf 14698111123) (lf 1135024767264325718) (lf 14698111123) (lf 14698111123)) (node (lf 7583948817) (lf 15839518824) (lf 7583948817) (lf 7583948817)) (lf 9445872513900345000124) (lf 9150566924451595370512)) (node (node (lf 12953329821) (lf 6980100104) (lf 12953329821) (lf 12953329821)) (node (lf 1810525) (lf 1062960572129689612) (lf 1810525) (lf 1810525)) (lf 3490077) (lf 8265069170114444247064))) (node (node (node (lf 9739988966106397196292) (lf 1135009369000722476) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 94905178124558541550665770) (lf 1004406082405629994) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1957999) (lf 111056580591672) (lf 1957999) (lf 1957999)) (lf 3178869)) (node (node (lf 15944596496403) (lf 7600923351756606799930) (lf 15944596496403) (lf 15944596496403)) (node (lf 127008023109831) (lf 129757338959940) (lf 127008023109831) (lf 127008023109831)) (lf 66528306077753) (lf 8264825971336519286800)) (node (node (lf 103914386186381) (lf 8265123242996786741326) (lf 103914386186381) (lf 103914386186381)) (node (lf 14698569875) (lf 129754317864968) (lf 14698569875) (lf 14698569875)) (lf 2056383) (lf 819738698689380376)) (node (node (lf 58827026554891) (lf 882782499154460684) (lf 58827026554891) (lf 58827026554891)) (node (lf 139103053766813) (lf 9002812830075578630164) (lf 139103053766813) (lf 139103053766813)) (lf 3277107) (lf 819740897712635932))) (node (node (node (lf 13624500363) (lf 1008923970718318636) (lf 13624500363) (lf 13624500363)) (node (lf 35738221912093) (lf 1004423675128807474) (lf 35738221912093) (lf 35738221912093)) (node (lf 16175194349) (lf 882808888037507132) (lf 16175194349) (lf 16175194349)) (lf 3359103)) (node (node (lf 5838921751) (lf 9298276008120105762874) (lf 5838921751) (lf 5838921751)) (node (lf 120410416439435) (lf 115461539430482) (lf 120410416439435) (lf 120410416439435)) (lf 8389615675) (lf 1116971880478507024)) (node (node (lf 221207) (lf 9150666044325327929434) (lf 221207) (lf 221207)) (node (lf 134155184144532) (lf 6936642381429482881036) (lf 134155184144532) (lf 134155184144532)) (lf 8657838145) (lf 8855220865286147522584)) (node (node (lf 25841409253391) (lf 1098955282677751820) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510321753) (lf 1062952876085051412) (lf 6510321753) (lf 6510321753)) (lf 3440961) (lf 9297978754052024352796))) (node (node (node (lf 3154255887) (lf 8265006131814288850990) (lf 3154255887) (lf 3154255887)) (node (lf 516151) (lf 120959097602104) (lf 516151) (lf 516151)) (node (lf 9224480056519836713138) (lf 1062970471492583492) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 105557613084716)) (node (node (lf 84628054252200188107210760) (lf 8265123235300205346880) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 761869) (lf 14966128728) (lf 761869) (lf 761869)) (lf 14020102025499227422780) (lf 963880281084444688)) (node (node (lf 1564815) (lf 122607492284424) (lf 1564815) (lf 1564815)) (node (lf 66526963769369) (lf 129751767777292) (lf 66526963769369) (lf 66526963769369)) (lf 3350935) (lf 7600923333064909127704)) (node (node (lf 11289920815357227327522) (lf 1004418175557320724) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 7852597349) (lf 129755660206118) (lf 7852597349) (lf 7852597349)) (lf 3277139) (lf 1008916278163537948)))) (node (node (node (node (lf 1409359877) (lf 837769590141796396) (lf 1409359877) (lf 1409359877)) (node (lf 104465887019158) (lf 122609103093798) (lf 104465887019158) (lf 104465887019158)) (node (lf 15906726059) (lf 1098976173398753330) (lf 15906726059) (lf 15906726059)) (lf 3162467)) (node (node (lf 1812111379) (lf 9298023804341949300790) (lf 1812111379) (lf 1812111379)) (node (lf 1728707) (lf 891820484734795844) (lf 1728707) (lf 1728707)) (lf 16712130775) (lf 1008919579315667022)) (node (node (lf 1286173) (lf 1135026966287581274) (lf 1286173) (lf 1286173)) (node (lf 7584096273) (lf 666609712007053320) (lf 7584096273) (lf 7584096273)) (lf 1056863) (lf 9298275985030361579536)) (node (node (lf 12953329809) (lf 15839518728) (lf 12953329809) (lf 12953329809)) (node (lf 8389369947) (lf 129751768039436) (lf 8389369947) (lf 8389369947)) (lf 3473695) (lf 9150548914451132366872))) (node (node (node (lf 1188963496839159812) (lf 1080969471201902636) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 7010609527555859234970) (lf 945860936517435434) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449731119) (lf 1098989367538040888) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 1243008891726479364) (lf 9298023806540972556346) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 8486430125394151096454) (lf 1004413780866187334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 113643749955258445950812216) (lf 702640709660016656)) (node (node (lf 103914654638221) (lf 9150593980134220103758) (lf 103914654638221) (lf 103914654638221)) (node (lf 14832787605) (lf 15838150664) (lf 14832787605) (lf 14832787605)) (lf 1958111) (lf 963853888912719896)) (node (node (lf 129205167022219) (lf 1004413776973873164) (lf 129205167022219) (lf 129205167022219)) (node (lf 16980353181) (lf 945837291111645204) (lf 16980353181) (lf 16980353181)) (lf 3522871) (lf 927827290380140572))) (node (node (node (lf 24740957921293) (lf 1080983764853276716) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953559227) (lf 1098976173398417458) (lf 12953559227) (lf 12953559227)) (node (lf 7852679251) (lf 103361073053756) (lf 7852679251) (lf 7852679251)) (lf 684626310546522128)) (node (node (lf 12282159239) (lf 1008916280579457088) (lf 12282159239) (lf 12282159239)) (node (lf 981897982089117834) (lf 115461539561554) (lf 981897982089117834) (lf 981897982089117834)) (lf 16980599003) (lf 7084369458605781860368)) (node (node (lf 1319067) (lf 9298276037806919712880) (lf 1319067) (lf 1319067)) (node (lf 103367511432038939215052822) (lf 76969572352012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 17249050817) (lf 7600878297068635340824)) (node (node (lf 1581231) (lf 860280997248581652) (lf 1581231) (lf 1581231)) (node (lf 1153045214564941984) (lf 129752305041428) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3547567) (lf 8264979100320919928860))) (node (node (node (lf 13892722831) (lf 1080973873409556526) (lf 13892722831) (lf 13892722831)) (node (lf 1564855) (lf 15838470200) (lf 1564855) (lf 1564855)) (node (lf 1675405039932162148) (lf 1062970471626801222) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 109964250497078)) (node (node (lf 10268885140) (lf 9150593972437638709312) (lf 10268885140) (lf 10268885140)) (node (lf 113813078204559) (lf 134153237332056) (lf 113813078204559) (lf 113813078204559)) (lf 139105067180253) (lf 1117002668415320080)) (node (node (lf 2214830105) (lf 107764957872136) (lf 2214830105) (lf 2214830105)) (node (lf 67626072694811) (lf 7748479264659274694668) (lf 67626072694811) (lf 67626072694811)) (lf 3260681) (lf 8855301930079440338968)) (node (node (lf 12282388627) (lf 105013293416468) (lf 12282388627) (lf 12282388627)) (node (lf 7047274567) (lf 9002812842170206535722) (lf 7047274567) (lf 7047274567)) (lf 3490135) (lf 8043708243428550230044))))) (node (node (node (node (node (lf 286725) (lf 8265123215508996046876) (lf 286725) (lf 286725)) (node (lf 1089973376620322962) (lf 129757338566676) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135255904018630) (lf 129754317914162) (lf 135255904018630) (lf 135255904018630)) (lf 3342681)) (node (node (lf 13892968591) (lf 9150593962542034059310) (lf 13892968591) (lf 13892968591)) (node (lf 96718788228421268288241696) (lf 1004411581171810364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980549875) (lf 134156257230936) (lf 16980549875) (lf 16980549875)) (lf 1080971125838446656)) (node (node (lf 6107144219) (lf 1008919579651211342) (lf 6107144219) (lf 6107144219)) (node (lf 1071978770998018190) (lf 129757136805980) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 141304224653501) (lf 8855364976076177129488)) (node (node (lf 4362346521) (lf 122609640030216) (lf 4362346521) (lf 4362346521)) (node (lf 121510733373595) (lf 9002857861673805905932) (lf 121510733373595) (lf 121510733373595)) (lf 3178773) (lf 981894680130830360))) (node (node (node (lf 1105927) (lf 1135007169977434156) (lf 1105927) (lf 1105927)) (node (lf 66524816023607) (lf 14966128678) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224444023324234301610) (lf 103361072824376) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309929)) (node (node (lf 10403094675) (lf 9150512902146787754038) (lf 10403094675) (lf 10403094675)) (node (lf 12027736550504854511682) (lf 1004418178778546244) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16577781943) (lf 5756068777307456864272)) (node (node (lf 51131384569869) (lf 1135039060915486832) (lf 51131384569869) (lf 51131384569869)) (node (lf 12470404365078690807826) (lf 81367618715656) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2105591) (lf 900805697581842456)) (node (node (lf 417827) (lf 105012756004876) (lf 417827) (lf 417827)) (node (lf 68725987057693) (lf 1099008060846669836) (lf 68725987057693) (lf 68725987057693)) (lf 3375405) (lf 8855446045267516456984))) (node (node (node (lf 9597722763) (lf 119860189937708) (lf 9597722763) (lf 9597722763)) (node (lf 1548349) (lf 129757338746922) (lf 1548349) (lf 1548349)) (node (lf 16040943791) (lf 15838412856) (lf 16040943791) (lf 16040943791)) (lf 3219847)) (node (node (lf 1220755) (lf 1135017069743407162) (lf 1220755) (lf 1220755)) (node (lf 13490503876) (lf 122609103208522) (lf 13490503876) (lf 13490503876)) (lf 16712122612) (lf 9297861653864642740240)) (node (node (lf 8117414157133615939732) (lf 9298140915524447191126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16443482261) (lf 1098981670956531720) (lf 16443482261) (lf 16443482261)) (lf 8658067569) (lf 1134990677302935576)) (node (node (lf 1053944579064422538) (lf 990896930777956364) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 778327) (lf 1098959680723943444) (lf 778327) (lf 778327)) (lf 3391803) (lf 1116978477548273692))) (node (node (node (lf 86321394720907) (lf 1117024657037197356) (lf 86321394720907) (lf 86321394720907)) (node (lf 139100906021021) (lf 122608700391480) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443662547) (lf 129754989396028) (lf 16443662547) (lf 16443662547)) (lf 109964250251288)) (node (node (lf 13745439023113) (lf 8043708263219759530048) (lf 13745439023113) (lf 13745439023113)) (node (lf 761931) (lf 1098993770618060882) (lf 761931) (lf 761931)) (lf 16846250171) (lf 9297996761853464100880)) (node (node (lf 1269911) (lf 122604941836296) (lf 1269911) (lf 1269911)) (node (lf 999917328870719638) (lf 9002812825677532119052) (lf 999917328870719638) (lf 999917328870719638)) (lf 17248952513) (lf 7084387477402337886232)) (node (node (lf 1581201) (lf 1004406080929234964) (lf 1581201) (lf 1581201)) (node (lf 942183) (lf 103358120001574) (lf 942183) (lf 942183)) (lf 3342661) (lf 7600923335263932383260)))) (node (node (node (node (lf 1204359) (lf 9150593952646429409308) (lf 1204359) (lf 1204359)) (node (lf 1548437) (lf 105014769303590) (lf 1548437) (lf 1548437)) (node (lf 1621361844068098150) (lf 9002857882564526833714) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3318163)) (node (node (lf 2214731785) (lf 9150422830154240180278) (lf 2214731785) (lf 2214731785)) (node (lf 565315) (lf 105015977639996) (lf 565315) (lf 565315)) (lf 2040053) (lf 119860190797914)) (node (node (lf 12550643867) (lf 1008923977697722454) (lf 12550643867) (lf 12550643867)) (node (lf 647185) (lf 1099000919389798492) (lf 647185) (lf 647185)) (lf 139104127525053) (lf 9150548910053085855760)) (node (node (lf 6510092321) (lf 120952655151112) (lf 6510092321) (lf 6510092321)) (node (lf 9224371956933029675162) (lf 1062958373106401292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326229) (lf 1135017067461705752))) (node (node (node (lf 13355835527) (lf 1008908577555300396) (lf 13355835527) (lf 13355835527)) (node (lf 1531963) (lf 134153237332006) (lf 1531963) (lf 1531963)) (node (lf 16108069098) (lf 107758045659192) (lf 16108069098) (lf 16108069098)) (lf 3457393)) (node (node (lf 14161240211) (lf 9150666024534118629430) (lf 14161240211) (lf 14161240211)) (node (lf 113812943986823) (lf 107764958167108) (lf 113812943986823) (lf 113812943986823)) (lf 66528440295513) (lf 900803498021683216)) (node (node (lf 85837127663781805736230924) (lf 8855401038958056620110) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16309215443) (lf 15838003208) (lf 16309215443) (lf 16309215443)) (lf 2056439) (lf 9150287705672744402968)) (node (node (lf 1400875) (lf 122604942196748) (lf 1400875) (lf 1400875)) (node (lf 123709890977949) (lf 1098959680723795988) (lf 123709890977949) (lf 123709890977949)) (lf 3408175) (lf 9298239960631389061144))) (node (node (node (lf 13624270987) (lf 138551887888428) (lf 13624270987) (lf 13624270987)) (node (lf 33539064438813) (lf 909824987639660594) (lf 33539064438813) (lf 33539064438813)) (node (lf 1974385) (lf 7453367414664683094076) (lf 1974385) (lf 1974385)) (lf 3473789)) (node (node (lf 1286293) (lf 9298167921729048674362) (lf 1286293) (lf 1286293)) (node (lf 6107553867) (lf 129755928846410) (lf 6107553867) (lf 6107553867)) (lf 8389615731) (lf 927820693310373904)) (node (node (lf 270363) (lf 8855446081551400173658) (lf 270363) (lf 270363)) (node (lf 134155184259220) (lf 15838543880) (lf 134155184259220) (lf 134155184259220)) (lf 8658034785) (lf 900815593186639896)) (node (node (lf 1351112876580225036) (lf 122604942589964) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 1827031) (lf 846758099712180244) (lf 1827031) (lf 1827031)) (lf 3350935) (lf 7084369465202851627036))) (node (node (node (lf 10470137994) (lf 7084369475098456277038) (lf 10470137994) (lf 10470137994)) (node (lf 1135012671898730652) (lf 12818513976) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16846315731) (lf 1062960575887786052) (lf 16846315731) (lf 16846315731)) (lf 878307490923020316)) (node (node (lf 48932092846101) (lf 8043744292016778559552) (lf 48932092846101) (lf 48932092846101)) (node (lf 6241738765) (lf 122610311200856) (lf 6241738765) (lf 6241738765)) (lf 14020102025499227619420) (lf 9150449830861283524624)) (node (node (lf 1237135) (lf 14965587976) (lf 1237135) (lf 1237135)) (node (lf 66526963769431) (lf 76971719983116) (lf 66526963769431) (lf 66526963769431)) (lf 3219847) (lf 9150422813661565763608)) (node (node (lf 1466419) (lf 1004413777510744084) (lf 1466419) (lf 1466419)) (node (lf 1990891) (lf 990895278289027110) (lf 1990891) (lf 1990891)) (lf 3195211) (lf 9298023790048298139676)))) (node (node (node (node (lf 1597587) (lf 9298275991627431346204) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 14965735462) (lf 1499191) (lf 1499191)) (node (lf 16040960235) (lf 1098976173398622258) (lf 16040960235) (lf 16040960235)) (lf 3490145)) (node (node (lf 87970662170764) (lf 8043645207327418089526) (lf 87970662170764) (lf 87970662170764)) (node (lf 1614019) (lf 129755191410748) (lf 1614019) (lf 1614019)) (lf 7986667575) (lf 131954818703472)) (node (node (lf 12550627467) (lf 1008926176720978010) (lf 12550627467) (lf 12550627467)) (node (lf 925793) (lf 134153237332072) (lf 925793) (lf 925793)) (lf 9335178535360133824700) (lf 8855446040869469945872)) (node (node (lf 15100813469) (lf 14966128648) (lf 15100813469) (lf 15100813469)) (node (lf 6510321755) (lf 1062964970176266252) (lf 6510321755) (lf 6510321755)) (lf 3522845) (lf 8855364980474223640600))) (node (node (node (lf 1188959098322862084) (lf 109964048203820) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 94905178124558541550665754) (lf 882810541734133802) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584211023) (lf 990902974870536248) (lf 7584211023) (lf 7584211023)) (lf 3195253)) (node (node (lf 10182728842672787832836) (lf 8265006138411358617658) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 118211393151111) (lf 1098986074036666436) (lf 118211393151111) (lf 118211393151111)) (lf 66528305946681) (lf 8855121781696298680336)) (node (node (lf 121506572230797) (lf 9150566958536455831630) (lf 121506572230797) (lf 121506572230797)) (node (lf 8929206034056095482002) (lf 1098976173398310920) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 2023663) (lf 837753097467297816)) (node (node (lf 102816082649227) (lf 1004410478438940684) (lf 102816082649227) (lf 102816082649227)) (node (lf 16980386013) (lf 846758097833099284) (lf 16980386013) (lf 16980386013)) (lf 3309875) (lf 837755296490553372))) (node (node (node (lf 7453250302387237781643) (lf 1080981565829988396) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 68723839311917) (lf 105015306682418) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248952557) (lf 1062957276815982652) (lf 17248952557) (lf 17248952557)) (lf 3383707)) (node (node (lf 14429659287) (lf 927851487286640704) (lf 14429659287) (lf 14429659287)) (node (lf 129206509461643) (lf 115455096979538) (lf 129206509461643) (lf 129206509461643)) (lf 8255135803) (lf 1134986279256424464)) (node (node (lf 221199) (lf 9298276025712291807322) (lf 221199) (lf 221199)) (node (lf 1761367) (lf 666609716570521612) (lf 1761367) (lf 1761367)) (lf 17249050873) (lf 9150368770466037219352)) (node (node (lf 11142328850567594852390) (lf 1099000914021089292) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 106390194929471084095537184) (lf 9002920916466635718676) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3473729) (lf 7084387479601361141788))) (node (node (node (lf 5301985295) (lf 9150449847353957941294) (lf 5301985295) (lf 5301985295)) (node (lf 516143) (lf 122610311200824) (lf 516143) (lf 516143)) (node (lf 2007157) (lf 129755526266948) (lf 2007157) (lf 2007157)) (lf 13423370284)) (node (node (lf 87971199107220) (lf 9150566950839874437184) (lf 87971199107220) (lf 87971199107220)) (node (lf 6241689613) (lf 15839256664) (lf 6241689613) (lf 6241689613)) (lf 14020088513050675216444) (lf 981894679593959440)) (node (node (lf 1826959) (lf 12818251784) (lf 1826959) (lf 1826959)) (node (lf 1549304248956297302) (lf 1098955282677432332) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3178761) (lf 7896071238244798824472)) (node (node (lf 11289920813158002606098) (lf 105013293285396) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7047258181) (lf 15838412838) (lf 7047258181) (lf 7047258181)) (lf 3293523) (lf 1080973872201596956)))) (node (node (node (node (lf 4630585349) (lf 864791188308672556) (lf 4630585349) (lf 4630585349)) (node (lf 135252682399922) (lf 122609640030246) (lf 135252682399922) (lf 135252682399922)) (node (lf 16040943819) (lf 1099008063396806706) (lf 16040943819) (lf 16040943819)) (lf 3195235)) (node (node (lf 3422724115) (lf 927851486615552054) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 909834889686761540) (lf 1613893) (lf 1613893)) (lf 16712130743) (lf 1117005970372755534)) (node (node (lf 15944730714125) (lf 1080987069293920352) (lf 15944730714125) (lf 15944730714125)) (node (lf 1513271053890732048) (lf 76969572139016) (lf 1513271053890732048) (lf 1513271053890732048)) (lf 1007711) (lf 702645107706527768)) (node (node (lf 15100813457) (lf 134153237331976) (lf 15100813457) (lf 15100813457)) (node (lf 6241869853) (lf 1098955282677694476) (lf 6241869853) (lf 6241869853)) (lf 3490079) (lf 8265123213309972791320))) (node (node (node (lf 1138699) (lf 1116998268757737516) (lf 1138699) (lf 1138699)) (node (lf 9224227824150620029098) (lf 105014769680426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16175194347) (lf 115454627168312) (lf 16175194347) (lf 16175194347)) (lf 3424633)) (node (node (lf 1243008891927830532) (lf 981894682412531770) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 8486466154191170060422) (lf 945864779774967878) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 113643749955258445145505848) (lf 7084252365015470014480)) (node (node (lf 121506840682637) (lf 9150666037728258162766) (lf 121506840682637) (lf 121506840682637)) (node (lf 16443400389) (lf 945859281344233480) (lf 16443400389) (lf 16443400389)) (lf 1958079) (lf 981868287690637336)) (node (node (lf 102266259726474) (lf 945832893937762316) (lf 102266259726474) (lf 102266259726474)) (node (lf 1135030266232520860) (lf 81369766494228) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3178809) (lf 963856087935975452))) (node (node (node (lf 1946296333) (lf 1135026961187029036) (lf 1946296333) (lf 1946296333)) (node (lf 106115557187741) (lf 1098976173398679602) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852679219) (lf 129754989264956) (lf 7852679219) (lf 7852679219)) (lf 684626312694005776)) (node (node (lf 14429642887) (lf 1080973874617516096) (lf 14429642887) (lf 14429642887)) (node (lf 1053955576127045770) (lf 115455701016658) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 16980598971) (lf 8264961079325340647440)) (node (node (lf 1319063) (lf 105012756471820) (lf 1319063) (lf 1319063)) (node (lf 135804116164807) (lf 846753699786440716) (lf 135804116164807) (lf 135804116164807)) (lf 17249018097) (lf 8043600154838469885976)) (node (node (lf 1433745) (lf 1004400583371014164) (lf 1433745) (lf 1433745)) (node (lf 1153045214564941984) (lf 1098959680724336660) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3178821) (lf 8855274910680699322396))) (node (node (node (lf 11745222795) (lf 1117002670428586030) (lf 11745222795) (lf 11745222795)) (node (lf 1564847) (lf 15839518776) (lf 1564847) (lf 1564847)) (node (lf 1675407238955417700) (lf 1062964974337015882) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 109964250529850)) (node (node (lf 10738671766) (lf 9298167925027583557696) (lf 10738671766) (lf 10738671766)) (node (lf 131405532717199) (lf 134148203995224) (lf 131405532717199) (lf 131405532717199)) (lf 139105067180221) (lf 1135017066924834832)) (node (node (lf 2214830097) (lf 122608700391432) (lf 2214830097) (lf 2214830097)) (node (lf 104576584825608357357961242) (lf 846753701665669132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293449) (lf 9150449835259330035736)) (node (node (lf 16308953267) (lf 81370840555540) (lf 16308953267) (lf 16308953267)) (node (lf 7047274535) (lf 129753781043242) (lf 7047274535) (lf 7047274535)) (lf 3178841) (lf 8265069172313467502620))))) (node (node (node (node (node (lf 155655) (lf 9150566931048665137180) (lf 155655) (lf 155655)) (node (lf 1548467) (lf 1098983322371915796) (lf 1548467) (lf 1548467)) (node (lf 13282196226605860044900) (lf 1098976173398360114) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3359067)) (node (node (lf 1187857) (lf 9150666020136072118318) (lf 1187857) (lf 1187857)) (node (lf 11806492703664705601568) (lf 1004413780195098684) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2007283) (lf 134156257230952) (lf 2007283) (lf 2007283)) (lf 1135014321366990912)) (node (node (lf 6107389979) (lf 1080977173689270350) (lf 6107389979) (lf 6107389979)) (node (lf 8781650092016033906830) (lf 129757339156572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141304224522429) (lf 9150512881256066826256)) (node (node (lf 6509830169) (lf 12818513928) (lf 6509830169) (lf 6509830169)) (node (lf 138003407855819) (lf 882782498684698636) (lf 138003407855819) (lf 138003407855819)) (lf 3195157) (lf 1008916277895102488))) (node (node (node (lf 2617319431) (lf 864793387331960876) (lf 2617319431) (lf 2617319431)) (node (lf 66524279136281) (lf 15839256614) (lf 66524279136281) (lf 66524279136281)) (node (lf 139104396091627) (lf 129754989035576) (lf 139104396091627) (lf 139104396091627)) (lf 3342697)) (node (node (lf 12013723795) (lf 8265123229802647207990) (lf 12013723795) (lf 12013723795)) (node (lf 12027736546106338197510) (lf 122608700555332) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16577650871) (lf 684626311150501904)) (node (node (lf 85837127663781805736280084) (lf 1135043458961997944) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12470512451469747699730) (lf 846758097832804360) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105583) (lf 8043483061248158040088)) (node (node (lf 30239724199943) (lf 122604942049292) (lf 30239724199943) (lf 30239724199943)) (node (lf 8389369885) (lf 81367618863124) (lf 8389369885) (lf 8389369885)) (lf 3391789) (lf 9150593950447406153752))) (node (node (node (lf 10403029131) (lf 123158724870188) (lf 10403029131) (lf 10403029131)) (node (lf 35738222026797) (lf 105015306289202) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911055) (lf 129757136781368) (lf 16040911055) (lf 16040911055)) (lf 3375485)) (node (node (lf 10537345173) (lf 8265123232001670463546) (lf 10537345173) (lf 10537345173)) (node (lf 1646790) (lf 1004423676739420234) (lf 1646790) (lf 1646790)) (lf 17181909238) (lf 819734300642869264)) (node (node (lf 8117414157133615939724) (lf 8855446079352376918102) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16443285653) (lf 129755525971976) (lf 16443285653) (lf 16443285653)) (lf 8658067553) (lf 6715398552731947221016)) (node (node (lf 33538124898317) (lf 990868890211549196) (lf 33538124898317) (lf 33538124898317)) (node (lf 778319) (lf 7231970434992514236436) (lf 778319) (lf 778319)) (lf 3440955) (lf 1134992876326191132))) (node (node (node (lf 85771571798154) (lf 1135039055815114796) (lf 85771571798154) (lf 85771571798154)) (node (lf 12953559197) (lf 115461539381304) (lf 12953559197) (lf 12953559197)) (node (lf 16443662515) (lf 1098981670956892220) (lf 16443662515) (lf 16443662515)) (lf 927848735823216664)) (node (node (lf 31338296188949) (lf 8265069192104676802624) (lf 31338296188949) (lf 31338296188949)) (node (lf 614413) (lf 1098993765584724050) (lf 614413) (lf 614413)) (lf 16846119099) (lf 900825488254566416)) (node (node (lf 1269903) (lf 105013292728328) (lf 1269903) (lf 1269903)) (node (lf 1108007568553951382) (lf 846753699786588172) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17248821441) (lf 900822190256504856)) (node (node (lf 1974465) (lf 882810540257738772) (lf 1974465) (lf 1974465)) (node (lf 106994141370981130044981282) (lf 5906038822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439) (lf 8265006121918684200988)))) (node (node (node (node (lf 1597575) (lf 9298167905236374257692) (lf 1597575) (lf 1597575)) (node (lf 2007229) (lf 105015306240038) (lf 2007229) (lf 2007229)) (node (lf 1621361844068098148) (lf 1062957276144894002) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3375457)) (node (node (lf 10035172900632860393480) (lf 9297996782744185028662) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 581699) (lf 990896933999181884) (lf 581699) (lf 581699)) (lf 2072821) (lf 123158725681248)) (node (node (lf 14698127515) (lf 1080981571735781462) (lf 14698127515) (lf 14698127515)) (node (lf 7584096335) (lf 15839256680) (lf 7584096335) (lf 7584096335)) (lf 9445872513900345131228) (lf 9298122862643030704144)) (node (node (lf 10805813401) (lf 122610311200776) (lf 10805813401) (lf 10805813401)) (node (lf 9224371956933029609626) (lf 7748542315054057996300) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3424537) (lf 7896134288639582126104))) (node (node (node (lf 13355901063) (lf 1080966172666970156) (lf 13355901063) (lf 13355901063)) (node (lf 33539064487979) (lf 134155384815654) (lf 33539064487979) (lf 33539064487979)) (node (lf 16913375466) (lf 990899676335603768) (lf 16913375466) (lf 16913375466)) (lf 3482023)) (node (node (lf 14161436819) (lf 9298276005921082507318) (lf 14161436819) (lf 14161436819)) (node (lf 127008023060679) (lf 122608700686404) (lf 127008023060679) (lf 127008023060679)) (lf 66528440295481) (lf 7895891089861657165840)) (node (node (lf 86322065875085) (lf 9150548944137946316878) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430134419) (lf 129753780928520) (lf 14430134419) (lf 14430134419)) (lf 2056431) (lf 9297861658262689251352)) (node (node (lf 32438747504683) (lf 860290892316508172) (lf 32438747504683) (lf 32438747504683)) (node (lf 16980353243) (lf 6936777493816350752788) (lf 16980353243) (lf 16980353243)) (lf 3457327) (lf 9298275989428408090648))) (node (node (node (lf 11476885643) (lf 1008919572671741996) (lf 11476885643) (lf 11476885643)) (node (lf 68723570860077) (lf 105015306551346) (lf 68723570860077) (lf 68723570860077)) (node (lf 7584211049) (lf 882808886963765308) (lf 7584211049) (lf 7584211049)) (lf 3506557)) (node (node (lf 3691192343) (lf 9150666026733141884986) (lf 3691192343) (lf 3691192343)) (node (lf 99740291233317385788735498) (lf 129757339009098) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8389615723) (lf 1008885487811002384)) (node (node (lf 270351) (lf 9150593986731289870426) (lf 270351) (lf 270351)) (node (lf 134154513055892) (lf 134156257230856) (lf 134154513055892) (lf 134154513055892)) (lf 8658034753) (lf 7895990173451506008088)) (node (node (lf 164930771066892) (lf 129751768096780) (lf 164930771066892) (lf 164930771066892)) (node (lf 1827023) (lf 8117414150532183326740) (lf 1827023) (lf 1827023)) (lf 3375425) (lf 8264961085922410414108))) (node (node (node (lf 10470162573) (lf 7084387489496965791790) (lf 10470162573) (lf 10470162573)) (node (lf 532543) (lf 6376063032) (lf 532543) (lf 532543)) (node (lf 16846315699) (lf 1062964973934362692) (lf 16846315699) (lf 16846315699)) (lf 109964250284060)) (node (node (lf 48932092846089) (lf 8265105220901695832128) (lf 48932092846089) (lf 48932092846089)) (node (lf 761925) (lf 12818645080) (lf 761925) (lf 761925)) (lf 14020102025499227619388) (lf 9298023783451228373008)) (node (node (lf 1564823) (lf 105014769303560) (lf 1564823) (lf 1564823)) (node (lf 53332287348761) (lf 990868890009927692) (lf 53332287348761) (lf 53332287348761)) (lf 3285391) (lf 9297996766251510611992)) (node (node (lf 63225878437907) (lf 945860935041040404) (lf 63225878437907) (lf 63225878437907)) (node (lf 1925315) (lf 129754989035558) (lf 1925315) (lf 1925315)) (lf 3244369) (lf 927851484870721564)))) (node (node (node (node (lf 106662426919046) (lf 819750793317302316) (lf 106662426919046) (lf 106662426919046)) (node (lf 31339772796967) (lf 105015977410598) (lf 31339772796967) (lf 31339772796967)) (node (lf 16846266603) (lf 9003001997752602951730) (lf 16846266603) (lf 16846266603)) (lf 3514795)) (node (node (lf 1204243) (lf 8265006136212335362102) (lf 1204243) (lf 1204243)) (node (lf 1630403) (lf 129757338894396) (lf 1630403) (lf 1630403)) (lf 16712130803) (lf 136352865214584)) (node (node (lf 14698111115) (lf 1080983770759037018) (lf 14698111115) (lf 14698111115)) (node (lf 794641) (lf 134156257230943) (lf 794641) (lf 794641)) (lf 9445872510601273245884) (lf 9150593946049359642640)) (node (node (lf 12953329817) (lf 15839256584) (lf 12953329817) (lf 12953329817)) (node (lf 68725987057755) (lf 990868890010189836) (lf 68725987057755) (lf 68725987057755)) (lf 3359007) (lf 9150512885654113337368))) (node (node (node (lf 1188963496369373188) (lf 927847081589604396) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 94905178124558541550600218) (lf 882798991828877354) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584210991) (lf 111057654333496) (lf 7584210991) (lf 7584210991)) (lf 3277173)) (node (node (lf 1243008891927830546) (lf 8855301948771138011194) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 8486466157489772093634) (lf 1098986069003329604) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 70926621024313) (lf 9150269686876188377104)) (node (node (lf 88521223348365) (lf 9298140911126400680014) (lf 88521223348365) (lf 88521223348365)) (node (lf 14832787653) (lf 103358120001544) (lf 14832787653) (lf 14832787653)) (lf 2023647) (lf 864774695634173976)) (node (node (lf 129205167055019) (lf 891789698409218060) (lf 129205167055019) (lf 129205167055019)) (node (lf 15101304989) (lf 882786895388934164) (lf 15101304989) (lf 15101304989)) (lf 3326259) (lf 864776894657429532))) (node (node (node (lf 1155085) (lf 1117010363385823276) (lf 1155085) (lf 1155085)) (node (lf 68723839311901) (lf 129755191328818) (lf 68723839311901) (lf 68723839311901)) (node (lf 140753663541484) (lf 8117477222917199183932) (lf 140753663541484) (lf 140753663541484)) (lf 3408255)) (node (node (lf 12282159251) (lf 963880284305670208) (lf 12282159251) (lf 12282159251)) (node (lf 129207314768011) (lf 990907373118521426) (lf 129207314768011) (lf 129207314768011)) (lf 16980599027) (lf 8264925050528321617936)) (node (node (lf 778267) (lf 9150666047623862812768) (lf 778267) (lf 778267)) (node (lf 48934106587207) (lf 1062930885315297292) (lf 48934106587207) (lf 48934106587207)) (lf 17249050865) (lf 6863008534118911098904)) (node (node (lf 11142328850567594852366) (lf 105013292875796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 140752589668572) (lf 81370840498196) (lf 140752589668572) (lf 140752589668572)) (lf 3506497) (lf 900822190524940316))) (node (node (node (lf 9731956875) (lf 981894681607225390) (lf 9731956875) (lf 9731956875)) (node (lf 1581247) (lf 12818645048) (lf 1581247) (lf 1581247)) (node (lf 68727597867123) (lf 1099008064604766276) (lf 68727597867123) (lf 68727597867123)) (lf 109964250431534)) (node (node (lf 87971199107220) (lf 9298140903429819285568) (lf 87971199107220) (lf 87971199107220)) (node (lf 5302214727) (lf 15838470232) (lf 5302214727) (lf 5302214727)) (lf 14020102025498824769596) (lf 1008916277358231568)) (node (node (lf 8191210140627507527822) (lf 14965735432) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1549291054346977304) (lf 7231970430594467725324) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 3211529) (lf 8043645190834743672856)) (node (node (lf 11289920815357025861650) (lf 990873288258060308) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852564549) (lf 15838543910) (lf 7852564549) (lf 7852564549)) (lf 3408215) (lf 1117002669220626460)))) (node (node (node (node (lf 1409392645) (lf 109963377033260) (lf 1409392645) (lf 1409392645)) (node (lf 1107989974220161174) (lf 14965997606) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16846250187) (lf 882808885621522488) (lf 16846250187) (lf 16846250187)) (lf 3178857)) (node (node (lf 5570207763) (lf 1008916279908368438) (lf 5570207763) (lf 5570207763)) (node (lf 1459221259480481796) (lf 909834883244310596) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16577880279) (lf 1008923977362178134)) (node (node (lf 33537050976269) (lf 1117015866312949856) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728595) (lf 846753699786227720) (lf 1728595) (lf 1728595)) (lf 909407) (lf 6715317487938654404632)) (node (node (lf 15101075617) (lf 134148203995144) (lf 15101075617) (lf 15101075617)) (node (lf 68725718605853) (lf 1062970467734487052) (lf 68725718605853) (lf 68725718605853)) (lf 3162407) (lf 8855419023669752184856))) (node (node (node (lf 2885787659) (lf 1135012667535654956) (lf 2885787659) (lf 2885787659)) (node (lf 9224227824150620029082) (lf 1004423674591936554) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16175194343) (lf 990907372917112888) (lf 16175194343) (lf 16175194343)) (lf 3449251)) (node (node (lf 10268876947) (lf 1008916280176803898) (lf 10268876947) (lf 10268876947)) (node (lf 8486466157489704943750) (lf 1004418179181199434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 140754200477940) (lf 900805697044971536)) (node (node (lf 121506572181645) (lf 8265123247394833252438) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584277) (lf 103359999082504) (lf 14161584277) (lf 14161584277)) (lf 9445859000902036996286) (lf 1008889885857513496)) (node (node (lf 128655344124075) (lf 105012756414476) (lf 128655344124075) (lf 128655344124075)) (node (lf 1826911) (lf 990873288056438804) (lf 1826911) (lf 1826911)) (lf 3309881) (lf 981870486713892892))) (node (node (node (lf 3020038157) (lf 1080987063388209196) (lf 3020038157) (lf 3020038157)) (node (lf 139101174472891) (lf 105015977410616) (lf 139101174472891) (lf 139101174472891)) (node (lf 7718199347) (lf 1098981670956761148) (lf 7718199347) (lf 7718199347)) (lf 878307490117713936)) (node (node (lf 14429905047) (lf 1117002671636545600) (lf 14429905047) (lf 14429905047)) (node (lf 1053962173196812426) (lf 129756466503762) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16846315739) (lf 9150404794865009737744)) (node (node (lf 1319055) (lf 107764958093380) (lf 1319055) (lf 1319055)) (node (lf 118211661586583) (lf 129751767629836) (lf 118211661586583) (lf 118211661586583)) (lf 17249018081) (lf 8264961083723387158552)) (node (node (lf 1974447) (lf 105013293023252) (lf 1974447) (lf 1974447)) (node (lf 140752589668512) (lf 1099008061383540756) (lf 140752589668512) (lf 140752589668512)) (lf 3195205) (lf 9150422815860589019164))) (node (node (node (lf 13892706443) (lf 8265105211006091182126) (lf 13892706443) (lf 13892706443)) (node (lf 1581121) (lf 134153237332024) (lf 1581121) (lf 1581121)) (node (lf 1675407239156768868) (lf 129755928789066) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 927848738507571264)) (node (node (lf 10738671764) (lf 9150666030031676768320) (lf 10738671764) (lf 10738671764)) (node (lf 1071978770998051014) (lf 134155384815704) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 139105067049149) (lf 7896134284241535614992)) (node (node (lf 4362346525) (lf 122609103093768) (lf 4362346525) (lf 4362346525)) (node (lf 104576584825608357357895706) (lf 8117414146134136815628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326217) (lf 9298023787849274884120)) (node (node (lf 12550824083) (lf 122605479460884) (lf 12550824083) (lf 12550824083)) (node (lf 6912794663) (lf 882798991359115306) (lf 6912794663) (lf 6912794663)) (lf 3211609) (lf 8855364982673246896156))))))
set_option maxRecDepth 524288 in
private def p18786 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34ce08384d5046d34c6083837e8407080c10d4d2f85560fc2079c0d101e534b62a482869a57043c1c74d2982ce0252693c195076e0f62692c5cd0c9d348e28583528bc318ac2d585c30bc2075a690c11909ce0e3a68fc2a9060a14d41b44d1d82fe346e2a882869a33067465045838b06175a1dcc3b90cb1345e14381cf0b52175266fc553050d335e2b485850171334608181289963012c0364c9989b60e3a318c5d90c612ece0ce83dc8cb306541ee45e182aa08da2b7c56f0bc1195e268837c8cab18a4279465383323282325c441060919261fb8d108c8b110422b464385520da231fc5470c770e941ea4637803633421edc3c907b506de13e81b68c5f007466f461784de335a147c28f193118360118cb08c17126425f414b8aaa052a2edc20d176507c60d281f0851309bc14441d784ea075a167c291059d0a9614782a4835706840d541a9834206a2119c2710465075613a81d483ef06940fb41f3834a07ca142c26f05090a0e1378282850309bc140432785260c9a153c28f054d0c8e1498322864b0a4c192437f87860dfa2ecc5db0bb116ee2ed85ba82b3185c0ac45938c2e164a2e6c6170c15160e30b85828aff17342bf45b78b9a16da004c60d001117d630685f48c5b18bc31645af8c5e16ba2d4c62f0b5117e631f85f88c53192c32446098c9618222e2c64b0b89169e32585a68b3b19542ce45718caa15c2303c6550c0d170e32a85c28c3b18a431b46038c52180a2f7c63b0bdd160631d85808bff19142ff459b8c86166a2b4c6430ad117c632185f08a431964290461b8cae14822cec6530a410f9e30e83e68b37186c1f341598b3a05622ccc59b02b1165e2cc81588ae3165c0ac40098ae200222b4c569001108c61388230846b09c411a423784e208da1bec3c306f90d661e2835886b70f141ad432985260ca21eac3c107a9341e0c68d069a0709e46814ca38796328a1efc3c907bd33be13b8cee99bb0f3466e4cf184f233c265bc553196d332614c8cc8999b11c46664cbf853232fa659c195196532d61388cb499830a646604cbd879632f22f9c2790be532461d98c9083b309f40ec4307879e0c1a150c29505410e261e5838885c30a6417042db85320b6a16cc29905b10c061e7830085ff0f3c17f4305879e0c1210ec27b0439088613d8220848709e4121423d84f208f211dc27904750cd614d8334857b0a5c15e436b879a0daa1b4c3cd06d10d9e1e68366843709ec10d421f84f6087a15fc297057d0aee14b82ba856f0a5c15b42b9852e0ae216ec29905b90b7e14c82de86c70f341b14365879a0d92145c27705150e461e58390871b0f2c1c6438b87960e2a1c7c3cb071d0f661e483d887af0f241eb43dd87920f72652c3cd194932a613d8ca899ab02740fa8cd501753456309858f8c7e163a689c023053d17ee30b85fa8b7318fc2dc4d1188f60a7c2f186389a1f027467e4d0d8b1618e2685c42707e1342626e84d704090206040807d002d0a7e146829e9a0f0f042a983d487b70ed41ed4d0582fe092408181268b2b176c2ca4cf3831a33ca681c4dd047906de0db823c9a0310fc21e83f099ff184c31ec63f0c7933f614680230172336414f4cfb85360a541a74cf990621fac3ef82470f8933de1e684a3055e0da267ac77d0eda091c3a14cf38782154c1ea8cb9050d20c6679883d049220c211fc279047d32ae0b1817101e9063e655818f02ca05120fac1a503e933ce1268253117133c626e823e99df156c1454ced806e33ae312857d8c1a15f2120c279048133a613c84dd0481339e2118053038533961fa840a8893112422283f087bf158c1ef484399ca339c379805f1085339e1b887f700c2212a672c6ad00be1ce2671c37106de247a670c72d0d6e016c3a14b5596aa03bc0758b5096ab2db40748b5499bf0fd414f4cdd81aa0d9a2f1c60d0bc5336e0ad816501f9162e306858a99b317942c6c5cd0b190c0e1e4807b0605067e13b8567033e0a2a66bc549050933562d8858499a70a5c1e783cd057d333e2b38cce99a303ac05c45b18c8616c2667c3c9033e0f7a07fc07b012903ee07d815d01fd33360578334843309cc10c4ccb8aee177a65bc26f196d332602582da998f0f3406e8017021205da2d5c6550b5533160b081730129330e30885918c96164226cc4d909ae0fc2660c04b05b9145e1e780850a2d32fe02582de997b137c198838c997710642164cb98bae185630b8614996f06341444cb589aa041c11a4cb387920edc1ed414b8912144a0a4c14902b6052a658c09d017515de32285768993137429f44c5899214942624caf8aae143a656c50d086132ae0c780f89953129c06f821e994f027c05d4ca5894e037c1b345898c521622651c4db071932861e483de993f0a64211805305b92ece1078207176517ce272823c800b001400185f2814702940518176993b16c432186328b83102c2cfc5c10b3d145e22583028a2b14542918516993700bc00b45f388ba07d22f5c3cf0605179e2d1860d0bd515ae2b585e68b83190c30f45738ae617022b7c56f0be532661fd82a68c43102c2b6c56d0c4116ce2b785b28bd315b42f44c978c86167a64ac3fd0815037606c80dd002d324e06d80d7002d324626d810f07190a1e1378286991f057c0b38146991b14ac291810d047d322e48e83170df1322618a830b1209) (ReplayFast.packedGroup 6 0x9dc4e584c1065312cc67c41b39bc6283410482070366276c51d8a310046027c19480b901d225ba194c09f08b616142f8832906f2289c1718a38836726044ef8a670046116c04f828d0f6a068453b897507fa18bc01385dd192e15a42cd81b3035126064f789e31512027c549898119f920c6259883108f6343405d49ef88ea05bc29581610a72130407a89ef15b627ec4c8809f19eb03a467e49ef84f209dc2598cf5130227bc4b3845b003a34424c0c4b3004603a44c0845b1a21385623a816f04f214ac0b0853904ee082410389e71506298c55684c112f603d425980e919e9384e70983f307ee2ab2709ce1107ea082c58a4e1184162ad2707c01100d53836005806a88cf025c2334e0b802201b2704c0271995381e01380e9006538161f6842e9c0712cc23d4e0184fa09dc0f54dff806a33ac2044dfd8972102a6fdcdfb003a00644d84dfb92f600844b14ae587f61022448c891044e237a233c09f04f209ec506820508ce2b926fcc03f008228d46f48a9c9997007414f8ccb006937de04e89de9beb177414f4ce5803a17942ef857f0ada00dc1138ce49be7089c114881c9be30fa42174def87d210a26f6c44d085937ae1f4842c9bd309e413e81c58846014c0e24637813a377c68686369bbf0fcc6ef447987e6102c311861d08f20e841cd894e9bcf0dbc4a74de586e20dcc385470d8e1a1adc1b7871682b30f1c03a81588d531aa411286aa9bbf11745074d979b2e241418686f6945b28b46ef8afb09662bba6efc4b9096a2c52516ca6d14ee12c453f4a27883232fa511c13f1961285e0778036854b0fec1524381870232fa509c50d028209b2507c4b108f5209e1288826941b09e413d89d7815e11c4102496b883210a244cc8ff044e22623dac7b5134a283450982790a5609ec29c8277144625ac4eb82110412083451684c1141e285c2598cf9045e223406388b9044633d24b5c7b5134a2834509816f04f2058413d82770162289c6ef820b041e283c50b822f12d603d407487570e6a089412a8cf509161dba6efc0b114461ed44d28a0d142605bc13c852b02c214e413e8a2d098212cc4b580f501d21d543a181af0ed9289e05887b5134a2834509816f04f2058413e827712d603d407487650e9606bc39b49a584f209f40de47b5942605bc29581610a7209dc3da820d041e275c51689a514461304259896b01ea03a43be49a5944626943da820d13ae007c1078a2d040e283c50983f31bbd1ed64d28a1304f205840b4827b04ee285c5138de50422275c0a1811f0f661ed43db8225049633e424587c69bcb269450b8a27142609e4295816102d209ec29c82771bca275c0a1811f0f661edc11284c119f1379651689a5144e284c295853914461304259827904ee33e46f280c70e85289e0e38a269bcb09ec13b8823907a088c4114a27944e28346f1c27904fa352a6efc45d013a377c0fa85b50b62162c31980b9045211ea6efc2250446377a6f0cd0d0171377e05c8d0d08f506f602481bc9bbb05bc0b080fc9bb703b405c4dd98a5614e42634dd78a5614e42614dd588ba11ea6dec3711b79355e13884d30b3911be2378d569ba7134c2794dd180ba05f40944dcf82be17aa6e6c1650721326e0bb80a91935372e08c84e7071937262aa8dc78912130a6e2c55f0985370e03b8079002d19661db855f0cb1160e2c18288846b040c26982349b83157c6504dbf874a04a26dec0d109220d6269ac7af0eda094469a45bb8b7618620ffc1ff047d36560c08d949b7736ec62484b5190d36ee25884b91895338e3c38ce3121936e61cb872e922336e448883730f0536e61b6836f0f1502b624884ba815302b405481769b6f0e841d18395101136d619583629b3b043413081429b37366c6ce87169b370c5c6cd4db38a9213441cd8d449b6309e408681769b5f0eb41ee4d63810611046b14dad821a09026d5c19319dd35be0e084431add24ee185893a927b255c184893c892b112c042830481a7034c24a4da9848e06bc6994da7868e144a6d2c2371b420a1a6d1c18d19bf06bc12384d5020e337c11b8da18b8a17426aec049083607022d2c437048e06bc0e685a50b5216ac2ea81d7029e346a132c2651ab9367e0c68cde9b3b0c243834d3189aa34c26cdc30d1275366637d83111211365e18483170de1365608184d50732172e11b85cb025102fe05f80169b270cac1b34d91804e06aa6c7c4d109e5363606b821a9b170cac296838c9b130a6c14c838a892b125410c4d878a46149c6c2c38f1b07059c2f54d818b2a04a22e5c5930b9534d608184d31a6a04a26bfc167071d35f62b683e69af70cac6524d79832203fa6a6c1951a9935de0ca83d89ab309e46ac4d75833a0f626b9c2531ac135c62c785d3051135be21185ea9adb100c15e4d6b833a0f7a6b4c56307ad359e0ce8d509acb07a42184d63855a0c126b0c2870252357e2c985d688d711ac25441098212042c00b4d5d821a33a26adc49f0a7d3566270823f1aaf11ac29f4d558876075a6a9c4e5048135462ac83da9a9f040c12481289a5b095c6964d3784a234da6a6c56307b9352e20d81be9a93158c6594d478a9235161438d4389e6350631485d0877315641dc4d3f82da03d269ec4d5059a0dfa69dcc93044134e627383909a6f040c1d281810c22164402e81289a6b13cc2cac5950ca1)) (q (ReplayFast.packedGroup 6 0x2596293852f0a1d23de2aa84be90bb064c1454809891a13123d0c17f1a9d1e6e11282230f4d19ae22e81f48c430a8c1634097812e0fcc51783f514320104058896d02e2058c1a080f71442287c075834101620f240b1816b079619aa04bc96d0082287c075801b012e161c2b686208cd7083c24781450f45188623c840b0972285204bc0b9013e027404b8a1d08e2284204bc3cd0796025c04f83351439167e04f8dda8a6315dc2c3447f8162010223cc04107fa285450f84b90a6e14a42638171079a058c1e580b101da03e43358479013e027450e8ccd142111e60b88163016203e41fe8a1f142a03b429b8529098e12e41e487a7079a1e6c1e587a107c20f941e78cfd0c42388c1ca89cd159233241a089a7145e007c6f08a0e8827002c0364345992e15d2174c0270816167c0d442db809207020d2c3cb079e3322020c2e90a760b6c0208a05068227a41fa833913e60a4c4ec8509041610c421789dd089a10440d2845f1afa1022020c53b05d2010416d85290a6e13045028a0b13c212cc1f989d9068a05041098e2713e6116c1dd8431089a0fe623d8965080d0d1629885290792058c0b583cb077a01b4286804913ca0a2c1208cf885d3010416d853b0a520f240b1816b0a6e0f2c19d813f05d2387c1a1820d132a08241de806d13fe130470b828b09d2002c0248a1b19f22a845458a33150e116c23f82930346104c319859b07f20fec6698a8485d30b6c020813f0a6214a41e483cb077a0d14106851080830b6c02089a313a20ba41a189b485b714c429482db10ba389442e82db08f2084458c8b0709d6083454b447990ba0b6c29d85290a6e08442608479161a29d42598a7502e214dc1108a21115e085c1048a5288f3083429485370422130429d80cd02c614a41458211079611e44f6880912aa23dc12989f914c127b623c81630a520a2c10889ed14f928ae024806c93db0f244f6839911fa256412989f989662a624f6c1710a6e1fb440a822504421f4a42ec2db140911e61e483cb10ba1f1a170c0cd00dd0b6e02085310a52387c170820d08f226ec108851305b511e610685310a520b9417189c91556369c16d42e193f20b944f642db819a359403740418082387c29d8a0505b60fd41f98af315650b6e29d8041140a0b6c57182e1148a28ac1e583cf05b2104423c8ab3004237d414981a30b36117c1048a5888f30f2c29d8a2b0a520f2429b834706862c645838af9097e116c258847895e70d1c58c4ab988b611ea515c3fd14552176431839910b92a861068a9893ff0fd41f982111571010602089ff06860bc41738aa095db06342a982891972341a4ffc2e713d90bd601382f4808301044ff49d987fa2762020c2f30081286e50d84b3096229c250dcaff09722a024e6c3fd143518861fe8a188643188431a42f58116332a020c2f5158e010457989cd0a762c341f985290a6e0cfc56c84bf15da12c4564829107920f2c5818a21131e0684013840b0c3e18942b4857d0642379c01b4b03879a0f2c1e78943059a24ba579c019131d2b261fe8a20955f106c21542f585ea27fe4fc82ed13d90bd61a382f5158e27361758aaa85eb0d1c17682f5154126561e483cb0a120ef2153c02b07fe0a9a29dc53b155e2c4c1718ac88a7714ec4e682e71b7114ee1e583cf19922b241728b03132a14ec1a18af301d627fa6dccb13159126b600f812101790b6e1e683cb079e0b6c16c801107da0cd229dc53b135a032c4ff42e187960f3c029842305c126b60588cab0a772bcc4d6853b1c3e2b246dc848d1c470f241e58e2b059a388a715c3c9079e38aa6dcc9ad0a520f2429b83cf1b7114ee29d85290792115c717830906161e92717c3c9079e1e4c716c3150f2936e625f8db9059a38ae3c9836d0f2d36e61e483cb0f3a26b4294853715e612fc6dc4e299a8213ba713c3cd07963882712c2110a1d388e3ce8db986da1e823d4c48f0a251e8e6dc87a90f3a0e943d147a987320e7c3d44d5580ea355207ec17102c603f270dc5ff0bbd26b64d681e913852c4e70f8b1293870f241e683cf13861c2c18486fe93870c5c1e483cd079e0c3449549ad935a0f241e683cf13862756185892a93870c544d6c3c9079a0f3c4a383091259178e2a8828285d326b42f18e1f05d20d144e445e3938627344ea84b10bc5259630e86228bc70a3470d86250bc618bc4b249ad939a268c01183f5053e177c2b68e1b138612e44d64e218536333270fc3cb079e387620c82d89c370fd464a89a685d30ba417a89ba9c33095c12887649a8b15242688d449c2f098c6784db98e4e36e43944e158aba131a264c557099137961fa8dfc9a53056c694470d9bca1c32709c3f3141d38460ce8dc09ac314d422b4d1189620dd2653c11f194d343620d842e99eb106c2164adf89460fc216ec41905b92b6e21182de95130ff401381a894cf13742884a3b87fa3642509c27904ee284a51cc5710b9d281e0bf8d609403085c53c49ef8a16276a4f1c0eb006d276e20c842e8c83153c25d86410bb20a224c0c54f051120ce12b883290630f940fa44678ad216120d9c20b0412384c0d98e11140e119c53f8cf5133906ce1048e13141a09e4295853904ee11d470a81b314022b7c011809f08b629e41038a95098220c458741b38412384c0d989ab040e05840b489af028611d413c852b0a72) (ReplayFast.packedGroup 6 0x9140a981cb05022bfc41e428185020dcc43a88f50fd62c3445c42818e961ddc3b28b0d0e45072e122826304d623e40a98e67062a16520a9c8f3116a1f9c4398839020a135403081af0b950476293852f18a2143c1c981dd03d207941d785350f36175431685d10b4e175c2c985cf1cb210cc08e8153062a255c1b987410ed61d4c66f879e82a7170c13787c911921e842a880610396114442c882d095a0f0c579411d8a6a1e6c2e785c30bae17342c98e59050233cc3e481530f4204740308859105a0b9c26a837e8f431e840948105118d23264a688c910be36a444148ab98a222aa4abc95310ca233c4ab8cdf110d23e671b8e308b2b23e471a8e3b0b290a0629a828119f2174467985a70395380e2938d188fbb380c3e182470fb91c7e114871e9cdb0c544914c89991224726edc1af1aa922ae29785271bb51e6e72c82810a9e0a1a3afc79b115608a43af47338e661ce2735c18502fe1c92734c5510511228647783710ef12276450830f1139399646d88dd061e23522cac83b0fd239a42ca88b695f339943be8af911f5399673287709cd30e8c3f44e6791fe0c5447d4e6586e6236a731c8dd062a236a678ccf10fb6091c3e04e6181d62ed20e5c88510c2232c0d781ca8c63154422886311a35380e1298249105d33c6129824910591f263ed88050f8236a43e44ab390f206bc45f47299a062acc67841538a9e1ca411481529b3f05740b6809498a307a46b942819cb20a046288e0319f2367c68d895698a31f444558d9f04a6208c3a1428185020a242a88c509a0b094c12487348e5318542c983d50ed234143944e5f80c2073272ec84706e61ce2628c81104a62192626cc5105de0b946264c5198ae0b8c6284e5b852e0a541614e599c6e06140bf87289caf395c12582570fb5395e4668249101d28661cd8a18824f134c08181269cab1344082839f06f9049e09384f28fa31f44111872c9ba706140bf872c91571e6c4554d25873e363a3b6c76d04462232469c31512791f7e469824b04ae1f7a469c8150492234a50cc549049628646928dd29ca70c4446a402b805606aa728c0cd029118ee2a183730c75393e1da85129a570eb4695458d8b1a189a721c54f1c8537d61da84851a0124e618689388dbf357c72046db83f237d411f46a98dbe1aa411482270db51b7e37686b704461b7a6a7c5351a9e268a440c36f110121fe1b9837110fd1c36071870c9c9b0ab40184e4b82ba0882724c68f06121a22308c52f0a6a1842723c25702591c7e39182250e3d39163b282250ead390e2a188fc9bc337843c34e418a9e0a124a5c7e7116a094447e4799929638fc3cc87a49c7f0dcc1b889468f330db43cc4e3d80f60c0271dc54d0a9e23e23fec30b0ff922b603c80308ec31d84112877a913322b444c4e3991ba248c11487889c6f06340c081870e4538d647c81870ef538ce0058c930061338e3c38229123d24464888ce29c631de40bd87e69c5f1a5c347836d0d1523a647483150616239a715c047008a05da712c2070485388e063818e9c0707e470b8df582ca087a6f9c29b052a0d226f3c683061219fa6f2cbc905ca2f3a627c54306e60e841ea45958b2a0f524b2c3a5189e28922fdc5fb0bad121624289649bc30c3c3c04cfd876233f26edc48f0a2136fe06580fa82a705ec0a982849b7305741ee41538ba6175c2c7859302a536be0d68242956704540e045979566165a6d5cdab043d328e0b28ca2858b0cf41624dab82ca090a6d3c415085535f6086826103f208fa0a9c15301e135ce20a842c9a9f0aa466649a3888e268a100c201047d34f63e1825710cd34b6009806c9a0f088c4124cfd86622792239c52f0a6a0cb4243847283fb07f410e481f906a088c40f4cd385360a5c1b148239be6208a668c13500d933361968362998706641ef4b0d835e01846ca4611872205941b545958c2201842c88b0c824f1654093423389a608ca65cc3b31a55329e02e87b8992307e46544c858a4e14d425f4c4f99860f5258cc15b07192c4e1298c4e915b08a411188ac939b06444e6421983f2385a067c0cf04312c360c0824d19a10d6e248835a9607033c0784aff86e61cda57cc37311bd2bce26a859c95c7037c1104ac982ba328254bca9710ad185e0bf82570c2d182630485d0825b04146c08d8e825704ac0a6812c82a7054c0934ab38b7208624a5c9570f560dbc4a548e991f20c244744aab86de243a550c11904851c563c4892306e62472382c70506121c5254cc37310bd1cee39f836d0e752a5e1b9837110a5215e3a1886106de215a079c37101e51cce4258229106908e61128732838708e40e14a8b828201ba543cceb00692a162598c84815302a419a4467809201aa05dc467017529f61208dad022a01b2530c01d004e2a2452cc345006929160c88142946702743354a2f87e6380a512c1811b7d269e0c089a6899309e42644a1f87fa379250ec01f194d056613a81589433041c69e4a1181b60882507c2531a3908d61288234941706546d74a0584ce36aa4ffc17f1a5906de27281b68c5f0a3431749f9879632424f9c097144927b61fb829e8433124c10c49e5821e0e324eec5350a5e11cc68042b9805e0ae24ecc02d02ed27361e7807b02ed26d60c280f0934f0e641ea49a388860fc24cac52f0bd525b60c085531ae50e16028838505bd))) (q (q (ReplayFast.packedGroup 6 0xc0429a816d06d5138e17f83010a5e35fa1c5c389071614bc6c144df823234e21f2c61105fd0c8e26f84e307e10c7622085ea85bb01ec182429f878a0f0448640a58a6a0be41b5406780ce0a7c2b7831d07e6029419b86390962282430185ff0c4618d420583e51c250a960418016814b0a5418e82dd096228242fe85f106460a941a689bd0bea0a842f485ed10ee0ab415583f109be32f41c480a500a2005a43bc60519820e241c5852d02ca0d9a152c31d05ba28242fe856b054a17fc31a84b1052a21dc4e389b71bbe26a4172847113720a8420c83f1055e0aac3024877852a0a8416385e906660cc41958605055a268c65b80168c0b0f1c1e283c1125e23d449545e9878e0f0c51383b307ae149c2af8b9312690b7614a831d15d6270415082c70c720b945618a2700960b7419982ad002d15be033831d0ade17a450482f315d517a62b7831d0c0a15fc2f4833f05e626344fb8aeb011621da2b7c31d07260d0c19b856f011618e450485fd0c0a17c42bf832313e221de07580008c732b5422d83230be218cc5178a6e8beb15ac2f882a506462af22f4c2f30bd117b620b8419071117a65758ad7141217bc191456f9312263450483370bfa274c4c1447d84ae351a22cc41907e10a7e57b8999063a0f141e084b106ea019c2fe85f106462b84302833f140615fc00d80eb006e009c514406780ce116418e83f3053e15bc00e8998853f0bbc57083f3160a0cec5018023053e2bda22cc31d07e60bc417782e308b2267c1f9847d0bd20a7c56145e9804608244f5447d87e6293422e8ac30962282423d85ff0c6911661df89b912ba271c20c842d085e155c27484fb0bd2104c22c846988a614fa22cc45908d226f4191847d0bea18e22f4c55712ba0efc21f853f0806128c2f48305009a0ebc16f45e9878e0f141e082d9075624aa209c29907e1019e164806687670f1c1e183c5078224fc15489328577359c218406795620ecc4d98067057610b421783b9059f07a403742bb878e0f0c20883e9082e105420c841b153e28dc02182cf0bda17a41528a9b057634ac47c8903108a22f428b81af10ed0aee037841306060aea033c95f078e0f0c1df83c507821a3c48a8905108e24345548417082a106420d85170bd628dc559807b008a23e40334aa9885a10bc220855709b614fc24f8ade87670f0c1e08ae715fa2454173806105e62a7c3f98aa908320ecc2174afd95fa10641738a9e95fb2b9c21783b90786018417987f107562aa2573c3c30782211442382e705e62a7c5548419075610ba568c55d08ad2ade1a189fc94130f141e08d1093f3012c035429f878a0f04258829f1c360dd22b7c29f0ade0c8e22d83c3078a0c8a4e9c45b07860f142f88322863b0c7455b82f105c6274c58b8ad1133f1064025842d0c0307a4035431d8542267c4fc8a09063a2b9c1928afc86ef022c6364325878a0f040758377064a17be2f885fc863b267c14a89f914120f141e08ca71972274c19b8afd161603ac1728377162e2b443008419144e330402585ef06660cac18e4cb985e632e2653c44d162e329c65cc3371615329e1728cbb15a10c761e383c507820c7404380691aee329c4a34cb7808a012c2f542a5878e0f14152432587860f1404f83249447158c32249f9944627e45684a2394462adc1728cb693f332e44fc89d29973288c55b82f3196f0d0c58549f994462adc14a804b00da2c5c513841905420b74061833f13f210a4653cd63002d288e1718ad105e20bbc4e98a231615326e22f81f498db006401a45dd87fa009c2ee8ce5192e36425f9c27f03d5165e04d8099013a165a56dc05315b52e4e6e783d8961b06641ec4aff80be329a579c4a306d12b8e1d3839b100111b623684690a7d29c623184610a7d29b612a8286893329c45368176892f126424b83f0952f15841bd44bd89220dc425e4957876a0f5a25fc49b097d252e24d89078552190c0b6830486b703441b8835a8b5b0aa4163443b83d6021422585ad0a2d0dee133885c82b308a465b403b887609d41e185d30bae173c2fc81590b3a0dec1ac403989360da2000c03b000200e247cc2611b5923d62af83d691e7100c29f46758abe0f722d6cce703b114560c48286846f19d400b414f89a602da016c2b7057a00b42f5414d8a5e148c22b40bd891e145205bc247035e154421b80b703ae053c0aa8da4816f16b42d585c50b9e08dc0a68d1a800702f400180b69193395c4a548c78036381a455c54d1c8522862a58e3a83fb12840fe40cf844e033a449c49f19990f6e0cc83da90eb00744f6487389be33f242cc4db1971129e2538ae290af0a5c64d473b90ae2a5c39d484198620bc45b9482d8a9a0f5220ec41d05b1208e41182e705e231b2411cb8905c62e4a3f3c16507191f5e0ce80fe8fa3228447d459599e216523e4cde10f111ea63ee883a8f4309a43d4464988b619223cdc443197e38f23adc309120d1d4e112875a8e9700a40138bf28b2b16543f3437f86fe1f8c41a824d11611d0e72c88f88e3f208c39b411d8a4e14d46e3811c8b970c2c4204595916a093441c437f86fe094c124882886ff1ee412387d6823b36fc08e4281844e224a11cc82304721d0a0e5cb7305ce30e20a9c71f0fa1047670188ab091e09ac131824503d207740f28c510a5e149c2878393023a0ebc13588f904c6) (ReplayFast.packedGroup 6 0x17ac0b9836b0a7d0296052829f0be200e41e183c106720b1416140a5853e17c41e183c1014a0b1414f803901b2119416140d9878617c41e080a50d420a7c4d1830502da0bec01c82c315e60cf406c849e85f717c41e083c3014a1a8414f803905f615bc17f846513450bee1e080a50be20f0c14f82c585522452159c33d06cd029614f80a506560e2a052c29f014a059c17e8d8b05650296168829f007211640528463082502961df8039053e029422c82d108250296232838d02ca05a40528a70853f17c401c83c3078a0f0449f869f09da138c4a4848309b6268c6c282d107e217fc1e083c50be21a7c01c84e31292120c1e1893f09da136c4d18d8502ce0bec1c682c5053d138e2f883c50782147c4a384e909da0f0c49f803906321c2c03d861107160cf427146118be20f041e284ed0a3e18444a385f509d21a7c1e1893f00720efc16882f90852258453883f08c230f041e2894706321c2c03d84e9078624fc01c8e3d060a0b442978429093e2c1419e83a713ca200a2fac3c1078a111c18c890d0e160aac16e451f89d213b42f883c1078a1a7c1e1893f0a3e200c439810f0bea0fa421786448c0711041e083c502be17fe18282ab121917d619183f105a20e3a28fc4ed0be20f041e2851f0bea17f62fe83a7152117f608d84e903ce09b22fac3c1078a00e42f883c3127e13a424384ed0d3e372c690833d05a20fc46f8849e89db17c41e083c5078624fc1d783b11292200c276851f84b2214a276c0390be20f041e283c3127e0ebc1d884ed100625241c984750a3a055c28d84f10c9e164c6e8870b00f6147a276c5f1078a0f041e1893f0762200c1d7894900720e4c23a851d0a36251c18c84ed0e1619442ec83c5078207944ff88ee8be30f5c2f883a908fa0a122f8c5f1010e0f5c1c98ca1199e32cc0ae815f1a3e0ea423e85f48be30f5c01c83c306720ea41618d1905521bd22f6c197051516460b083dc8a3f110422b85eb0a12276a1c3c2f1139d0dae296835d00990ace0b9816d077e14fc1b5829705660c8a1b5c36b070e0bfa24fc49f1609138e2f584411b4e014224fc2ef1561116622382b30609036614c845880cf29c4232846102de0d9a028cacd05c62ac201cc03900a2019c06c8051007214941d48d9302ba0f621c4c5270a4a241a192c3eb05660eca152c3a907b103660288039078e0f1406c83a907ae0f642b1819d125a0c6437f40d981b2014401c83a908fa37cc1eb8d7707b2361c2b1815b02be0674168896b197a0c141e282a5063234bc48742a5878a1c3c36083a71609036602880390a4e019e1d483d680a3127c02880d900720a5403382a5055a0ccc198801713460b4c03f85ea854b0a541998331066e268c271830505a60a92033c05101b200e4033829515e20b1c4c98add064a0ab415589fd06460d0c1c5838d05a6044a028c0d90072019c1e383c5078224ac34d849f00a20cac16b82af06462bc44c98add07120c9455b4051893e0f1c1e0869b078a24ac06c803900ce0cac16b82b1055e0c8c578899315ba0c944fe8343071a0144089c113002d127e16480d885af0cac4498db506ca14b4251816501ba0fc416b839081b30f041e3890500720364195829e8767268c17f830505a205b457983f081b30f141e080d912190ad60b2816d132a0e4206cc0390586036429a852f05f237341b340d980720ecc0b685eb05a6036416182b5052e005a1d9c2c305660a5c01c83670a5a127c02685eb06070b441f8404d82ce0bec1c84039878201341e18039078a24fc1e3893305860ecc48a42c386ca0d8c0b685350609013623e804d050b0f141e18945199e23b46938ae30605013623e8ccf007214741e383c302a2146c026836719ba05741ec8dc107260edc16188e50ff61e4449a89370452095c6a182848587013401c836702ba32842b1852702da11f403385eb12d62c42026c47d199e149429a849b07ae34646598ca10726057c0cc82c30bd60132161c0390a4a32840ae8365052e06641eb839319663464251849b093e14d423e8ccf07860fc420c804d0552115c2f6404d878e0f0c0ab81510a3623943fd87010f2224d449b822904ae37446af828480730f0c1e2804d00720b0c23e89448587013466783c5078600e447680670a3e054416185631282349c40082570c610c0e1e283c31a4e200412b851d02a2351a161cccf078a0f0c47683d71a3232cc1c987091002095c16185910ba227fa161c1571ba100e6181804d00720aa41e383c3058624dc23ec55912ad0b0e1e38303009a00e415483c31a4e1fec66788e504ae0b0c0ce870102ae146c02e83a7140d0b0e1e382a90786349c3fd8ccf11ca14740a883d91aa20e4c23e8936807300e41ec8337058500e66938ccf078e0f0c0ab815102ba057c0ce819906d200e4292853507ae255c1828393126e239449a87910ff61c0412b82290dbe3742181c04d0be20a6c03383c707860f142fe85270ac617b44858903065a0c0c18282b307e2106458845fd809a333c1eb8d191966255c1c985f58786055c28d88d912361fc437a825700ba281a2f6c5ed122d17c60af8ca10ac617a61e383c30bd2240c03d85ed86321bd22f4c3c3122d01361e183c1122a0f041e183c712660f1449f829b0766353c17f830502da01ec02686430e220b7c29283190832115c4a6456f85fe)) (q (ReplayFast.packedGroup 6 0x126410b85390a5608442618afb03322a34299827904f609dc574851309d622bc44d888f045209243b18e230fa50bb60cc8a8d04f205840b4827d13ea0f04574814502460ecc51e81c5134a2b0417689be87671ed40b7827902e605840b4827b045e0ecc3e543c1833207b410983bf80420d0400441998f6a05bc0b9816102d2083c1068afb13ea126422e809d042e19ac2d88633145e2bba010c7b502de05cc0b08169051a2bd46f18a3d0782008401f83bf13ea0f0c527809d093206644c343c3877e0a741058a0d069d0efe1e08af51bc628f41068a8d038e0824527822f0f6a05bc13c817302c205a413d83be87832bd46f18a3d053a1ed40b7827902e614ac0b0816904f614e40d98a4f07822a3411783c3042212642618217145a22321e1caf51bc628f414e81b3149e0f04546822f0f6a05bc13c817302c205a413d89f5093203e410b875701d2261a1e0c29d15ea26fc107820d14260d4a1dfc81b0767085c24c43ab879a356a1c5c46f04090e1e0308a068463040c118436b86c20afa192c19102890c0e44c87aa85fb0bf43d2830b0f250bf61848e2c85f7059411f42f98a9204141cf8a068403138410042d7804e0b161fa8cca8587127426342b5830a35c2152c1a910450a7e1798b888143028464d42858b6e189a11cc2f118e907ee5d084b3174907d620c82de83e707cc5b482e316d507ce17882e7185505460a8871e83df0fd41fb8c8683530fbc21441a7893a087a0d2c1fb0435055e3da81a104fa09dc3398819034e15a2004c7b5034a292c556897b14c60ff40138217035616842d9800903e207cc04e845d13ce084455a40098012269451a87b5155a0ff40d28a4b14c6085c4bd8027035616842d981ef045e2a0c107866b156900263da8aad07fa06945258a63042e25ec01381ab0b46055c0d0827b136237ec6fc81a903de00241488671153a06bc6f48a3483df1ed455681a51496298c0f7809d13ce084455a84b307e601620d4c9b11bf237ec3da8aad07fa06945258a63042e25ec01381ab0b46068413c852b04f614e433c8009013a279c1088ab5098212cc44641a5834a298a0abc7b504f609f413b8a6302ae0694525821710da205c1238a83041a25ec531816f02c209ec13e89e701ea03a43a341a58f6a09e413d89d7036608245518df913ce0a4c04f801f12f606660d0802701d2335a0abca630f6a05bc13c816104f609f413b886b10de085c1118a4b0e92082407a415184fe08e2052c2f105de2e7a033c18503121aca02cc3fd042e102c30f8c970b6206ac00381f48087263c02c804100360294033853b08f206945638a2114ea0a440d080e9006e15d464b85690352010c0e88a3f1aba2c1a02cc04100360294033847f02ea058c4e48095011600d453a8cab0aea15ec074865b0d4e162432e80b500b215a208bc531006d036618a884e814b009c5104067813e02745298e2715b101460878195075a0512026c48107e100e60338039009a014405283d902b60cf408b40a580ce0ea4028c039009a0d0414f404d80ce333c026803908ea14741e383c302ae054428d83c5033224a4472829f00a224dc0528ca11b82149449a8393199e239423a8d27067232943fd8cdd056a0a12028c04d007214240288cc901b102960ca87fb033a1c041c9825700ba029214fc3c7009a0f0c0338ccf11ca00e423a851d02a2146c5868d7707ae1e443fd855f0ab224d416289368333019c16182a502b6066416b829f022d0b5e1d48066854b0a9403342c3809a0f1c03382d105921fba14fc32b00ce0a7c667804d007211d428e83c702a2146c1e288e312621e3c12b83a90c0a08a416142d1875a35da14fc55907560f5a08bc38d0a460f5a06cc3871561019e02683c707860f04499869b078a24ac06c8067055e0c8c158803906560b241a0838d0227045c08940d9878201341e3869b078a24ac1e182d7126502966c084f080cf01341e383c1120901360338525053e334c06c8325014a149c291832b0606013214fc3c507820a7c34f80d9014a019c17d8d8705a20fc42fa89470aae019c14f83c507820bec052869f01b2361c16883f10bea251c291803905f2180c08789e5019a0cf40a289ef093d0be6052803900ce0a7c1e283c105f61a7c06c8d8705a20fc42fa894705f2372c19e842f093d0bee1e2829f07821a7c06c80a500ce149c291803906820ce402682d107e2243415582c085f30f0414f80670aca23241e288030bfa2522162c22904ae0b0e7148e40853f036403385590ac6148c01c83a91b0e0f64168815b08520e3419e849e850b095c14f40d980ce0f0c16182f901b2156414285670a4a0b141c487850452236206cc06701b20f0c1e083c5071224fa17cc06707860f141e082f9127e0e2448a42f985f2019c2ac828485f3019c2ac83890ac6149c2f485eb12d629ea162c0d503322c3407c833b19b90b0e03382c307860f141e0893f0abe250a161c2c300ce149c1e183c1129e252c48a42c380ce0f0c2af838912310ad615a8229044a1d7215ac777044e225214fc4f11a823902052c4870071013617f804d0bd5019e01c85f1053e0294232846100ce15bc15480d9056a0d9a06cc3c307822452033c039014a119414f83bf00ce0be416140a5853e029416283bf01b10b1614d8299052e0f9206cc9a3064a0ecc19183f105a2) (q (ReplayFast.packedGroup 6 0xf3c05880eb01ee0bf216cc3cb079e0d5c16c85ef05ca0f3c1e5835705b20e4c17989bb03d217d22fec027012d17d60b1816b08fe10bc03785f184d605121abc2e50be210641f483ed079a0f3c17989bb06ae2aec15f800b0c010d5e0f483cd0796270c7078335157e0d5c56245f18bda17be1728ace8bdb0f2c1e78cc905e627421f7ce190e42092c391423f847e1b6c10f852307dd11a622a8468817f0f44469408380fe020c05f4585873e16122f4c15f19410d9619583648bc300bc4ec45b78ab61e822d9c083002d004e13080128b430cac6c983af1945161608286570c12185a207c4db0a2110361d483dd02ba364a1f0c40f07c21032200c01b13c5013620088f2801f003c0264323801e0c8a089c00f022515be0078cc68213003c0844497801e125a28fc00f1a7514760078df48a37003c7194519801e268a27bc00f13b913d60078dc2817f003c05f4449801e1122278c00f1a1513b60078d0089b3003c26c44eb801e324a06ec00f01b9005e007801687e3003c1f844e39a820d2a267c39912d9110e24d8e14802b060400a428983120a221eac54907a90dae201836a80cf063403341a581ae069216ac44305a902060078080899b1e6c16e415384fe054a263c17b0c75127e0418e4c890301ec2f54463873e35121ffc21d043614941f7c15d0515065e0cb8cee87cf122426243d5849614521c3c21716c50de622281d8869713dc28c84f4860f06bc21b85e108a108fe296852504b6127c11f42db891214b447b423b847e08ec21082da80e301c418343498aba1302193c52f0a250c4e2af84c6861f127411042f98a8e0f52166c25d10b90b0626784cd07cd0a962968512853704141ce8253070d0a660c28e68852f15645d942958a9a269a0d4cd151059049e0c38c4e819715941bd401383f2084a007c00f052a0a6c009834904220d2a009c0cb0026396c1898e488197396c06586950636198414b8299061e38f434440cb89da004e06581271ad6004c15241279cb60ed406581a900ae0e4c34a86990a3a049c1ff41a99cb606a2152c3b700d106a61d4868c824f05fc2a88e4681f3095c17c40d58bde0c9a065c0cb054a13b2065c0d505820a941aa829505360dbc72d8e2f0cca06a407c8509019503e6337818107261a641de854701f20de427181270162146a0d4c3ef077610ba07cc24504ae03e40d442c1852e0a6c16684f105d62e541ab8b8c854b035416082a4859b0a5414b829b18de0d5c63542a5876a0a92160ce5b075235ac189868d0a3a1a2433082cd00ba0a5c14c829b17160d5c5c742a5852a0a6415240d5852e13ac669829b06ca05742928ca109d60a5c669853505320a6c1b2816d060e0354231848105821a8c184869c85830a5414b837305821a3a28ec3b70cdd146e2468cfa89e30a5c14c829b18fa0d5c63c44ed9cb61a3a275ce5b0d15120633383090cd10ffe66781a885f7368411a40cb81960d3a11bc10d04750786284842e802b151c4b2400f802a003a0e0c1f9043a086c29682fa802b005400983ef053210b40f4806b07810056007829905c631fa007c295185a0a5472d8015001e004c1f783ff03c206a433b81e703ca08dc0e086950cc22ffc0d7867d04b6067c18d868e87ff396c00a800f00260a5411b83ff0cca03ec063820d09010ffe11182290cf60ffc34b4481962619ba1ffc3ef052a12746e48e15085631c2015c3ff00550eb6107821102910bde26081e38a5a14420d4c1e303520a5c14c8e3c8353379c0d486871ace078e0f081eb0cbe0c4c186867e8353078c34281a909d9078e0d4868305ee0a5c14c830f03c50bde18d865e8353120433683b7090219b41d6868107360654274829705320f746a6852703520bfc63d867f05ee3202240c4f109d212040d4831309d619fa278c4e9090206a4276c297053211946f344eb861a0c2c32f8d6b0d09120608d8295053234b44114313852e0a6423241e39c7a19fa0f0c31303c2120433f81e306161a12271c299053619f426f868c893f056c145431383b60c4a231c49b19a50c4e0ef865f090219fc1898684875b0eb423140d5852e0a6c06a836487b715641ed448188960a5c14c8085060d11be0b2815d0289119622082fe88c7043c6c441a783f2069a0c9c19304ce0512230c50309f614fa22cc2eb1595105620a84170a7d10a617782f3170d107e12986c4882714d429384c685ab01fc16a43e5950a320a1e3ca990e810f162ad8a66847308e45d043c3861a239a0fbc45d03ed0f0617182f117210b5616a85ea80b3117402c43bf85520b721d9c3fd1bf90e0e0138a1685db2bfc36542df883e0e0c16f419980a6108c0e0415782060944094412d873e04b207cc5610bd900860cc8a4f004208244fa4021804206645278a0d0162082c1a640218332293c01082071519008657a83bf00420ecc0cc8a4f04f209ec217843107da08140f48e0e80430bb412283bf0332293c5068ad3004200240b781730a5605840b4827b0a7209dc4df8af5068627d40a1809f003e047c50e85851bc6126426180f9147a054c0e3803f02ad0bb6010800906820bb41d9c52b04f214e413b83bb098628b467c42ed85da09e413d827707662224127881c876709e413d824b04aa206a176c27904f609dc44d888f048e20920ccc02100120bb41a187b502c205a40b7817305da) (ReplayFast.packedGroup 6 0x2b6c28b412d8a8604b23aec77506da1df21b2c36512211d46036865106751d2609d813301f919c613d80a71b19190e29a867081570c2442840a7814e02aa2afc7dd0c861ea21e3c3c708610b0e2af82c28e8f09ec24e83ca882310440cc46b78c020c643cc4667876e394231fc6b71069165e13d8666892b081c10d4411892a327a1e3c501079610b21b5c4a10a3d08f61e38864840707e411e4023804610420c0c1810c7d035e06b8202805f00bc1b5427384e6165a390cc2d05c630ca38fc30d062e366c3c9837112551c465b682e718651c3e363883c8e1731c41788b9a8e130b8c61c438f87220cdc1c746ff924e1e3411488e08d2b1a5437f82f316d118263af86088e03227c3c3822311b502ae05580fc8dff1a5461746e196de0b9c61a447388e613b233bc0dd06cd13c627686768757155c27884d907551b7e39f8861045220e2332c66502c51b6e24b8dc88d97019400b46c78f8a095c43446c1849220ca35ec0c1002d1ade42682570f711a160a685108507153c141410982121a12357ce5d1095121624284ec8d47213441a87b901f22112007c43f001d1a861f985dc8c73178433f8191148a18e40b84095833a025234fc16500aa13aa10fc065043d08ee0fc823a8d3b109c22a8497098213e41e7421f84f613ac00b80fd0156087a34dc2e718b11a6600582be8d2f32746ea469585de0bc45b7468f8a5614f422b468d8a4a3582121c26d03f2090a345c5e1021a19fa342c11104d906360c68d1688430ac400b41bf884206fa340c6810d0a1f5412787ec8d13309c0e38bfc8d0f081c2734685848e09543f0468387de1cba340c25304b2093445d467f8cfe238412788b08cff095412388c48cfb19e43c58759044a1dc233dc4fd082e10ba33cc891044608a4451465d8f1a1dc439280f90f09196e32e865a83873894136404f809e070a33bc42507e119ce3a8887f110918d63068634818b031400b46718a5a19c22b7c0650add19c621284a089cf139c55040e18276038221ec2070222090a19dc33b00d9003e21e800f1909194600586508cdf2e642598b9c8cdb03ac59d450789fe141a334c4270aae13f4333c4a102c5138620b84e107e119961d584a307e119862ef8900868b0d1401b4609912e182447d465f830e1aaa306c60d165203b45a543e59b760f9232ecb55163603b459045078a0e058a32dcb55163912965b684b116e102d605a85310001128625284a107e1180638686008caf0c5432b40e19c1e01ac070833a8caf0c5c382465180220382327c4fd0a0a058a304c2270ef1181630480ef0c0911fe017847e8c871fa412688b68c6718cc3218c67096a316a321c4b30972317a26bc42f09ae0fc2260c497098118ee030805f0d7d18e606084f48c6b2f0c59d80eb188918ce6148c2509623082317c6e1049e1bba02cc4b307e6016230bc5130a5a101426c43c987960f2421743cd848213941e6461185b617f22f9cd030be610ba05fc4b1017d177e44d82270efd107e20f85de8c1b03bc0748bd88c132c9c0768b3e8c0b03a45e64603966e39846104047808e334222ec45d18b917f624585550a2117d60b3815f028917be2968523098117862f785e10fc517be12a82530ff1107e12a841e8bbf1af412c86ee893321d425884990bbd178612c88e08bbb009c1fe8dfe8b1b21c43a6822910f915ce19d806a8acf125c70a453f8126024407e453b8d921b1c11286d2860722643b083028a6f23ac11188a48a5314a45dd8337177d14a61a1833f187d0f4e1e989c48993394c3734111822a044400b44998ada0f8223fc3611ad911ee27a809488f3057c69f446d81162d1211fc1f904b608fa234c08103b111861f98c9488bb319422e84610c4a189c2be8573184e2d0c077822b17de009c10b8401181608245e94461984e11742308c6907e6102c1fe8bee88c31174108820b17a6302c07684610b7e15f45a1801b07062fba230c22b042e2fba22ec4b9184d036618580d8882b0fdc68944118c1a33644f643f98ace3462020c0410bc10136020804c879f010423443cb808210521e4c04108c10e2e020838a867701047154321808211b20bbc041099105d6020885682e301046d8416b80823562051c0410145058e020853e81fb01040bb40a9808211b405440f78a2e35ba05fc3f3064211ea04bc1991a41010e05f893a808301040b5817501fa05c40b1804314d212644bb801b0bde027c05c85870aee10040138a148087025c07e8a8101ee010c0ba817102c605ac19d8e27066e2784524849914ca17bc19cc3f71a1d03f604b853b143603f404b85370a5213041e48041067203a43d383cf06121e5a19cc9f30a76025c4d083f308f201040d0811707960a4c22d8a2f07f218cc2cd84111bda266a08bc45d042e28cc64e8a2e812f14ec07b80430672010423f80970682180c53285f512fa2a94076859f0bfa045a04bc09701ee010c19c817502e2058c0b5858d0bfa18bc2f285dd0afe100424c458d804625dc4c2898b143e16342cf43cd84020fc21e5c3cd079625cc71089848c0703dc0218341154d180635986af06da1ada2ffc5dd0c5d17d62fa8023003a25a22fac9e9003625f22f7c0eb01da25da2f6c48f0699064e066819286af07a46cb42d987da10b207bc2d905ca03da16cce1f0bd903de16c8ac512fe01040b883c902c6))))) (q (q (q (ReplayFast.packedGroup 6 0x296451d476187fa06aa3a9ca8708151c6e0e38a4281fb13d407e47138a4e14bc2884043808624f2383cc2318122fb4631805918c11bb66078c7718ea2fc402c8c30849320dc3dd824910551bae3fe880a8dc71fd418a87f283df07bc63a83f318ed03fe07f81e90b651b1e363825504a620522c8c4311bd61642055c0d90156217a1e5c067079519de033867703061baa33bc06707961de2339c76117050cbe008832f0ced197e037813d0ae518e66f582d91ae612a432743cb8316197a1c8c3cb0721160e190879289471d4c3b9446d991e11b21cdc4a31b6e203c1cd8804811f06242c1808e8a6f1c4c376871b0dc628643834349892e0d22140c2810a6d128e1d1867286c7128c1b1433387620cca1e2c54914d906e603e81b884bf097c1e24499848a18e210fc191043d0e5e24c880d102a0e5c40344e189c236b2330c66102a50a0611482808bc305940b685e08ebf0c9c6d34123824204940918b508d7b08840b681d888db11b435e449989320e941cc895482432ed4611812116cd1d6e66787548e53106c3948d4a8caf1d7c3e544d99bd610c426c86570ab2393a32bc42d083210c46b9865719ea35cc1b387ab03d5195e677815f0cad1d563aa8315062e1b423aac6cf0632217a3a7c4b308c10e76406839d129d127e06d849e8e8f0e8c1ca88068e171384120470989420882382c7ef18651c0e354805d02a51ba61738b588ce70e9c3394363855e0d8a34ecb3d01162dea34ac04d058d11b60858054888f11b45c243018bd60c0422382bc815f11c4057807e8a330d9c03fc07f0a3217aa2c2c31f0b091a162928ac88647156426c8e4e8227044c191446b880611aa061c137018519ce1ce89508bcf19cc34285e70ea91a16339887f1101195e2f583668c8b000c01b4499893225622fdcc8b06320c5437b45e786da0dcc3a745b399120c543ad43678cae0d9a20ec16702be050a1c5c8dd124a095c3fa43678dd21c0c185870480ff01fc2d941f5860a01fc0fa43278a4e0c9a175c0a707150a9629282a4827310741b3413198260bac5b240fd827204c407e45e180aa03722c8c4d90a25139637e8319124913062fd835a88f3149429685350cc900ae2f3802a883b14b429a85390cc90e4602683f084071394101432386460e42204c5570d090d3e01383fd08110c4625a84b91745020e041847882d705ac3d440a59b7e02920f9c4e70332137a052c0a5083a0c441a781f3087b083c262434f8ac6109c260869d03c216420f9c3110ac610740f481f3014a0b240cf865900de10bc20c8747069e17841768b7705c62de220ec0a503e60c440f382c9083a10bc32284170836352421e867d0d07036c24a441d85920294229831103ce07cc2b18427083a19f2322c2c90622079c0f981e90e661c2c33e805f038219fc6a4806f0e1110762cb84a109f636e41104385844e2222052c3110fbe158c22b8645014a208c1d4841c83e71a0c18881e90fbe07cc34a8419070a0b240f381df033210bc1dc850d05da33a41bf8b668d3319fc41a88290496213231fc2d50d3118ee2f0863e85db18ec17644f7840e13da3efc31103d23524037431190120c423d9cba10edf2e945af805916c51b96007845681c301ac00580e089931d14683883e88531c7411187b28783218c47e824711990d3e40f873886230b2437281e70e66079c188845508a61b94164834f03d2132433e827b08521c2c02f8b87172e0f041e4841909411d6667188da8e171b9c28fc6fb04521ab2264c2c90622114c0f484c882a7054c3e68723044e1faa188c311069e1c2a188c6e50592079c33e81e90d1a147c18886ef888232da372c34f0dca30b41788b6c8dcb0d3c0f489f90e4113260358cb71b2d0c462648ce31b3208a418886ac8993132446d469f843a086c250816d08321a7a364c2ad05aa005a330c25904a6198233cc6c90da608a4353443d887a09b2317c62f04aa1bbc12386e4825f1aa418b86088187030c0978041002d0cce19989e489330e7c4a7434f90120b240f386790eb20b240f38af903d21264106834f0a1a348a1a7c24500ce24443ef876f041e0d4c1a783930656351448a8373123112663ac81e90592079c3578af91222115422987f1084e1f7c3fc891f091e113424c8247117e28b426e86648ff30dcc18b86fa8fe30b240f481e70d5e2be422687df0ede095424c82110c051f7e35683170f0d1dbe493837312411d660f386830592202433cc91115f2129c33c470996ee2e045ae85ff163d1a0e0f4884113f20fba33cc6790eb208943c5440999da102224ccc29184a307c24c8b368907120c1f843ef8e1230c2128c8c907de0dcc12843ef87de1a0c3bf82490edd09463ef82508fdf30dc2588c3a8fd332cc03747e18a1210c23eec5590861104e2098ad0837306e40ec47d59a6e060215bc4a7056e0ae420182208f97112c3d5447f843a11fc10d47ab810a07623d4cd5307e10c4618887808f4307a4170479b84aa091c3b7479382c60134254479189420872344c68916e514c60538204800714c400144a5894a2dd23c7c519090115962b2885c85ff146417f476185e23152128c76111720944480429f862a0e8449240a5814a0a7a374c31912710f0e1e1831706121ba21e1c3c30dd51c7e38f8600853f0a7c63947758892076234dc69b17011d863ef87ea8ebf) (ReplayFast.packedGroup 6 0x33e439d860100be26ba070c08b0d4102a60f4806f077602a40b481610f4217c2064c2bf058d02a622981e900de0eec05482a10f42123c1a940a9859207a403783bb0aae01ac4cf804510b204dc2b9813b01520384064818f0a160d3209dc3bb084e0eac23c83630c9e0cfc23740e183d204dc2b9806f07760384170846e826f07a4037899f10b2109c1dd8e0f0aae057409b813b02620fac67b83350bd903860f4806f0cd20382098c4830261094631786d481b7036c10d42479196089c445413f841a0c8c197824700120fdc09f87a1042209e413b8dd71c02021c128899112f20ca44ba432f848e002410887b514fe2c542ff899c8647015c12381b3001208443da82ef1612294453980591601094670487b4848f08446eb87a1042214cc13c852b02d209dc7008343041a36fc5d98513067e03340108a2d071a09441cb8a8e840b1a3c70041f58b8228ea02ac0550d9e0c243664055861a0c5c427400d843e34a402a819b06ba0ed4152821f03d237ac16c8591085a33d419181f50ab610646a98c991ca20b1c0f482bf1b3e091c110800d0c66081425c405583360d7419382a5043e07a41df85a11c3a33d42f0832f09ea0da402a842086bb087c0cd81e909fa141466282c705b20e441c4835d041a0d321c4c21f1b3e33141f381e9040e086c31c421f843e09ac27e819b0b6e141468c8dbf0e8607a416c81f5048a015c1f388e909de153c021421f833610a429181dd1aba15040498cef03360e2423e8091054a12bc10980571b7e07a416c81f514fa14c4508821f0e861fdc277c0ab1a2e23a2257c09319de066c1c4847d076a0c9c15281e90412033410e8d031962120425785a1048e135e31984b984921c1a257c0931b7e1d42214c1e90b210ed62f7814a8693182418a8302860f36fc0f482fd11d208a402141f583d21fc20cdc3b50776143428184fb03d20b640f4842d08321e3c67a8deb098a066c0fa8247079a29f469441f58c66010a09cc13902de19920cdc19b051506d601c854b086e093c26981f5095e0c1a060c0c1036a07e429a852f1b5507d6269854b1aae18ac3238451096613ba0bcc3f1089206e2096c80903ea158c6508161025a109c27d84530cc904b60f4856319660bb466783a90f56158c65983a9199e32840bc81e905da18ec096854f1a2e1a8a096c8e111b204b43f141f58ac632840bc8cb31986333c0f4847d0752210c31d87ab0cba0dc448589131b66235a0d1c1f51c3904c60928513085d049620b84d6818300440da84688133047c01d400181de0002031c49d11ed00ce60e8063042600cc5b282e100662d94031821317c62cd460d809918220d0c4cf8c1705ca304a04cc027010e0b12031cb350bb600cc5b28c0701d2267c6df806308620b64135850500de1e3c68c82fc80c700cc5b285db180e03a400d81e900de046c322802717c5013e545850d1ac900ce603804f17f600cc0e38c0d0bb62cd40748063089a022c60d80010afe189c1f084b91829018e59a8c0701d22f8c060857b0b1232b44d68c168067301c1a48033166a306c5f180630bb602640f581d11512168c2be80c18116231a04cc2690861018e02b834901323044019804f181a084c1a18c170ebe049401d80c108d207ac5028062813332ec0984063869210c2019c349009e2fec6038a5d14b607940ee8b3517c6009c04c8c0d006603bc60a4033803236fc043803f0e6e00cc2bc858100c617cc6824099804e00646df8087007e068c12285db01d2231c33187410e6e1cc42ba857903a615a42c080990136018c0bf8a391a390d261a4804f00ae1a7a1a4c1e708520d2420c82e7182510a60f48c07085214ea027c41b0bd21884606841b009e352c70b842e8c43106c12285e90e5210ba2f4c1df085910a60458b34881b155c22b41e38a4a078a1fcc77503d50e2629585330a250c4e24b8312807700ec6df871c8533109c384403b80761032144c18506e21244114864080770a2401d86ba85130e243de81e9033a38441fc8d510f8a1edc21883710452311201dc2990f620e243de80d1030610a46b483df199e11f41d4815f0f6e1f1c3df854910121f141b8849104520a242e9803b0bf21eec1ad82a30c9510a618c87c285330e243de81db0f6e1ee421485e903be1f0c14c85d30bf218841ad45e990121f12214c1db0f6e038c114842905861f121c4c5e90f86158c68c86bb0f721f041c4830d0f7517a63e087b907120c2c3dd438985520e242f483048f8310343e487bb0a4e346418686ba881b10343e047c98a4e1f2468c86ba8f931104225808717e6333c3db440d862a0c5c3e181e90d7506a648e8aed11b903c61b98187035203c217dc2fb13fd0f766df81e90f923994111889d1b7e07a43e48223113d051e1d4832b081a0f742968b1881fb06440a380c101f9091e2af830b048d1fde2af83150b290aee0f482ba8fe310b420c878e8fdf0b1c15047eb809235ba3f2c309048d1f7e12988e88fb3212418a88468e1737bc557870a8f530ac43d446c78d8e240412c87ea876f0edc23747ab8fee237c48c80f9124d1d2e46e87f5122e03e449245ad9b7e07a435780ab0b5a1cea3a3c74b1995025e04b84e6873b34f441d42498e8e0e72123c2490f561f6412387e48f57093412988b28f53037445647879b7e07a43c483150f0d1de6413883e8ee7)) (q (ReplayFast.packedGroup 6 0x2f0c4cf8bb882c714040b141bb826e343208ac161022a08041f881bb1aa50cee72282290709087e3b688b8817b0ce41358a05077602f42478e51019a084c2fa834d08e2087c23383f8867309ac1dd813701790b6e2aa848905b6087c2874335875235a211dcd9d04c208ea198c137090a04dc206432f81da19b2196c46d0291063e048818e86531f443ae836f06e623c20fac42503e900e601c8d56864f00e42cc4321807215c2175c0390a410b5e01c861a85ab00e42ce42c588be33520b9c10f032503266df873e801f12342ae81e902e60a84035860b097e38340078cb7019105ce22981e902e632dc035417380de0b2432c8d96828f051c292852302e50ad602f803a827704ec65d42b387622792146c14d195d0a1618f8e548503312c5e18c051676312431b8c4484f70bc45af40098012273207ec00901f909e600482ea84ef00243c940a78012029a0c7c009031d09ce0048748845f00241e3420580120eaa0fac0090cc907c6004850683c3002419d41d380120f220d9c0090a7d01060048040809b002402641b180120f3a0bac00902e9028e00480a282c700240b14105820a133a0b9cd9306561f9a061c009018505be0f684750162084a0b0c68100761b043bc414386ae16ca09fc17b160501fe24d8d92805f2f4c593813f16a6050c4cf82a11bca002416382d5055601bc70783bb1c0a10c46f8807f08aa0494017839082872ed45e3801d027e2d4c5e882ef05c62f3c5e4841903c20e040098bcb0966192209fcbd11752009c5da8019011600d42ba857f192e189c51d874f042e004c1058bae822f30040e38ba481eb12cc0094099856a26d201fc1171ac900260b78161007e04fc07a80991bb2050c00441698502128c3cb414384f609dc010c609025e0c540f48302801300fc3da816f02c204fc07a8dd90132002429e81730a7229dc4ba89df14f2267c2f5802101d60c8419382b314fd045e247821e807f331401f809904f609dc4d58dd91b7e04ba01fccc51c02045c00c8cc50f6a009c04c8039034209ec13b844d011600d410285750afe378c64b86271bb236fc15386a914ee28c407085dd14762a241f0803f03a629fc1f18569042209cc4ef413b826e276a08bccc5013209ec13b8ddd1bb204bc4ba40998a560584650400980122644004809912ea08344b387b5041e081c4ce811712e1002605280091c02015c6624009813202947008009036604ec4e58a5514ee04fc10789fb162a03a419c413b810e1ed4013801d038a00d42ba857f192e179451d87b5041e08340a1813b14fd050e20a84b313bd026604c80090f6a09e413d82771bc6029470080871b7e050c0b4899112f225d44b783f507fa071c0d9896312e204fc10b822f12ce22243ab809d045207c4142840a82d3002404c80a51c02021c6df81431bc60a343da81a1003a009c0b48a771462297c53081c7036200d40d989ab0aea291c09f8df70ad105a600480991bc6029470080871b7e1ed40138143058a2a4c52081c70366272c09f8168838b009c00e83f507fa1d4a0b4c7b504f209ec54981c51481050e6f187b504f209ec13b814302d22a4c5208a7702a2375c108820b038b27ec52a80e9042e08bc3ab416985ae1ed20a1c7b504f209ec13b897912ea25bc0a88dd7041625c410b822f103502660b0816904f609dc58780a51c02021c6df81c5065225e44ba815103ea375c02b8211028602644b341f59b7e00240d981f4865336fc04387b507fa00241fa827b04ee007401380350afe189c20584ab02a229e20fac7b507fa0fd413d8277132e29e41948151095607d20e2c0090f6a07140d989970652007413ec0270ee5071613c827d152a1c6c0e2845886531ed45008a56864f1c7c0f482fc8643009c20084b106410c8e01384b118da0c86675846085270a4c04f80ba85b30db441642d5808e14fc32f402396522ccc5a78023168d0aae0f4819b086102ae05581e900a9066e284819a854f19dc1e883ca837311140dc424983d233d20d5c68b0931063e0c8856e805700ac153417789a21bd2091c6eb062a0c243ff4121824604845b7811f177d04e60d7824d1b29019e06e8aaa80272f7c009806719762f52033c0670dd102a61d98ceb0705019e009813917bd004e5ef817716b207a422a8bdd03ce2f1405282a100de01ac0548dbf1966131421782d51b3604bc02a83c3096e004c11480670f36345a0bbcbdd165600640f4844d01162eb401383fd006a15d42bf8c970c4e06ac1f081e7042a12ac5e280fb0d5104ee10b80328273267c21882d9043e11f47078518826f02a4098c2a1014902a616480a9084e155c09b834706861b6c1068209026239442ab851309ba136c0f383271ad2185c15584d70fca165209bc48f084e155c09b8453027228b41908177031e0fc209ccdbf026e0cdc229847d084e07a436d80a90aae04e41f8813b031f0abc163413b866e05dc09d802082ef0fc424781771c42084c27e869482ef0fc426d8694827711f436d848f1b7e1cec300805f0276136c2cb82c70cb61e4c1e987a68277388419a8213002209ac27e836b058e09244e285828273109c2ab81e907d60c84196833102620084135873b0c02092402f89c4826f123c6df80a9069a14340f38213077613ec286847d084e07a436d855708a604e42cb82c708d60f3c0bb8a2d0042) (q (ReplayFast.packedGroup 6 0x49c30986190bb2056441d837b0a4617e46de831f0565011e41d80ad10aa36fc3a0836f19e6011c05a40b9999e217a056c0ad017102c60f2883a815b02c43ec80ad0163349c01d817b01a6219c058883b073a031c4108223019e217c23180ca819f0e9405a40c781a6219c01d80b1107627fc2eb85cd01be033c432807f018d033e0698867007602c441d89ff0bae1854263822910be051c652858510b5032e0a3885a818f3294142885a8163333c069886710be00ec08f8865098e183c2e186130c7a16e42c780e3047a151c065882101c2033c2498227016207b425d84750426031c0f286d08197032c654411f893612342b084c281a7034c2458555097d034e069847d10bd034e43280d300750386113813e81a7034c41080e10c1e186430385d902b220ec11f815f105e216c08184d507320df418f8ca481c30dcc14a8d7b10b5034e11383730079032e0f681f9046a20ba063c7d504b620ba05acaed016a21541b780b8816b02d442440b99b7e1d0205ac3d1015b0b1c15480aa8143034c2dd82d8813b018c28940479076157c1ce80470432208411283e710c9011e0b2804719b61d02023c229044621940d38820808b01142598b4d01d22f6a022c01301d22d3a01bc0b1048a014201ac3e90c7d007e1b680ad19fe0b6200dc79d0446229a002cdbb07ca00f2001cb85000a2df2000c0470002000c007844d1646007c5ab8b5f01d2006c0138037069e15d41f98c97174a1d841058386803f0844104876e800f2d7402c8b608007003c5d04001808e011405281e703d2104c0008003000e0064013808b006a15d464b8a3b042a02d2003c09d001e113400380b901422d3c594820b067a007c08f8b331692085c16240a1805e2d1400f820b067a2cc459e8217014216d42c5859f167d02e61088b4e800f0ff425983f3080e187c00380b904122cca05cc3f3080e188c30e8ab916922d0c05c833702910276226820d041e081c04e8b4f07fa113425983f3080e187c0038b32813b0064013808b01c2004c019809d0069000e0f38045008e0004209868d03d22d34045800318ca08341038bdb1832231c04ec09d042e0802001c00317b6082410e853b0d52031c20f400381d2047c00188c6816b36fc354400197ee00045fc8b2d041e082c108801901162fbc5f08bab023e027407480b4800311342598b2d01160f84312857d00022fd2023c1df014a011c00780cb041e08441a083ad024200ec34481990395032e5f48c4b089a31240708b3a808f003c5b94045814a123c1468337081a13dc204400f859e0ce40f4806b008a012c233800f059e032c02b804708aa37c418e81250fd223e46df82a71b3622ac0ca404783d201ac025814d08ce011c2b18541059e23e4022831d01960b8402b80fb03d20a9c0ca404783d2119c167814d11f201ac022804b063a383400780cb08ae10fc05284f105421fa424382c7057e11cc10380471b360f0c06a8632801f157400786e48343083410780128327142c1ae40e1803203820b1c1f9043903f607e8a4480830f440c981e900820e8c371404183260f440a1804105ba07a408e829e8083058c1e881430326043c0c8804103ae136c19981a083af064c0f4829e83431b2c6bc419387a20e4c2fd8331062e0e8437e4163862e0c541ca86f503d2245a02ec05d0da60184361415f89b60ebc2db413d9962367a085c3a9173d039624d85a0817703ac05f40498022012423440a98312060c3bd4005800a2c7c0178b6717020fcc00d80a916b900165b3820916c22c7c0028b5c800f16c464b82170cd6001c3b0400581de12d410b822b0b7a16fc2d8857d000a0e0a057c3270b5e075a04dc2290bbd023627c816280bb017415a40899b7e07a41a440638a1204dc286819b09b10156036865103c1013e218849d045e018a01ecb39188600f45f3404780aa1bbc3aa403d8646311414882cb004e068419a804f008e021c044808d0e420b8405f804f14d60a84035806f004a202401e810b0236191405d829301ca026c04e8c3d0642300c19b85cf015e064c6cd89810785013e00d80bf007e0b82023c323188a0cd41658027006a15d464b8761151208540e88d5d05ca1c84620803f05c20bc4035834100de013c02383bb027a114c22a80450426057c13c433586460b2c3884323986604ec6224273860605a61858168828f0ea40a3425191aa0c3437341958786065402a41d380ca13ac13941959a2e035612a80d482bf36b46a9842f029903561288317078102e6363870e804b0c8c09b8ccf05760b1c16483231ad20f7c0af84530ac6074c201852d032a01bc0ad8343089a0f4468689db063a0cdc0e183cd066a0d044048161005e18cc29b84470d3a027c012833a813f007c00d8b1e804b00bc04f845b01aa0d5415f80250172161c2b6857707c210045a040b9805e027c05c859f0c05035606a83748677317c5f58c5b16fa038459f432386760c8c65687dd07ad0cee21885590a120f5a191c2bb09b10bc621887e10a1a136210fc33b043d07c60f8834c85c7190c10e42018aea325c2d888311b2102fe1718b5104022edc5e08bc3133e2ee45d383fd05e2004c172852908b602fc5de42f185c62d445e18201176e267c5dc834105ca2efa171cb251782022c5d382e306462ef2171c201176e004c1a082f3177d08061788b5105c6) (ReplayFast.packedGroup 6 0x2c40168039042a1dc43f1817b116206bc081807303da08c42e385c90bf216bc0ea8d550056129c1ad88d680e706bc65480db11ae034403a88d5015e01cc373811d05ba0af4201821c815f09d4057407584ea01d46ed85af064d02c605086ff009a07e470b80db02210286007800b0e6602942a5858d086e09d4050804d09d206d401c8771116232440fc8d7d11ae1f8c31d849106e2034405888d909a20e7c32a82d681631ccc052849103e6139c18f81ad06b217dc2d38e5e8143002c026852d1b7e058c05040a58072237a007c00f1c7102862c682750e66132c007804d014200b40528071045210dc2a588b1035e06d437f84db11b234cc2e282d70922129c46b40a591be248c43e80b7118502863b88789016e1d9a016c37f017a19fa005c04d03fa00b4224800b06d500c600b820901b500b602681b9088a0fa40d284a7002e13ac040803101e600b204bc2090f2101f634180168017013406081a508d2339c0dc807d001607f425384a102f2101418082b6801f02840078039012d02860f480390dcd003e661800f03d200e40508a2304a1028601c81e90dce0c5c3ac4097862e236a01ccdbf00721d640508229012e07a473640a180721e1c01c8759012f0c5c28f403984de01340508dbf016208a42a7878d012e1ab406287670496134c1ea85cf0b8602943a684a701721e0c0f6849101be32d411980390e4a1e140d684331416149435e40a58b5601340528789086e0b5424884a70f05029605287811bb61cca062c04d03f202e610d86850439025e114878d009a07a40ce81dd0f12163421b80b90ece32440fc87830e66124412a80971cd60434066823a812f153c114826f050e18c42e785d109660b54314834b09a20e4c04b8784817308a40f4878903ba16340a78732816336fc050892701621bec0f481dd1246163418589090172230c0a7884a817301ec02681dd0f16061464881f901b61ccc1808255033236cc2738918816336fc3c58319061a01c448480a5801e288a050c0a107b6359c28f40a181420f6c18c8e388143003c28e840c81070e9c085404d9b7e19f2001c00f00060b1a007c04d0142159c22980030286003c041830502da02e41b240838006114c0268143060a05b40508567007a020c0f3867d053210ba050c0030162050a026c80908aa194c6b481e900c632840ad8cb300de079c31d804d082e106c09682ed007a2df4121867c809b35a4031842e806b05f40c487e2804b05dc37e400f800611040d18464800704dc09880250006003c02681e9059210bc4ed8035063a01ac20e8343191d00960988df1009a000c2b2800f004a07a415f8e0d014a34344048e5109c20d0406a812e8007114c007804d03d201bc09b8df11c0a028415f81e71a1a10bc0928455101236fc13b80db040608241058161015a18cc6708002814304c409b8df103d201bc2298025009a115416481e71a1a04944ed831d02ce05ac1c78161077a0e6c050400f82620abc00784530409003e00780cd02620aa4007804d004a0abc158844303d208440f380c5022a04ba007c0fb022606ec069804d03d204c401282a903ce0abc27080a501aa38741588443025e0d04007832c81ab02ac06a83c2825f18cc6cd40d3809a079c09882a9022638741588443004a0ef41cd81e900de381427686e108aa129c069870316fd044e09882b1055e0cac217841902250136098804d0552110c09d802503d2129c0f38dbf001e083c0978d9b094a0b9c382404d8cf611540d88137101206ec007804d040e381409f4149886211f465d8367085a145c20b82f10b6e07aa09fc69f0951049e0f288dc8243125c6e4842a823f0104679409d8aaa0272011c207041e1bb401181ef0e8d045e5b982f3188d041e11187d281e7108c1bc40df81be1e32078cdd30ef9027624584dd04c602742fe40e18b1e17e431e8029816a03cc014854904de12f41ad828909220fcc57283fb08ee187c2b6856b0b360b04147843905d5037e3b882fb0ecd034e6f88d0d02c204440b540cf8aaa0bda065c68704d9031e08b8c688173020c18240b5830a13044c040b187da106417f40ad8c0a180a050cb7f05ce315a046c0ab0fbe048a006cd65091e00346b2819b03260a92006cd65023a02340064071924608a446e40479b7e07a438a401f9b7e1d0403880a1003e2194114875b1075007e038801f023636fc3a080ad1076088c410848d093a371442f83a3008d02b605086d1062e02e2050c01f0142217c1d1811b03ca011a050c0710142384443240a19b7e1d0411480b080e3202443280ad10aa36fc3a083710079007e01d801f10ca01c454b883a80e3007c432803b017a219c03883a1014101c66df803b00e202f443385490e82061400f88650446208405a882f04960a1c2eb8615015a215432c885f06de0be205ac261038101c600f8865007602d40388866816b007c432803b0772217c05a83930eaa02ac16d8d7880e301c4050c65910bd01c61d080b4803f00ec00f8d2710bd007e00f80bd10cd007e2a68dbf0e82061c056885501a2049c1d086190bb2056441d826700e2208411380a101e205bc00f40719b7e1d0409386190bb2056441d80ad10aa184c2fc835b0546183c30383a1030e034411f837b105e149c13880c710b60c24698810710a20b2c0388320818f02b442a8dbf0e82)))) (q (q (ReplayFast.packedGroup 6 0x36fc0f482fd06e60dc44ea8e3e8023005401d801108f606440ee800d03ca00240f488090072072c08b81990d12007c06c831505a6006c1de403b83ca00240f48015007602ac05b8123011a01845b38809060d00ee00a800d1012077403d8d6f1af234a40f2800903d200e434481cb022e007c16f831504821654613403983ca01ca01ac343022d007612e8c8d0599002601a82a1007600540cf87d7006a07a400480390576172c00e8c308077005401c8091008200ec61382ab133e313201dc035002a067c0ce803b0772019434c80c302e200fc02880dd05722b6c07b40418072024401a8015033e0aec613803b07721a6401f841107dd00fe00a819d046e05c410483b6807718ec1bf84dd145629f201cc035002a067c0274035859200347088015033e06746b38d191a4e148c01a8d2908f601cc61381ff02c100d668c85230a8235d41c98d67002a067c6df805706820d0c5158a7d02c202b4319872d01e234d2001cb3700062d0a014c0010011000e0268c51001a000c0148cbb03ca367c2408073061e02c2014c03f0099008e35683710de5003e0c580351a4e236a004c0450076003c01488dd00121fd448e85530082245a004c029123a003c48b81431092002408688c10cae368c43d40098052064407f8065001e050c26680c300460c941228008804700a401c8925007636fc3c4804511ba008c0c880ff026a002412a8848808b079401dc0290bf500e601c86f907761fd4014891d001e245c4248061020a049a01cc039005300ec01440418536007a01dcccf11ba349c3fa800f122e00de1cf817f04ae3512007c03b001e00a623e8924801f36fc01d8147121e0ea401480410cb2003c0b988dc801f1e2449183710a86034413f8229001e00dc04c40419b7e1e24020802311b90106667803a801f248c2a1878903061a4434988dd001e14542e985d901c100ee0148039862e2472014c6f903ca237401c89251ace00a201cc6f91b7e1e240118191021e0ec40668145048a0b44004c1911b7e1e2448e814301fe047c004806500cd00a648e83af09b600a40f288dd007609140a58039008206a201dc1e511ba00a408f891c805336fc3c4891d008e0dbc072890e804706142a484e904fe0e2c14385d70b2618543fa80290e96008c48e84c703020e94512892306de04ac0ab8155121e03b407588c100fe0cac04784df027a1be2011c02904fe13a43a581850a920e2c14385d30c7a17e42c785d90d221a4c0a383a9121e23d401140298fea018400f4023924601c4014401b823a0b741518847019220e430883bf10c202d442940159b7e006c0498023002a09ac02a8063002a008c00d820f041a098c1358093023a07740de8045007607843f7836106be07c2022cdbf052e156465884ff03ea015201dc2c9023a01b465b81428037083c00d40238046018c04881d3040e28ac036804b05c5008e6cf8494802b083c00a801b80f207942628072802b081c0f2820f0122024c1068015045a09b40a08133012a019403b809500c6046c106808700450056049809100f207946df81e9048a00540a0826103a6087c33a801b11a20c54466401b808a015c00d82230076206a022c1e9116a0c5445b403b830a152468b401b80ae36fc0f4876b0eca1da439a854503190056107805700f207946df81e9048a09b400a81650076006c0228a2b0196070c05084cb0bde054c1818545039e16a432685d509e627fc1cf8776808b36fc0f4877f09921eb43978763141e08942e887af0b4e17bc6d781c8807705940f28a2b038614b410e401b841a01e4031860c802b0794136820d0126083c02b807900c609140d981010232042405780db002a06845ed8bb100b22eaa00ac0150036041c3f6401b9b7e026c07480b3007500560748015003602cc022803b96662d345a781f707e61a5a00dc7cd1666085c596401581da039c11182290a92005468b803a802b152414385d70b2636fc07c8129002a0e4c00d8675115102be6df81e9015e1dec3d6872b01f21e7a057cdbf014202bc3bf872f0aa2281c1c98d750f4502be6df8545039e16a432685d5015e1c8c6928776815f15146df8287141e1d0c3938d8f072619d406d8152814300ec39e873701f21d1204ac093041a02441078065028204cc3f78175069901e6103820d041e018c140407782ea0d42031c1e90862018c628813b0901018e0318297001a050a039cdbf03d201cc1818077062a182203bc0731b7e07a418187d702d101ce0158073012a01e403b809d834a005a039cd9f0e1208840d28535060e1b2416e404f9c2200aa00ec29d009e0034039801d108101ce14e8238803b0774027800d00e6007414e8b23038e0284597401d87ea021c00e827b038a09f417a821703f6082c5b14073853a19ca027c29d013a01cc1fa80af0ce600ac0f4804f02420fb420c878f016338441ee40af966e2d9c17a8be4813b34a46cf809d015e03f41bf409d9b3e02c434480b7035600ac04e837e816f34a46cf80fc8163077414e80a0815f07a41248ce90e15029612980611a2d02860cc8822809f07a4027407580ea0134632407580ea00fc632407583d22e0434d82f318ca25ac0318c6080e7319462981e90862018c1778c60809b000c0a4400180060002016c003086100ae6df800b009a1634399800f086e029405086ff017a) (ReplayFast.packedGroup 6 0xc401b4045889200da01fc179006d00860dc80368037020401b4011808200f2005c20d01f6083c2628071040e002c01280210021004e04280be8023004400d801304c201dc03d4021841e0834008801b1a4e004e02e80a1010a004a004c009004211f4066863a80731834008402190121aba00fccef03c6392a001c11b00de016c01d865b0422083426280990005001e04c80208007001c02d800304b2256418d80a480072df400180ef16cd006e32d801e802f076c01b4007802e001c038807b0f96145c1318ce6802f046c026805b008a001c38980a300e2006c00b809904a601e405c401b809201a2003c269000e065c0084007808a156c026851104be016c00d8075015a076c0478209037e031c003868880370114026855b0a22078c20780a304be016c08d824d0516076c0ae81bf044200e401f824701320c6c00d404580b6013408d82110076196c515820f0c1a00e2020c2c701260aa403d403f811e382c6848212807736fc0084037806e01c201cc03d0d12014c047802e806f00dc6678065063202d401bc317062a00e2017c0ef017500b6004807080432dc45ad8b7507e600da00bc071004a005c5b3401b815600ec06280b7027202ca00ac01b002900662508404800300040384017804a074402680750006005c00c8bef00fe00940018017001a028c07180e9005e024200bc04d170500366df8017001a2024020400d802e003403a8dbf101200b4010802f806200ba00bc20700160834107800d01f61314010400d802e003400b8031058636fc0208075005a00ba018c1a5012e06e4018402d800600940e8804d013e03a403f8bee802f36fc012804d002e083c10384c501221eca00bcdbf004a013400b84c50626082c0db816108b9005e026809100822e0a000c0090002005c0104025811e03ec0128029807a014c01680be804b023c0128809012a03ec0ed8517019100960fe8449009201aa006c2070017069403e81b90f2100260ed8009063200a2004c00f0956002c0148055008a013c23e808704aa0a0c2e885d50b4e18b401e8009013610d402887cb1a4e06b472f803e80130a0c2ec847d010e09bc014854b095a113c25882eb001a00941c983d707b22c34292815d1b260022022c3d1011101060b081c10cc100ae3be82550f5d003e0448ccf011211f4043800f0c76095432c88de801f013422e8029011211f40438545005610f402388df001e022c68b402b809a014c5a68b2d041e00aa01bc07103a20ff4174402b809a02245a780591666081c0cf84c5005500ce10885750afe325c3138a3b0e9e085c1048032805b03ac008401f81f6004200dc80f063602ba008c0110036007c18b80bc803f006c00f847d014e004402f8ccf00e202a405883c504aa17442d3830d039a030c0d687ca80370c64008c06d008a11f40318ccf005a00440678041006e006a016c067019611f403180cf008201bc01680610105033e0368d270089032e0368045862a011203fca89004e0d1203cc31b11f500ee055805b0075004e05f801300fe12d45eb4001800201e2021c1d100e100060008042802f000400b40c9800209ca00fc001003d02a600080a881270004049408d80020232044c0010111021e000808680f7000403d4077800201da038c00100e101b6000806c818b000446740c380021e52060c001101502f600087a48173000447f40b78002221a01dc001007500e60008038816b000444140b38002254a058c0010ef502be00088128157000440840a780021eb2052c00112b5021601e80eb00a7013459d4017893e112c04281d90a2e01dc02980d7002d028e244804d019d003e0c4800e8143038c048409b8a96114204cc4a5062219ba021c04304520bf203fc0f5017d008e36f831700fd00260048022809b002402640258012009202ec00900b9025600489f88127002435b409180121c0a047c00905c102360048754811300242fd40878012139203fc0090cf101ee004836680f300241e1406b801201aa03bc009087501ce004870c80d30024034406f801201ba038c00903d501b600486b480cf0024353406580121b5a031c0090d71015e004871680ab0024373405180121bc2027c0090ded012e00486dc808f002437d404580121aca020c0090d4900fe00486be8077002438c403980121b6200dc0090d55005600486c480230024358400d89c6178a004cdbf03d200240f2800d02861f64731807b002206446bc806503ba015c6b78015062a21e42d288bf02e20994275802d12421c0412a8261184d00560068028802300340148dbf03ca00243a181e9001a398c3ec83150aa202943f9400d83ca07a40068011002a006c01c8a2b00da32dc2978a7d0076157c22e403b8076004401c8a2b002a006c0368cb70a5e29f400681e500120c542ca8c5c8077004401c8a2b002a006c0368cb70a5e29f40ee8dbf03ca00243a182c70552202402b81e90e760ca43cc85e7062a15442d280a50fb500e6163801b05520ab403d8011002a202402b800d03ca00246df81e903221b2c0ee86710146029c3f58237007202fc01e85ad06521e642f383150b4a0cbc3b4403983ca0024044401b901200440f2800903d2010c183803b0072006c01e403980ca00e201dc1e903ca00244048043114236fc17e88e9030a02ac052812280731ea40c7401b8012)) (q (ReplayFast.packedGroup 3 0x74465400b80020054060880d036a089c3ed823f0f9d0026000804d04ce083c002880c800f007c10583fe800336fc006800900860004404800b0042009401e8053009a11f400880071b76033402e400d8012010c000847d00160094333800c8013002400c801a80430844014401b809a00a4047803505910066021880902a200c402680388023004c613800500550006004800110120042000c809000220240114009808600b4404801902a2014c39c884b007a00bc108820d001218ca00cc04300320adc23f81f900ed00660d2801b03fa011428d809d0042006401f4009801200da006c00d006d009601280368063) (q (ReplayFast.packedGroup 2 0x23c019802706ee2e6a002c04d1012015c002803b000e01cc253804b044e08440094007802200f2001c001011a005c4048089000600ec07180408007000c01d8317000200f40268009140a09a44068227000e1f3a004c03d009a0024005800d00230014108860c801b000401e804d12b2183462e8209049e) (ReplayFast.packedGroup 1 0x1199e02340018005000e00241b9803a80130134007803b01c618d410884c50081001e026803d0076320c5fa860d1696))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18786 : (runProg 6 (evenMask 217) (s18786,get4 s18786 0) p18786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h54 h68 h82 h84 h86 h88 h90 h102 h104 h106 h108 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u82 Z997 82) 84) 88)
  have u92 := (R u88 (R u84 (R u82 Z1007 82) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5178,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u90 Z1268 90),(R Z6162 u54 54),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2632 113),(R Z7488 u54 54),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3727⟩,⟨⟨(R u79 Z343 79),Z5497,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1627 u24 24),(R Z6492 u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u106 Z2994 106),(R Z7813 u54 54),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4536⟩,⟨⟨Z618,Z5752,Z618,Z618⟩,⟨(R Z2025 u104 104),(R Z6690 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3214,Z4878⟩,⟨⟨(R u15 Z762 15),(R Z6006 u68 68),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2326,(R Z6989 u116 116),Z2326,Z2326⟩,Z3375,(R Z5013 u36 36)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5349 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z6280 u83 83),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R u113 Z2744 113),(R (R Z7638 u92 92) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3794⟩,⟨⟨(R u1 Z426 1),(R Z5614 u36 36),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),Z6540,(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,(R u127 Z3057 127),Z4696⟩,⟨⟨Z689,(R Z5785 u36 36),Z689,Z689⟩,⟨Z2096,(R (R Z6726 u68 68) u108 108),Z2096,Z2096⟩,(R u63 Z3247 63),Z4909⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6028 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z2362 38),(R (R Z7034 u54 54) u116 116),(R u38 Z2362 38),(R u38 Z2362 38)⟩,Z3503,Z5049⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5374 u36 36) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1497,(R Z6338 u116 116),Z1497,Z1497⟩,⟨(R u127 Z2840 127),(R (R Z7678 u92 92) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3864⟩,⟨⟨(R u90 Z491 90),(R Z5669 u36 36),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6610 u108 108),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,(R (R Z3119 u92 92) u116 116),Z4762⟩,⟨⟨Z717,Z5854,Z717,Z717⟩,⟨(R u106 Z2179 106),(R (R Z6836 u68 68) u116 116),(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3264,(R Z4949 u86 86)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z6083 u108 108),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7115 u92 92) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3587,(R Z5084 u86 86)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z5413 u86 86),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u90 Z1532 90),(R Z6452 u92 92),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2940 113),(R Z7727 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4012 u36 36)⟩,⟨⟨Z562,(R Z5716 u36 36),Z562,Z562⟩,⟨Z1923,(R Z6667 u54 54),Z1923,Z1923⟩,(R u127 Z3163 127),Z4838⟩,⟨⟨(R u79 Z745 79),(R Z5947 u54 54),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2235,Z6960,Z2235,Z2235⟩,(R u127 Z3297 127),Z4988⟩,⟨⟨(R u88 Z1216 88),(R Z6124 u92 92),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u49 Z2509 49),(R (R Z7330 u54 54) u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3637,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5186,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z6167,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z7584,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3735⟩,⟨⟨(R u40 Z360 40),Z5587,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R Z1631 u24 24),Z6510,(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u106 Z3003 106),(R Z4560 u36 36)⟩,⟨⟨(R u79 Z645 79),(R Z5766 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z6698,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,Z3220,Z4889⟩,⟨⟨(R u15 Z766 15),(R (R Z6011 u68 68) u108 108),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2342,(R Z6999 u54 54),Z2342,Z2342⟩,Z3417,(R Z5018 u36 36)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5353 u36 36) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1413,(R (R Z6287 u54 54) u83 83),Z1413,Z1413⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z7642 u92 92),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3823⟩,⟨⟨(R u65 Z447 65),Z5645,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1796,Z6555,Z1796,Z1796⟩,Z3068,Z4738⟩,⟨⟨Z695,Z5823,Z695,Z695⟩,⟨(R Z2108 u42 42),(R (R Z6746 u54 54) u68 68),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3251 127),Z4917⟩,⟨⟨(R Z940 u20 20),Z6051,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2375 106),(R Z7057 u83 83),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3531,Z5053⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5379 u36 36) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1503,(R Z6404 u92 92),Z1503,Z1503⟩,⟨(R u127 Z2850 127),(R (R (R Z7685 u54 54) u92 92) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3874⟩,⟨⟨(R u106 Z498 106),Z5702,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z6620 u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,(R (R (R Z3123 u92 92) u108 108) u116 116),(R Z4788 u86 86)⟩,⟨⟨Z722,Z5859,Z722,Z722⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6872 u54 54) u68 68),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,(R u63 Z3268 63),Z4954⟩,⟨⟨(R (R Z1097 u18 18) u24 24),Z6088,(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7120,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3594,Z5098⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u102 102),(R Z5417 u86 86),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1539 90),(R Z6472 u92 92),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2952 113),(R Z7732 u54 54),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4108⟩,⟨⟨Z579,Z5729,Z579,Z579⟩,⟨(R u38 Z1929 38),(R Z6674 u108 108),(R u38 Z1929 38),(R u38 Z1929 38)⟩,Z3177,Z4851⟩,⟨⟨(R u79 Z749 79),(R Z5960 u68 68),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2240 u108 108),(R Z6972 u92 92),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3317,Z4998⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),Z6132,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u113 Z2530 113),(R (R (R Z7341 u54 54) u83 83) u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3644,Z5145⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5190,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R Z6244 u83 83),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2700,Z7596,Z2700,Z2700⟩,Z3759⟩,⟨⟨(R u88 Z382 88),(R Z5598 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6519,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u63 Z3024 63),(R Z4577 u36 36)⟩,⟨⟨(R u79 Z656 79),(R Z5777 u36 36),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z2039 40),(R (R Z6703 u54 54) u116 116),(R u40 Z2039 40),(R u40 Z2039 40)⟩,Z3225,Z4894⟩,⟨⟨(R u79 Z786 79),(R (R Z6018 u68 68) u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2347,(R Z7011 u108 108),Z2347,Z2347⟩,Z3452,Z5031⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z5361 u86 86),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1468,(R Z6302 u92 92),Z1468,Z1468⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R Z7650 u54 54) u92 92),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,Z3832⟩,⟨⟨Z459,(R Z5653 u36 36),Z459,Z459⟩,⟨Z1800,(R Z6563 u54 54),Z1800,Z1800⟩,Z3085,Z4746⟩,⟨⟨Z704,Z5827,Z704,Z704⟩,⟨(R u106 Z2115 106),(R Z6807 u68 68),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3255 127),(R Z4937 u86 86)⟩,⟨⟨Z1026,Z6062,Z1026,Z1026⟩,⟨(R u106 Z2381 106),(R Z7105 u54 54),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3553,(R Z5073 u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5394 u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1510,Z6434,Z1510,Z1510⟩,⟨(R (R Z2881 u24 24) u54 54),Z7693,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3879⟩,⟨⟨(R u15 Z519 15),Z5706,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1911,Z6627,Z1911,Z1911⟩,(R u63 Z3127 63),(R Z4796 u86 86)⟩,⟨⟨(R u15 Z730 15),Z5865,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u106 Z2187 106),(R Z6889 u92 92),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u63 Z3273 63),Z4962⟩,⟨⟨Z1129,(R Z6096 u54 54),Z1129,Z1129⟩,⟨Z2454,(R Z7125 u116 116),Z2454,Z2454⟩,Z3615,Z5125⟩⟩,⟨⟨⟨Z300,(R Z5454 u36 36),Z300,Z300⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6476 u92 92) u108 108),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2958 113),(R (R Z7761 u54 54) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4263 u86 86)⟩,⟨⟨Z588,Z5741,Z588,Z588⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z6679 u108 108) u116 116),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,Z3200,(R Z4860 u36 36)⟩,⟨⟨(R u79 Z753 79),(R Z5978 u68 68),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2252,(R (R Z6979 u92 92) u116 116),Z2252,Z2252⟩,Z3325,(R Z5002 u36 36)⟩,⟨⟨(R Z1256 u26 26),Z6147,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z7360 u54 54) u83 83),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3697,(R Z5152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5316 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1364,(R Z6256 u83 83),Z1364,Z1364⟩,⟨(R u113 Z2732 113),(R (R Z7630 u54 54) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3764⟩,⟨⟨(R u1 Z408 1),Z5605,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6532,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z3049 127),(R Z4588 u36 36)⟩,⟨⟨(R u79 Z660 79),(R Z5781 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6712 u54 54),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R u63 Z3232 63),Z4901⟩,⟨⟨(R u79 Z791 79),(R (R Z6023 u54 54) u68 68),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2352,(R (R Z7028 u108 108) u116 116),Z2352,Z2352⟩,Z3463,Z5044⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z5369 u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1481,Z6318,Z1481,Z1481⟩,⟨(R u63 Z2820 63),(R (R Z7665 u54 54) u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3848⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5661,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1813,Z6568,Z1813,Z1813⟩,Z3091,Z4750⟩,⟨⟨Z710,Z5832,Z710,Z710⟩,⟨(R u106 Z2168 106),(R (R (R Z6824 u68 68) u92 92) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u127 Z3259 127),(R (R Z4942 u36 36) u86 86)⟩,⟨⟨Z1065,Z6071,Z1065,Z1065⟩,⟨Z2390,(R Z7110 u92 92),Z2390,Z2390⟩,Z3575,(R (R Z5078 u36 36) u86 86)⟩⟩,⟨⟨⟨Z255,(R Z5408 u86 86),Z255,Z255⟩,⟨Z1520,(R Z6444 u54 54),Z1520,Z1520⟩,⟨Z2912,(R Z7709 u116 116),Z2912,Z2912⟩,Z3886⟩,⟨⟨(R u79 Z551 79),(R Z5712 u36 36),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1918 u102 102),Z6660,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3152 127),Z4810⟩,⟨⟨(R u15 Z741 15),Z5871,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2212,Z6900,Z2212,Z2212⟩,(R u127 Z3293 127),(R Z4981 u36 36)⟩,⟨⟨(R Z1181 u83 83),(R Z6108 u83 83),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7165 u54 54) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3619,Z5130⟩⟩,⟨⟨⟨(R u79 Z331 79),(R Z5469 u36 36),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6486 u54 54) u92 92),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2986 u42 42),(R Z7774 u54 54),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z4423⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z5747,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z2015,(R (R Z6684 u54 54) u108 108),Z2015,Z2015⟩,Z3208,(R Z4865 u36 36)⟩,⟨⟨Z758,(R Z5986 u68 68),Z758,Z758⟩,⟨Z2295,Z6984,Z2295,Z2295⟩,Z3353,Z5008⟩,⟨⟨(R u90 Z1262 90),Z6156,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2594,(R (R Z7397 u54 54) u83 83),Z2594,Z2594⟩,Z3719,(R Z5156 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5179,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1273,(R Z6163 u54 54),Z1273,Z1273⟩,⟨(R u113 Z2634 113),(R (R Z7573 u92 92) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3729⟩,⟨⟨(R u79 Z344 79),Z5503,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1628 u24 24),Z6494,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u106 Z2997 106),(R (R (R Z7846 u54 54) u108 108) u116 116),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4540⟩,⟨⟨(R u15 Z621 15),(R Z5763 u36 36),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2027 u104 104),(R Z6692 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3217,Z4879⟩,⟨⟨(R u15 Z763 15),(R Z6007 u68 68),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2329,(R Z6990 u54 54),Z2329,Z2329⟩,Z3397,(R Z5015 u36 36)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5350 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1400,(R (R Z6282 u83 83) u116 116),Z1400,Z1400⟩,⟨(R u113 Z2745 113),(R Z7639 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3797⟩,⟨⟨(R u65 Z434 65),(R Z5615 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1765,Z6546,Z1765,Z1765⟩,(R u127 Z3061 127),Z4716⟩,⟨⟨Z690,(R Z5786 u36 36),Z690,Z690⟩,⟨(R Z2104 u42 42),(R (R Z6729 u54 54) u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3248 127),Z4910⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6032,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z2363 38),(R Z7035 u116 116),(R u38 Z2363 38),(R u38 Z2363 38)⟩,Z3505,Z5050⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5376 u36 36) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1499,(R Z6342 u54 54),Z1499,Z1499⟩,⟨(R u127 Z2846 127),(R (R (R Z7679 u92 92) u108 108) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3866⟩,⟨⟨(R u106 Z492 106),(R Z5670 u36 36),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R Z6611 u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,(R (R Z3120 u92 92) u108 108),Z4766⟩,⟨⟨Z718,Z5855,Z718,Z718⟩,⟨(R u106 Z2180 106),(R (R Z6837 u54 54) u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u63 Z3265 63),(R Z4950 u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z6084 u108 108),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7116 u54 54) u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3589,(R Z5085 u86 86)⟩⟩,⟨⟨⟨Z268,(R Z5414 u86 86),Z268,Z268⟩,⟨(R u90 Z1533 90),(R Z6454 u92 92),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2943 113),Z7729,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4059 u86 86)⟩,⟨⟨Z565,Z5726,Z565,Z565⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6668 u54 54),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R u127 Z3164 127),Z4847⟩,⟨⟨(R u79 Z746 79),(R Z5954 u68 68),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2236 u108 108),(R Z6969 u54 54),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3298 127),Z4990⟩,⟨⟨(R u88 Z1218 88),Z6126,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u49 Z2512 49),(R Z7331 u83 83),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3639,(R Z5138 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5187,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z6168,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7586 u54 54),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3739⟩,⟨⟨(R u40 Z366 40),Z5594,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1655 u92 92),Z6512,(R Z1655 u92 92),(R Z1655 u92 92)⟩,(R u90 Z3004 90),(R Z4568 u36 36)⟩,⟨⟨(R u79 Z646 79),(R Z5774 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z6699,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,Z3221,Z4890⟩,⟨⟨(R u15 Z767 15),(R (R Z6012 u68 68) u108 108),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2343,Z7001,Z2343,Z2343⟩,Z3418,(R Z5019 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5355 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z6288 u54 54) u83 83),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R (R Z2801 u86 86) u114 114),(R Z7644 u92 92),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3826⟩,⟨⟨(R u65 Z449 65),Z5648,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1797,Z6556,Z1797,Z1797⟩,Z3071,Z4740⟩,⟨⟨Z696,Z5824,Z696,Z696⟩,⟨(R u106 Z2110 106),(R Z6747 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3252 127),Z4918⟩,⟨⟨(R Z941 u20 20),(R Z6054 u92 92),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2377,(R (R Z7066 u54 54) u83 83),Z2377,Z2377⟩,Z3536,Z5054⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5380 u36 36) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1504,Z6410,Z1504,Z1504⟩,⟨(R u127 Z2852 127),(R (R Z7687 u54 54) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3875⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z5703,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨Z1871,(R Z6622 u54 54),Z1871,Z1871⟩,Z3124,(R (R Z4789 u36 36) u86 86)⟩,⟨⟨Z723,Z5860,Z723,Z723⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R (R Z6876 u54 54) u68 68) u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u63 Z3269 63),Z4955⟩,⟨⟨(R (R (R Z1098 u18 18) u24 24) u54 54),(R Z6090 u116 116),(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R (R Z1098 u18 18) u24 24) u54 54)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7122,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3595,Z5115⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z5431,(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R u90 Z1545 90),(R (R Z6473 u92 92) u108 108),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2953 113),(R Z7739 u54 54),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4116⟩,⟨⟨Z580,Z5730,Z580,Z580⟩,⟨(R u38 Z1931 38),(R Z6675 u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3196,Z4855⟩,⟨⟨(R u79 Z750 79),(R (R Z5966 u68 68) u83 83),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2241,(R Z6974 u92 92),Z2241,Z2241⟩,Z3318,Z4999⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z6139,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u113 Z2531 113),(R (R Z7348 u83 83) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3649,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5191,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z6246 u83 83) u92 92),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u49 Z2719 49),Z7611,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3760⟩,⟨⟨(R u88 Z393 88),Z5600,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6522 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u63 Z3025 63),(R Z4579 u36 36)⟩,⟨⟨(R u79 Z657 79),(R Z5778 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z2040 40),(R (R Z6704 u54 54) u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3226,Z4896⟩,⟨⟨(R u79 Z787 79),(R (R Z6019 u68 68) u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2348,(R Z7014 u54 54),Z2348,Z2348⟩,Z3456,Z5032⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5362 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1469,Z6308,Z1469,Z1469⟩,⟨Z2806,(R (R Z7662 u92 92) u108 108),Z2806,Z2806⟩,Z3842⟩,⟨⟨Z460,Z5655,Z460,Z460⟩,⟨Z1808,(R Z6564 u54 54),Z1808,Z1808⟩,Z3086,Z4747⟩,⟨⟨Z705,Z5828,Z705,Z705⟩,⟨(R u106 Z2116 106),(R (R Z6816 u54 54) u68 68),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3256 127),(R Z4939 u86 86)⟩,⟨⟨Z1039,Z6063,Z1039,Z1039⟩,⟨Z2384,Z7106,Z2384,Z2384⟩,Z3559,(R Z5075 u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5404 u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1514,Z6436,Z1514,Z1514⟩,⟨(R u88 Z2889 88),(R Z7694 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3880⟩,⟨⟨(R u15 Z531 15),Z5707,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1912,(R Z6654 u108 108),Z1912,Z1912⟩,(R u63 Z3128 63),(R Z4797 u86 86)⟩,⟨⟨(R u15 Z731 15),Z5866,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u106 Z2188 106) u108 108),Z6890,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u63 Z3274 63),Z4963⟩,⟨⟨Z1141,Z6099,Z1141,Z1141⟩,⟨(R u40 Z2465 40),(R Z7126 u54 54),(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3616,Z5126⟩⟩,⟨⟨⟨(R u15 Z308 15),Z5460,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6478 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2961,(R Z7764 u54 54),Z2961,Z2961⟩,(R Z4271 u86 86)⟩,⟨⟨Z590,Z5743,Z590,Z590⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z6680 u108 108) u116 116),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,(R Z3201 u54 54),(R Z4862 u36 36)⟩,⟨⟨(R u79 Z754 79),(R Z5980 u68 68),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2261,(R (R Z6980 u54 54) u92 92),Z2261,Z2261⟩,Z3328,Z5004⟩,⟨⟨(R Z1257 u26 26),Z6148,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u49 Z2543 49),(R (R Z7368 u54 54) u83 83),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3703,(R Z5153 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5340 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z6264 u83 83),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u113 Z2733 113),(R Z7631 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3765⟩,⟨⟨(R u1 Z411 1),Z5607,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6535,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z3050 127),Z4636⟩,⟨⟨Z671,(R Z5782 u36 36),Z671,Z671⟩,⟨(R u40 Z2050 40),(R Z6713 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u63 Z3235 63),Z4903⟩,⟨⟨(R u79 Z792 79),(R (R Z6024 u54 54) u68 68),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z2356 38),(R (R Z7029 u54 54) u108 108),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3464,Z5045⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z5370 u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1494,Z6326,Z1494,Z1494⟩,⟨(R u63 Z2826 63),(R Z7666 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z5662,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1814,Z6572,Z1814,Z1814⟩,Z3094,(R Z4752 u86 86)⟩,⟨⟨Z711,Z5833,Z711,Z711⟩,⟨(R u106 Z2169 106),(R (R (R Z6827 u54 54) u68 68) u92 92),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3260 127),(R Z4946 u86 86)⟩,⟨⟨Z1069,Z6072,Z1069,Z1069⟩,⟨(R u106 Z2393 106),(R Z7112 u92 92),(R u106 Z2393 106),(R u106 Z2393 106)⟩,Z3579,(R Z5080 u86 86)⟩⟩,⟨⟨⟨Z261,(R Z5409 u86 86),Z261,Z261⟩,⟨(R u90 Z1527 90),Z6445,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2920 49),(R (R Z7724 u108 108) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3973⟩,⟨⟨(R u79 Z555 79),(R Z5713 u36 36),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1919 u102 102),(R Z6662 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3153 127),Z4827⟩,⟨⟨(R u79 Z742 79),Z5872,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2214,(R (R Z6920 u83 83) u92 92),Z2214,Z2214⟩,(R u127 Z3294 127),Z4983⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z6110,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2503 u108 108),(R (R Z7170 u54 54) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3620,Z5134⟩⟩,⟨⟨⟨(R u79 Z335 79),(R Z5470 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6487 u54 54) u92 92),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z7792 u54 54),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,(R Z4432 u36 36)⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z5748,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z2016,(R Z6686 u108 108),Z2016,Z2016⟩,Z3211,(R Z4866 u36 36)⟩,⟨⟨(R u15 Z759 15),(R Z5990 u68 68),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2314,Z6986,Z2314,Z2314⟩,Z3355,Z5009⟩,⟨⟨(R u90 Z1264 90),(R Z6158 u116 116),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2597 49),Z7422,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3722,Z5167⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5183,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1287 u81 81),(R Z6164 u54 54),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z7576 u54 54) u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3732⟩,⟨⟨(R u79 Z346 79),Z5504,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1629,Z6500,Z1629,Z1629⟩,⟨(R u90 Z2998 90),(R (R Z7848 u54 54) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4544⟩,⟨⟨(R u15 Z622 15),(R Z5764 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2028 u104 104),(R Z6695 u54 54),(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3218,Z4880⟩,⟨⟨(R u15 Z764 15),(R Z6008 u68 68),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2330,Z6991,Z2330,Z2330⟩,Z3412,(R Z5016 u36 36)⟩⟩,⟨⟨⟨Z88,(R Z5351 u86 86),Z88,Z88⟩,⟨Z1401,(R (R Z6284 u83 83) u116 116),Z1401,Z1401⟩,⟨Z2750,(R (R Z7640 u92 92) u116 116),Z2750,Z2750⟩,Z3799⟩,⟨⟨(R u65 Z437 65),Z5630,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1786 u36 36),Z6548,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u127 Z3062 127),Z4733⟩,⟨⟨Z691,(R Z5787 u36 36),Z691,Z691⟩,⟨(R Z2105 u42 42),(R (R Z6736 u68 68) u92 92),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3249 127),(R Z4911 u36 36)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6038 u83 83),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2364,(R Z7036 u54 54),Z2364,Z2364⟩,Z3527,Z5051⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5377 u36 36) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1500,(R Z6344 u54 54),Z1500,Z1500⟩,⟨(R u127 Z2847 127),(R (R (R Z7680 u54 54) u92 92) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩,⟨⟨(R u106 (R u90 Z495 90) 106),(R Z5671 u36 36),(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z6612 u108 108),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,(R (R (R Z3121 u92 92) u108 108) u116 116),Z4767⟩,⟨⟨Z720,Z5856,Z720,Z720⟩,⟨(R u106 Z2181 106),(R Z6838 u68 68),(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u63 Z3266 63),(R Z4951 u86 86)⟩,⟨⟨(R Z1075 u81 81),Z6086,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7117 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3591,(R Z5086 u86 86)⟩⟩,⟨⟨⟨Z275,(R Z5415 u86 86),Z275,Z275⟩,⟨Z1536,(R Z6456 u92 92),Z1536,Z1536⟩,⟨(R u113 Z2946 113),(R (R Z7730 u54 54) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4084 u36 36)⟩,⟨⟨Z567,Z5727,Z567,Z567⟩,⟨(R u40 (R u38 Z1926 38) 40),Z6670,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,(R u127 Z3165 127),Z4848⟩,⟨⟨(R u79 Z747 79),(R Z5956 u68 68),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2237 u108 108),Z6970,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3299 127),Z4991⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z6128,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u49 Z2515 49),(R (R Z7332 u83 83) u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3641,Z5140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5188,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z6234 u83 83),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7587,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3756⟩,⟨⟨(R u40 Z371 40),Z5596,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6514 u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u106 (R u90 Z3007 90) 106),(R Z4572 u36 36)⟩,⟨⟨(R u79 Z647 79),(R Z5775 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6700,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,Z3223,Z4892⟩,⟨⟨(R u15 Z768 15),(R Z6015 u68 68),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2344,(R Z7007 u54 54),Z2344,Z2344⟩,Z3420,(R Z5020 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5359 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1447,(R Z6290 u83 83),Z1447,Z1447⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R Z7647 u92 92) u108 108),(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,Z3829⟩,⟨⟨(R u65 Z450 65),Z5650,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1798,(R Z6558 u116 116),Z1798,Z1798⟩,Z3079,(R Z4741 u36 36)⟩,⟨⟨Z697,Z5825,Z697,Z697⟩,⟨(R u106 Z2112 106),(R (R (R Z6777 u54 54) u68 68) u83 83),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3253 127),Z4919⟩,⟨⟨Z1023,(R Z6056 u92 92),Z1023,Z1023⟩,⟨Z2378,(R Z7067 u83 83),Z2378,Z2378⟩,Z3538,Z5055⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5381 u36 36) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1508,Z6419,Z1508,Z1508⟩,⟨Z2859,Z7689,Z2859,Z2859⟩,Z3877⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z5704,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R u38 Z1873 38),(R Z6623 u54 54),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u63 Z3125 63),(R Z4791 u86 86)⟩,⟨⟨(R u15 Z726 15),Z5863,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R (R Z6881 u54 54) u68 68) u116 116),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u63 Z3270 63),(R Z4956 u36 36)⟩,⟨⟨(R (R Z1100 u24 24) u54 54),(R Z6092 u116 116),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7123 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3613,Z5116⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z5432,(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R Z1550 u86 86),(R (R Z6474 u92 92) u108 108),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2955 113),(R Z7746 u54 54),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4148⟩,⟨⟨Z581,Z5738,Z581,Z581⟩,⟨(R u38 Z1933 38),(R Z6676 u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,(R Z3198 u54 54),Z4857⟩,⟨⟨(R u79 Z751 79),(R (R Z5968 u68 68) u83 83),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2248,(R (R Z6977 u92 92) u108 108),Z2248,Z2248⟩,Z3320,Z5000⟩,⟨⟨Z1235,Z6140,Z1235,Z1235⟩,⟨(R u113 Z2534 113),(R Z7349 u83 83),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3663,Z5147⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5192,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R (R Z6248 u83 83) u92 92),Z1341,Z1341⟩,⟨(R u113 Z2727 113),(R Z7626 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3762⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z5603,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6526 u54 54),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u63 Z3037 63),(R Z4580 u36 36)⟩,⟨⟨(R u79 Z658 79),(R Z5779 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6706 u116 116),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,Z3228,Z4898⟩,⟨⟨(R u79 Z788 79),(R (R Z6020 u68 68) u116 116),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2350 38),(R Z7025 u54 54),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3458,Z5033⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5363 u36 36) u86 86),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1470,Z6310,Z1470,Z1470⟩,⟨(R u63 Z2814 63),(R Z7663 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3843⟩,⟨⟨(R Z480 u26 26),Z5659,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1809,Z6566,Z1809,Z1809⟩,Z3087,Z4748⟩,⟨⟨Z706,Z5830,Z706,Z706⟩,⟨Z2135,(R Z6817 u68 68),Z2135,Z2135⟩,(R u127 Z3257 127),(R Z4940 u86 86)⟩,⟨⟨Z1063,Z6064,Z1063,Z1063⟩,⟨(R u106 Z2386 106),(R Z7107 u92 92),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3560,(R Z5076 u86 86)⟩⟩,⟨⟨⟨Z244,(R Z5405 u86 86),Z244,Z244⟩,⟨Z1515,(R Z6438 u116 116),Z1515,Z1515⟩,⟨(R u88 Z2900 88),(R Z7695 u54 54),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3881⟩,⟨⟨(R u79 Z545 79),(R Z5709 u36 36),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1913,(R Z6655 u108 108),Z1913,Z1913⟩,(R u63 Z3140 63),(R Z4798 u86 86)⟩,⟨⟨(R u15 Z732 15),Z5868,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2189,(R Z6896 u108 108),Z2189,Z2189⟩,(R u127 Z3291 127),Z4964⟩,⟨⟨(R Z1151 u24 24),Z6100,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2477,Z7151,Z2477,Z2477⟩,Z3617,Z5127⟩⟩,⟨⟨⟨(R u15 Z320 15),Z5462,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6480 u92 92),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2965,(R (R Z7766 u54 54) u116 116),Z2965,Z2965⟩,(R (R Z4276 u36 36) u86 86)⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z5745,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨(R u38 Z1942 38),(R (R Z6682 u54 54) u108 108),(R u38 Z1942 38),(R u38 Z1942 38)⟩,(R Z3202 u54 54),(R Z4863 u36 36)⟩,⟨⟨(R u79 Z755 79),(R (R Z5982 u68 68) u92 92),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6981 u92 92),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,Z3351,Z5006⟩,⟨⟨(R Z1259 u26 26),(R Z6150 u108 108),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2544 49),(R (R (R Z7390 u54 54) u83 83) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3704,(R Z5154 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5341 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z6272 u83 83),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u113 Z2738 113),(R Z7632 u54 54),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3767⟩,⟨⟨(R u1 Z414 1),(R Z5609 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,(R u127 Z3051 127),Z4644⟩,⟨⟨Z676,(R Z5783 u36 36),Z676,Z676⟩,⟨(R u40 (R Z2055 u36 36) 40),(R (R Z6719 u68 68) u92 92),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,(R u63 Z3239 63),(R Z4905 u86 86)⟩,⟨⟨(R u79 Z793 79),(R Z6026 u68 68),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2357 38),(R Z7030 u108 108),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3465,Z5047⟩⟩,⟨⟨⟨Z194,(R Z5371 u86 86),Z194,Z194⟩,⟨Z1495,(R Z6330 u108 108),Z1495,Z1495⟩,⟨(R u127 Z2834 127),(R (R Z7673 u92 92) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3860⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R Z5667 u36 36),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1815,Z6579,Z1815,Z1815⟩,Z3096,Z4757⟩,⟨⟨Z712,Z5835,Z712,Z712⟩,⟨(R u106 Z2170 106),(R Z6833 u68 68),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3261 127),(R Z4947 u86 86)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z6079,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2398 u102 102),(R (R Z7113 u92 92) u108 108),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3581,(R Z5082 u86 86)⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z5411 u86 86),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1529,Z6447,Z1529,Z1529⟩,⟨(R u49 Z2921 49),(R (R Z7725 u54 54) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3975⟩,⟨⟨(R u79 Z556 79),(R Z5714 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1920 u102 102),(R Z6663 u116 116),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u127 Z3154 127),Z4834⟩,⟨⟨(R u79 Z743 79),Z5879,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2229,(R Z6921 u83 83),Z2229,Z2229⟩,(R u127 Z3295 127),Z4986⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z6120,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2504 u104 104),(R Z7171 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3632,Z5135⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5471 u36 36),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6488 u54 54) u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7806 u54 54),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,(R Z4476 u36 36)⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z5749,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨Z2019,(R Z6687 u108 108),Z2019,Z2019⟩,Z3212,(R Z4867 u36 36)⟩,⟨⟨(R u15 Z760 15),(R Z5992 u68 68),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2318,(R Z6987 u108 108),Z2318,Z2318⟩,Z3357,Z5010⟩,⟨⟨(R u90 Z1265 90),(R Z6159 u116 116),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2598 49),(R (R Z7432 u54 54) u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3725,Z5168⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5185,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z6166,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z2669 u20 20),(R Z7577 u92 92),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3733⟩,⟨⟨Z353,Z5506,Z353,Z353⟩,⟨(R Z1630 u24 24),Z6504,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7852 u54 54) u116 116),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z4552⟩,⟨⟨(R u15 Z634 15),(R Z5765 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2029,(R Z6696 u54 54),Z2029,Z2029⟩,Z3219,Z4881⟩,⟨⟨(R u15 Z765 15),(R (R Z6010 u68 68) u108 108),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2338,(R Z6996 u108 108),Z2338,Z2338⟩,Z3413,(R Z5017 u36 36)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5352 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1404,(R (R Z6286 u54 54) u83 83),Z1404,Z1404⟩,⟨Z2781,(R (R Z7641 u54 54) u92 92),Z2781,Z2781⟩,Z3800⟩,⟨⟨(R u65 Z446 65),Z5643,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1788 u36 36),(R Z6552 u108 108),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u127 Z3063 127),(R Z4735 u86 86)⟩,⟨⟨Z694,(R Z5788 u36 36),Z694,Z694⟩,⟨(R Z2107 u42 42),(R Z6737 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3250 127),Z4916⟩,⟨⟨Z934,(R Z6040 u83 83),Z934,Z934⟩,⟨(R u38 Z2368 38),(R (R Z7056 u83 83) u92 92),(R u38 Z2368 38),(R u38 Z2368 38)⟩,Z3528,Z5052⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5378 u36 36) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1502,(R Z6402 u92 92),Z1502,Z1502⟩,⟨(R u127 Z2849 127),(R (R Z7683 u54 54) u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3873⟩,⟨⟨(R u90 Z497 90),Z5698,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z6616,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,(R (R (R Z3122 u92 92) u108 108) u116 116),(R Z4786 u86 86)⟩,⟨⟨Z721,Z5857,Z721,Z721⟩,⟨(R u106 Z2182 106),(R (R Z6846 u54 54) u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3267 63),Z4953⟩,⟨⟨Z1084,Z6087,Z1084,Z1084⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7118,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3593,(R Z5087 u86 86)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),(R Z5416 u86 86),(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u90 Z1538 90),(R Z6470 u92 92),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2947 113),(R Z7731 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4092⟩,⟨⟨Z577,Z5728,Z577,Z577⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6671,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R u127 Z3166 127),(R Z4849 u36 36)⟩,⟨⟨(R u79 Z748 79),(R Z5958 u68 68),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2238 u108 108),(R Z6971 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3300 127),(R Z4992 u36 36)⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z6130,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u49 Z2524 49),(R (R (R Z7338 u83 83) u92 92) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642,Z5144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5189,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z6242 u83 83),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z7595 u54 54),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3758⟩,⟨⟨(R Z374 u24 24),Z5597,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6518,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u106 (R u90 Z3010 90) 106),(R Z4576 u36 36)⟩,⟨⟨(R u79 Z648 79),(R Z5776 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z2038 40),(R (R Z6702 u54 54) u116 116),(R u40 Z2038 40),(R u40 Z2038 40)⟩,Z3224,Z4893⟩,⟨⟨(R u79 Z785 79),(R Z6016 u68 68),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2345,Z7010,Z2345,Z2345⟩,Z3434,Z5030⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5360 u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1452,(R Z6292 u83 83),Z1452,Z1452⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),(R Z7648 u92 92),(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,Z3830⟩,⟨⟨(R u65 Z452 65),Z5652,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1799,(R Z6560 u116 116),Z1799,Z1799⟩,Z3080,Z4745⟩,⟨⟨Z702,Z5826,Z702,Z702⟩,⟨(R u106 Z2113 106),(R (R Z6791 u54 54) u68 68),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3254 127),Z4920⟩,⟨⟨Z1025,Z6058,Z1025,Z1025⟩,⟨(R u106 Z2380 106),Z7096,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3540,Z5056⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5393 u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1509,(R Z6430 u108 108),Z1509,Z1509⟩,⟨(R u40 Z2865 40),(R Z7692 u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3878⟩,⟨⟨(R u15 Z518 15),Z5705,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1897,(R Z6624 u54 54),Z1897,Z1897⟩,(R u63 Z3126 63),(R Z4795 u86 86)⟩,⟨⟨(R u15 Z728 15),Z5864,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6883 u54 54) u68 68),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u63 Z3271 63),Z4960⟩,⟨⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R Z6095 u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7124,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3614,Z5123⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),Z5443,(R (R (R Z299 u66 66) u86 86) u102 102),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6475 u92 92) u108 108),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2956 113),(R Z7757 u54 54),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4152 u36 36)⟩,⟨⟨Z585,Z5739,Z585,Z585⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z6678 u108 108) u116 116),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,(R Z3199 u54 54),Z4858⟩,⟨⟨(R u79 Z752 79),(R Z5970 u68 68),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2249,(R Z6978 u92 92),Z2249,Z2249⟩,Z3324,Z5001⟩,⟨⟨Z1254,Z6146,Z1254,Z1254⟩,⟨(R u113 Z2535 113),(R (R Z7351 u54 54) u83 83),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3691,(R Z5149 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z5314 u86 86),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1343,(R Z6250 u83 83),Z1343,Z1343⟩,⟨(R u113 Z2731 113),Z7629,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3763⟩,⟨⟨Z406,Z5604,Z406,Z406⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6528 u54 54),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 Z3045 127),(R Z4584 u36 36)⟩,⟨⟨(R u79 Z659 79),(R Z5780 u36 36),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6711 u54 54),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,Z3229,Z4899⟩,⟨⟨(R u79 Z790 79),(R (R Z6022 u54 54) u68 68),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2351,(R Z7027 u108 108),Z2351,Z2351⟩,Z3460,Z5034⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z5365 u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1471,Z6311,Z1471,Z1471⟩,⟨(R u63 Z2815 63),(R (R Z7664 u92 92) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3847⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5660,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1812,Z6567,Z1812,Z1812⟩,Z3089,Z4749⟩,⟨⟨Z708,Z5831,Z708,Z708⟩,⟨(R u106 Z2167 106),(R (R Z6818 u68 68) u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u127 Z3258 127),(R Z4941 u86 86)⟩,⟨⟨Z1064,Z6067,Z1064,Z1064⟩,⟨(R u106 Z2387 106),(R Z7108 u92 92),(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3561,(R Z5077 u86 86)⟩⟩,⟨⟨⟨Z247,(R Z5406 u86 86),Z247,Z247⟩,⟨Z1516,(R Z6442 u54 54),Z1516,Z1516⟩,⟨(R (R Z2906 u104 104) u116 116),Z7708,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3882⟩,⟨⟨(R u79 Z550 79),(R Z5711 u36 36),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1917,Z6659,Z1917,Z1917⟩,(R u127 Z3151 127),Z4809⟩,⟨⟨(R u15 Z734 15),Z5869,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2191,(R Z6899 u54 54),Z2191,Z2191⟩,(R u127 Z3292 127),Z4979⟩,⟨⟨(R Z1153 u24 24),(R Z6106 u83 83),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z7164 u108 108) u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3618,(R Z5128 u36 36)⟩⟩,⟨⟨⟨(R u79 Z328 79),(R Z5468 u36 36),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6482 u92 92) u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2966,(R Z7768 u54 54),Z2966,Z2966⟩,(R Z4332 u36 36)⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z5746,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u40 Z1978 40),(R (R Z6683 u54 54) u108 108),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3203 u54 54),(R Z4864 u36 36)⟩,⟨⟨(R u79 Z757 79),(R (R Z5984 u68 68) u92 92),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z2264 u36 36) u42 42),Z6982,(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,Z3352,Z5007⟩,⟨⟨(R Z1260 u26 26),Z6155,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2549 49),(R (R (R Z7395 u54 54) u83 83) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3718,(R Z5155 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5342 u36 36) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1390 u92 92),(R (R Z6276 u83 83) u108 108),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2743 113),(R Z7633 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3793⟩,⟨⟨(R u1 Z415 1),(R Z5613 u36 36),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1736 u36 36) u42 42),Z6539,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u127 Z3056 127),Z4680⟩,⟨⟨Z688,(R Z5784 u36 36),Z688,Z688⟩,⟨Z2083,(R Z6720 u68 68),Z2083,Z2083⟩,(R u63 Z3244 63),Z4908⟩,⟨⟨(R u79 Z794 79),(R Z6027 u68 68),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2358,(R Z7032 u54 54),Z2358,Z2358⟩,Z3498,Z5048⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5372 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1496,Z6336,Z1496,Z1496⟩,⟨(R u127 Z2837 127),(R Z7674 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3861⟩,⟨⟨(R u106 Z489 106),(R Z5668 u36 36),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1817,Z6608,Z1817,Z1817⟩,(R (R Z3118 u108 108) u116 116),(R Z4758 u36 36)⟩,⟨⟨Z715,Z5853,Z715,Z715⟩,⟨(R u106 Z2171 106),(R (R Z6834 u68 68) u108 108),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3263 127),(R Z4948 u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6082 u108 108),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2401,(R Z7114 u92 92),Z2401,Z2401⟩,Z3586,(R Z5083 u86 86)⟩⟩,⟨⟨⟨(R u38 Z263 38),(R Z5412 u86 86),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1530,(R Z6450 u92 92),Z1530,Z1530⟩,⟨(R u49 Z2932 49),(R Z7726 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4008⟩,⟨⟨(R u79 Z557 79),(R Z5715 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1922 u102 102),(R Z6666 u54 54),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u127 Z3162 127),Z4836⟩,⟨⟨(R u79 Z744 79),Z5915,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2230,(R (R Z6930 u54 54) u83 83),Z2230,Z2230⟩,(R u127 Z3296 127),Z4987⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),(R Z6122 u92 92),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7172 u54 54),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3633,Z5136⟩⟩,⟨⟨⟨(R u79 Z341 79),Z5495,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1606,(R Z6490 u92 92),Z1606,Z1606⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7810 u54 54) u108 108),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z4524⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z5750,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R Z2024 u104 104),(R Z6688 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3213,Z4877⟩,⟨⟨(R u15 Z761 15),(R Z6000 u68 68),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2319,Z6988,Z2319,Z2319⟩,Z3359,Z5011⟩,⟨⟨(R u90 Z1267 90),(R Z6160 u116 116),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2610 49),(R Z7448 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3726,Z5169⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18786 ok18786)
