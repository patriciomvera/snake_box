import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s36155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445872513900345000124) (lf 990900782491205702) (lf 57349)) (node (lf 1564815) (lf 94568939257900) (lf 7674692304856976687146) (lf 1564815)) (node (lf 680003) (lf 9298113862040845713436) (lf 680003) (lf 680003)) (node (lf 12987084341976450596896) (lf 1135026961187029068) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 9740061028098951421958) (lf 3326229) (lf 7231790284410349322248) (lf 9740061028098951421958)) (node (lf 7046897705) (lf 1008926176385433690) (lf 8707800054874742849596) (lf 7046897705)) (node (lf 59928820162635) (lf 981877085260431400) (lf 59928820162635) (lf 59928820162635)) (node (lf 16577781927) (lf 9127583752) (lf 16577781927) (lf 16577781927))) (node (node (lf 927820697673220230) (lf 3342667) (lf 7674674273965792755724) (lf 927820697673220230)) (node (lf 4362461225) (lf 8043744265628499492880) (lf 127558113624156) (lf 4362461225)) (node (lf 102158438002440724053245970) (lf 116553870213166) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911055) (lf 105015977410596) (lf 16040911055) (lf 16040911055))) (node (node (lf 31337759285257) (lf 3424633) (lf 11408850980) (lf 31337759285257)) (node (lf 66524816023577) (lf 981897974504865816) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139091) (lf 138553095848026) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926621122665) (lf 1004417078058942514) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 1597575) (lf 2056431) (lf 1062960569982378058) (lf 1597575)) (node (lf 123156108116112) (lf 1335372) (lf 7231970454783723536440) (lf 123156108116112)) (node (lf 56630687883271) (lf 8043555127638289121320) (lf 56630687883271) (lf 56630687883271)) (node (lf 942115) (lf 9298140911126400680014) (lf 942115) (lf 942115))) (node (node (lf 2885902347) (lf 3227941) (lf 8560036922513145774088) (lf 2885902347)) (node (lf 90068884532267570048622626) (lf 702640709794234384) (lf 8117504248913009967172) (lf 90068884532267570048622626)) (node (lf 59928551661581) (lf 102266124582956) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899561) (lf 765688908842614796) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 720655664502898824) (lf 3277139) (lf 8117477196528920117260) (lf 720655664502898824)) (node (lf 11216124825265393434640) (lf 85769423388696) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8929206034056095482002) (lf 1008923970718318638) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 1826852) (lf 7718199347) (lf 7718199347))) (node (node (lf 8043618171440365453450) (lf 3506559) (lf 936856480001851428) (lf 8043618171440365453450)) (node (lf 103916399648923) (lf 7895963154052764991516) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398294605) (lf 954865381221597242) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058410315284664) (lf 12348547128) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4630683653) (lf 8658034785) (lf 1062972121699680338) (lf 4630683653)) (node (lf 56628540153895) (lf 102265520652346) (lf 8117477220718175928376) (lf 56628540153895)) (node (lf 14027382921) (lf 11274813480) (lf 14027382921) (lf 14027382921)) (node (lf 8929278100447367282850) (lf 9298167937122211463254) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3359031) (lf 108860778528776) (lf 42334217707533)) (node (lf 33538124898341) (lf 774698308261478416) (lf 114362497499206) (lf 33538124898341)) (node (lf 131405532684431) (lf 1008900880973955116) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250187) (lf 9396019212) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013756563) (lf 3408225) (lf 101165002326036) (lf 12013756563)) (node (lf 1089973376418857106) (lf 4295344152) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470319301) (lf 119859250413626) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724918087124272316500) (lf 1004413778718703654) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88521223348365) (lf 1597464) (lf 15570108452) (lf 88521223348365)) (node (lf 68723839311931) (lf 113260167282716) (lf 68723839311931) (lf 68723839311931)) (node (lf 105181121517887267174711324) (lf 1135020364117164096) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16846119099) (lf 14966816828) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 1044956072647655516) (lf 4764917767)) (node (lf 2751782949) (lf 123158389325900) (lf 7453367414664683094076) (lf 2751782949)) (node (lf 50032947060747) (lf 1008898681950699560) (lf 50032947060747) (lf 50032947060747)) (node (lf 15906676933) (lf 630578720997998600) (lf 15906676933) (lf 15906676933))) (node (node (lf 702640716170477700) (lf 3195205) (lf 7231790286609372577804) (lf 702640716170477700)) (node (lf 130303739125901) (lf 79169937997840) (lf 8707854105766852788298) (lf 130303739125901)) (node (lf 62128917192721) (lf 1008900882047959084) (lf 62128917192721) (lf 62128917192721)) (node (lf 110016824868412175078228012) (lf 909808494965243924) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 954848892909928580) (lf 3309929) (lf 115458653700116) (lf 954848892909928580)) (node (lf 135801968418983) (lf 1008906378532012056) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104422856248672278) (lf 15033172044) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 14966669354) (lf 8121147479) (lf 8121147479))) (node (node (lf 221207) (lf 837759151358033948) (lf 7674728331454972461094) (lf 221207)) (node (lf 138551150198940) (lf 927827290380402716) (lf 138551150198940) (lf 138551150198940)) (node (lf 1135028616763703452) (lf 1008919572671742028) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 139105067245757) (lf 1004423676336767044) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 90119) (lf 1056887) (lf 1062958370959122502) (lf 90119)) (node (lf 2214830097) (lf 981879287706239020) (lf 8117450191423830261802) (lf 2214830097)) (node (lf 1728707) (lf 8265123215508996046876) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942032) (lf 138546787516492) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 11342520455) (lf 3490073) (lf 9002677715489687502856) (lf 11342520455)) (node (lf 128105521160359) (lf 1117015865977405536) (lf 129754989428796) (lf 128105521160359)) (node (lf 42336231399437) (lf 1116985074618597416) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642341) (lf 1044940126038065160) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 44531361882121) (lf 3408207) (lf 7231970430594467725324) (lf 44531361882121)) (node (lf 7583686673) (lf 9298122862643030704144) (lf 134155988795496) (lf 7583686673)) (node (lf 118211795902611) (lf 136347495432238) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695761) (lf 108864469516324) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6107144219) (lf 3539321) (lf 846777889042399268) (lf 6107144219)) (node (lf 136351858475176) (lf 116555749425176) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003407855819) (lf 16912449648) (lf 138003407855819) (lf 138003407855819)) (node (lf 13872496543863466164280) (lf 14966734898) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335443) (lf 2023647) (lf 13960208464) (lf 1335443)) (node (lf 417827) (lf 14228676692) (lf 103366441533496) (lf 417827)) (node (lf 12027736550504384708614) (lf 11274666024) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1990885) (lf 8265105231896812109908) (lf 1990885) (lf 1990885))) (node (node (lf 10403029131) (lf 3162407) (lf 101164197019656) (lf 10403029131)) (node (lf 129205167038635) (lf 702640714223419408) (lf 8117513256112264724548) (lf 129205167038635)) (node (lf 44535523139655) (lf 116559775957036) (lf 44535523139655) (lf 44535523139655)) (node (lf 1925227) (lf 846753702135431180) (lf 1925227) (lf 1925227))) (node (node (lf 936836693155233928) (lf 3359063) (lf 115458116829196) (lf 936836693155233928)) (node (lf 63225610002451) (lf 11274616856) (lf 63225610002451) (lf 63225610002451)) (node (lf 51132995624981) (lf 136347495825454) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 127556167467044) (lf 16443662515) (lf 16443662515))) (node (node (lf 33537050976269) (lf 107212047761424) (lf 1098986069003108388) (lf 33537050976269)) (node (lf 138001394393243) (lf 9297915703657241051164) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 116553870311488) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056315) (lf 1044940129259290680) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221568645) (lf 8657838145) (lf 14764728412) (lf 13221568645)) (node (lf 88858040197222780681601030) (lf 10939367488) (lf 8117504242315940200504) (lf 88858040197222780681601030)) (node (lf 15637979273) (lf 117659019165736) (lf 15637979273) (lf 15637979273)) (node (lf 7047258181) (lf 1008926170815397978) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000834017446539126980612) (lf 3506491) (lf 8117504215927661133832) (lf 81000834017446539126980612)) (node (lf 59927477723179) (lf 963849490866225168) (lf 120959567364166) (lf 59927477723179)) (node (lf 8781650092566125265038) (lf 927836086473424940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 1062926485121916940) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3514795) (lf 107762072190996) (lf 1220629)) (node (lf 65424767508531) (lf 12482723864) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330671253) (lf 622656) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 14966636582) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 121508719763613) (lf 113260637044760) (lf 1062970465587003428) (lf 121508719763613)) (node (lf 35738221912093) (lf 123155772080156) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709890977949) (lf 116555749425216) (lf 123709890977949) (lf 123709890977949)) (node (lf 70926889558125) (lf 1004411581708681284) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11208302727) (lf 3383707) (lf 1062972122370768988) (lf 11208302727)) (node (lf 2751782921) (lf 136352529055820) (lf 8707746011679214305340) (lf 2751782921)) (node (lf 99740291179273090748661770) (lf 927833887450169384) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 74773166325768) (lf 7047274567) (lf 7047274567))) (node (node (lf 774704907479523460) (lf 3342661) (lf 882782497342259212) (lf 774704907479523460)) (node (lf 129753983303820) (lf 1116971880478670864) (lf 127557308317776) (lf 129753983303820)) (node (lf 12396716473473078771728) (lf 524334) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 138554371817700) (lf 9932890132) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5838675991) (lf 3309933) (lf 127553281785876) (lf 5838675991)) (node (lf 9076653869361651925142) (lf 119852807749656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116066455) (lf 119860592590926) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 1062942977796333610) (lf 16712130803) (lf 16712130803))) (node (node (lf 86441664369572614215221262) (lf 107212853608476) (lf 8707745999584586399782) (lf 86441664369572614215221262)) (node (lf 532543) (lf 1008892084881031196) (lf 532543) (lf 532543)) (node (lf 778331) (lf 963886874261880908) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 1062972120760156228) (lf 141304224719085) (lf 141304224719085))))) (node (node (node (node (lf 1106053) (lf 974943) (lf 1004418179181199434) (lf 1106053)) (node (lf 4362346521) (lf 1597486) (lf 101167015591986) (lf 4362346521)) (node (lf 11953940561512599404548) (lf 9298167905236374257692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564843680) (lf 8043744299713359953998) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11342585993) (lf 3490077) (lf 936823494652755976) (lf 11342585993)) (node (lf 127555698237606) (lf 702640708586242064) (lf 8707908141265799938108) (lf 127555698237606)) (node (lf 51132727140421) (lf 819749693805674540) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282160193960349040680) (lf 1099000913752653832) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 82209907356971112272592904) (lf 3178833) (lf 7453367388276404027404) (lf 82209907356971112272592904)) (node (lf 4362444817) (lf 1116971880479064080) (lf 4362444817) (lf 4362444817)) (node (lf 133605361377491) (lf 7516815406) (lf 133605361377491) (lf 133605361377491)) (node (lf 8657969257) (lf 122609103093796) (lf 8657969257) (lf 8657969257))) (node (node (lf 10537361547) (lf 3416479) (lf 990893079265738788) (lf 10537361547)) (node (lf 16644513960) (lf 1117015860944044056) (lf 16644513960) (lf 16644513960)) (node (lf 9224371956933029675162) (lf 1008906378532094006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554745) (lf 1062972119552196658) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 872488965) (lf 1827007) (lf 14094426194) (lf 872488965)) (node (lf 10773096719422698307588) (lf 15033720928) (lf 7674728341350577111096) (lf 10773096719422698307588)) (node (lf 15503909063) (lf 927833887449923624) (lf 15503909063) (lf 15503909063)) (node (lf 1990887) (lf 9150566961834990714964) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3195179) (lf 103363220307976) (lf 13624270987)) (node (lf 1053936882281627786) (lf 8043537100045640073232) (lf 129755526299716) (lf 1053936882281627786)) (node (lf 114912858300615) (lf 138550008840236) (lf 114912858300615) (lf 114912858300615)) (node (lf 8255266891) (lf 891817738975625228) (lf 8255266891) (lf 8255266891))) (node (node (lf 5570207763) (lf 3391835) (lf 134149814779916) (lf 5570207763)) (node (lf 11289920815357025861650) (lf 92366493253656) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045637) (lf 116560447045686) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 129757338239012) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127537679366701088780) (lf 89619861864464) (lf 990902974870536228) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 8264916049926136627228) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057741) (lf 136347495530560) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980599027) (lf 882810542942093372) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 882786900221427845) (lf 141304157634784) (lf 15570108511) (lf 882786900221427845)) (node (lf 100616656707719) (lf 10939662400) (lf 115461069619256) (lf 100616656707719)) (node (lf 127556637982856) (lf 819747495453573160) (lf 127556637982856) (lf 127556637982856)) (node (lf 7315693605) (lf 1135030259722092640) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 3350935) (lf 115457848393736) (lf 86321394720907)) (node (lf 7315234853) (lf 1134986279256440848) (lf 114362765934666) (lf 7315234853)) (node (lf 62127843434573) (lf 1008900880974053420) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722662989) (lf 105013292859412) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10182981044251920580612) (lf 3228003) (lf 108861583835156) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 14227767320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 990909030104334484) (lf 14630469696) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104664461525) (lf 882810541734133802) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 121508719730829) (lf 13087146008) (lf 6936777503711955402790) (lf 121508719730829)) (node (lf 11658900734477227884572) (lf 9150404801462079504412) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 139103322218709) (lf 123152819290176) (lf 139103322218709) (lf 139103322218709)) (node (lf 68726792364093) (lf 936856487451033668) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 1099008064269221996) (lf 11208417415)) (node (lf 57727112241161) (lf 1135020366734786638) (lf 8117459208518689669180) (lf 57727112241161)) (node (lf 120410416439435) (lf 1116985074618302504) (lf 120410416439435) (lf 120410416439435)) (node (lf 6912794663) (lf 882810539452432392) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301723147) (lf 3260743) (lf 1062926485121433612) (lf 5301723147)) (node (lf 3154468903) (lf 981863889644388368) (lf 9003002014245277368400) (lf 3154468903)) (node (lf 15101206673) (lf 15033172014) (lf 15101206673) (lf 15101206673)) (node (lf 1135037413930598572) (lf 1062930883168428052) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429642899) (lf 3482023) (lf 9003001981259928535060) (lf 14429642899)) (node (lf 35737953558569) (lf 138546787123224) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 123159530176596) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 860290894866645042) (lf 16577880279) (lf 16577880279))) (node (node (lf 1564833) (lf 107213658521640) (lf 8560226090190170095654) (lf 1564833)) (node (lf 1564859) (lf 8043708243428550230044) (lf 1564859) (lf 1564859)) (node (lf 1827035) (lf 1135023662652096588) (lf 1827035) (lf 1827035)) (node (lf 141304224653501) (lf 909835982755938374) (lf 141304224653501) (lf 141304224653501))))) (node (node (node (node (lf 1597573) (lf 2105583) (lf 990902975072010314) (lf 1597573)) (node (lf 6510092321) (lf 12483584058) (lf 114361155321906) (lf 6510092321)) (node (lf 14295801989) (lf 774711499179786280) (lf 14295801989) (lf 14295801989)) (node (lf 876647) (lf 9298122896727891165262) (lf 876647) (lf 876647))) (node (node (lf 2885787659) (lf 3490079) (lf 6789149491433807593480) (lf 2885787659)) (node (lf 1400875) (lf 79169132363792) (lf 8117477227315245695044) (lf 1400875)) (node (lf 51132727140365) (lf 927836086473179180) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712016103) (lf 105012755988492) (lf 16712016103) (lf 16712016103))) (node (node (lf 88520417976457) (lf 3342673) (lf 8707745985290935238668) (lf 88520417976457)) (node (lf 7583834153) (lf 85766202163224) (lf 7583834153) (lf 7583834153)) (node (lf 8929206034056162730178) (lf 1135020364117164078) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 122609640030244) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111123) (lf 3359103) (lf 990895278289027108) (lf 14698111123)) (node (lf 32439015923739) (lf 756690503600504860) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 8043708257722201391158) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641238713) (lf 891817741928415288) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409392645) (lf 8658067569) (lf 1044950575089516626) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 16913031292) (lf 8707746009480191049784) (lf 10773348923200854310916)) (node (lf 14027382981) (lf 1116985074618056744) (lf 14027382981) (lf 14027382981)) (node (lf 1925315) (lf 9298276022413756923988) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 7748515291257270468616) (lf 7453250302387237781643)) (node (lf 3020251173) (lf 774698303832293392) (lf 9003002007648207601732) (lf 3020251173)) (node (lf 114912858267791) (lf 837764096207568940) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 1004413776973873164) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3244381) (lf 7231871355800711905300) (lf 12013707411)) (node (lf 133603213598867) (lf 11543085080) (lf 133603213598867) (lf 133603213598867)) (node (lf 12544308438262509879316) (lf 138550679928886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306159701) (lf 1004400584578973734) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 103914386186389) (lf 1008895936393117712) (lf 1044949469739221028) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 85769423536156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51132995575837) (lf 981897974504865856) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846315739) (lf 945859282216828988) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4764803079) (lf 3219847) (lf 15839518828) (lf 4764803079)) (node (lf 1035920284480454790) (lf 117660831105100) (lf 134152767569976) (lf 1035920284480454790)) (node (lf 50033081294923) (lf 92364077531176) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906709733) (lf 1826879) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743109) (lf 3506497) (lf 129751499767816) (lf 95117487743109)) (node (lf 59927477723173) (lf 123154966773776) (lf 120959835799626) (lf 59927477723173)) (node (lf 62127843434513) (lf 8265105209906579554348) (lf 62127843434513) (lf 62127843434513)) (node (lf 68726792233005) (lf 860285395295158292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85771907383428) (lf 3178857) (lf 114359142055956) (lf 85771907383428)) (node (lf 101717107859607) (lf 16643981336) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 16912449600) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1117027414004498644) (lf 945860936517435434) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 8117414157133615939724) (lf 756690503801831452) (lf 8560118003799113007142) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 1008892084880932892) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135030266232520916) (lf 138546787516480) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672121417788) (lf 13154115652) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1122313) (lf 3326221) (lf 7231754255613330292744) (lf 1122313)) (node (lf 31338833158153) (lf 1008923977362178134) (lf 8707773033276978577468) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 954855487496159272) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638257831) (lf 945860934235734024) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731956871) (lf 3195211) (lf 8560090967907697573900) (lf 9731956871)) (node (lf 3154485289) (lf 8043708236831480463376) (lf 120960372670546) (lf 3154485289)) (node (lf 63227757764691) (lf 100060658843694) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584211023) (lf 122606955348004) (lf 7584211023) (lf 7584211023))) (node (node (lf 963870385950048390) (lf 3309941) (lf 936839987327189028) (lf 963870385950048390)) (node (lf 66524279136297) (lf 123151745384472) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626206978131) (lf 123159664394326) (lf 67626206978131) (lf 67626206978131)) (node (lf 16577650871) (lf 891817741525762098) (lf 16577650871) (lf 16577650871))) (node (node (lf 1564827) (lf 11544059948) (lf 129753513033766) (lf 1564827)) (node (lf 1597507) (lf 7896161312436369653788) (lf 1597507) (lf 1597507)) (node (lf 12987084341976450695248) (lf 1117010363385823308) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 139104664395965) (lf 1004418178912763974) (lf 139104664395965) (lf 139104664395965)))))) (node (node (node (node (node (lf 90117) (lf 9445872513899808129212) (lf 990900776048754758) (lf 90117)) (node (lf 1826959) (lf 94568939356204) (lf 103365502009386) (lf 1826959)) (node (lf 1614019) (lf 8043744272225569259548) (lf 1614019) (lf 1614019)) (node (lf 141302345474257) (lf 123152819290188) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9740061028098951421956) (lf 3375385) (lf 7748299118475156291592) (lf 9740061028098951421956)) (node (lf 7046766601) (lf 119859854573658) (lf 9002947960054632546364) (lf 7046766601)) (node (lf 44535388921869) (lf 1008898683024703528) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 14966390792) (lf 15503777959) (lf 15503777959))) (node (node (lf 1187857) (lf 3375437) (lf 101164465455116) (lf 1187857)) (node (lf 7583686697) (lf 8265105194513416765456) (lf 129757136912476) (lf 7583686697)) (node (lf 102158438020455122562727954) (lf 117653516058670) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 131407344877774) (lf 122608163455012) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10330428900450345598996) (lf 3449251) (lf 1062942977795899428) (lf 10330428900450345598996)) (node (lf 66524279021593) (lf 1008919572671741976) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733439131) (lf 15033303136) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 945860937054306354) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1204363) (lf 2056415) (lf 1062972121162809418) (lf 1204363)) (node (lf 303139) (lf 1597516) (lf 7453331383668640809016) (lf 303139)) (node (lf 12027736550504854511682) (lf 8264916056523206393896) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 106994141370981130044981282) (lf 9150593980134220103758) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5033385995) (lf 3260709) (lf 6936804508817045258248) (lf 5033385995)) (node (lf 90068884478223274941366282) (lf 702640711002193936) (lf 8707800059272789360708) (lf 90068884478223274941366282)) (node (lf 59929625468941) (lf 11543248940) (lf 59929625468941) (lf 59929625468941)) (node (lf 15638241449) (lf 1004396184787566604) (lf 15638241449) (lf 15638241449))) (node (node (lf 7674566190327676371080) (lf 3293523) (lf 8707773006888699510796) (lf 7674566190327676371080)) (node (lf 1466419) (lf 1116978477548142616) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 117655261069358) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 120959097602084) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 3539327) (lf 13153894436) (lf 1286173)) (node (lf 138001394393267) (lf 8043537106642709839900) (lf 138001394393267) (lf 138001394393267)) (node (lf 51133398294557) (lf 102262098100282) (lf 51133398294557) (lf 51133398294557)) (node (lf 1121531563521933496) (lf 12819300408) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630814725) (lf 8658034753) (lf 1098993770618060882) (lf 4630814725)) (node (lf 30239724199943) (lf 102265521045562) (lf 8707773031077955321912) (lf 30239724199943)) (node (lf 15637995657) (lf 11274911784) (lf 15637995657) (lf 15637995657)) (node (lf 1876069) (lf 1117010363386036310) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3424567) (lf 111059801817096) (lf 42334217805837)) (node (lf 24741897609229) (lf 9664053264) (lf 8707800060372300988486) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 94565516705836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 14966423564) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161240211) (lf 3440993) (lf 103364025614356) (lf 14161240211)) (node (lf 8929061901273685835922) (lf 5100650520) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 117112149942421) (lf 123157785346106) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101522781798484) (lf 1004418176765280294) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 103914654638229) (lf 10939269144) (lf 15838576676) (lf 103914654638229)) (node (lf 33539064438813) (lf 116558702215196) (lf 33539064438813) (lf 33539064438813)) (node (lf 105181121531399715324264476) (lf 963886874261880896) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 9298289549712696230074) (lf 1044940129527726140) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4765048839) (lf 3326211) (lf 1044956066809110620) (lf 4765048839)) (node (lf 31338833174565) (lf 10939662412) (lf 7674728343549600366652) (lf 31338833174565)) (node (lf 58829979639883) (lf 92366493450280) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443547845) (lf 860268901815189512) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3227973) (lf 81373255860236) (lf 774698310208405636)) (node (lf 130304812884109) (lf 963849490866372624) (lf 8707908148962381332554) (lf 130304812884109)) (node (lf 12396716473473078771788) (lf 9298167914032467279916) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 110016824881924623227781164) (lf 945860935041040404) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 116558702747780) (lf 3342697) (lf 8117513229723985657876) (lf 116558702747780)) (node (lf 135801968320663) (lf 1116992771199516696) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248573974) (lf 917580) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 990896932791222314) (lf 8121147447) (lf 8121147447))) (node (node (lf 221199) (lf 89620667170844) (lf 7748515307749944885286) (lf 221199)) (node (lf 1135011022429847708) (lf 954848888547278876) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1135030266232471708) (lf 113257214492748) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180253) (lf 1044942878508122180) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 155655) (lf 1056863) (lf 1062972120894373958) (lf 155655)) (node (lf 4362346525) (lf 94568939651116) (lf 114360618450986) (lf 4362346525)) (node (lf 1613893) (lf 981870488190664732) (lf 1613893) (lf 1613893)) (node (lf 1013431976714698912) (lf 7896161339924160348238) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 92918464454789) (lf 3522841) (lf 747672307484622856) (lf 92918464454789)) (node (lf 128104447402121) (lf 1135030264486920288) (lf 134153036005436) (lf 128104447402121)) (node (lf 59929625469003) (lf 1134999473396514856) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528037642281) (lf 1062954524547579912) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5435957261) (lf 3457359) (lf 7453331359479384997900) (lf 5435957261)) (node (lf 4362444841) (lf 8265123208911926280208) (lf 134156257230956) (lf 4362444841)) (node (lf 133605361361107) (lf 138546787123246) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194665) (lf 122608834625572) (lf 7584194665) (lf 7584194665))) (node (node (lf 6107127819) (lf 3187075) (lf 882806686598234148) (lf 6107127819)) (node (lf 16644513974) (lf 1008923970718318616) (lf 16644513974) (lf 16644513974)) (node (lf 120410684874907) (lf 837769591349788726) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259417144) (lf 990896933328093234) (lf 13872528070710259417144) (lf 13872528070710259417144)))) (node (node (node (lf 1597587) (lf 2023615) (lf 13959422032) (lf 1597587)) (node (lf 1368227) (lf 14362894422) (lf 8117414170323392626744) (lf 1368227)) (node (lf 14430101703) (lf 837761893560336424) (lf 14430101703) (lf 14430101703)) (node (lf 1876163) (lf 963886876006727764) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3211559) (lf 8117396129536604045320) (lf 11476770955)) (node (lf 129204227498123) (lf 756683905322778640) (lf 9002956971651933814852) (lf 129204227498123)) (node (lf 43435743043599) (lf 119858310889516) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315742795) (lf 1004406080392364044) (lf 7315742795) (lf 7315742795))) (node (node (lf 936836693155217544) (lf 3424599) (lf 120955675049996) (lf 936836693155217544)) (node (lf 63225878437907) (lf 819747494782369816) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135158341) (lf 138546787516462) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 127550328922148) (lf 16577880275) (lf 16577880275))) (node (node (lf 51129237020685) (lf 10939924496) (lf 13288128548) (lf 51129237020685)) (node (lf 102816351084699) (lf 774704900902060060) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767885) (lf 117653516156992) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389615707) (lf 1062954527768805432) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10000375941) (lf 17249050873) (lf 14967079004) (lf 10000375941)) (node (lf 88859811120685952419553314) (lf 113260637044800) (lf 8560226100085774745656) (lf 88859811120685952419553314)) (node (lf 15638077577) (lf 123156577386536) (lf 15638077577) (lf 15638077577)) (node (lf 7047258149) (lf 9150593986731289870426) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017453136398098442) (lf 3522875) (lf 8560226073697495678984) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 1008885487811018768) (lf 127556637229126) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 954857684640301100) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930667) (lf 1062972117002059788) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46730922074131) (lf 3539297) (lf 8117450179329202356244) (lf 46730922074131)) (node (lf 30239992635415) (lf 524312) (lf 30239992635415) (lf 30239992635415)) (node (lf 134705007206549) (lf 13825065024) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028069) (lf 1004423674323501094) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 103914386137229) (lf 119859854393368) (lf 1062977062656868388) (lf 103914386137229)) (node (lf 68723839311917) (lf 10469900316) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766869) (lf 981902372551442496) (lf 139103053766869) (lf 139103053766869)) (node (lf 68727329366109) (lf 909834889686761540) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355786375) (lf 3178761) (lf 1099000919389798492) (lf 13355786375)) (node (lf 7046766631) (lf 954876381639639118) (lf 9002893916859104002108) (lf 7046766631)) (node (lf 99740291233316286277107722) (lf 954855485617045544) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047274535) (lf 860280996443275272) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3162439) (lf 909804095509135372) (lf 1171471)) (node (lf 1062952877763674252) (lf 1134986279256588304) (lf 129756331606096) (lf 1062952877763674252)) (node (lf 15101206735) (lf 622638) (lf 15101206735) (lf 15101206735)) (node (lf 1135037413930598572) (lf 14966489108) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5838659603) (lf 3342701) (lf 129752305074196) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 123151745286168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951430) (lf 123159127523406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712130791) (lf 1062972119015325738) (lf 16712130791) (lf 16712130791))) (node (node (lf 1319067) (lf 92369915854888) (lf 9002893904764476096550) (lf 1319067)) (node (lf 516155) (lf 85769423781916) (lf 516155) (lf 516155)) (node (lf 778327) (lf 981901273039798348) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 1098986074036666436) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1138821) (lf 115457138689183988937637950) (lf 13557555274) (lf 1138821)) (node (lf 6509830169) (lf 13086752814) (lf 107764085456946) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 1116978477548830748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 843877) (lf 8265105228598277226574) (lf 843877) (lf 843877))) (node (node (lf 756683911430455428) (lf 3522845) (lf 9127100424) (lf 756683911430455428)) (node (lf 127554691580040) (lf 756683904919994384) (lf 108864805060676) (lf 127554691580040)) (node (lf 59928820162629) (lf 837764092583591980) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196222757368004648) (lf 860268902083624972) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 79724190736521) (lf 3211601) (lf 7674728317161321299980) (lf 79724190736521)) (node (lf 7583834157) (lf 1134986279256981520) (lf 7583834157) (lf 7583834157)) (node (lf 120410953375891) (lf 954876376337989678) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584161873) (lf 114362027737124) (lf 7584161873) (lf 7584161873))) (node (node (lf 12550643867) (lf 3441021) (lf 1044936275599491108) (lf 12550643867)) (node (lf 1531963) (lf 136347495825432) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 1116992771199598646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775456441) (lf 1098983324385181746) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1409359877) (lf 9445859000902036996286) (lf 14093639762) (lf 1409359877)) (node (lf 10773348923201055662114) (lf 15033983072) (lf 107764488110136) (lf 10773348923201055662114)) (node (lf 14430036103) (lf 954855485616799784) (lf 14430036103) (lf 14430036103)) (node (lf 1892547) (lf 1008922872280514644) (lf 1892547) (lf 1892547))) (node (node (lf 11476885643) (lf 3309867) (lf 8117414143935113560072) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 8264898028930557345808) (lf 134153572876356) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 819749694476828716) (lf 131405666967755) (lf 131405666967755)) (node (lf 7181262891) (lf 1004411577950584844) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 3440987) (lf 8707854071681992327180) (lf 5570453523)) (node (lf 102816619585683) (lf 1116985074618007576) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 123157516910646) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 134153237332004) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280084) (lf 107212048007184) (lf 1062960569982205988) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 774704905331245084) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555702301) (lf 138546787221568) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980599019) (lf 1004410481660166204) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3162371) (lf 15571083368) (lf 1105927)) (node (lf 127005875314855) (lf 13087146048) (lf 120958627840056) (lf 127005875314855)) (node (lf 127557309087880) (lf 9150404808059149271080) (lf 127557309087880) (lf 127557309087880)) (node (lf 7852564549) (lf 14965792804) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 3375425) (lf 9002956938666584981512) (lf 95117487743115)) (node (lf 4094009357) (lf 9664200720) (lf 8117504252211544850506) (lf 4094009357)) (node (lf 44535523155985) (lf 94565516804140) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930637) (lf 81370236092436) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981046450943836164) (lf 3260771) (lf 111060607123476) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 14362001432) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364884) (lf 15033172032) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513108) (lf 1004410480452206634) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 6936696433977169445004) (lf 138551552344088) (lf 7231952430489609371686) (lf 6936696433977169445004)) (node (lf 11658900736126696652828) (lf 837755300114546716) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 123709890928797) (lf 1117015860944044096) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792889672658419804) (lf 945863686705791044) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355901063) (lf 3178765) (lf 1099008066416705644) (lf 13355901063)) (node (lf 3825541157) (lf 1008922875703066708) (lf 7674755365147364638780) (lf 3825541157)) (node (lf 1053962173398212802) (lf 1134999473396219944) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040927463) (lf 891817738707189768) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301723143) (lf 3293511) (lf 7231871351402665394188) (lf 5301723143)) (node (lf 3154468879) (lf 79172354015248) (lf 8707908152260916215888) (lf 3154468879)) (node (lf 123159329751184) (lf 917550) (lf 123159329751184) (lf 123159329751184)) (node (lf 138554371768492) (lf 1062972117538930708) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 12282159239) (lf 3506545) (lf 8707908119275567382548) (lf 12282159239)) (node (lf 35737953558553) (lf 113254932774936) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 14227996756) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 1004406082942500914) (lf 16577880247) (lf 16577880247))) (node (node (lf 1826977) (lf 1008898686447255592) (lf 8707800042780114944038) (lf 1826977)) (node (lf 1564855) (lf 8265069172313467502620) (lf 1564855) (lf 1564855)) (node (lf 1827031) (lf 981902372551442508) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 1004413780866187334) (lf 141304224522429) (lf 141304224522429))))) (node (node (node (node (lf 1138823) (lf 2105567) (lf 1004423676739420234) (lf 1138823)) (node (lf 10805813393) (lf 13087752250) (lf 8117504239017405317170) (lf 10805813393)) (node (lf 1026937276495052932) (lf 7600833269868454576168) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 8265123242996786741326) (lf 942183) (lf 942183))) (node (node (lf 5033271307) (lf 3522847) (lf 6936723444023752441864) (lf 5033271307)) (node (lf 32438747504683) (lf 963849490866044944) (lf 8560199085085080240196) (lf 32438747504683)) (node (lf 59928820162573) (lf 1008900880973807660) (lf 59928820162573) (lf 59928820162573)) (node (lf 136904835915945) (lf 76972189581324) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114908697043081) (lf 3162451) (lf 108861046964236) (lf 114908697043081)) (node (lf 7583637521) (lf 927827290380009496) (lf 7583637521) (lf 7583637521)) (node (lf 8043744303020015894674) (lf 981901273039798318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 516132) (lf 7852679219) (lf 7852679219))) (node (node (lf 12550627467) (lf 3383707) (lf 1044938474622779428) (lf 12550627467)) (node (lf 67623924949035) (lf 756690504405811228) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555817037) (lf 8265123229802647207990) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956185273) (lf 936853738202202168) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 2483134469) (lf 8658067553) (lf 1044950569250971730) (lf 2483134469)) (node (lf 1368103) (lf 100066497396790) (lf 108863999754296) (lf 1368103)) (node (lf 15637995717) (lf 1134999473395974184) (lf 15637995717) (lf 15637995717)) (node (lf 1925283) (lf 8265123247394833252438) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 3195187) (lf 107761266884616) (lf 1155085)) (node (lf 4094009387) (lf 774698305040252944) (lf 9003056050843736145988) (lf 4094009387)) (node (lf 131405532717255) (lf 927836086473326636) (lf 131405532717255) (lf 131405532717255)) (node (lf 15906726059) (lf 945832893937762316) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3277149) (lf 7748380189865518874644) (lf 14161191059)) (node (lf 837769598262853778) (lf 94562295316504) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785989) (lf 12482773050) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867093) (lf 828753597277077542) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 103914386186381) (lf 107212048302096) (lf 1062963868517138468) (lf 103914386186381)) (node (lf 1548349) (lf 102265050841116) (lf 1548349) (lf 1548349)) (node (lf 68725718556701) (lf 1008919572671742016) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846315707) (lf 1004418178241675324) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 16376127604) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 119857706909772) (lf 8560280143281303289912) (lf 8486322021408760414342)) (node (lf 58829174317131) (lf 927833887450071080) (lf 58829174317131) (lf 58829174317131)) (node (lf 16443580645) (lf 1564767) (lf 16443580645) (lf 16443580645))) (node (node (lf 95118293082253) (lf 3522881) (lf 134149546344456) (lf 95118293082253)) (node (lf 59926403915789) (lf 9664593936) (lf 127556905664586) (lf 59926403915789)) (node (lf 62128917192781) (lf 963864885774172204) (lf 62128917192781) (lf 62128917192781)) (node (lf 110016824881924623630630956) (lf 882810540257738772) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 954848892909928580) (lf 3211625) (lf 8117504222524730900500) (lf 954848892909928580)) (node (lf 135802102669479) (lf 100059853537304) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 13825065036) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 1004418177033715754) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414155484147122316) (lf 774708756574732316) (lf 103365233573926) (lf 8117414155484147122316)) (node (lf 139100905906333) (lf 85769423683612) (lf 139100905906333) (lf 139100905906333)) (node (lf 1008927827197329564) (lf 954876376337989708) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792886373586534460) (lf 14966882372) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 79790579942186610048679940) (lf 3457297) (lf 76974940848136) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 117658683834454) (lf 114361826410556) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 8043744278822639026216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 945830694914506760) (lf 16040911047) (lf 16040911047))) (node (node (lf 13892722831) (lf 3244363) (lf 8707664920497642422284) (lf 13892722831)) (node (lf 4362461229) (lf 9150512881256066826256) (lf 127557442535506) (lf 4362461229)) (node (lf 50033618214931) (lf 102259682132014) (lf 50033618214931) (lf 50033618214931)) (node (lf 7584210991) (lf 105015306240036) (lf 7584210991) (lf 7584210991))) (node (node (lf 13745439023113) (lf 3342709) (lf 11140382756) (lf 13745439023113)) (node (lf 66524279136281) (lf 7516815384) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961242) (lf 14362214486) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9150697582724241866934) (lf 1004411580500721714) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1826971) (lf 11543273516) (lf 134151559610406) (lf 1826971)) (node (lf 565315) (lf 8043735265026314502172) (lf 565315) (lf 565315)) (node (lf 12986944728738600452128) (lf 1135024762163740748) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 139104127525053) (lf 13289119814) (lf 139104127525053) (lf 139104127525053)))))) (node (node (node (node (node (lf 155653) (lf 9335178535360133824700) (lf 1004423676470984774) (lf 155653)) (node (lf 8191210140627507527822) (lf 107213927055404) (lf 8707709972986590625834) (lf 8191210140627507527822)) (node (lf 1630403) (lf 8265105201110486532124) (lf 1630403) (lf 1630403)) (node (lf 123709890896033) (lf 1135030259721961548) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 92918464454791) (lf 3408153) (lf 81372987424776) (lf 92918464454791)) (node (lf 57728185999369) (lf 123156241973344) (lf 120958896275516) (lf 57728185999369)) (node (lf 51132458688581) (lf 9150593959243499175976) (lf 51132458688581) (lf 51132458688581)) (node (lf 9076870068535266164902) (lf 990896930509520904) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973577) (lf 3539277) (lf 8117396131735627300876) (lf 1140973577)) (node (lf 4362461201) (lf 963849492611383312) (lf 134155183489116) (lf 4362461201)) (node (lf 120410953392339) (lf 123151745286190) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211053) (lf 107764957872164) (lf 7584211053) (lf 7584211053))) (node (node (lf 10330428900450345598984) (lf 3473785) (lf 936846584397053988) (lf 10330428900450345598984)) (node (lf 136901614297257) (lf 113257214492696) (lf 136901614297257) (lf 136901614297257)) (node (lf 138003542139083) (lf 138553498501216) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528070710259515496) (lf 1004418177570586674) (lf 13872528070710259515496) (lf 13872528070710259515496)))) (node (node (node (lf 1335435) (lf 2056383) (lf 1098989372571549770) (lf 1335435)) (node (lf 319523) (lf 13826023502) (lf 7674692312553558081592) (lf 319523)) (node (lf 12027664488512300269574) (lf 774711502401011752) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1892581) (lf 1117005965339525198) (lf 1892581) (lf 1892581))) (node (node (lf 5033517067) (lf 3309861) (lf 7231952413996934955016) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 7600761199080276983824) (lf 9002947964452679057476) (lf 90068884532266470469812234)) (node (lf 100344827939109294114897932) (lf 11543347244) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16712016041) (lf 860285394758287372) (lf 16712016041) (lf 16712016041))) (node (node (lf 936828446616682632) (lf 3342675) (lf 114358605185036) (lf 936828446616682632)) (node (lf 32439284424723) (lf 774711497837576216) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995625029) (lf 1008926169741606958) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 120952655151140) (lf 16846332147) (lf 16846332147))) (node (node (lf 15944730714125) (lf 734172510832263184) (lf 990899676335603748) (lf 15944730714125)) (node (lf 103916399583387) (lf 8264898035527627112476) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605901) (lf 8043735281518988918842) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058410315186360) (lf 12348809272) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 9463472261) (lf 8657969249) (lf 1099000918718709842) (lf 9463472261)) (node (lf 56628540203047) (lf 107214866874426) (lf 7748569360841078079544) (lf 56628540203047)) (node (lf 15638077637) (lf 113260972589096) (lf 15638077637) (lf 15638077637)) (node (lf 7315726437) (lf 1135024762163953750) (lf 7315726437) (lf 7315726437))) (node (node (lf 80999653353768227677749252) (lf 3506487) (lf 8707773004689676255240) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 79169132544016) (lf 9002947965552190685254) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 1116987273641459756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 1044940126306500620) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 3473761) (lf 7453367392674450538516) (lf 14161436819)) (node (lf 1499191) (lf 7516569624) (lf 1499191) (lf 1499191)) (node (lf 134704470319253) (lf 12483166266) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028083) (lf 12819152934) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 103914654638221) (lf 10939367448) (lf 16375513124) (lf 103914654638221)) (node (lf 68723570860077) (lf 117658213859356) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890978005) (lf 981901273039798336) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 891820491177246788) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 1062970471157170268) (lf 9597689991)) (node (lf 22542605918217) (lf 7516815427) (lf 107764756545596) (lf 22542605918217)) (node (lf 99740291233317385855918146) (lf 1116985074618204200) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1099008067021611204) (lf 666607518017028104) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 774704907479523466) (lf 3260741) (lf 8117234002149041668108) (lf 774704907479523466)) (node (lf 103365704237196) (lf 1008885487811166224) (lf 115462680232016) (lf 103365704237196)) (node (lf 12396644407632502292496) (lf 12214255662) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 139104127639725) (lf 945837291984273428) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1677910023) (lf 3178861) (lf 9002956945263654748180) (lf 1677910023)) (node (lf 7010591510958326464662) (lf 5100797976) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804116164807) (lf 16912449612) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798679) (lf 1044940128319766570) (lf 7986798679) (lf 7986798679))) (node (node (lf 778267) (lf 927831143905607708) (lf 107763280150566) (lf 778267)) (node (lf 138551150084252) (lf 963856087936237596) (lf 138551150084252) (lf 138551150084252)) (node (lf 1826911) (lf 1117005965339246668) (lf 1826911) (lf 1826911)) (node (lf 139105067180221) (lf 1062957277017636932) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 155659) (lf 1007735) (lf 1098987173548294214) (lf 155659)) (node (lf 6509830173) (lf 94565516730412) (lf 129753781469226) (lf 6509830173)) (node (lf 11953940565911115702338) (lf 9298140883638609985564) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1153045214564941984) (lf 8043735292514105196622) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 9731907717) (lf 3375389) (lf 828737101985251336) (lf 9731907717)) (node (lf 128105521160329) (lf 136352529055856) (lf 8560280145480326545468) (lf 128105521160329)) (node (lf 51132458688525) (lf 9298275998224501112872) (lf 51132458688525) (lf 51132458688525)) (node (lf 13282196226605860044900) (lf 1062924286098661384) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2214731785) (lf 3490127) (lf 103363488743436) (lf 2214731785)) (node (lf 3020234769) (lf 1008885488885170192) (lf 8707908158857985982556) (lf 3020234769)) (node (lf 120410819158163) (lf 116553870311470) (lf 120410819158163) (lf 120410819158163)) (node (lf 8657969261) (lf 111063492804644) (lf 8657969261) (lf 8657969261))) (node (node (lf 6107389979) (lf 3219847) (lf 936849882931986468) (lf 6107389979)) (node (lf 136351858475176) (lf 117655261069336) (lf 136351858475176) (lf 136351858475176)) (node (lf 9224371956933029675210) (lf 100060658925622) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710125199416) (lf 1044940128856637490) (lf 13872528070710125199416) (lf 13872528070710125199416)))) (node (node (node (lf 7158066364012550996100) (lf 1958111) (lf 14966980688) (lf 7158066364012550996100)) (node (lf 1400995) (lf 14631067738) (lf 8560136028093227171896) (lf 1400995)) (node (lf 15503843527) (lf 92363272077352) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 9298122900026426048596) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3309863) (lf 8560117987306438590472) (lf 13624254603)) (node (lf 837764100167843978) (lf 756683906530738192) (lf 120959433146436) (lf 837764100167843978)) (node (lf 100949364644900102929465358) (lf 123156845821996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315742763) (lf 882810539720867852) (lf 7315742763) (lf 7315742763))) (node (node (lf 1204243) (lf 3490135) (lf 127552744914956) (lf 1204243)) (node (lf 11289920815357227327522) (lf 92363272028184) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 46734814781461) (lf 12214337590) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 129755190755364) (lf 16577880243) (lf 16577880243))) (node (node (lf 51131384569877) (lf 13087408144) (lf 936859778536783908) (lf 51131384569877)) (node (lf 138001260109979) (lf 94568469331996) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057749) (lf 123151745384512) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389615675) (lf 1062950674377728056) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 13221601413) (lf 17249050849) (lf 15570108479) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 117658683621440) (lf 8707800052675719594040) (lf 88859811084653856798556166)) (node (lf 127557309087940) (lf 11275206696) (lf 127557309087940) (lf 127557309087940)) (node (lf 7852630117) (lf 9298167939321234718810) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017453136196747268) (lf 3277117) (lf 8707800026287440527368) (lf 81000834017453136196747268)) (node (lf 4094009381) (lf 79172353769488) (lf 129755660517446) (lf 4094009381)) (node (lf 1712209) (lf 963864884029259820) (lf 1712209) (lf 1712209)) (node (lf 62129722712141) (lf 1098983321835044876) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 46731190542357) (lf 3162467) (lf 8707745989688981749780) (lf 46731190542357)) (node (lf 65424633258023) (lf 622616) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470204565) (lf 14227767360) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104933028053) (lf 860285396771553322) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 121506572181645) (lf 123156241842200) (lf 1099005860212703268) (lf 121506572181645)) (node (lf 68723839311901) (lf 138548935098396) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 1008923970718318656) (lf 121510733455517) (lf 121510733455517)) (node (lf 68727329366077) (lf 909834883244310596) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3211529) (lf 1062977062656868447) (lf 11208351879)) (node (lf 31338833174537) (lf 963883580894396494) (lf 7674737350748855124028) (lf 31338833174537)) (node (lf 99740291233317385788735498) (lf 1008898681950797864) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927719) (lf 860285394489851912) (lf 7449927719) (lf 7449927719))) (node (node (lf 3154255887) (lf 3211591) (lf 9395535884) (lf 3154255887)) (node (lf 1062952877763674252) (lf 927820693310636048) (lf 134154378182736) (lf 1062952877763674252)) (node (lf 14027448465) (lf 14227767342) (lf 14027448465) (lf 14027448465)) (node (lf 130307833233580) (lf 1044940126843371540) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5838921751) (lf 3285391) (lf 134150351650836) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 7516717080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999917328870719638) (lf 13825343566) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16712130775) (lf 1098983323848310826) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319063) (lf 107213658374184) (lf 7674755353052736733222) (lf 1319063)) (node (lf 516151) (lf 1134992876326453276) (lf 516151) (lf 516151)) (node (lf 778319) (lf 1008922871206674508) (lf 778319) (lf 778319)) (node (lf 141304224719037) (lf 1099000917779185732) (lf 141304224719037) (lf 141304224719037))))) (node (node (node (node (lf 1204357) (lf 2105595) (lf 13556768842) (lf 1204357)) (node (lf 4362346513) (lf 123156241842222) (lf 8707746006181656166450) (lf 4362346513)) (node (lf 97926681115943859833552900) (lf 774711497971826728) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 963883577471844430) (lf 876645) (lf 876645))) (node (node (lf 1138699) (lf 3359007) (lf 990866690986508296) (lf 1138699)) (node (lf 1044936279962468488) (lf 79167924404240) (lf 7674755369545411149892) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 94562295332908) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282196226605860044840) (lf 666609717040283660) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 114908697059469) (lf 3244369) (lf 107761535320076) (lf 114908697059469)) (node (lf 7583670289) (lf 756690501989793816) (lf 7583670289) (lf 7583670289)) (node (lf 133605092909203) (lf 981897974504865838) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991999184976) (lf 115461539381284) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 14698127515) (lf 3506557) (lf 936852081955274788) (lf 14698127515)) (node (lf 33539064487979) (lf 756690502392545308) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 981884780365316150) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283625) (lf 860290895269298232) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 2483101701) (lf 2105473) (lf 14966997074) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 1335408) (lf 8117450199120411656248) (lf 88255274378863047984037892)) (node (lf 127008023109831) (lf 1008898681950552104) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 9150593983432754987092) (lf 1892515) (lf 1892515))) (node (node (lf 13624369291) (lf 3326251) (lf 8560136001704948105224) (lf 13624369291)) (node (lf 1053944578863022218) (lf 756683909751963664) (lf 8560280149878373056580) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 819749697698054188) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040960235) (lf 909832137485139980) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3490139) (lf 9932406804) (lf 10134659219)) (node (lf 133603213631667) (lf 1134999473395925016) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045589) (lf 12214730806) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 134155384815652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280076) (lf 954852740864573456) (lf 13959299108) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 10469359644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057693) (lf 954876376337989696) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 891817742196850748) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 15839256684) (lf 1006706695)) (node (lf 819747502366670982) (lf 138549404860480) (lf 127555697705016) (lf 819747502366670982)) (node (lf 127557309071496) (lf 837761893963087912) (lf 127557309071496) (lf 127557309071496)) (node (lf 7852564517) (lf 12818571300) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049483) (lf 3408193) (lf 120955406614536) (lf 95118293049483)) (node (lf 7315234829) (lf 9664299024) (lf 8707800062571324244042) (lf 7315234829)) (node (lf 62128917192783) (lf 927836088755142700) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930605) (lf 1004393986301149204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108525670547) (lf 3309923) (lf 8117477200926966628372) (lf 117108525670547)) (node (lf 101717107957911) (lf 15033171992) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098995421161226388) (lf 917568) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135043461982863588) (lf 891817740988891178) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 8117288054694580748428) (lf 756690501989851164) (lf 7674674288259443916838) (lf 8117288054694580748428)) (node (lf 103916399599773) (lf 85767007764508) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103322218653) (lf 1135030259721961536) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 1004418178778546244) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13356032135) (lf 3244301) (lf 5460866824533992112136) (lf 13356032135)) (node (lf 2751766537) (lf 116561319690324) (lf 111063291478076) (lf 2751766537)) (node (lf 981897982089117834) (lf 8265069178910537269288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577798375) (lf 909832137216704520) (lf 16577798375) (lf 16577798375))) (node (node (lf 5301985295) (lf 3342663) (lf 6936741460621285212172) (lf 5301985295)) (node (lf 25841409253391) (lf 7822347307946563190800) (lf 9003056057440805912656) (lf 25841409253391)) (node (lf 1728595) (lf 16643981358) (lf 1728595) (lf 1728595)) (node (lf 7584211051) (lf 1098983322371915796) (lf 7584211051) (lf 7584211051))) (node (node (lf 14429642887) (lf 3178869) (lf 828753594659684388) (lf 14429642887)) (node (lf 66524816023607) (lf 117653516156952) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 138552693194836) (lf 1794139) (lf 1794139)) (node (lf 16577781975) (lf 882810542271004722) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269911) (lf 92369916395560) (lf 9002956955159259398182) (lf 1269911)) (node (lf 4362575929) (lf 927827292662120476) (lf 4362575929) (lf 4362575929)) (node (lf 1827023) (lf 1008923970718318668) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 945864786217418822) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1204359) (lf 2105535) (lf 1044946171204460618) (lf 1204359)) (node (lf 15100813469) (lf 1335360) (lf 127555295051826) (lf 15100813469)) (node (lf 1630279) (lf 7822194198753371848744) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 981897975981359182) (lf 942187) (lf 942187))) (node (node (lf 2885804043) (lf 3178789) (lf 7674593206973476683784) (lf 2885804043)) (node (lf 58827831894059) (lf 79172353589264) (lf 8707773037675025088580) (lf 58827831894059)) (node (lf 59929625468997) (lf 94565516558380) (lf 59929625468997) (lf 59929625468997)) (node (lf 15638257833) (lf 122604942032908) (lf 15638257833) (lf 15638257833))) (node (node (lf 114909770817677) (lf 3195219) (lf 7674755338759085572108) (lf 114909770817677)) (node (lf 7583834129) (lf 963856087935844376) (lf 7583834129) (lf 7583834129)) (node (lf 8929188018558074372242) (lf 1008922871206674478) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332435) (lf 1564708) (lf 8255332435) (lf 8255332435))) (node (node (lf 14698111115) (lf 3441023) (lf 1098981670956531748) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 7600815248872875294748) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057755) (lf 9150593966940080570422) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 945860937456959544) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 4630618117) (lf 8658067521) (lf 1062964973599031378) (lf 4630618117)) (node (lf 30239724216359) (lf 1008906383028650038) (lf 7674755362948341383224) (lf 30239724216359)) (node (lf 13356277897) (lf 100066832859176) (lf 13356277897) (lf 13356277897)) (node (lf 1990851) (lf 981902374027870294) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 3309875) (lf 8707745983091911983112) (lf 24740957921293)) (node (lf 3020251149) (lf 774698305845559312) (lf 9003074065242245660740) (lf 3020251149)) (node (lf 113813078204559) (lf 954857684640202796) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 1004418175020449804) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3318163) (lf 9002758786880050085908) (lf 12013723795)) (node (lf 1089973376620322978) (lf 94565516541976) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206611) (lf 12482871354) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434676557187077582389332) (lf 1004410480183771174) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 121506572230797) (lf 1135014318145765392) (lf 14093533220) (lf 121506572230797)) (node (lf 35738222026797) (lf 10469507100) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718491165) (lf 113257214492736) (lf 68725718491165) (lf 68725718491165)) (node (lf 16846250203) (lf 12819333180) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 16375513183) (lf 4764852231)) (node (lf 1035927981061849222) (lf 119859854393420) (lf 8707854095871248138296) (lf 1035927981061849222)) (node (lf 43435877294091) (lf 954855485616947240) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638241477) (lf 129755190755423) (lf 15638241477) (lf 15638241477))) (node (node (lf 95118293049477) (lf 3547567) (lf 8560280116893024223240) (lf 95118293049477)) (node (lf 103915460059277) (lf 819734301314039824) (lf 129755928952906) (lf 103915460059277)) (node (lf 53331750395921) (lf 8265123224305089069100) (lf 53331750395921) (lf 53331750395921)) (node (lf 110016382146554406048989228) (lf 1004411578487455764) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 116558702747794) (lf 3228009) (lf 8560226080294565445652) (lf 116558702747794)) (node (lf 135802102669463) (lf 100060658843672) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 14227767372) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982748884) (lf 12819185706) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 8117414157133615890572) (lf 10940022812) (lf 8560136018197622521894) (lf 8117414157133615890572)) (node (lf 103916332482716) (lf 1116978477548437532) (lf 103916332482716) (lf 103916332482716)) (node (lf 9298167940976811344028) (lf 963883575726948428) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139105067245805) (lf 990899682979577924) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9740061023700435124228) (lf 3277077) (lf 8707493781512778776584) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 117660831318102) (lf 8117504244514963456060) (lf 57727112224777)) (node (lf 44535388921925) (lf 8265105207707556298792) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911015) (lf 1004418174752014344) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706443) (lf 3260747) (lf 7231952416195958210572) (lf 13892706443)) (node (lf 3154485265) (lf 9298086833846011674640) (lf 134154512400466) (lf 3154485265)) (node (lf 102158438020456222141603906) (lf 1135009369000722478) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7449731119) (lf 122607492284452) (lf 7449731119) (lf 7449731119))) (node (node (lf 31337759301641) (lf 3252619) (lf 1044926379994693668) (lf 31337759301641)) (node (lf 35737953443865) (lf 136347495530520) (lf 35737953443865) (lf 35737953443865)) (node (lf 104576584825608357357895706) (lf 138552827412566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2039929) (lf 909832140035276850) (lf 2039929) (lf 2039929))) (node (node (lf 1237135) (lf 13087637548) (lf 6936777505910978658346) (lf 1237135)) (node (lf 581699) (lf 8265096193911231774748) (lf 581699) (lf 581699)) (node (lf 12987084341976450695200) (lf 1008926169741606988) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445872513900345131228) (lf 13288333382) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 286725) (lf 9445872510601273245884) (lf 1062958376529264710) (lf 286725)) (node (lf 2214830105) (lf 927836092177694764) (lf 107763548586026) (lf 2214830105)) (node (lf 1663171) (lf 963856089681149980) (lf 1663171) (lf 1663171)) (node (lf 141302345474209) (lf 136347495825484) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 9731907719) (lf 3424537) (lf 8117233999950018412552) (lf 9731907719)) (node (lf 101716168335497) (lf 123158389456992) (lf 127555966140476) (lf 101716168335497)) (node (lf 59928551710789) (lf 9298167911833444024360) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 990866691188293640) (lf 1908841) (lf 1908841))) (node (node (lf 1140957193) (lf 3359055) (lf 8707691942095406694412) (lf 1140957193)) (node (lf 7583834159) (lf 9150548910053085855760) (lf 129757942218856) (lf 7583834159)) (node (lf 133605092925651) (lf 7516717102) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211049) (lf 122608700391460) (lf 7584211049) (lf 7584211049))) (node (node (lf 3959660571) (lf 3506553) (lf 11945787428) (lf 3959660571)) (node (lf 12416630952) (lf 963886874261880856) (lf 12416630952) (lf 12416630952)) (node (lf 121510733373595) (lf 16643981424) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872528070710259515448) (lf 12819251250) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1597579) (lf 2023663) (lf 1099000918181838922) (lf 1597579)) (node (lf 352291) (lf 14227767363) (lf 7748479288848530505784) (lf 352291)) (node (lf 12027736546106338197510) (lf 9150359772062875484200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925349) (lf 1135020364117442638) (lf 1925349) (lf 1925349))) (node (node (lf 9597722763) (lf 3326245) (lf 7674674271766769500168) (lf 9597722763)) (node (lf 102815948431499) (lf 7895909104260166680592) (lf 115461874925636) (lf 102815948431499)) (node (lf 1695823) (lf 113261241024556) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425576) (lf 1004400582834143244) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 936836693155233932) (lf 3424597) (lf 8707800028486463782924) (lf 936836693155233932)) (node (lf 63225878470707) (lf 92362064068632) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045651) (lf 123152819290158) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 122610311200804) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143888187405) (lf 774708755769425936) (lf 1062957271447273508) (lf 18143888187405)) (node (lf 138001394393259) (lf 756690506821730332) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398229021) (lf 113254932774976) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058410180968632) (lf 14966784056) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 10000343173) (lf 8657969217) (lf 14765514844) (lf 10000343173)) (node (lf 56628003266567) (lf 1135009369000796218) (lf 114361557975096) (lf 56628003266567)) (node (lf 14027366537) (lf 116559507521576) (lf 14027366537) (lf 14027366537)) (node (lf 7852597349) (lf 9298276023513268551766) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000833945388945089052676) (lf 3440955) (lf 114358336749576) (lf 81000833945388945089052676)) (node (lf 33538124898317) (lf 79169937850384) (lf 115462009143366) (lf 33538124898317)) (node (lf 8781650092566125297806) (lf 1135001672419377196) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 1044912086343999500) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 7748515297854340235284) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 12214255640) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 138550948364346) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641320661) (lf 11140849702) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 121506840682637) (lf 13086851096) (lf 1044956066809085988) (lf 121506840682637)) (node (lf 68723570860061) (lf 119857237147676) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103322218715) (lf 1008922871206674496) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084845) (lf 891820484734795844) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10134560903) (lf 3416479) (lf 1062970465587028060) (lf 10134560903)) (node (lf 57727112241189) (lf 13087146060) (lf 8117450201319434911804) (lf 57727112241189)) (node (lf 99739700883462732043010058) (lf 1134999473396121640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1892455) (lf 105012487553032) (lf 1892455) (lf 1892455))) (node (node (lf 774704907278172292) (lf 3293509) (lf 765688905285795852) (lf 774704907278172292)) (node (lf 129754989961386) (lf 79172353916944) (lf 120960238452816) (lf 129754989961386)) (node (lf 12396716465226540220432) (lf 12482723886) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 139104127590573) (lf 12819005460) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3691192343) (lf 3244397) (lf 120956211920916) (lf 3691192343)) (node (lf 9076653869361651925158) (lf 117653516058648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118211661586583) (lf 116562057658446) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 1062954526829281322) (lf 7986667575) (lf 7986667575))) (node (node (lf 778263) (lf 89620667564060) (lf 8117450189224807006246) (lf 778263)) (node (lf 1564735) (lf 981870486714155036) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 1135020364117164108) (lf 794719) (lf 794719)) (node (lf 139105067049149) (lf 1062957271447494724) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1007711) (lf 945866978798223434) (lf 77978150488493595035746308)) (node (lf 2214797329) (lf 1335342) (lf 134151828045866) (lf 2214797329)) (node (lf 11953868503918561476612) (lf 1008892085954936860) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9445746397716005126304) (lf 954876378217087054) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 11342520453) (lf 3391773) (lf 846751500763168776) (lf 11342520453)) (node (lf 101166412513416) (lf 138551552344176) (lf 8707854098070271393852) (lf 101166412513416)) (node (lf 59928551710733) (lf 11543101484) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487820840) (lf 1098983321566609416) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5435957257) (lf 3539279) (lf 8707709956493916209164) (lf 5435957257)) (node (lf 7583670313) (lf 9150593946049359642640) (lf 9003074085033454960744) (lf 7583670313)) (node (lf 133604958691475) (lf 123151745384494) (lf 133604958691475) (lf 133604958691475)) (node (lf 7584194641) (lf 111057050353700) (lf 7584194641) (lf 7584194641))) (node (node (lf 10537361555) (lf 3391869) (lf 12348489764) (lf 10537361555)) (node (lf 136351858475176) (lf 123152819290136) (lf 136351858475176) (lf 136351858475176)) (node (lf 8191345281055680184474) (lf 981884780365217846) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554793) (lf 1062954527366152242) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1089541) (lf 1958079) (lf 1062972121565462608) (lf 1089541)) (node (lf 1466531) (lf 14631329882) (lf 7453367412465659838520) (lf 1466531)) (node (lf 13893165191) (lf 92364077383720) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 8265123246295321624660) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3162411) (lf 7674692286165279014920) (lf 11476787339)) (node (lf 1053944578930204834) (lf 7822176171160722800656) (lf 127556503011396) (lf 1053944578930204834)) (node (lf 100949364644900102929432590) (lf 11543642156) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449960491) (lf 882782499154460684) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422724115) (lf 3359067) (lf 129751768203276) (lf 3422724115)) (node (lf 11289920813158002606098) (lf 92364077334552) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327135158293) (lf 12214435894) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 129749620613156) (lf 16846315731) (lf 16846315731))) (node (node (lf 51131384569869) (lf 837759150552727568) (lf 13556596772) (lf 51131384569869)) (node (lf 138001260044443) (lf 774704902110019612) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555767837) (lf 7516815424) (lf 53332555767837) (lf 53332555767837)) (node (lf 8255135803) (lf 1098983324787834936) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13221666949) (lf 17249018081) (lf 15570821224) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 123156241842240) (lf 9002947957855609290808) (lf 88859811120682653817520134)) (node (lf 114362498449544) (lf 138549740404776) (lf 114362498449544) (lf 114362498449544)) (node (lf 7315693637) (lf 1117015860944175200) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000834017453136398098436) (lf 3326269) (lf 9002947931467330224136) (lf 81000834017453136398098436)) (node (lf 3020201997) (lf 1116971880478523408) (lf 134153707094086) (lf 3020201997)) (node (lf 53331750412365) (lf 981879282807177260) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478797) (lf 1099000914021089292) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182728842672787832836) (lf 3195235) (lf 9002893894868871446548) (lf 10182728842672787832836)) (node (lf 93696104730989123407855638) (lf 13825064984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364932) (lf 14362001472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905641205973) (lf 1004400584847409194) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 121508719730837) (lf 10939662360) (lf 1099008059235991588) (lf 121508719730837)) (node (lf 68723570745373) (lf 819740898383806492) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103053766813) (lf 117655261069376) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329235005) (lf 1004413780731969604) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 1099005865245966440) (lf 13355835527)) (node (lf 57728185999399) (lf 113262784806990) (lf 108864268189756) (lf 57728185999399)) (node (lf 129207314800843) (lf 92366493548584) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798631) (lf 860288693024784392) (lf 7986798631) (lf 7986798631))) (node (node (lf 5301739535) (lf 3227975) (lf 990868890009763852) (lf 5301739535)) (node (lf 129754989961356) (lf 963849490866470928) (lf 8707854109065387671632) (lf 129754989961356)) (node (lf 123709085573265) (lf 14630469678) (lf 123709085573265) (lf 123709085573265)) (node (lf 138554371817644) (lf 1062954525352886292) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 12282159251) (lf 3457393) (lf 8707854076080038838292) (lf 12282159251)) (node (lf 1515577) (lf 136347495432216) (lf 1515577) (lf 1515577)) (node (lf 1108007568553951382) (lf 119860995244116) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712130743) (lf 1099000916034355242) (lf 16712130743) (lf 16712130743))) (node (node (lf 1319055) (lf 92369916002344) (lf 114360350015526) (lf 1319055)) (node (lf 516143) (lf 7896134290838605381660) (lf 516143) (lf 516143)) (node (lf 1843423) (lf 116555749425228) (lf 1843423) (lf 1843423)) (node (lf 141304224653533) (lf 909835989198389318) (lf 141304224653533) (lf 141304224653533))))) (node (node (node (node (lf 1335429) (lf 2105591) (lf 14966931530) (lf 1335429)) (node (lf 6509830161) (lf 13087146030) (lf 8707773027779420438578) (lf 6509830161)) (node (lf 15369674949) (lf 94569274638376) (lf 15369674949) (lf 15369674949)) (node (lf 942181) (lf 9150548944137946316878) (lf 942181) (lf 942181))) (node (node (lf 1006739467) (lf 3440927) (lf 1044909887320260616) (lf 1006739467)) (node (lf 127555698237576) (lf 9663873040) (lf 111063828348996) (lf 127555698237576)) (node (lf 59929625501773) (lf 94563100639276) (lf 59929625501773) (lf 59929625501773)) (node (lf 13282196226605860028456) (lf 1004384090159480844) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 114908697059465) (lf 3293521) (lf 8117450174931155845132) (lf 114908697059465)) (node (lf 4362412049) (lf 819740897712504856) (lf 4362412049) (lf 4362412049)) (node (lf 133605361344659) (lf 1117005965339246638) (lf 133605361344659) (lf 133605361344659)) (node (lf 1990771) (lf 115455096930340) (lf 1990771) (lf 1990771))) (node (node (lf 12550627475) (lf 3539325) (lf 12616957988) (lf 12550627475)) (node (lf 67624059232307) (lf 92369446043676) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810525) (lf 1116992771199696950) (lf 1810525) (lf 1810525)) (node (lf 141303956283577) (lf 882810542673657912) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 4630585349) (lf 8658067577) (lf 1004423677276291154) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 16912449603) (lf 8560172056890246201400) (lf 10773348921001831055364)) (node (lf 8486466157489704943750) (lf 92366493302824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 9298167936022699835476) (lf 1990891) (lf 1990891))) (node (node (lf 13624500363) (lf 3244337) (lf 7453367386077380771848) (lf 13624500363)) (node (lf 1417261) (lf 9297915697060171284496) (lf 8707854102468317904964) (lf 1417261)) (node (lf 131405666967751) (lf 837764092986343468) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846266603) (lf 909804096918732812) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3539291) (lf 990873288056274964) (lf 10403094675)) (node (lf 133602945163411) (lf 94561087356952) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135043605) (lf 136351656640566) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 1004396186532397094) (lf 2007157) (lf 2007157))) (node (node (lf 86322065875085) (lf 954870333050617872) (lf 990906273405468708) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 85766202310684) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718556749) (lf 963883575726948416) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980598971) (lf 909830485197799484) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2617319431) (lf 3195139) (lf 15838576735) (lf 2617319431)) (node (lf 1035927981128999074) (lf 117658683621452) (lf 129754720993336) (lf 1035927981128999074)) (node (lf 1663051) (lf 837761897184313384) (lf 1663051) (lf 1663051)) (node (lf 6778560549) (lf 107764958093380) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720901) (lf 3440961) (lf 127552476479496) (lf 86321394720901)) (node (lf 33538124849165) (lf 116557896908816) (lf 115462277578826) (lf 33538124849165)) (node (lf 53331750412305) (lf 8043735273822407524396) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722466349) (lf 860280997248581652) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108525670533) (lf 3342691) (lf 8707773011286746021908) (lf 117108525670533)) (node (lf 135802102669491) (lf 917528) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002017000365523092) (lf 16643981376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982863572) (lf 909832139498405930) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8117414157133615939732) (lf 756694358065217564) (lf 101166210285606) (lf 8117414157133615939732)) (node (lf 139100906021037) (lf 927827290380304412) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053717661) (lf 136347495825472) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 13154902084) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 7305658333200028598407) (lf 3293453) (lf 630578717038575624) (lf 7305658333200028598407)) (node (lf 7046766629) (lf 1008923975214694486) (lf 8117477222917199183932) (lf 7046766629)) (node (lf 1053955576127045770) (lf 927833889731887144) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257863) (lf 909801897895477256) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 3162443) (lf 8707628891700623392780) (lf 9731956875)) (node (lf 61026049810471) (lf 7896134284241535614992) (lf 9003074071839315427408) (lf 61026049810471)) (node (lf 50033618231379) (lf 16912449582) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211047) (lf 105014769303588) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429905047) (lf 3277173) (lf 846767993437601828) (lf 14429905047)) (node (lf 31339772715033) (lf 119852807847960) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398278219) (lf 119861129461846) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577781943) (lf 1004410480989077554) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269903) (lf 107213658914856) (lf 127554489745446) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 9150512887853136592924) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 117655261069388) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 945864779774967878) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1335431) (lf 2056439) (lf 1062960575552520266) (lf 1335431)) (node (lf 15100813457) (lf 1597504) (lf 8707908135768241799218) (lf 15100813457)) (node (lf 47834057990151) (lf 7895981175048344272936) (lf 47834057990151) (lf 47834057990151)) (node (lf 942147) (lf 9150566958536455831630) (lf 942147) (lf 942147))) (node (node (lf 5033287691) (lf 3195173) (lf 91268592222216) (lf 5033287691)) (node (lf 90067113590792198824411146) (lf 6198808649475800924176) (lf 114362363281476) (lf 90067113590792198824411146)) (node (lf 51132458639373) (lf 100067101294636) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712016101) (lf 860280996711710732) (lf 16712016101) (lf 16712016101))) (node (node (lf 114909770817673) (lf 3227987) (lf 111060070252556) (lf 114909770817673)) (node (lf 11215908652483279650832) (lf 1008892084880637976) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 8929206032956583854226) (lf 116555749425198) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332403) (lf 778276) (lf 8255332403) (lf 8255332403))) (node (node (lf 14698373275) (lf 3473791) (lf 909834881834975268) (lf 14698373275)) (node (lf 103916399648939) (lf 7822176177757792567324) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555816989) (lf 102259682181178) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 1004418177973239864) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483200005) (lf 8658034801) (lf 1062964968028889170) (lf 2483200005)) (node (lf 30239321546759) (lf 100066497790006) (lf 111063023042616) (lf 30239321546759)) (node (lf 15638077639) (lf 102265856147496) (lf 15638077639) (lf 15638077639)) (node (lf 1990819) (lf 1008923971792142422) (lf 1990819) (lf 1990819))) (node (node (lf 42333143965709) (lf 3326259) (lf 9002893888271801679880) (lf 42333143965709)) (node (lf 7315234859) (lf 8264916043329066860560) (lf 111063962566726) (lf 7315234859)) (node (lf 131405532717199) (lf 981879282807078956) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943787) (lf 12818939916) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3375457) (lf 97866467393556) (lf 14161207443)) (node (lf 1089971177395601554) (lf 376856) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510330785941) (lf 116560715481146) (lf 121510330785941) (lf 121510330785941)) (node (lf 13724936103172250681444) (lf 1004411579695415334) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 121508719730843) (lf 107212852920344) (lf 14764703780) (lf 121508719730843)) (node (lf 35738222026781) (lf 10469605404) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983244) (lf 1117005965339246656) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16846250171) (lf 12617244732) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2617434119) (lf 3293443) (lf 16376389748) (lf 2617434119)) (node (lf 1384489) (lf 123156241842252) (lf 8707908139066776682552) (lf 1384489)) (node (lf 58829979623499) (lf 981877083783823400) (lf 58829979623499) (lf 58829979623499)) (node (lf 16443613413) (lf 860264503768612872) (lf 16443613413) (lf 16443613413))) (node (node (lf 6346382602072256233604) (lf 3178821) (lf 666609713080860684) (lf 6346382602072256233604)) (node (lf 130304812884139) (lf 837748699823554576) (lf 134153975529546) (lf 130304812884139)) (node (lf 62127843418129) (lf 981879284283686956) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623630434348) (lf 909832138022010900) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 116558232961156) (lf 3260777) (lf 8707800032884510294036) (lf 116558232961156)) (node (lf 100617327796375) (lf 981884780365135896) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 14630469708) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 11409285162) (lf 2023543) (lf 2023543))) (node (node (lf 778273) (lf 13087506460) (lf 7453367402570055188518) (lf 778273)) (node (lf 138551150198956) (lf 1134992876326354972) (lf 138551150198956) (lf 138551150198956)) (node (lf 1135030266232520860) (lf 981897974504865868) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 990899676537126980) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9740061028098481635332) (lf 3293461) (lf 666607514057605128) (lf 9740061028098481635332)) (node (lf 3825541129) (lf 1008926174237950042) (lf 8560226102284798001212) (lf 3825541129)) (node (lf 51132727140427) (lf 8265123222106065813544) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781959) (lf 12818907144) (lf 16577781959) (lf 16577781959))) (node (node (lf 13892706439) (lf 3293515) (lf 7453313345080875483148) (lf 13892706439)) (node (lf 7583686701) (lf 7896161305839299887120) (lf 9003002015344788996178) (lf 7583686701)) (node (lf 102157552558725185994768402) (lf 5100797998) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040943823) (lf 105015708942372) (lf 16040943823) (lf 16040943823))) (node (node (lf 18143619751945) (lf 3375481) (lf 846770192460890148) (lf 18143619751945)) (node (lf 66524816023593) (lf 963883575726948376) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 123159932829786) (lf 121510733439179) (lf 121510733439179)) (node (lf 66528440295481) (lf 1004413779524010034) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1564823) (lf 837764099630121004) (lf 101166478721066) (lf 1564823)) (node (lf 614467) (lf 9150539909450900865052) (lf 614467) (lf 614467)) (node (lf 106390194929471084095471648) (lf 1117012562409111628) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445872513900345131196) (lf 14966898758) (lf 9445872513900345131196) (lf 9445872513900345131196)))))))
set_option maxRecDepth 524288 in
private def p36155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e3c92c864305ba48a43e6870b26a9437e1d2862d0c564e3c92c918f26de48cc024802d025a198492b82230c86189c09c92110e364ec486f889d10aa22e4198839327720ad48ff53b9a31e088c9c79259074a18b4315936f24660124016813924221c6c321866124ae4ec486f889d10aa04ec928894d08021ab49d9c6230cd210f491d50df84463e8c7d39387220608cc15b82d921be48a29d8c277231d4e1e111803b270d4dbe9d8938f24b218ac31393b3113a215448d93b9008a011c88191410912127c29b923f24a64dbc23c53b9a766229443088e7231e010c1fd83a5271e4964321862d0c5600b49da91410a6e104a9dbd103091248fa9dac8a510c2239c1fd938f24b2190c09d92510a56104a9d9d18f0086088c32193a8a763463c02183fb04464e3c92c86432766011c8a093b110cd4ece8c7804304460e949c792590c8618b4315802d273a4ec64738861114a4ea613b8236a747088c1608238a73b0fec4338415228214ac09d9250a6831ab416586dca1bf4ea40e593530226037a1d2d3a3273a48a431686271f463e9c8c7803b2206437c8ff82dd074a0aca86fd3a3231e01a48eb8267274e495c112806b247619a402982f12682437a9d3c661231e010c919539da74601a48eb82250c86463c13380432466198492b939d05b208ca9d1d3a3274e463a1d2c06700ca00449d483a504094ebe20886e1275b238c9d5c97d12cd4ea60e2811901bd4e9e03491d7044a190c1338236a747463c029806b2476227442a88a900d2475c112866904ce09349d193a585e247fa9d1c06b247619a444e885500a6229443088e711d60ff4321862d0c4e0ac49ce92570cc20b849199103084e1044253848927431b8c91f539d80d2475c133864327394e7e3e68742a73b227c42c895b00d648ec33493998e161a429c7c65f24ae4e649c7918f0cc648cc0218643272e463c32f939b85a2495a9ccd18f0cc648cc02183fb0cbe495c32193950822463c32f9257111a198c91980430c86239c43088a5272f09dc98d5395890e12849c9d23f015a440a9c7c8a510c2239c44e885511d6463c331923300860fec32d92550c8618ac313938f22821044243849d0942124c91f92532206491c0e6804b01c2046c85484772723129c258923b0cd20164213538f914a2184473918f0cc648cc02183fb0c864e3c91f848708214e3e33192330c56189c9c8938f08f14e468c786632466010c1fd864308254e3e29685332719248649085350a5e4e36929857f24a12486490897726de1d0c3e59252a71721744bb8742a713463c16d803b24b2088c321823909420fec321862b0c522274452885510c223dc473841510ce148c298852b2282494c928813b0a3e15d42bf923f01361aac235538785b608e29c2c77902ee0da29c1c2c3231d4e06928937f8afe147a9bec8f71316237a9bdc85b12ce22129bcd18f007608e2446c2c505b647fc0559102910b1c2c36e4235807a089c1618657046921a61fd88672282008c009840d082214c401e9253220607340ad48678ca6010429b841482cb18f4314841a80ab054c0a8800f040e05940da888d111e21a44338895110a07a402a8184a6ef14bc0988152a6eb195411c53738ef205dc2b75371841a07a42fe8895133624fa9b7c5750afe494420087190262140a9b6c2230a4614ec928813104724dae0a9936991464d9e4b6887ca6cb194401d822307fe123c9b2925904722274450885510b623dc4a6887512ce11a423580cd01921b8436e85a909b2494c923853b088a10e4928925524761c643348622a6cb0ffc2a0854724a2494c2bb81ab091a11ac06688f7131621ca9b1c78f0f2a20ca9b0c1690ec206143c5935f911225244c348c187da059c3b183510f1623044cd897e82c71ed42c8415d82c600540ae46118bde18429acc0ad0d7211dc2fa84c91032208440086e88dc7101c9ac46df8dc6185436f535da6a605629adc6ab09161b829acc6c5016e11da9abc7bf07654d5636d86190d214d4e09b81350409437e15f9348900f06dc0e080d5040a04d486f4805900a205440350df8456038401681b70382437a995c22f26554d462fa84c691e724f4479534f931623da9a6c85511d5001e00380010cd6093299ec40326794d2e4c588aea693001c00186ad05454d1e42e8920a68b19a421348ed90b2256a45dc85911d922ae455898d11754d0e47b898b12c94d0699d824ca67f2634455533d8cc6153420d48ff90c223fa99dc8ab131a22c299cc83f0f0d4cde4c588a890f725c443d46f382e205d401646ef8de6189c377533582e605bc01653338f6a06542c8533180ea096a3aec085011600b23abc75d0c521d5a87bc2d1059e0ae487b532fa3860b54876532da4661494928525f8e261c3c92f532b82721ca419f532983da07d40ec5327a64e48d42449240a64f123424f922ea64b4c9492184a1245d4c96247848924714c8e2509260a64308ac010863304b94c7e0f781f703b14c761a9838aa637088c11a5319845618c419a825ca62f207440a82a7076d26a64d48a17060a26ea948c70f0e264a424d4c307063a26a298ac06d21bf01c41024acf860e0c74567507f809a106a83bc04b02c141d683b9075006200d486f5075a0ee41fc01d9074a0ef00cc01c803f20ed4c4e989912f093e4c0a989c4a1093a44aa988c21907ed) (ReplayFast.packedGroup 6 0x187a42ac11b01c11e9e02a92550cba48cc32d865924ae4e2488183fb231e010c92c864310ce10548a085230096072c9ce81608c3f015492a865d24660fec8c780430cb621a492c43a582724d5202ac643074a42a4432918f044609f402a91d7124221544548237113e2164436895b0f4d01561d290a9231e09f4432861f247e190c532866124ae1aac168931b1142216c4b3805510fb1c2c36d4055983a0e94854918f04fa21943218a650cc2495c168931b1146217443e88a110b6259c43a889d10aa246c47b88530c3e48fc355938f24b21a1c31686250f8a1f2c3e6925324524db4881804d03a20b7414b91ff0e16029436e80550902178c12c9247003613c4070536d8f96494c3e286ab07fe026c247805508d603342ba81a30bc14d96278861080ab148c355822307fe3e847d287cb0f9a494c29d854924a2450438c813126da4d9402a81890a0530761d290a9231e09f4432864314ca198492b82d12636228442d89670c3e48fc3558687271e1e8c92c82970e16309c36d873b082e3072532c3a52152463c13e822310ca190c5328236a6ab012c86fc1cb02b129961d290a924664e3c432861f247e0ffc92c8643114a218447384110826122424285230a6e440c9299141009607349da815a9243088c44e823691d71a1c22847a7844a19ac1388057049a01f418486908f471e9c40b87a290cb00d48c7461f8c3e18ac313886507f60ff4200923324764944330925708f211dc2bf84b124a6491c24b870914c9219630f83a52152190c315862721be48cc330918f24ae09f423b8921220601349bc889d114e2154432892511d64d549c89246a6f3088c11b53558e1218ac313861f08ee129c23c8575271e4964321862d113e228442c885b1226256c4b386910d2e186430d86690cd648ec8eb8075005a04b49aa849724a615fc92885030a5e1cec8a086db039a0adc07353558dba139c15b810301c52486253827d05b64c6c44e889f10aa216447589132722491c24d8920a6874eac45048839252266c44150dfa71e496430f83a5215221a446f885511d6102c343862b0c4e11dc9c884549243042438484e6915f14dc298852b2282494c928813b270121a6321862b0c4e104c298852b271a11e230fc3a521524e3c92c8643004602b488180310c3e48cc1fd88af10d2104c9c9938124a522be1d290a9015a440c01880b723fe4e0c32188e710c222948c7888d84fa4c6a30fc3a5215202b48818031016e47fc9c18227012a008c9c792590c8619848c7925704fa1ab498d889d1142215442d894d10ea259c30f9247111a494c457925108021c643118669087248ea457c62b0c5214ec9bf488d8f96128c370461f8062126c08480c8874b22bc9198661231e495c49083a5115e48cc3309257231e22349c7925921be1c64928861f0c3a025401186430c5618a420b84470a3e491c2ba84810e1211ac9a186dc915f4e3c92c90df0c3e0e94321937924a614c49c9840d11be239c42a8861115e22949aa9103015647fc9db93a727714d5686f861f271e49649bc92530a62190c1d29393081a237c42a88af27664d5491f93b7016e47fa9bcd38f24b2437c38c92510c3e18741d280230c8618ac3149379247e02dc05693810afe47fc8818521270600f42ad93bb248e12549aa840d24ae238c384885b12ce1b729ddd38f24b21c64928857f0c3e186c321862b0c4e11cc25384b12476104c211934d11bd4de69c7925921be1c6c90886210c3a0e9404a80230026190c31686292766440c05591ff2776121c23e9257248e4e9c08d918f277a4efc91493a3113a21544579378a77f074417180e8a77b0adc16080e903a248a29ddc3a52766440c05591ff271e496486f871924a2187c30e80950046190c315862910d2237c473885510c223dc452846b0aea147c29f914100824ee69b7918ea76f4e3c92c90df0e364844310861d074a02540119257057e18b43149378a767102c9c7868709124d543325379854a0e4c1a050df874a437c92b866124664de49c99253276647fc05580b7276d4e4e24f848527254ece32190df24ae4e9c8c7936f114a2184473866124660fec1d28023271e49649d9923f2702104a9d9c64321be495c9d3918f26de227442a894d26f2198491983fb044611f435992470c4619a4220923aa70318ac31485230a564e029d4c7fb0ddd4de686f935524ad4dbe13b82b926354d56321938f24b20e94330923310d2239c43088a5231e088c9d393a8a1bf437c8c7486987f610342918868a1bf1b241d2938f0d0e190c111888d0cca24841ff86ab088e10f4923923b09021c2433486dd0c4625944c5894c92430e9491f80ad220602dc8ff86ad0d0e1b249c78665111a088c32193791142216c4b3870b0dba126c2239246874b4e3c92c83a50c5a18ac8c7936f2466012401690df04ee248286fc7190e3649440a292109243463c86f9141007e4e3c92c82230c8608dc44e8855129a228c42e936f2466198492b935523fe1ab4490923f07fe4eca490c6430c56189c4908478a6ab463c86f9141007e088c32182371142216c4b3889f10b2256c9b7923326aa0e948c7936f2466198486f9141007e088c3218237113a215445c862d0c560124016812d0c4e4ee417782b507260e7c1989210a77318b431382b0a6ab198492b82d10c5a189c158866124ae)) (q (ReplayFast.packedGroup 6 0x217c007485790ae003a429c853001d2166111864d10b150760278549282d0e761f5839c8af717a42bd45618bd615822b1c5eb0ac512be2f684ae88cf0ffc233446b87fe11aa232c3ff08c9140e2008502a837179c2fe45f98bce17e22fdc5e70bf5501e2019406a7ff08649ff53fd87e24ff20b1c5f102c54fc611593f0a0ff100c83f4b6f845a2dba9f2c3f127c94fd620493f4a79f1acc9e75391880e4e429d3c733274d4dfe203937e90cf0fec43353878ca24e1a893c407224d21a61fe886882cb01340b2536d8be24db29abc3f126ad4cce2e79332899717d426542ad845a0ab2158c22d05610abe11682aea833101c83f458d8be21632a0bc403083511ee203847a88eb101c23a4473880e11ca262c5f50989130e2fa84c2899317d4264436787e60d9a1b5c3f306d50db61f9836c8a33102428c43b987e20ee21d9c3f107650ec61f883b084b708ac12d42578456095a12ec22b04b90ace11682b2867708bc19d433f845e0cfa290c4090a41146e204851a84ab08ac12a45738be615ca2b8c5f30ae115be2f9856e86cb0fcc1b2436987e60da21a1c22f06850cf6117833c868308bc1a042b5845a0ad221bc405086d11de203847688f3101c23c451f8812147a2b5c5f30ad515b62f9856c8c1b17bc30645958be216522c8c5f10b21163e2f8858e8b2717c42c9460b8bde182a304c5ef0c11183e2f7860ea8071014a0153ef88124fba9ecc22d27b14dce2f99372915308bc454538587e64e1299ec04f2679505632d8754a827060ca08c943110f260c443540f82760582a06c041082524b64a4892c9187260c461540b8326074a4bcc7410826239c4bc5139825e2d8a6c9d1391b25502643f8978a80f198420d540580d201d4228540380ea1a0c21b441387f6104aa00c633004209629ffc5e7109217f29c7c5d10c194c5e26d938ea3c7066c98b513ba27614bc2959148a277458429b92a68a3b102428e5139a27244ec29b91e2a27314bc2959138a55314bc954494b908216bc5ad820d129606cc449c8dd11254ff63db83b28c03179c30053fba55e45a4299930098a3250c4c0c98313012d6e2f3820d0b5e17f2595cb5b18a22cb41ba8b2a98a30e041bd8c5096b70e0c1bc837f16b54fe606d81daa7ef19e435352ff80d2011c04952b9a2e24ae429692fea3eb205c40f87fc96c70fec02081512786104a28ec7330a392cce5b18b32a3d7064406a81d2a27b17cc3ba84310ae1364e89e91f50a5a47aa28ec1450a39314e2288455096210da5b7c4070d8a19021dac3f1076922d646888b496c72d8c1be837318a52d8e63283771b252cce5b18b3306e22dba9fac13b0a3d4fce8de852523454fc6034825aa7df17c42f98518a7db1a0433e8832865f08a419753eb8a5a42ea9f4c3f515d2375c684c3091a114f9e204813b0a394f963db83b4a7c7435429490d0a7c3102428e53df92c221be49e886ea7bb08ac33c8256876f0fc41db53db87e21edc1db53d98d8a02dc15951338c921a4a14fc22701320a7a207c3fb081d448611380990549445e22a8451096e10da69bcd372242445c2439132a24334dc890848522314f5e3248412a243122c69bd123224212748884b5996b24f5c69683811a6d4f5e1b9837b1aad2d665ac8b4706ea2d2a9eac81f102a1e929e9c48d09124ada9e8c03d27994f3e11380a505494f36327841491cf24f447353cb826200fc297937526d2054243fc93d10fd4f261c18740a78f197c3fb8754a78b0fec24f81ab10ce21b49e1c8e91103234444053c18c4e18a43e1511d8d0644729dfc6590cf21ec29ded303090e123c956907f2255131e2f784ef01f6131a41ec83d07ed201e06d80d5100e01b401653bb87f6124c3278410a77319343e686e0a76f4d2c44e53b58f62212c4194ce3880a17d42f9843691731e4c3cd88328daf029415146d5931622e2095c12b0daa1b5c702412b99a21b4c6714125825607bc09252bd81f6048a8d4d1a90caa194495e51a9a34e19348d452a5a54a4a8c32992f6a54b193432792a4a76719043a286e8a74f0514290434f87da0d3a9cec61f11c14e6e01b8410a72b4a7c24e92e6a72700b499a833706d14e460568474a71f138426a8aeca6632504447c991111d1ec63d987b10c8103a635e870281cb039400980e884b308ac12c5127815a11da88ec22b2661444e88e92a322264a5288ed11d0912121c893511da5aa128488e538d8d8211dc23980250f7219029c4c65b0e9a1a9a9c1c65b0f321a9a9c0c1890af9444e247848722254dfe0568478a6db1ee42858590983b1964532c6b90dd9259e46c89479292251a4adc5f107e21f0441948f78d321e72457c74d100122a63998145067d077639186410ed61d620edc1db03d60772436c537025e054a11bc64b046d21a63388063085121961328861a636217603e885b913e187e4c6886c80ab190c02a92550cba463c91982230086187c11c805524aa463c32c939a90b30b6411c47a78096056230fc8a510c2239c3d3861f24511e9e452886111ce228c42e89771142216c4b3805524aa197491983fb231e010c32d92590cb2495c32187cd05b21e9c20a86e1115e1aac91f47a780aa495432d92590cba48cc32c92570c8618ac3138487272a127491f9253115e11e49cf857f0e32494230fc05524aa1974919865924ae1e9c243923f272a) (q (ReplayFast.packedGroup 6 0x9d48c954fda15a09dc84654fb8de615c2728c0ab01cd04ae728812b19c153e610681890b3e50b6a16941aa5c30dec970435186f6059c3b183509ca304ac72886d91c0553de0d681af21c54cbe99782d1059e44baa78c7610f0d4b860b394f0a53334dc4d0929909424b8209fc143027e0812a7ac50d0bbd53ce96e912f09124ac2606c5b10b66166c6065313a6264ab2600c5b10b6616ac60054f1908250461099410a9df004400d80e69c4708742e9860a961f388c58784cf15f5388e26e84d31c4553260c983b686bf4c641af54a985621bfca544e4fa992393aa76c43d08760a4aa75c43d08760a5aa74c1c326a5539e05586bb0561532670384cf1c491d9e0c993e4869f53240da416d82da1d9c0f488c5069d5396282856e80cf179c0b480670c015376a6e81990675538e17083b6a9c3197c3aa424f80ae093aa6ec8a929ba0cf2a6fc7ab0fb1537639885909217242c4a253c58b5a084c9e254db82720ceaa6cc1770ae14f16a0d93c50fad4f2e41d93caa9af1024203858ea9ab00740ac490f912e243aa69c1990409534640a8819299f164ca66c1f726a1532e4cb81b4a9932244464544d830e1eb4a2681b4a98f265c3eb54c583ee164aa61c50526e5530643c88e8a97f23b447054bb83b64c7c0ec94bb024552f6043802ca977011c0439490a9730134a0354b78f7e0aa41db548387e2520aa5ac04700ca00b2a59c42b098552c694591430a6e4992a57c065012552b69e2941aa95707dc0945365843e21349b254a98d8a4d42a53c13902bd529610f884d0c21528e31386370eb1524e1539492a94324ac4a1549f88561132865d0cb2122099c84e41b1829a06c2a4ec1b52937224446c5499a8ca104a2eac84d0ba9525e0f78610a92b24a449f8600a9270ccc016542f909a50ba0c8c18f03221d721cec187073952460c7819100590e761e3839c86bf0d7c19f490992622422a47c18f02aa075aa46c817103e200aa45c6e1291321e44b554878ee220caa42c4590dfa12b2a41c7bb076a52063968832a8ff1a4ca3ec8ed113d51ee38d894ca8f300f406654778d860ad2a3ac7bf076d51ce3da85c7100551c63918758a8df061c1df81b490f721ec4a285faa8db061c1cec7ad073951ae35d82aea8d31f64a33c97711a9255e4868956a8231804a088184a8cb229c47447af8f5e11642be5463811603640925461a66a0daaa2fc0910249517607a84aea8b7133430454598f821652a2bc14d030551561718124a8a70364069802ca8a3012c0704d878f76361aa27c0f90251361e0cb8339077133d667a8d869aaf22a41dc4cf59aae0c1c67a544d8fb2265e4498996a6e34dc40da544b856a0ba2a24c42d0c814f2e9e585fea88f19e412c45d5843a17543075445843a1842a21c1950b2551060fb8122a87f1fdc2ac543d85b64e1c9a186e0a877067c3e08592a87310ac2625437829a06caa1ac42b099250ce41385709117222c49b543191b2251c300542f8baa4f5aa16d331036950ae4b385fea85302b407354278f6a164aa12c85311bd508e10f860ca84313c4a0fc21f0c214f5e10e860ca7a74d1c47253d18f5615ea9e6c92b0ac14f2e3ec93c592ee25029dfc8e711314ece0b48182a75f254c49f406790c624fa032c06500ce08129d1c67727371964353539383d2255a4bcc65312f14e3e32c93f6a71b10ac2b85381828a1ccc1a05375802200740b05371817604929acc65926b1201e0258806a6df194c4904c53880e314a9a2c3f327254c4632f93b29667179c9b84b2b87f64eba432c03510c917f642085fc91830dec46049a38bde4e3a4d0c48f27a5267e25093d0933b00dc9eb441b880e106a4cdcb2b166520f611593be87d30fa441e499184464f2a4c7c3fb279926361fd939a931701049e246d78d661b5a4c1c5e9270125f61fe934492e300fc9ba49498caa4e8a11bc223046d24f6203938c90db010443648f78ed623da457c84b115d24d6325936e8463088c11842a1844e0a82152c22705490a8e11382a288db0ffc23645ff8bce17fa211c3fd084510a61fe842886a30fb41a8424f844a093a125c22504950936112824c84930894124446987fe11a2119c223046508e61118238866308a4198432d84520cb246ec3e926210fde1f483f688230fec208440d87f6103220ac3fb082914062008500884b0ff4212442787fa109a27ec40109f913fe20084fe8afb17a42be44ad8bda12b244bc8dd112d236e46e88da91972374465488b91ba222a0f4c94903d122464a48890921b252448648d1929224d2444c9491111003e468800e919f234446748a791a2229a43cc8d110f121c64688870917f234445f485f927a217a48bc93d122d21de49e8876924724f4491496f92e225ba485c9711215249e4c189269257260c49549779322263a498c9911261254e4cd895290c7266c431492f933624ba494c99b1251241e4cd890692db25b44bb493b92da24ea466c96d119924e64be8938922b25f448a48fb92fa23ea45bc97d116d21d64be887492272634489494d93162532429c98b10a5246e4c5891a9027267c40949999346204a4abc9a1102525564ce881292a72664409462392a6188a4a8c9510c45253e4a78622929b2534311489b92ae188a44cc9550c4507a644c81e8912f226c0f44895912e07a2431c89503d1003e431800e90bf) (ReplayFast.packedGroup 6 0x8a4acc83f107e6568412f827d04aa095c7828f091e663cb4029801b0c5e18c433383fb006e0ad477b86ad06523c3423b84a712fa4d3445d88df129e2634195c7212b4a3c52194c6ad07f608a41f883f3090e029420888df129a214c19583291b1556867ab95a11e3956961f9849d09423c8c74c853d0afe02b428f8479003a18bc12e55a3806a19a402c88e911c221c445388ed00fa4c6c18a8690ab4300d482a823728ff19a4a3f559f806a227411b559d87e2563636280b70569562e98d947f913e23b49cc4f7d8cd20ff4a3f4e8f89021b72060cf452b320304321865d0cc619841f9862504ae097c12e806907e2189c00d82b50c5200741a18e8f00a6413c7fd83f1056a3d7478e803520b6089c33483fd1efa08dc44e947fa69a25344be86b30d5a129c23b901e9efb1c6c7c34e8f9d1e3a2c7398e891cce39ac73686ad07fa19a411182c50e36253444e8232958f1ab44a640c181822b1c7a24ed98d6611a2563c81d07e620ac73f952508920a1c3d28b591f4503060608f45103a0fcc4158ac7088a3b647738f7d0f4a3e8c0c08b6516ba0dd45be4f7d9efa54a27cdc011282d3df676c95991ff63e6caaa4eed863a0c2467f4ed9903a0fcc415933d0f3a0e2c40e882b0f3a0fcc7d195951d6b2df4587cb0f1b2d2bce00a9416958f07c403c8201025240a40878ae1158e0c1c5794b0f86e60dec6d8495f8c620d0a060cf45103a0fcc4158b0f1d6a3bb422280c12a521e944cd8fa281833d1475a8f7d018239fa47ac3f107e6558a060cb0f01823ad4776844512be3e6c47a8ee700b2097c1f9904f20b619a4a3f864712c63b6434948f59dda11147cd80590a460fc41f985410a8e566c773904f208e40c4098947f11ea24944be84a72b26404c2bb85030e2e1c8419e8f86a8ff00cc12f83f310e201fc0c0838b1f453e6e12f877d1f363b9a7f7d34711e13e6e019904f1e3a19a4325947f046d3df67a28f57ab323fea4afc0c10a46566499e941d0a863fec0f8881d0c1a07e4412859110561e7412f83f3209e416c82390310cd21c6476c86470d26257c4b6873d0b6216947254eedab320fcc77693dd08a53bb6acc83f308a60a243528b591f353ad65878eb49db30e2caca485b90b64c6a75ac44720513a961568f4c9d3f0e1c7d44e63855e3d32060d59907e20fcca0b801100260054017804f0092013412a825d04be18bc31886670d3a0ad475f882b03fe15c49f083f107e60d0c7fd83fd01823bb47318ed11dae3b64771864b00b2088c16180990266544c98d40c19eba0ff404c80c11cfd3a4e49188a481833c7402c83f107e60d0c11180c1269a214c2148131025e156c9f08f82818321ac44e807d0182547a587d59907e220bc10083f3099a132458794170022004c00a802f009e0124026825504ba097c31786310d3a0ad423b83431d26120c76f8fef1eae39d47868f7d07fa089c161809900b204bca89951e9d273b147498eb11d4a3ad472f8e991d3e0ff4114812f00b2029411b951390be2292587c4cd2b320fccac6958b2a26564c587959b904a07e42a085470b21544ea89904708fe404aaccc3f32b2f1a0c03a825caa27562c266958d03fe0fcc41585470a7615bca018b0f961e4f74224867905120974029905b1cfe3b9c7d18f1d0302544a587c4cd103a07c4308958d10561e74229952501220a1c58795959f46416c3c1904eaa8300fc0c09540ab171334ac6882503f250742a185912b26411c24c847f2b2a562c75a5595892e11fc80f559387e611cc23a95918c5e563e00d825cab1b20bc10083f3099210b4217825cab1711fc0fc88250b22404cac4c6b926fd561e328823926864d6aac2c89d114a22849a78877275611a406484d90db9560e17380e6ab031974a0e557fa93208e2211c669084555f62bf937eaaf71fec0e883e2aaf30fc435d940700260ad2abac6632ae923164628889030555de3938752aaeb151c83f557387e20fcc0a28733068555c635c86e8aadf197483f556da7561b6aab5c7c50dd155a62bf85e0aa870fc4aa1546b87e251aa45ec37506e655a21bcc71b025e0de419788bd0daa21fc4ba93c9a79205421bcc37706f255a60a894090e81559e0e583dcaacb35541828cf2aac71ca419e5561877e351aaafc099019955762a581cd02b9556e011815eaab31f143ad5557872a1ab4890487590ea2282aaac3f30715554e352838aaaa31c9caa7c65b0eb155360e69076aa971c9c3fa875aaa631984a98554983a606a4aa3cbbd17760f045e655458ff60f82aa1c0ab055955060a89369046d54fe3be838aaa7b00fc0a8936926f144ce3349132aa771c840998500aa7304ec0af5537903a20ac3d0553584721d04a99c96d114554c60249416aa5f1fdc1ef552d8e4e4fd2a95d52b06e20ddc5a5552b96520dcc620552987e60e1aa93c81d10561e72a92c3f300d20952a91d4652635520628a85728e631cc4a4055218f5a1f62a8fc03f0461547605f82090369546e40b8570aa3307d42ca5517a6a213242379448aa2b1d840b48562aa2700d413c86552a2301fc42d9378aa1f067c3e08590aa1b213c3d0550b81ee03e401655098ba64f5e42793d6aa0f0f5c9ed55058eee0db2a81c1690ec21582a80c8a71135204e38a896f102553fe32b8412869f061c1e3834ea89b0f1ca26434f869e51b2a7ed4fd0506)))) (q (q (ReplayFast.packedGroup 6 0x2b9c41f86fb10253e0e733820103e205640e581cf02423e3474c8f23093e2b527bcc65707e64f7412f9379114a239c1f9867904ba00740088f790825264631b82b4919f3d947eb83f327ba0a2c33c825d00a63c7477386570cce39fa03dcf6507e619e412e801b00a600449ee825f05165664467807b0ca626447848e671da200dc0c085371b164e742094991932239fc0c08ee69323194c0219379114a21bc03f8e7e80f73c147388edb0caa00d40c09379114a21fc437807b0206041c75680e301c20adc0d18991029e3f4c09795731ee9233e7b288cf1fad3a2e0e680e09ceb026404d8f512b3a3f2a467c3f30cf2097400e801b00a600449ee825f05163e0c7bc86531cea00dc2098f8b11d2040c45388cf1d164de47c6c1071d313a2e07180e1056e068c0e5931b1e023c8c1fa87cf07a539d63298737104a20747338e8500864de445288e7082a127c242849d1cbe39d474586b90cb21bb437482e310013e0e32983f30cf2097400e801b00a600449ee825f05163de47c181cd01c2040c73f8f8b806e3e2a7c1c6531f06399c74c8037020e3e2e209939d00f93e0e3298f7d8086257a7bcc52302bd3dc617782e50d760ad27b2c3f327ba0a247d14f5787e62d627aac62f0de13b161f883f3055e5644156432981820ca4758ceb10c9619247824eb19fc6195c794432981820ca47a24ea58c5e1ba274fc1cf02b53a2632f87531cf318dc3744e73a6be060a736c31d06123402735c6b9224d30f632f87f50ea50ca61948f1c8d9f54ac61e432986521b3a731c53722711b3e40e882b0d9e1e74aaa4d8b80b201fa367c81d10561e7caca8cf48d9b1e0c67a468f8cbe1ba2333c03f030209e4a8843298652199c03c959908a1199e39b8d8b0d1e197cacc83f10d9a199c73986cf1cc63e643fb87f51f6a400416683f51a76328c6a48395093e3d541708eb08d9b197c1f88e890d9e398c7d487f70fea3f0c83082cd07ea34ec6518d49072a127c7b282e11d89199e6c5866704f61b32333c66700860fec32f8223104a07e41f99379113a229444f934d11ce23b420984112266148c3be87570eb21fd431887170c6e1c9c12e894d0b22014c00d8069084e11e422d8e749b174decacc83f11f8a3f8c7ba8d8b0f8a1fdc3fa8fb11fba39ac73895250d9e097c7cb82cd07ea08cc69d8ca311460e544668f5107a60b840d78eac9cd719a41f9827d006a4de444f88ed0d261df45ac838b1f2d362e7f195991f8a197c7318e71006a362a731c81d07e620ac03486cf04ba18c43d287549b1719a432f827d26f2227c47686930efa1ba44bec6370ea92576393813b0a8a4f8239cc011003a057a367c2872a491b3612f83f304ee3a7a347d37b2b323e4c73c8f8d0d1e097c13e95251cd91a3e36680430d1e4c6a366c3f1056e51ac7a682c12a5e3dc2347c65f114a227c47388ed082644cc291877d0eb21d5c39387f51f0614947c54329865256643668fc51fc63c147f286690d1e39c413e80351b151a3eacc8fc50cd25494143825f1f2e0b443858783046651f434746cd86521b3c7ab904f0d9a3cb402187391d165494143825f1f564de43c1889f11da44ca39cc0430cd21c6c11483fb00b209f4acf95a3269a25342098411084e14c429584a708b6419481e901f0afe564a366d04f1e3a1c6c1f883f30d9a097c13e825504ae54944be801b0c5e1ab415a8e6a8d9f0ca43678f291f1a010cab987392072097c73146cf87f656644ae8f091ef2401c11180432ae61ce47fa825f0e3214ac9bc889d114a228c473896d133a263c3a186670d9e25324aecea52ae61ce412f895d1e5a40f40218e638a56257ea4c937892bb1ce412f95730cd20fec1f883f30d9a3c5438c852b12ba097431786310686008c09c82b51da23bdc02082270d5a4efc209495d87f60fc41f980530036007403483431cce18dc4ce82b511be3bdc1138f7c8e730fc41f9825504ae00744af46cd8086088c33483fb26f24dbc452889f11ce23b4209841122661a4439c86cd12990ca61948e6312b93e3e02c818100fd3a96acc83f31eea3de477d8f8f0086562c12a825f28fe08da731d59907e20fcc73c8feb26f63bec7c780431d4a18bcac5825504be51fc98d82b7058a398aa3fc25f28fd562e752862f00860fc400d8069056a39b47a6827d28fe0b1498d4ea580860fc41f9825704ba097c00d947f26360adc1628ea4a6f70fc41f9906f867a0cec318801d04b939e61f883f31cf13fae1f883f31fd6558c7ba500d856a0b9a73ccf792ac640324aec3f107e641bcab18f8c86530ca4827495981560ad2195c09901910ca6194832b1fae4154021866712b24decace895d0d5a0b4473c8e6a92bb25649bd897d0e4225729bdc0430cce39d41688e79aa4a097cac5495d80860fcc9bd825f04aa095ca92895d003618bc73c934d08f2237c2bf8411093a3a129bdc0430cce362e168958a92fb256402183fb0cce08a44a7889b1176229c4ae825f05a24c6a4aed59907e6095412b952500a6006c3178e731cea11dc253897c92b30b444ac4667ab320fcc333866904ba01a473949598d56121c021823926f62282195c3292b320fcc7828e671e123ccc796952500d219a412f825d0e1618c4348895912ba4eac1958f0d090e1aac6d78d1105f61b72195c3fb0452567477b86ad057e253419586dc8653) (ReplayFast.packedGroup 6 0x37aa832c6bb05be1bc2830c6bb0dd9410e0d4936b047140f635c8476a0731b1423c41e989361c2436e4097812e07a2812c3db05dd407e04d848f0191401e2ec81950bc540062ec85e31feb06542ca4e8f8d561c247474feb873e0d027ebd373067d3e4e04d86ab1f253eae04d848f01993e763348059084d096e1a9825a90af4cfc42b4f93891e11a27b6c353067d3d9e25084109ecb00ec01a90789ec704cc198888b04713d3601180e69e1b0fc40e78f0c9e6715fc9fa43e39e3a0f8c7eb86570086148ca4c8da49daf0f1c3a1499d80f60bc47ae495f90860fdc67d878691a70b8c1f8957a87c70f8c7eb48c78046038a455c6550e364de4197888b8daa2272125c88b113a4de430b8613065e22ac125488ba66e1b5444543e3933a3c7441883e31d7d218e43188d287c7231c1f185331dcd0f8e4638ee7208e14dc4af865700863e4c9bc889d2696416c0e8807b044a0fc43fc83e3056e0bc436b8f9d2ad2404a4afcf591eb9231e7ac8657008601ec7998ed7118e099c4af48c7918e3c4e6a68ced05f632a2463cf591e9a04bc32b8043077601ec15b82e304723d9c44e88a511461b5443f88e712da054c20a849d1ec6231c7898f6c918f1c6c19783310e861d041a3834d28da1f243c58981118d3d6616e95429e6701ec1788cec9e1304cc7844f2d8cae3ca602182389e2b105447488a704713c4e1f881d11e1b1fe41f04f098e42140a4cec99d1f793c063fa8ef78cbe1d6a193c07b044a0fc41f98d311a7e33b41938f64933b267475f4eef890e1aac3704ecd80f608941f88ecc9da301ec11283f1064e0efc6748ecd848a090c44d88530d52025415a499d9e3a20c44ce8fd69d33550c7a84da59d9a01ea4cec99d07e234fc6a68ced077a0efc6548bc301b60c1456b499d9f0e369474c852d0a6e14cc777865700863b4482a82d9047222849d5899c9deb0f046514eef9e8a3db47ac8f631dbf197caa5499d8d56121c4ce4ed19eba5674809499d9eba1b843e2899d0c4e18dc3ad905a9d33195c0218ed72b3a550c7a2899d1dbe0adc77786a90c4e18dc243823911424eac9dc86e12ab23bd26d2c07b07e2346e1ca82f119cd33ee46d8988917f0cc445f889a801f089404e805b001d335e2bb85029117092c30d832e9063222c7d588311d3125a61f88cff078233ea418d5731e2a3c141f883f30676536c19e812d00463b4438b86370e520ad47998ef71e0220c41f083df03a20b8c4b48f230f963cb2418cf331e2a3c14768852d104a0fc4418881d0f8a25a41ee81d126663c8c2ab87fd2b123c342bb8da51a360a6c66b4969856e0b8c79686ad1fd60fec03d822512d2226437086710cd6124c7848f29087e3c4a7f5c52d1246239c28188670aea121c9bf8f0c9e030fc431b82b51dee3c547828ed10a5a01ec78082f107e233b46738ce90aae0f041df8cf70bae2ed27e1c2f119ed3ed699b824c9f57222c7d586531e093eae44583f107e6558c799488b8646222c32b86551fd53e6600d80e29f1b005401180e09dc710549d686dc91173f5c0218f792ae601ec44582631f323b8c47a8ef50a561c649bc88a312da3e327ccc88b1fae55cc7cc8f9d8a5a40c27ccc07b0086098c4af4f8d8e821df47ab488b9fae3de44458f931dce55cc47a804320b6396c8188f8d26f13e4e130807a9f1b1c642978131080201ec11283e7113a2294451891b10fe25b4280850326ee05443a087430ec205a43d585a90312081c41b878b26c2261c02b88d103d2214c04f857c9f0714bc38c939e9ef30fc41f994da9ecb091414e894c9d9b09849bc499d87e225624c1c52b1f39222e1f883f329b63b9c7b2804307f601ec33582672ae6089411b889d114a228c43f88e712da3b3429b8867133a40c448d81310e324ddc0a8894d0a02140c3a08743040e05a422f87ab0b4e260c3c1888b03093b361f883f31ef2558c7664f79808601ec1338237114a239c7bc8f8307e20fcc05582b50c6e0cf27c1d5731eb214b42094f79808601ec13382372ae60fc41f98f792ac6410a7bcc07b0cd60fc41f981310a5a0cf438b872907f601ec112889d1236253428186ad0d6615d4838958920493d96ab98fd308023ab403d866b04ce0c8c11283f107e60ceca6d833d1fd604b40118edb0e2e18dc01f852f056a08dc7a8889d1236253428186ad0d6615d47f295891f953d161f886bb12b13bee16d931a9d8b15dc2354e6780460d0a72fc2331cab4d0c36e4ae1819a16a49ad4adf80fa4f7c3484add8e261a42188c311006e00c475643119ce200f472f42fd85fa0c4468348cf8cd21a42409c309063a2d02194c72727c1056e2a6815e81834de4a32841080f73d141f980c106524f741458f6500f6233c7eb815b008600dc733415b87e619e412e801d003600449ee828b1ef23ccc32d932b1df63e0c78083f51026056c08180e1039a2b7c67f83091b5d056e1f993dd051619e412e8011003a3e0c780932b1df6399c029825f07e201f443888e915a6056c6cf898d072a193c77b8f2d05c23b120adc3f30cb619e412e801d00222b7456f854b02b52b7e1f99321045620940fc8f23093a12147968f0d2b121ae42c887270c812b760e680db1e4612742428f2d183a3c32409c3f51cce395434383f104020f9c0f883f302423e3474c8add158a2b7c57083490d4a0e5c250849527d2)) (q (ReplayFast.packedGroup 6 0x17cc2f885f52b4611d4239809500361aa43178ce310fa1c2c4428cdb19be335450684a3206e13ec802487d8a46229447388a70076192c11190692082402cab484010cd23fa444d854d0e3241ca414c81b20a620a443e85490a961e74acf80bb05d2414c7bb88a510ee080c13b82cf007617bc2f981f30be217d423a8473012a006c3178ce3089a13342798103024202440628c271846307c6108c1b182a2c94420820d03120fbc07a806690fb3ddc45093ab114a21dc167803b0c9617bc2f885f508ea176c2ec8473012a068c3e286a9018a040c08584f310fa40ba39ed0530bde17c439e8eeb1e42192c01d8fc9059e3ddc452887712ae3b548118f290bb6208c40d809b2b421ffc0d180cd281238e2794c5ef0be23cf276ad0530446192c01d82cf1eee3b5480b4957914a239c57885490a96255a76ac48f0d56026c5788ed50a4615242a58f289f9300ec829864b1eee229447395a915e256ac4ab4f85827205627bbc03b0c960b3c9cb4f4b895224ca79ec1cf0bb53ca61ff889d114a239cad38fd51fda2ffc38c894c9dbb25949a78f929dab17bc2f888a5114221dc9d580cd0dc217760d187c50bb938e62448fe8911b192c4464e358c9210426ffc1cf0bde17c42a5959495e314fca5f49579fb6405c82f90350a56569a49bc5ef0be2151c49b9408916b255c257473d8e7a3baa3c0c5f30bea19ac3348ed528063b7239ec8b520961cf480b87812b4a206c414879d091a17c481a85771bfd1e0682588b50e7a405c24695a520a617cc2f88e3520be1e0481a85771c723ca45788df31e7a1802578c5f10bea377c2548af11ffd3cf62f88f2906de250c44393b316ed3ca61098b7695e302ec10181f30be210f421c8e83205a048c0848af09c7317bc2f88dfc9c6b417c3c18fa69c6317cc2fa866b0cd23d04a018ff2921f243c25644fb89f6107c4294bff8be617d433586691e7a500c7e4473d9fb620a445a881b0f3a412c8298649007a127c5ff956911d221e4453905f0e7a1e0c7d38e311e42099c11b4e31a02e026c01e85f30bea3d24a018451050e4bfc08180c9059e3c82665c5f30bea3d24a018ffe97ff14c482f473da0be00f43248823103617bc2f885312ad223944b68ccb0a9e38c471a859d0b3e1cf471c8bff0e2e1c6c38c880107b23c0c7c24ccb8a6219242f985f10276148438b874095c3013ca0349018be617d433586691e96500c80248b5916a3bac99e904b1202208c5708ccb199f54ac81a4ccb8a4a44ca570c48d2a5602ec41185ef03e607ec2f88fd50aee44cc6fe85ad0b5e38045f381d90fee0f6c7f48ccf05b63c1a480d52b0176404480d8fcf093e149457090230bde07cc0fd85f11bd637b42ce859f1be224045f14ae1aa56404480d8fcf0a4a127c411881b0bde17c43648f291bd637b4665859d0b3e37c4aaa8be292031fdc0ec48b5916a3baa47ec5771e1122d682590530a4615342a28ae11ec2405c35995bf1faa15dc762890111fa22d49a38f091eee56f41c9912105863c1aadfc6b3091a192401e841511be23a49a788a71d8a24d478c55bd8e523c0e09c834095c315142a685231e0641647ed904b07f6267c47193ab11d221e446f934f094200f4829864515c2405a794c2db1e212b8604d86ab1d8a11ac57082db1e312b8604d8ae09e0715142a685230176414c0f981fb0be23ca47838f271e323c44324803d2ad215dc46f891b1e123bf4394813906820e7c0ec8f03035e2f1a794d0530a461534ade8fdb0076192c794956920953ca63258f28ab7b0b5c7e095bb8cbe41963fb90649fd71ca47f555b98026008cadbc1a302b15306aaf94c1131d54962f885f5272125564c08954a8db17bc2f887f50bbd5026aba85ef03e607ec2f8933d2a4924de3fc85d89267018c338842690c7218c1fb48cb8e3250249bb48c398a21e2a38fc71b1102194c1fd886d025e1d0c3a0820703121c7c198832f0b5215ec1e38167126624dc46188cb112e0d44007946ca83705a4109883b2826506aadac823103617bc2f885d90bb607443ff55b38d56122c2bb8464ab63146c9f7862915e556be2a0952aa7174e2c4724f558c4a3d52ad6cd61177e167c6af552f8bde17c4a9755ab8fea17bc2f8854b0bb156a6330941cab4f122420a55a58a8652fa794d4651e51568e2f985f10bea11d423980230c6e1482ad0c5ef0be21762acfc5f10bea566605b86c508f556563fc85dcab271ca41a055918bde17c4ac5c7c50bbd2e162f885f508ea11cc0098627282d2dee26784d516f503ce5b984db170903c607880f310a51f56a3387d4ab0b17cc2f893a6aaf70db41c55569893e1052a04d4090e8555661b48b5889a717bc2f985f509a62c0c57784cf15ed134e2f985f509a6135c26e8ddc89a717bc2f985f51c26134c6fa555587b6200aaa5c2f104993a9e2f985f1025a04c40978ebd1d4e1ccc290552f8fea1762a5fc5f30be252faa95c72727dd54960e985daa97f04ec28d547f9d7a3a9c9d3c409274d51062f885f527d31ae42394ee38f82067c1db47ad8d56193c771471f8e3e1eb419853df8bce16b439d85fd18a21e1a9dcd4bf0d214e7e0f59440a6f7018c126425b8cf2096a762c09b091a3b129b7c2db12e14d0e04d86ab2b09410e16b9042a26713d42cb9132a6430b5c11c51398f6a1632899c58d0aee12346f550718aee) (q (ReplayFast.packedGroup 6 0x104280dc22f045a402e1ef900587ca064c1dc4ff3809a50a27f6c6570a66226227dc52f09f53fa6a7e82730502425a7f0c0990d5a0a8a7eac57f08f13f3e31f863d0de600b421985709f934d4c0b04fb3843652ea7c7c0fd09893dbe3bc94d8921719cc33a8832895f17fc48584ae9ed7008c00a811d038e03827a9c1950b213cf610e860a9e5307d40f681d49e4f1af423d4f158d6a1964320406f80de0812783c25106d53bce13f94fc9dab3b54087810b20f53b5686381072249378e10d80f904093656398834099b717d407d8204952308ac20286830f610856105821504222a4266bc939123d300e601849d090e49da601d267091649825c8c5af22cd25565de8d4d029a2d2a491c3bf179123f636280b70b9e11e2465c6ff0c8122ee41093509133010c78a485f903220843fe471d90961e72383c5f129a51ac6105946e8d270dd41b98b908c432104a784617890212a46f144ff8be617c4825853b2b6113ee01f88ca88b7409cacf8f6e88531c6c197416d9082084ca4a9502818f332c1fe81f303f617c42fa8687018e56bc0b68ec3206a1cf401c8149126e075482581ab0852116c80b959f08ea51047b0809520b2089c16584a3019a2f9c5f084fb10e5116e2bb848d17cd10a62f785f30be22f94601859b180905b6063804d0cc6505c0b6864b1e4105b60638ccb2a4a405cad7903502da0ff443e84290e3a1ac444c82231e4110a6063854d1dd6332caba904b2a4a405cad790350aee116c81684471d0600cc02c816d12c2229409885231cb21cdc43e85e509fe140c492891d050621c445d86930d223e3c2148761107e1e1c383895489ff56bc81a86170a9a3bacaba904b2a4a405c2bb845b205a111c741803305064de4790445b8be217d466b416d818e56bc81a854d1dd604c429195752096549480b85771e92332c2f885f5124623fc22d88fd09fe1874310816d20b2217c8168cd78952336a42fc86f2a4a405c02683fd088e3a0c02c80330506217c03e8095014a040c7b08b7785c2038a0b6cf892a4a405c2bb8e590bca17c424595b308d612a425580a3205a111c7418b7702fe06040b68fa706a6365222dc13119ad031e66583fd10fa17c42fa86871fb61924063873d1dd6116c6108ed51d863c8482c90351f12088c0218721164a253446f8411090e3b769c89016964b1aa43558b25202d3b5634380c71dd6116c39e8fdb1e924cac1a986491d863c8482c8fa72a4a010c13d9017090e0302475c7270a41031e4758fdb15e63b5444d86490082104c47088ed11d221e48258edd0e26031c8168ea302363b0c04c809b1ec2567c80b40c780821c4c8168ea30206046c76181ab093e031a76acfdb15e61924020841311c223b476a8edd90fa1a4413b8f209dab40d47ed81491daa154482585f10e16416460f9441202d3b564758ccb1e921074343844d00d217bc2fa870b20b2197c3fa86e909e618bc04882589d4717bc2fa84f291d7332c20e88ea9d231ca43aa4e8f807e4dac9bc4e7d858a3a8a71cd3c302a525fea788929925225fa718c84129f1336e23f8dde999f52e4ada4c75844625c49db86d6970b134463a4af395e62e147ed853720bd2e165c28523199d2e16579852d1fb52bce2918af30c52198c9f78b851e6a14bc78c4b8599962bcc291862927de198c71c86612b6a39f45c2844719b52bce2918ccb15e60124223940720fe2e147908cdb8c96405c761902d20b212a476e8cda95e7148c66585f30be238c483f8e7d15e6146a73ece8f1cfa14bc49b8e909d1f052483a8523170a3c8402c83fd0c9609f47478d8b0c3e227c6134e8f84fa192c111814b26f22274429901701363b0a71cce3920d614bc81b4e398a6a14a48224e318a4638c4a95904b0a6a417a718d04b0a5240d26b4c0331f1d338e331907e99bf4da44904cdb85b63a3a42ac0450156215266ac64b04ee2b74a3e9378984f09f49bc4c23aa664de2490c03f02a122fe0e685da800b088c45f894d000a24825ffccab195a167c5d64957a66e21aa22dceeb0e7a414c41181fb0be2308422d8f191d3a562499e95ab1e223c1c7938649090a149420688df123623f477e95bd12ae0b8ca714957904607eca7383b70fee255a4b1c6bb05c2240605582b088b73bac829845b12021df4325865f267a2ffc13b869312c6229c11982cd05723ecc8328f529203116c3be8eeb0e7a414c2f88ec32b1209dc4804c1f8a4a121483849018086192c9bc88a5113e239c47684110d2638c4ad584851201306e02b951088b7306c829864b1dd6308432f873d0be2307c76195891fb60fec0219379113a229447384110826148cad587590e2e116c24285252021116e32582231202406c22d894c98431514a5f4c1fa67a3baa60dc27720a5117e1a9833c88b717c42fa845f08b635a256ec64b04ee2b72592c5f10bea02b423d4ac78e7a3b0a506c2270c8a2b1a4abc1cb07c90b1e19f83b8835f0b1c0d780cc913714f4a95473d8e7a3c82442c94d10fb19ac3348cca90cb008c0ac482980ae21923c0c2db05863daa39ec73d2882414c7bb889f11da09dc325873d10521e049cc8ef29053414c414887d297e3ddc45093ab114a239c167803b0c9617c42fa8b8508e61aa4442906920823fa42929568910b221425084a31fc121f6acf80bb05d23ddc45093ab113a0b3c01d864b0446) (ReplayFast.packedGroup 6 0x60ab15c7490e694cee07d8091267558a69c08368ac4f16c42ce8d5ea8af167c0c48b32a4bf497c8854a7dabe629f2739c76102d22d6e739878a9297081ca2b48c396b607840a6894a90f721ec3b088c2ac4b1fdc3ad562384560a3a46ccee30bb5221e13a909e87d318c431b87028307053410883cd0b760fa446b88d9110e22440c1550383da15ba441c8832a0558862e5936cac3f52e422a561d975a0efc650561b86d20d9c0b98258ac3307f40945617994e133c65245078a0e15bab0ac1f502c5326664c8cbaac2718e438156118d4a0a5ab07c42b0ad5583635a86ea99330c1c64c560b845608bc1b356098d7e2402b03cc510f1156969c09372830756940c1560588161142b01c6730d4d2eae1838baaac031ad437655ff885657aa465c701119557f641b873b0f0d443e93c910f24d157ee8b5870b22d157e638592b0abef495c91984a122055276a4e83f6abeb500c22955f3881210142b555f182ee0db49b99433845e10243998640a82707b4a194b5b84260534a098b5aa7634ec492a54fd886e11422abc4f50aad202640494fcabab575459c480984ee09848fb478d8e4e1d623c4c78d10121e22af7c7f90ead57b63b0878aabd7141c2b54fe98c82141c9b94ef39de63fa2af3c83b2bcd57a60808204abcf16c42fc55e58cc21152aedc4a3222957362b895cd0ad5242605782b08f5f063448487aeaa5b16540fa8572aa435794a9649978426059caed41b3932e06ca257c4cf095d52b6a569520a6170e0498555e585720b4490655e384ee098485055e18f064ba2aefc27523814bfe9c08554a1ef0a0c134827522f91f6e41b873b0fb5439e87b90e6a243084c97f873b101a4482aeec5cf288521ee4208600822321ec08855dba82617eaaecc17706d9575e5e5814d1ae557565d6814d195121a6434937aaba707ac2c855d18b6a0f344b355cf8ba21562ae0c4d504265702ae6c1710a3d572e0fa836ca8572124a1588dcab93211430055c7908a17e2ae2cb3b166e0c1c59e55c380b201f220ac0430829570642289450c01442e8858cae8fb716dc3ed55bfa1ae1c2c86c532582820812862d325220e43f424390fea0fb56fc862848920f9326e1838c9aab7f121c86155b5833e065c28f55b3905247e2446c035111a016442e535f830a4d7c3c355b182ee0daaad7c6270c4a1c0aad5c04326f155b64c087849f6b3ed444e54df8d5a327436e540d808650329a4d56d114132764b2896b2696229c9a4931a85fb0bf464e537b8ce24dea64ecab91939534e0f68610959b0504566493184160f341f448d592622352a06d523205d30960c494cb29bd0be617c8c2529a65032ad3c03f26353096a698c24ab4b07840d955a3828a154226bcd6d15b6135c6c155a18ade500aacac1970eb955a667a8d3506f62d5aaabc30b24bf0c4c17f8ce8a497497c926870b2495476663b9557190546ce8c190ad04d642628c1c28304d24762873d0e72305038e05680e2a34f4e041b650f1a34e43c424491b285f30be418982ff061e30b26decdaf1ba2133c6de51c9833e0ee2067c0cf2366469c24291c8aaaf133c63742f985f2318c17d8c36aaab01d412c5541a11609ac84b4ac5809a039a479c8f321250bf656282fcaa5b470c15f9180aa57015c9ce5183a3060af48784ac585fe0c541898ac4a1cf0b5415f90e699f70fdc67d878a9a0f2db44b38b8e95cf35544b38d82959b0e841a0430b9aaa0bec67942fd85fa2b9c17d8acc85f30c2c17c8d06a2bf21ac03e515da2be45728b9d2e90e164baa8afc7130e1e45ca8aed15f0e164572a88c10b21d91d8e41b876302ce4e4aa7ed1c104d645eaa06d40d198553e642082130c014cee276812891e709a48bd48ad890e2632126d33b049921a645688f310d112de25b8702a9cf470c38591c0a617084498554e3839e0572885d10b19455366a098600a9a7534c18383191829534e60c8303192952fe10c930aa97733d46518381167150c60e5815ca7ff07f40904967a7fe259c46e530b909250c446e4c9d99862b041828c9c95771e0c9854ab995720c241838aba9573325418e8ab8a92b074407254859032209c3ce44b389661b8aa40c877203d51be24391ae819f033c8d2848b233d033e243849d2361032e067800301954e7601b807d273a2632a14cc510c0150361808c9c928b25144b78714a813355467a940787022d5a885c307191d4426885848722114fbe9f7919f091e43a29f7c4a1090e43aa887c489221d4f7e0f581f702414f162768702a77304f419f4ef599623bd465053b78236011407153b38436074a9ccc4b3224d4e5e9dc8410a6df086c090536b825e10a2403c22b100d397e3288e5e9ec71c847b1534389024d0a033c21300cd4d1635e8478a66718f49a24b2b8c9e2caa7e7c7711f9d06be04c81aea08700ec82152ff906e4f7a0f4c64503d11eb624387aca2670a14aa0435f80e20d7a890c83b27893c563398f149133195c44c4c278c96309a77dc03b1df541c601e95a6a0d71924a06506984464dba777c64f1ddd0b2616495568f5f03d4a42418d831a1eba2fec5e70bf940be32b902e9fc30b2c7f04edf8a7a3b7a783c1731e0d223601a888c9ecb010c7b250658ee252024d1c84d1345267e1fd899e8daf089c36b4971844625c246ec84911b941162a2952ca06f17c4999502f8086))))) (q (q (q (ReplayFast.packedGroup 6 0x3722af0c211040e2a8a695cae5060a34aaab2c3051a3d375e92395e125d9373e35a86e89a5308643004acf959e2baa568c6e70c812b0e5688ac29a4704e43d3487b908221ea684cf8d0f4d2a861838aa09a0710ac7b74c75828a147a588c5c70ff92a5e67a8ad307022a5a586c309176d2ba6a4d884295cb37641848d0a95a3559418e830919d12b3e568830716252b2e1788c748c6718cc5658309060a3552565c63319e60c7467446338c662b0e5618adb060e2b4a564cae5159e2b2254aca9515952b965728309060a373a54aca95063a59a2572cd03063a348a565cacb16192b3e571830716092a566e883051a4d216e42d8a951bae0c146944a95959e342242dcae9162101fe42d807e90272b944098a99060e2a52b34c3091a092b965b68a9d060a2d12565cacb060e2b92574cacf15d157fe41395ff1195599e09d854eacc74e04ade8550acc3005c01280e0acb710bc03b561f8fa20f42af2d0c72cb6491aad9cf8d068154b641088272a5951f6a3e8232ab2b1aac72f4b1796320dd458b4633812218caa56c5b529594d660cd9594a667087c07d84ef024d211e42383f6a61b02ccb2e4dbd8e1e4c32683c043007e452242bd3730715210e42183f68c67215c35a8dbd0e06598442b812524be0b8c06994630d6a18cc202842f26660a5c149822b263a00b4af286e91196341cb0f5333824a034cb0c9463104e4d64147822b2c6e4ccc78a53598d46209c144838b2b66598a319c0fb2216049435a88210c66131422986a30dd2113cac494170b964d642a08590acc3215c35a84ed1b7a1c0ab2ac48924c934761838d1caca74a04385927eab671c0437f80fb2b6601dc31983369c6338c42ca562b8e520cfa319c4070c66568607d84c49a8b35146aa53259082210c6e8513f92ce59025f9c4d117e533ee32b882897bf210c67d4bd597aa1b4c5ef4e318b2614342f1485f81f201da42bd25f10ae38c4992881900ea58dc1a2822b080a508412f8821104e0a5c1b7835906a65684092946308aa442c8b980db01a6514c096964f05ce0ee41dd83e110be505c68388cb2cd2500a683c821104e143cb15485f882e198c0ae885f0b2e341caeb9135210a45b489f80351155593e41082dd076a5972ad0c075045619ec202882f105a209c276870328061afc2b782e9022a047409f9452a64b0a4c718c857080a497c41386a3087e0494b0c8e3104560a2403a963728a60da4ad981452b4138c692f82b70206215c21d8e31087e0a3c1b79661024a036cb0c94630d4619ec202825f104e598c1c5822f2b660fa438180e90d7e59bc17393252cce10da992c2b700a600740ac83412c9e4c941eb803310e2187c74888e9113e4eec8d18971256556ce33d84050dfe10bc19b4e31a3864ac432b95b290af215c22984ed2b5e0fa42288403099a2064a10925f105e20844168293052e08ac9f6836f0c821afc17382e9077602ec06d8115023a0e2c1ac8251040a514c0cc96551c614c9603e8035241b00cc89a4857a64a113c201925f024a034cb0c94630d462064a10882710ae0dbc1478b5904563c1cb26836928a6232c09c920d1b76594c67a520da18e4b0402c967290af040c12f925f056e215c144918f24ae48ec85486511c9f016446bc03510c1215e92f82b702064c94b30844f0806209cb0c812501b61a8c40c882f105a208448586872842097c1479663071608bcb2b9453066e04b419986bf0dfe1af41738dbb07760f8442b8e4f11ae590242bc70f060e43648e192cd23f2483496e803504460ff402c937b014a215ab39d0c725d646d48ac96718ca2199ab36c03510ba08c2b30d0c725d646d4923865110520a248f75325903220bc4168821121613b438186bf0c7618cc92f882705d203640698115023a59841b78b59003e4c92b30d25f056e097c2228819105e20b4410890b09da03a438186bf05d2047408a863b0c665984b36564fa292454c8b5964f226959be84990c321b2593c85d566da31e48fc92b92332c9f1944b27566b80e258dab34c5090add599ea2981450add45ce8b987130e1e4c1aad9d0d92b66470a605c5b30b36302ab32c219041a084c58c566181a60364417882d104e0a24b30838aacc70a24abd5325a66a4c941b45661acae4cd41b69325a64a514ab2fcbcb1aaa0f346c4565d8d7e0ad2b2dc18122b138c67188cf4acb3086c06d8120a7ff07b49ff565781f205cc03b401f803e006c0088251266a01dab28d65116955956a5f9640aca70e04b28cb57060e2cfab27c487281959367839332a9f757cca7d49c1943e33d41c089c0866f08bc320833728a558660f69618963f08441058219163d2f665b5820717b158ce3949632ac9708b41745649a5a24a7c9728c1f25cd445e88b867b08a136f6339867d052536ee6de96491b7613446d6564989aa136c6d3562f9b120f345e54e319aa623766a88e311779235e4b388dd0b2e235c42f89812c5d591e2de85a91bf94e76327939cac272ed41e68cf69a8b2f2c1df8d448c6718ccb095637905e208441688192c6d59161dc83e0ac871af423b56419b060c1c678563f8152029c102563d8022004c080563b8b6631aab1cc0b3040958de9f6825ca95706dc073510b83d652aa185c30b2215497e885925f061558d620484030a9d58cea198554ac630e042d98966ac5f1cdc3c4562d8702) (ReplayFast.packedGroup 6 0x17a42f585e71bfa377c6f9860b085607b42b6491f8bd2179c48f89392ad616fab5fc5ed0bce40bcb5ed6a109c95aee27496b9922a2282b51c5ed0bce5a8a197c721065d5ade00e825106750b4e169839505e20a7ab5ac52511315ace355846a90c300d407380e1056e040c43054a1ab9252842b156b1908a17fa26cc4e109b235aaa15c219285539e632f8e79278d5abe3a2874b11955ab61f9876f106540e605b9038ad5707bc26448c7802a231a98ad31504b95aa63ba8570aa6b1cc419e51578caa54d28a6d16f229a12148ab56a78e7633d2b52c72f0e5620caa4ac2e329295a8e81784e32d432454471569f8e4a1c8c419569d8f6e0ee27d3d37f0f7e1b141db4fa39f4e3e8c102569b8ed61da43204ad18dca2b42b4cd25124b214ac91951a78ef2469ab4bc5d10c115a563b6879cad2710ac9c6969183fa1322b47c42b08a55a2e34c968aad1b1d3438e5687908a5a1ab45c69f0f615a2642587fcad0f085c2708600ad0b086c9d987fb03a953063a2871c98c701ec78e8267209d020e3b685708103145c2ca4001810600040404ab589425302556caad186e2ad41828c62abd719fc4194aad955a2aae18e830715552ab6616830915595786427860c91d715644758550a6d300fc9bc9369029d57763938518ab631b0423955a58d6e1baaaaac74d2a7b175c4025513ab4a4e128d3c1771ede4dcc83291a6a8bb25641734adf902a207c3ce40c7818e414a56bc84f0c2125ce32b852d026254f2486cd731a9a0c7456b48d18cb218bc35b88b90d4d20e6111826500ae544c11847ab84ea3bea2bec0590e161914141866915bd078e22c86f910721b4c2d287ab0e2a25cc468890d0afa078c2564b95972a2e9c1838b98a73319843744c659732319c1e38c549427211441d8dd893e3284c4f84c3998720c1c63244fb8caa13ea7c1c64d1f050d7e09e835ea35b1afc8d64dd1839a37428f8c84d23e137ae3648dea841f083caf045078ee2141a992c83f26494a763b895eaa2331bf4a2e4c27806a309a77dc6511df5333eaba8ccea22f213ca1051138f6a5772888c7792b6141963419554944f1af49cc476782e241921ecc3d90ecd243e2f6890e864f289c1934bd197a2445a6d8d29d100530be18c8307185d31c688991190926126c240911096fb31c4b428b7d1b615a161bf838316c94406b4291010926126c87e5101a20212849185685a49a48e424a9106ad074eb42065681890248bab3fd2ad2256122496c460f843e183ab3ec48924652df61be8b7ca53b55d417751238d7a11ca88cd1190906125494e5119a23211f4891567b81660eac0a081a09b7719cc3814c699b762e14634831914cd31a66348b84acf319643764d1186023442afac821104e15ccaf1c1f50b2155fe2d385b31c5d550605a858b0341030632b804301814766021957e98d30c6453784cf150d2e168ec8c6909b62e1268fc3010632347aa4cc21f09de4af28eec4f10249284e50983010632349a4f8c9f118c12c9e5988b2d060e2c9a4a2c845128a17fa4fbc9f718c546b633e8702a307192c02c885c98d331b426a8c68a2fb126c240911e896f19ec25b4ed9814a3b6287bd4651e59434e5e98cc2a17344348cb82c3240542b63309600a14343dcaf1954098f330cc62e830718f1425e796865700865262845d13b238931c65978c71070231625b1c1310a5a2d8a841cf2d28ca40ba137d0b92106425c845826f2119420e841827b04c64282841d083215942e68c1828504da09e48be50998cfa0962844d1bb090e46b2841c2672131420685c9081210614ac84450b9a17214dc29690d2a17342fc29790b8a1370994b3c4f4d8e361d0a6e8c04b0a7e503a682c0151e99315e38c8742986b30d485a908f04ce426a61acc35233609c48bb4c3584ca09f48ee4b4184ca57d2529c3031681284e6e883031a0927de62b83bf174d27c66418307186927b64f689f114a60c0c50949f186320c0450b49ed93ee27b418389f0a3ab42a48c7826523ad45e686391b504ca47ba84ed1d522f24274848517984da09e48bc51d5a3aa463413290a6a3731bfc9bf95a0a19746e4865509d84c642728f8c5d10c1d46e68dc827104fa45e28dcd1b904ca47c2b3cc05710b957d602b95f4accb194432291c0abeb194442ec03510ba4de2074c4bb01d125e6020853712f11cfe38c873e98eb1ccc63a548b8d5a0b2c04c948b0191561e01f95869bd7193c8d44bd98d7e1c0a58fcb1f17b12c8e2cf8dea962f2c5c5914bd9acca2f626cec13f0a352f4eafa8bb3077a2f4a58bc381162d2d8600b802501cd1a4e3498d9d07022d828b1d1630a56452aa06c65728192d761ba838116b92e460a68b908363081c0d855f587920efc65c55afa5161e0c943412383da07f40915277a4ee124423f9260a4ef49dc23e926697a3101420184508fb31014201844e8af71eac0c485a90af506ce0d987d896472f441b98b22a61b53942ef4d9d8d263672718c1991c614a662ef85589a6f56bc6e74d2ba6e657d2310c84128521882416c82f105a1afc15a930d015e0812572cd2b063a2b92554c5cb0ff92a865508aa8934334dc94c89a10946127c94e567792aa4502a1bc22d05c92a8e2dd943695432a84551567583da1832a21c5c9288559ce02280e0acdf0a5c1ac8292acd31744401556587164502736ce6d2aca)) (q (ReplayFast.packedGroup 6 0x5624056903d0a1a1414217802d14ee388c305821f01c1030e291903309fa08dc49240bd8006415c05e840300d641740249417087a148c06181b3209214ec017cffd005e40ca0d9c06b0bda17a42f585e7099a165c24c85530366296c6ef8df31bfa57fcb55860a836717b42f585e70a16141452b8df51bba182c46596aa818701ac02494170a464174266941d018502f6001905700d6417426680bd283a2b8429180c38a86412424c89390186247c27e903281871adc35c858c817b000c82b82cd0d0e417448b80c30a463a048248f1f0a76309c05e903281871a1c0019057059a245c05d806b282e004c3218483018606cc0848e80836717ac2f381b3085638a4a4c8afe8187120c00984cd1d02042406181b3a07a4052061ce81209202ec2f585e7085606cc58192bd1716086c60280c3029a3364769946304fa31f20d9c5e90bd652645718b010bd617242e38aa71612203c0f281df101617ac1e68a9b029a06ca321c0bb20ba17b42f585e70c8637d46ee949902162bba321c5ed0bd2179c2158de11bb6377c82485c71bce1cec3218de4922f100c035905d0bda17ac266859709320c544338de92d1e376a433c5351dd10c562f685e90bd6179c2a9831514ae37d46ee8df30c1210b428594d109cb1ae432043158bda17a421585051bbd0b3634384cd08a508de48b8f1e817b3a4c27e402f88463fbc27e40039fb2415c82e8647017a000c80a8237092a124476080ad005e0c5429b864700064054056802f0d724124abe886719ae3c5c02581cd01c2040c1664315856e0c548ec8f24862b1ae415b957d23b23c5a017c6470bda179c295903b09fa00bc0218041123a3c947698913039a1c4c73080e0846f417400190150d7208dc021803d0c8e17b42f38e9b0e26138c48988e1081a0c54295957d1e2d08de82e86470bda179c11b40038c8e17b42f3847d000608de208823711c1000e23e85ed0bd2179c001846711f208de389891309c502f603580bd08fa39da05ec68700d641742f685eb0bce133411b86ef1cf6139408186ed2c021ae474380e51d8202f45f094b317c93a1e2f485e70baa444c6fe4e7b8c8e17b42f4891112264d3c47084110006119c73bc6ed0d724052236c5ed0bd20294359846c9cd317b42f485eb0bce38ec2158e1a9cc3040c2744cc98c5e1bb248cc7090bda179c2718919122f229c61344658bda179c240956b09c6244c47c406b80d641742328cc88c87213cb4a44658c86189c48b84651cc139962118ffc88cb1c240268f1f04ee0b4423285ed0bce138c27484970902040c8249015015a4dfcabe80e10b9a40cc2e481cd1c6614bc7744e618cc2415a666c49b1d81245e78f89171d813326035865d20a125862e48f3c922f17b42f387131eee042cb5d42cd8bda179c3898277059a13a4232d6b9046508de2f685eb199a527c664406b80d63f6211ac5ed0bd2179c38984e31222245c9a7896108ca186456e406b80d608d411b48c78bda179c249870909c508de11b849120910c56817840d0a623c9211bc3151e3d08d678f806b0d0e41743328235046d219e1718fb72afa3ee211bc237056e0c5423e8643008640ec314862723b214dc7608f3319ad08de377831508fa010c2f685e70ff6219c081871304ee13a448c88a7046d219e3218043207618a44338eb7201e039446385cf0bae147a433c643008640ec314862710ce3aec754857f201240e474a8ea1058214dc8ec4867aafa4dfc81b80e4862b1c4cb514235892a042cb5f406ba0ba18a4313806b20a2196443388df11d20c549a788a7046a3a3473484932ad6010cb628e771cf615fcabe90091cc241a4732423591c2244c32185ed0bce00dc81d82350926043c2724cd79dc255f477248678c86219c01b898d20764eec76348679d1a39a402193ba862b239449d83151d1a3a1c24985311de10c5618a853120910c5632183150926043cb5043158c8600dc81d8235a0c63b1c08796be80d741748288235092618a432185ed0bd6219c029806b19ae103446f88e5269a4d3c48d893b084a55ac27e8ef11fee3fc48018f690629402629f93f499af08d424986290a56335c46f934f062a55ac7994cd7892640bc78f486799ae0c5402388669e67148c298904920663ccc80a4f698a7e3cca433c6a301250c5611a84930bda179c18a8ed310ce2384489870f09c53bc62f485e72d8d0c5611a84930e1e5a8a11accd70c86418c021903b1d8e5afc81796a311be23a49a788a7269a414432c903f201208d4778831512e108d6316862b0bda17a4023813b005a02542339021015a02dc7648f69046a097c04950098bda17ac029806b084a4022763c4911d8d40ee295903aa0c75b247954cd78206418c298852b19ae124cb5f8f1e99af040c32185ed0bce335c76396bd08213b1e24a847d1d8d418e08186432d421254248849308fa335c763903b88264f4c27e4ec78c4e5b2c32c8ec720c64074abe903aad97419c76490212afa40fa27ec5e90bd61c6427e4cd78086335cb64c6591e5d5a862f685e709ca5a842064cd780863caa2dfc5e90bd61c6429385bf19ae13f22dfc5e90bce1f2c29385bead8b17a42f5852b0e325b144c756c78f9616fab62d3d309f95b0e2499056ad8317b42f585e7099a13a408180e11e7a38faab5c5ed0bd21aac23244238bda17ac21149398bda) (q (ReplayFast.packedGroup 6 0x17ac48884df14f65122488c5eb16122c1455386d30b7a419a238c02f0006106c266806b0bd637a4238884d1c5638b426f86d315fe23c6263957120ad11c62f58dc303ca077c4058609283e51142cb85c715fe2fe471680bf170e0f341c0949c88371df4001802f20ba17ac26688190c12507c2e385c511e2244418ac77d0e760c54049c4df1c89000e2f585e71616106c2668b0b20ba00bc001809316b6130c262882703fa4e3449c4093961617ac2f38093083710ac6bc42cd8bce17ac6bc409388362c2c01785eb0bce13342368e29012611c47c74093805e13340358b0b0006113422785e70bd611b453c8a770aaa024c3dc8df5008e348416684c9104e38fc39a84df027252f458142cd8bd6179c07d82cd1605024e02388cb0986132423780fb01fe190434e80928837000c585802f00d617942f585e7099a102448f844f083629dc714850d0a16232c26184c908e2162c2bf81ef040252d42ac491f88122c2c017806b0bd6179c266842b085a29dc714850b1196190423793511a4203ec66b82cd861238fa001cb0b005e01ac2f585e7099a100c48f8003059a10ac2178a771c5214342858419005a232c23880fd26a10b3620185eb0bce106c53b8e290a1a142c20c853b1196247426484710599106e288850514e62c02001c91f000641742f685eb18f6414421d8e812066106c7fe4c7b8892414248fcc7b20ba01ac0178b0b10ce100c00184cd20a210ec26195a1098a209c66b81fd271a17ac2f3891f1c7d335e2f585e713722c0c2158511160131ee82e806b005e2c2c43384cd184e507448c48678a46505c0278867209215fc613cee90a5e40ca5c5c04f282d2e060cc802c96b73f642958531206615fc824486580262192585c5e70bda35aa580c8cb0986132423781fd2d52190245dc1f503fa22ec2ca4aefaa3215ba2ead6c31fb10e3e0fb84bd0b2900be2f3802f0bd213341c785eb1c7617b470d8e6908db15b42b581fd104e1322017c02f08cb17ac2f48b0a87ef2b5c3b69502805f1194266838f20ba203c2f685e903be202c236856f0ad607b43058ad70b2e00bc2e985d51b722fc45c08e1f1c4238746ef8381079a1b4ca3483f68bab11b41c7960e805f10ac017446d871e133440b861103da15b43048597288a507c3b68465085617b42f481e503be202c6dc8bf115f2377c5c08e1f1c420e041e6951d29360fda232c4cd071e000c82e85190baa2134a0f861103da2bbc9b9846d0ade1db421585ed0bd236e47068bf11702366470f814d06e61192577c5e90bd62c046f984df1c790e3e2f5838f0bd22bbc585c4cd161638f46e58b5b0c16087c18e8b0096b717ac2f48e3d0bda38443038df309be2c0418c933b18f52c2e2f585e91b96507c580831d1c7914664269696871f133482e806b00062bbc1c785190bda10ac2f48db91c3a0c1c68a45198bda17a423685190c162b5c308853b102e2064226844f0ae21a9c0fe8091099236e4574caf9063a387228cce230bda17a40f281df03da07bc10f85710106205c41386092d2e13242cb8e211bbe36e470f8b8117e22be41e6838115d25472236c5ed0bd214640f681ef043a15c40418827099238346dc8e1f17022fc40a6846c8a332b5c3088817103221342b89691005d0e3e3188b0b0c22205c1c78519086257321c7cb0b0c22206456b860b0c5e17b42f489a30a761ba45ad913d086207f40bb844d0992366434e8ddf1b7238845c08e1d06e60e3c3698fac96b718c431785ed0bd217ac7088521085a008c23c84c2961717b42f485eb03da07bc89e8e11085a1c04264402f8bda17a40178e0c95df179c2f485ed1c3613347348d250bd638ec7b78d9b1bfa392426f8b0b01f6132441391b90ae2048cb35809118fe08f47a34ae3898613144138a5b83fa15ca49cc5eb0bce38fc2f585e7099a5684581891f89be37d248ec4c3098a2084a6249198b1a163c41094cc922f4d0c9c34915833e5162488caff09be38aa478cdf91bf61cec6f4402f8bda17a401748ef89023f9a321c4910a56125423e853720323adc7708dd1201d16fea9684c289fb1ee43de864089d3195429387cf18ad11b61c084659022077c0f3880b16b5108e07d84c88837016427e8fef08490c56584873b160d030e41384bb0ae502f633a87710c8101266f3873b1bc900be70f873b1c41000e001802f0e121a1c03585ed0bce133405e8465062a11b48248049084623bc48a84e30936030c7ec40499f8e3fc429d841b0092114a236c7090bda179c24b84e312224d347324315a0ba000c0178fd909d20c5482440bda0ba000c01780bd1fb211b482484e9892e16fc819446d817a0c56001870900d641742f685e708ca40cc80a941d1dd214bc27e891d1236244c4ba84e309d23e0c24d81031f7e3b040e88237809a02b407040bd800600bc0358fd9017a125c24d904901873b0429d907e817b000c0178fd9017a10f474040bd8006246478f402f8e12124cb518f1e8007000c82b80bd005e52e4760402fa0ba030c29d8523005e40cc27e843d124a08dc74040c38a4641740618049087a3b047fe842311e223bc9a3891511f613f481989631ebe11b480a9589015a141438996c0859b03fc01641b38bda17ac2f38e171c26213c30440c388061a1c035905d0bd6179c26690491d823a0402684530186150c18a847f202a) (ReplayFast.packedGroup 6 0x1aa017c4cd00d608d423689b9005e17942f3843514e61414433446d8812101c20285be886b232c2388b0109fa190423793510402231c4194235818601ac4dc802f000617a42f384cd136e38ba061c06b085601ac00184cd01861c9c23640c3899a17a44dc85e701862a0453f806b005e38bc21a88cb099207f411a800308da5aa42a084e50c8637f221ac003099a24e211ac9b90bce17a40618a7f150201ac00184cd086a08d457184c30e4e232a21ac5e90bce106c6fe4235885601aa061c06b099a030c215891c818701ac4dc802f000617942f380c303ee080425f84bd2d3e15cc40f87750b22141453989111bd9030e03584cd0186208411a40c3899a01ac21a8407137200bc00185e50bce030c21584c92bea14142c58a731bda22ec4e640c38e4e16440fa81f901865a7a035c9b9005e000c2f485eb0bce133471d8a7914ee38a44ca806b1c821d243da87511196533c2378641097610b426444bb8bce17ac4dc8a7914ee00bc714800300d639043a887490bd238ec26689950f6a232ca67846f0c8217940fb8201097a16444858541089901ae4dc85eb0bce38fc3e28995005e38a42f48e3b000613346fa84df160603ec25d89190a8201aa25dc9b9005e179c2f58e29132a285471f8df50da627cc3e28a7714f217a471d80030bca11bc25d868f0c863974331969f0c8128562f385eb1c7e37d426f8b0301f61b4c3e285e91c76000c26695a1099211bc410868f0c86419c2a085bd1ea630124f9c5e70bd613343808df509be2c0c2168422939b13f4320846f0b2526564dc85eb0bce00bc71485e91c7617346028df50b96390400185970e6e203c40584cd1c7e1b4c26f87d31606265444889cd18fa17ac2f383191b9927360f281df0bd6179c0488dcd079a4dc24dcd45b137227342e28464939b26e401785eb1bd238ac26f942115fd26e6266861103da07bca1a49b78a7a219a4dac57f10cd264e2f485eb1aed247e4c989812bf923c66d58dfb2c5a2dd22ddc75700050b3636990568127067c3e083b4805f00bc166802f0bd217ac2668609288a507c6bb8597005e000c39b880f03ca202c2f585c7012616ec5ba8b1d16ce2a6c1e694c72a3916ee0178003101e07940ef880b0bd62f1439b85bb079a353a024c3cd0b7500be266802f03de07f402488f10c2217a42f38e4b0eda4e32478c02f03fa148c00184cd0efa10ac49c94712719130624a8ec8809300bc260857311e2133446384c30afe11bc3ba876d04021794001969f0bce247c02489398cc6196c226491f8a46000c488862d0eb124462038003099a22ec58048f98006412424884991fb23b04331941891e31304266802f0ae611b4463c81f0aca0e3a2b9c20103fa17942668833085615cc2c484c2898300bc0fe8827098215c245dc4e50cc6190e3218fdf0926419a035c4cd26a2247c20d8dcf00d516ee2dd94c71545190e24884971fcd144632d8752886b1c0421a84c8805f000c266802f0a22190c3938867885611b2321c8270a4610acae64511899a08d2272c4070cbe1392017c4cd005e08d621584c88093101c393857f0c82182452f402f8006133401786630cb608d425d844c805f000c26680490e4e209caf986ff0e0200bc32042358006198c32d841b046a3f64288956b203a3c3c38496a28a234d3c46f88f91226231c8178f2a846b106c001865b0cbe408483682351e5d106e001865f0cc60c5648f806ba04211f47f34049904e11b42b784bb117500be37f8701104e148c2668017045657c4017941700921824a0f94450c22171cb3081ed1b9e15c425d8c70809308ac38080030bce13345428a15147a137c215844d1372113c4e68091270627cc1bb823d1e7500be2f384cd005e07b43088a5e805f209c9c64003899a4174035802f00060c54321861103de012420d88672871106e0248003099a190c30881f103de07b401786090b8a507c18a806b0bca106c4db89b508e223c441388cb0a2215ba478c4fd10664d443b8846f0c81106e00184cd0c8600bc30485c51cd90126001802f099a190c30485c5283e17b44888003099a190c30881f103da00bc30485c7288a507c18a806b20ba17b42f280490eda020c3ce950d06de0fdc2c088331b9e10ec20d85ed16e6379c6d3818317c1106e82e806b005e000c26686430c1229ec20d404991e2012426f893894f715fc5ad941d184d24467078af509be376a321c4cd005e000c18a881711de190c2f689111b6a383c1838d12922317b482e8003109e213432189111273389c39d8e249223190c001884d109e41742f689111b820c1c68c491f8902124c7e649118bda1cec6df83071a2d23c657e873b15f523be2e294e503da182a321c4cd062a131e40c88172d2511c63188635086a2c0218ac00300d617b42f5831508e22064427884d1c2e391c7218df909be1b4c4788b0688e3000c266941f0bd62b2220dc64311de3f32049c5eb1612024c6fd4315800600bc035905d0bda17ac266841b08e21cec18a86090c22171c0f78e1910ce4d4218ad05d08e21cec20d8003005e01ac2f685eb109a38646fd8315098e219e4338b5a88e31334001802f0bda17ac2388e0b0b8a182c10f8e1515ee137c6ee44718836000c017806b0bd6133423885c50a3258d43048f3d0c1653440f581ef043e11bcab8936d0992244452b94489223)))) (q (q (ReplayFast.packedGroup 6 0xaf608584411fa1049e7d881271f6212f42368f51057a323a093c3f11d5a559c1f1400780f63f8c1358fb1097a11b47a880071d5a0b8c78282b91829001e03d8fe304d63ec425e846d1ea2049c7e582bd0dae22c49a5933f113a3c140038934897b0b7ca3541279cea02ec03d8fe304d60fc410083e703e2115cace8f5108da0af46158c2d1e0a00ec49a81df113a2294031805f00b64d2c43b8fc505461abc5568103024e031426684b10416061c4878c30897706cc031847188863f120d9cf5100f611b413081b288db01ec1788f5088cb4d4c023815e886b2b443ff441b8d5a1b821fbcbe31be216d46f6438f85e2077a18ac6551846315a126c4db2d6108d602a925924a214ac2979233283a450210ec1310a5e079e38c850283cb1984ab841df813206ce0d986150c26093415141b3a636030c44e861926960a8a061cfb5263502fe3b6856a80d71d3c3a386408093086c06d81d8805f0834a16400388da000c266804900d600bc2c586630c1618240f5884f097e1c9c2a08752805f1334236806b12c2162c001802f101e17b40f281df101617ac2e280bf1b6e15cc5f740bf80060124331846d00d61714a0b8013005e133405f861108e2205c40a86370e4e11dc57740bf8092000c331846d00d61714a0b8017002655d426689610b16100c0178737101e17b42f281e503be202c0f581ed03e2181c89e80bf086a130205fc4fd207a16543938c3d0c821db435a883280d7000c024802f0bda17a40d995751bbe01ac3fa843480d7012400181b30a8e133440581df03ca17a42f6880f005e11b46ef95751b721cdc710806b15ae3a2421a4049899a11b401780030e6e203c2f685e903ca077c40585eb009238446dc81b3017e38840358ad71c3e030c01780030bda17a46ef8e8903ce0c52061c5971b721cdc711853d26e62fc4061823483cf00bc23993910d72119205fc02f000617b42f487f51bbe0c549c8846480d708745f8821f15f2165c1e6806b017e377a0d9c5ed005e17a4266846d1b72182c10f8ae880931334236802f00061cdc40785ed03ca077c405858b0366197c0f383f703d60e3c25f864300921414283438f88da00bc0018737101e17b40f281df10160e3a1fbc1e7000606cc266846d0b1600bc39b880f0bda07940ef880b0c160e3e2e285070006197c313802f0836449c23241e7800606cc32d84cd005e17b4236896108aa01e45eb85eb17de1cdc40881df03ce202c58d838f26e60fdc58b935f17ed0e3e266846d12c200bc2f681b3071e15fc20d8be0871f000c0d984cd005e17b423689610cbe190c5f041b3899a11b44b0802f000617b42f5838f0c6211c40f681b3227a2fba0d9d13d00931334236858b005e000c39b880f0bda07940ef880b0bd636dc70c8b7f079a012470585c503660e0425d8e14871f133423689610b1600bc001880f0bda07940ef880b0bd612f439287270b7636dc5f785730b8a0e3a2ddc0030e4611b426688ef0b7515ce70c8e0b0e6e15ca2ddc0030e461c9c3928637099a11b42c5802f0e6e203c2f681e503be202c1fb856f03ea16542c885c9224e3a2423284c18a0e2f8225ec4cd08da162c01780030e6e203c2f681e503be202c2f58471043a12f42608a6d14e227944e48a4b0a0a012453544c1899a17ac40581df03ca17b44078003005e11b425e840908e207ac2c584fd0c8213042e2850506ea190c6ee458b909a171c30444c1899a17ac40581df03ca17b44078003005e11b425e847103e21cdc2f28753109e18242bf84c10a0e0c5435a88330eda382c6db8e190ae701245bf45079b4e379c5b980491bb51306236821d043e00bc2f68aa517c2137c5fa44bd88e208740f58737097a12fc2e2875307ee382c6db8e1916fe01245f744bf8b22205430444bd8b8e058a238c6110c162b5c3f585c50ea5119623284c11fcd06760ce8b8088db179c2f6802f1ad5119624d84931d5d10d6666905686eb13f4272859280d7532c3eb402f805e0dd423685eb086a179c53b8a7908ca01ac0178819099a37d471f84df160603eca8b446d886a17ac2f380030cbe198c2ea8df4886b1194017884d0bd610d423684711bee36ac6fd84bd0b8a17246f488f117c912f60018737101e077c40585eb099a3cf45ba8be507020f3425dc70f0faa210a238c465005e213440a8003099a11c42e294d10c1611bc0f5868f0b2215043214471805e213442785ba88db10d4232802f109a213c03580030bd613347218e471bf2137c3698b07043e182c2e28c3d20ad08d61e6823488cb00bc2f485eb0bce133423284c71c7511962328435805e0dd626684c6859b087c30540c381860e041ba8b5e81872da41bd8d8e80d7030c0358992846b1f5ca3388428187000c393802f1032205426682cd018616440f581f5046a23e421a802f102a000c39380c30b2207d440b85eb0bce15bc6fa4435805e133440a80030e4e030c1c7c59103d6182a11ac4cd0c1617ac2f385071af1030e01780030c6e179c06185c50a8e358400187eb0d1e1752061c02f00061fac03580c304690b36261838f26a108d62f585e71c7e390431486371bea1ba416640c3805e000c3f5884f0ead01ae01780030e4e206440b84cd0856296c264402f80061334035802f0e4e030c2158ae2805f01ac00184cd005e198c32d949e8187133411a80c3136a) (ReplayFast.packedGroup 6 0x56347ac90131d7e1aac243809b05424e1c16d943d113a22943e387c9269e253443b8f930ce219bc33680c901de22d20a8cf1d0086003c29185371dce14c4823852b206204ecab98f870e36193c1fd807b044a1ab41628239113a4d2c36a894d02a210a400682f10545054603d82451fc20542196cf1d0086003c29590312ae63e1c38d87370c9e1b241fd807b044a20941f8881d07761f3416c88590ffe227445086d527563bbc809959d1eba1ab41ca832d129a091467e4151aa9a3afa007c3f1001e3d74ac69013090e054475f899f11d2091e45393871e390546aa182b711323c72007c64f00f6003c37884a10926121c24e8ebf2052404c823804b015a07340708103023639fc02b82691f15003e356864f1cb601ec1f38ee702a2267c00782471f0d054620583e2801f04bc38d804107f6089446f88e911ca1b544a68881001e25b421483310cda21b40a887410e86061c1cd82070ec51bc63788f1c848f1ab4327840b07f601ec1128f792ae620c47739031007a02644cf81310e32237c429934b129a091c7f046f1858a2262357c5f3290d190e31486e88bdb197c37645eb8cc6505a2eac569086d172632a93208b7f086c0eb424f80b209a4338807d12ae093a079c0f3171e2de42688b8281e72dec07945bba37e14d48e2458b80ae19247c545738c4a18c43ad4507855a02bcb1c432d8e360e5419642a18ca20a82260c62f0c6e0d04b0d44bf9aba5a9c6b244bb938e2714016447199ea0e045a6432f8266222c197446d8d7211e21a3c63b0c5a1bc2190c32118b233fc1818dae864330bc6888c6e863f090cb2543118cae192c91b42d58c9e1924329930e818b00ec11c887501890afe32c824b0dd10af691992510a5a4502157c0db05f10a8601d82db122d0a7e14f917d25a2123c892429fa5d644bc24192dc849718bc31386a6849318d431686a6848718ec31686e8836718e431586e881874dcc88e40a19ede4194888409d8ede0da202fd49103a5016e297953f22ad001e03d829f049639c41348057048620c47ba8ead000e3f9402f8f510d5a11b402d82b71cae0fc41f38f0507c60b9c3288c9d006a072c0d9931b01860f84050809d113a19bc33687c526964cdc36d82a104921c341cd834b13322ed4674820b112d0a7e02f846d000e3f947f1870b19e5092e157829f051a092a14fc05f048620c47ba846d00f60fcc7cb834719c9092e02f846d1851090e02f805b000e02ec174405f9e0a017c7568243020e39c4157829f07e256347e580071fca123c355805b056e01ec77d824b113a1c2c99b8fe326f611c2121c243055f01ec1308f04853f0fc4ac68fcb000e3f9402f8ead091e01ec1f9829f060208f46c6429f87e256347e580071fca017c756848f0d56016c15b82430612092c7824299807206a4066424b8ca2395477d424380be3ab41f8958d1f96016c15b80071fca3c1477d803b024f5204452405f800e3f941f8958d1f961aac1ff805b056e01ec05d8f5910623ec478283e31eea09843288233113a229c36a805f024e122c2408fdd1fa2073442a8e71006a37447e987210495049e03d826100b60adc0038fe50ca208cc45093ab07e2397c37083070f8a1f447ee81cd17aa0f1c6cf405f80f6016c78282611eb23ec415b80071fca194411988a127560fc4ac68fcb0d56017c4b486e080bf01ec02d8f0504c23d647d880bb10623dd415b80071fca1944119889d266e229c1f183f12b1a3f2c1ff848b09023f747e881cd10aa39c402b8035049237447e981331ec63b445da405b800e3f9402d82d5057e3a64756405b8486016c7cb812707e6017c648424380b63e5c09383f3060e32d41b98b3c824f01ec1f883f3192a32cc2368347055e0ab47ba86371ccd016e1f880071fca016c9ec95431d5a3f2c247812704860c0418382af05aa1aa472f8f048487049c0038fe500b6550c75682d500f608040f883f3196608f460c82430e162ae47f1828d0241090e0038fe500b6550c75682d51985049e0038fe500b6550c75682d507e24f647e5848f192d016e0038fe51ea211b415f8c8e800f001c02d946b1ea211b415d8c8e80b7001c1f8805b08da1aec17082b51d5a3c1401d802300f6098415b8231113a229444f887711da0a647ba81272b72090a125c1331d9a0cba121cf0500760fc4236958d1f96026c03d8261019a0314241810706123f44738844b1fc63ac43358690824f0fc4236958d1f96026c1ff82b7077601ec11281f107e63b6c8f581a9025e0314429830504862f3a02dcf05056e001c1f8805b1ea2563435d82e11f960ad475683ff01363ab401d802300f6098414c8f75024e08c4125889d00164cdc124429987e20fcc19d41279d5a0fc4673807b04c200ec118889d266e4dec7e28325107239c415e88a1116e229443b831f077e031202dc3bb07e20a6417280bb10623dd41ca8ce6800f01ec7d884bd1ea211b40038e7100ae09a409382b705c63ab418881df1e09001e7d884bd08da3d4403d83f3000e016c78282610572305464a8c91051a3e5c02fc373166d016e25e807b056e0b8c7568f051cea00ec25d40079f6212f42368f5100f608ec72b83e71fc609ac0038127056e0b8c7568f05052239d401d8f7706de06cc44e88a51142018c02f805b269621dc45b8fc5053e0af418f8321018a1c44105818710c5)) (q (ReplayFast.packedGroup 6 0x6bc007800700f60fc407790470ff656a446983df1dce3afc15b803901320314178826103be042c12340efa0b619540028fbd097a3d7403d822507e220740f883f30b2e183416182c901de32b465089fb193e166c14e8245047a32ac11994dd113a51ec7c340ef800a03bc7de42c9858607c440e85970c1a003c0038661104a07e4678859b19de29942c942c3800a3ef425e8f5d001e001c03d82b705c63afc01d849905e209840ef8247a052018c21c8ffa835f00147de807b103a07c40d7860d208e091c82a84bd1eba0bc467585b319e1091e0d7904703e2207430680051f7a0fc40d183dd056e0f843e2800f000e01ec41286c9054a1ff43318f1d0ca2091c75f8f591eba0bc41308c9d26b61b8480985b30b4e5064acd8d24848f3c7432881af07e200147de81a307c20a9482387c5094650f20d7c0051f7a0fc40d183dd056e0f843e287fb0ff2415482d864d035a3afc0d782a50db6091c4b542a587e21ab43558f5d2b1a404a0d7c1a307e200147de83e10ff641540d7870f205106be0d183f1000a3ef41f0800f000e00147de87fb20aa1c2c222904e835b0fc40028fbd07c21fe482d87fb20aa19341ee82b70f8a003c003807b1eb23d7478e86ad04c20bc464e86db0e161c3c827844520510016007800703e207e41dd80051dce06bc16182a5035206b475f9575208d0b0e0eb957503a50a961f88bb5177a0c1c6a241af800a3b9c1f883f320b63c7401f8655035e369444e88a3114e25b416190550f9a3e0c6a38a371a7233dc81895731f0e04bc38d839505490b0e0028ee720b63c7401f8655035e0b0c6d288a510fe003c00383f129720b243e790470a7640c49bb83cd078e34ea164cf451eba3f0c03d41af9e3a0014773905b0776003c0038825103a1f1440087ff0cc20b2483f81af0a7640c2164c825077620743ff88010f8a3c740028ee720b6003c00383f103e207e475f81d303522eec27d90312ae614ec7c39579072a3d72161c0051dce0eec1f881f103f2552475f40059e3a003c003933d001e001c1dd8825103a07c482d80052062150c161860d208e20043e78d751b0a16ac6b242c3801e001c00290310a8604ec82d865507e20fcca6d8f870e360eec412881d2b52553482a87ff1d7e1f346a3803b0b920b2451b8d3919ee0c9444e88a7054b3b347ae4005a0b60fc41f994db1f0e0eec007800700f607fc412881d105613d42b782a5208e56a42a490550ffe1f3416c8d471ab235d46be8cb1077e13dc0028bcd1b0256347fa42a58caa0eec2cb87cf09d220046ac8d3919ee25ec6a3823d114e0ef411941af8e3214bc32a803f0e8654cc6d240059f7a3d741ca800f000e100c03d882507e22074ad4854920aa0bb483f81650ca21ab4aba86250c5a197421a905b209e318c38d87cd0cd6291c00240ef897a0ae47ae405b856e01ec25e838f1eb9003e00790550816016c0778ebf05a60f8a077cf1d001e415402d84bd1eba0b0c32b80430472229447380ef035e122420841af8fee404c35c868e80b703bc78e805b1f0e010c32b800f20aa0fc47de832705ae06bc11c88a510ee239c1528f5d2b1a1aec15a90130026025401190710912148c14c80cd1dce068c0b042a585ae08e444e86d5269602641ca82a51ec64f3c30e903120260cc4393853d0afe04b428f4327864e3c7402d8f871f7a003c82a80ef0cbe010c32b840b1d7e0f8c4b18f5d072a0b047b190310e4e15143ad43279e3a016c7c38fbd01de010c32b800f20aa102c3e287f5035e3afc1f189631b4a3d744518395058223347b183d12062068c09d854520ed06be8238f1d01de010c32b882503f20b5c24f82392d6a3fb445290311dce21dc82281af0b2656747ae40ef81de416a0a8c6590dd103be78e805b1f0e003c82a807b07e203bc0a88ebf12c63d741698d1b1f790b4e1f882e32acd0546007905507e20c9c298904705a605447de42d3864e14ac818813b0a46016c7c38043001e41541f882d70b922274452934b10ee0b4c7ae958d0d760ad48098013012a12240b081a301990b4e169807a864f016c7c380430cae0cb47de82d70b92226444e8489093e404c823959d1eba0e541938f630a7e40c2196c00f20aa0fc425e8f5d0586226424f904702a3073caa240ef9e3a016c7c38657001e4154205807b07e23b9c1f18537025e262c82190471f7a1fec1f081a304c23a3a02dd573206223d482d87190a56102c41880430cae07fc1f8820103e207e41f994db067a0cec77385550c6e04b40118d311a9a0ad445e8f5d1f460b0c02d400f87e20fcc007905b01de558c7c340ef9e3a03bc9a5889d02a23d743278043058a08e2077cf1d065a02ec0a88f5d0c9e102c02182c507c608e445188cd01de068c0e581cd1f7a411c1ca961e81df05447ae82c50c9e010c11c88a127560cb405d840b07c6012c007905b0d9203bc20d8eef093a404c82380ad1e1a560a077c2c50f8a03bc7de83950fa23d8c9e790472062404c2bf9044865b05447ae864f1d7e128401e82cb1e3a0cb40d1955f10ee229411c432d82a23d7475f8f1d05923ef425086ad0c9e0fc4a1e87c507c10b26164934b113a4e1a150c2f11fc105461f8958d2026121c03d8f1d04c20302077c3f107c1003e32783fb00f6089472d83f107ce003c29590312ae63e1c38d8f1d00860cb47de81511eba) (q (ReplayFast.packedGroup 6 0x4edc170918105c6465c31e802b07260e541a09186910f009c00c8e8a8fb3193c32491c323821fd40a846d1890e1b423c5c407235e00840138a05276e243a388c407081246bc2bb91bc8daf121424f911e8da3128488f45cd87ea287a255c5550ff2154222cc64f11590086010825f280205f64798261110d008650f87d902fa008422c831d095606cc2e686d3151613c44de44ab82fa1f64202840308a227b4010845906260c7435284ab0b9a1b4436b92932176016446b91a28daf18f43158405080e102424390c325ae4afc02c8f8b0a4614ac3ac92de8b9b05f4202840306260c7486c92cd2562016401b807d0c3e227c8e184bb8cae4c6a255c17d0fb21014201845113da008422c8313060e0c743158639080e1bb42559293252e42ec02c91a3006a01f4435934b266e1b5c9bd920723ca0b8416f82890b9a0fd491944ab82fa0c7425d87d9080a05f40108459080e46bc84991ab090a01648df87f5095616168e286531f1512ee0be87d9080a008422c8313063a010c32b931b0e22229443784ab09764354ae192c88977101c20484850a4a4b5a255c5230fb205f40108459080e10243fa8a370976161424484ab25bd12ee015954c88b3298427889b3063a287a010c17d080a100c22889ed0d4a1a1c3ec84cd005600840138019108a116453489a9111e250c4c0878b143e0e0425d488f908a223a4d4c75f0ec257cc52c4459880a100c22889ed0d4a33d40be87d9099a101c22c8987128e579cae495c729f208342cd89bf13a6444c4e5445988b21d7caf987611455223e6948a1e8b9b595488644ab8806101c20492970a564b5a22cc17d108a101420184510d0e1e2c202840308a227b435289c082fb1014201845113da1a9434387d9099a101c2048a67151a28f44d489bb13de13c453789eb150e05f4541859b08b217e4861929725ae4afc4a18059130212ac3c2417d880a100c22889ed0fb21a1c35289a9137613c454389eb151a28f453384cd080e102448a8a4502fa27a488989b5151e1734af38a7512861cecab6417d880a100c22889ed0fb21a1c35289a9137613c454389eb13de29bc5468a3d14ce13342038409041a18044a189411302223c3c5878502fa430c94b92d7257e0164255c6530a563e2a0bec1870b660fac2018405148e4a4c85d84ab166605f44e84a4789121ac450f4a3d8ebe1d8453e49a9943e040c4d44a378806102450ad13b256645b429692fc93f71e7c4fac81f0ffd27ce2cd87ae93df101420384ed2b4127ae4f58a89108a2a324f5c83f10822a1a4f2d2ef2542273624392d29393101c2049138938f07d40f681d6938b100c20489b9a5f24ab42959304936f14b48b349b5832a535a4ced593270205040b14995a7de43c24c9c3cd2a8d262eab0954692fb1fbc3f1883292f74c342f14969ad4a147a4b0c3d52815255e25c963c92731f947aa4935a53e4bb429b9158923b30e464449198b3616cc2d58bfa922f1b0c1d382b4922316043e1490f891243b247cc21f15ad23d64fa89eb060e27ba478c83b095f084c25748ef801e322a469cc41189a0c1c61448c79876322c1838c668dfb1ad435b8832895f03d437e84ae917b58fcaf448bb8c4a3a9245bc6570e2122d621887792be119be45a866e8f8f1f1c18d8319153119be6aa866f15b522d645a8ad30636310245ac319155522c6a8891b4862f2c4c18b8dd89143317c62a818d18b52236aeb8b568fab1f54598488b8ede21de42587a48b7716ec89a48678e3a0e42431d28704ee465a42cc1cd1e79210e313897c90570c145dc4811853a05160a29372901f121c91e480b9a6a2d5c1b98d548faf468c8de852d22691f5654e831716d91f1e5498b2d063a2cc23b1c17105491d4e3a2874b0c811c4602187108e83360c26e8ada8e23548c20946f1a3821e0c8e246db95764c1a337c317189919b694896528b931db43bc838c8b0b44a429591308a2b1b0c1da44fb892a00f420844f7ad061b7a274c76f06d90a8e17882a2897b347c68083031b9112d62f185df0afe155224cd4f50bc510d671885de87cf10142188fe8871f491c2499256865b03ec07b8476864f4e948eb4325880a10c40b8856f0a2a1902187d27b08fa49d2176c2ef01560b9a16bc0c1205e0c3c87b42d38cae3df2151c03d013203244398879269623a4151861508210b263fa868e85030a0413991c0858b213c3b687a485870c0c67442a58eda15ba150c6f92b81078e26881e2853b1de4aec42478afe31d2122c42b09da108a11ec2a903bf1efc1dc40c38186500a0d7c6c10b0a11e20d6c0b1096a11d2085c5852b6103be331875a818b16a4612405ba5d20a34923403984fa2232007c00f156e0c74633400f86320c6c575400583e2207403d80051f7a00e482a82a51e3a194402d8ebf1eb23d7416280c5208e003c306904f18c60bc43858c9d1a4e1b742d886da801f0314823803920aa3c740028fbd00b63afc7ac8f5d001e001c03d84452052125c162865104c20bc438794de818b016c75f80051f7a07440d640638a8e57ba02dc03920aa3c7416d803b035e01ec1f882611df62274452934b10ee0a847ae958d1f56404a01ccf1d001e001c0028fbd00f60fc401c87f707be0b8c1308ebf0076016c03180571ff610f473f4039807233ac0028fbd097a267201cd05b0caa00147de84bd1eba) (ReplayFast.packedGroup 6 0x4ff401783bf143100be01780671476283c1838a3e80cf08bc116802727fa0f14117822b05e647440c383990576019c17b82fb286e02ec52489e3137629440da933104990bde50782f5860e28d2179c18700ce0bec4da8a0f05ea0bdc2f383ef07320bcc1a642fb843208344f142f3908a28d2033c2fb141d00be50782fb005e061c48f8399136900be0c38a0f05e608bc115829d141e0fbc4e4802f149a2944524884509b6019c4e1402f8576264c4249437017600ba4c9c993141d272650789bb1326283c2d989bf860e298a4ddc9e30b66292215dc187137a0aec15c89ba937b283c4de8a00830f283c0c382fb949e0c1c5424187923e0beca1b8a1d0176283c0c383bf13270c1c4f341879092283c18389e714c6061c2d9802e85f70bec4fc491f845e08b401393fd078b2904117822d004e4ff4507830714850bee117822d004e4ff44e4822d05f60f0c8bf82b716c2264a17dca0f05f6278a1a3c3c31351009e507891f078a0a6c01382b7045a0d1c4df9204878b0f1448f89c9941e0bec52049c5892249a24dfc22d123e009c507829b05a245fa1e2c9bf078927061689204937f08bc11683b10326247c15b8b60878b009c4d4891e804f26fc48f82b7045e08b41e583cf078a009c4f149bf923e283c17d8a54907300d441c491f943a247c50789bd860e282a4ddca0f045608b48bf82f122ed26d6507822f045608b48fe82f123a1247e116891e936300f4aaf49af860629421cdc0df135109b6136917a869b0e6c1a5834d272526964d889af077e26924d9c9b313b60efc4ff49b3877a0f244f043c5940229541e28a40935b282c52883bd148526a611690b893270ae416790f4931718b431d86ec928b08bc11683d727f924a606d9436923f090c17347d5833e1f52487c52300aa505c15e48ff8ede0e1a479c333077122ce33c828b27e10de6020865306f122c600c874d103e5a2c38e48ad876a0ec43618900911f57b44949514910f0734056945090e7138426d8abc8d0b1dac34247dba67a26823ecc9dd1462167c51647d7878e35623eac22f045a1f041dc47c7acc250da3d6c5950b1e1ed42f147118f8e1f521fcc6530825006650f83f900311b5e35282948c7b208440046398ede0daa2fcc8410bf118ae99391048b9b207c400440d923e1f6a204cc0324f249a4242928e880f133c4f9440584265362201c64920d619a49df43f985f60c4c50b439581f6132a187c20d09aa1be44a242998ede1e8211cc1fb1065085e1a2825c8367195cad540ed8ede0d9a015c4a909f64df47c9402783260ec2010c2230ca21aaca80823880330a645118027003200ac4da80bb13fa28bc06d89ad004216942cd8a39285e28ca010c0ed004201e431e862b08064ab408890971466148c4e2942f0eb500ae00c80bb004e288c01080790b2e07344fe80db135a03b40888a33285e174c0158a288223137410b811081db03b4508402b8c7a18ac291875b146d0066201840714461854013862b0c721ba420184070c2a107c3fa85d7005600641ca8a28804f00ac20180190812009c1fc8027005600640b08a371451009e511863d0806101c0d98027083e3c0430a40278c5618f43ac875b0042009c2018019080a101c20480e10236568447c840d061e17344e49649012231a2206ca1f11f2101420395a10042100c2048091081a24542ed8c692c9110364ef83bf143506ce5118021004e100c00c8409081a15440d986d701c2046c18787110e9a1fd44e0809107221e2e1c792328e2318f4315840708121d5447c85df143e2454368430f8806101c18792648daf18ac31c8403080e18543fa86e88da3264c4c541b38812100c511840d0aa2101c3fc85cd03661856a7986d1252e123c88a45cd8c7a18ac3fc87550042009c00c84070812038408d88f908d7177c48a83e0883f59fc36b9297091a4452206c02b003205621fcc1590aa90e560af8a3681eb20eca2b40ed81da03d44d689ef14490a664438a05110e0fe42069197081246f420391af0806468c015863900320e54876809b053221cc43c934f11d2104430a8ec50fb246fa14cc299019a56dc89a4395910e0e548c083f9081a465c20391af0806468c31e862b05c2470c32786ab08222cac47187c50f9a4eac8e286dd0eaa539c3cc85cd231d103620191a30056006401e804121da44d40ac81b7039a535c8df871114b90fe620191a30056006423583952302009c31c83f905ba0ac21fcc407235e43b404d840323460fe4443840f11d221e40648395230222c420391af0806468c010844b081a0b7c3c5440da386539c3d643f98056100c00c84090a464fcc3eb8161039e46fa1cac887080a46ac20491bd080e46bc20191a30c7a00ac1fc8227014a1acc20688b3279e0e4c1a09187072a465c447841f0a464fcc8df87d70056006474f441f8266103c46f934f1236214c234841f2a75223e20191a300560064235c03d008243b486f9134881b101c8d786b3014a10248de8403234600ac31c88e711fe11ac2bb91bf0fb21044206803d0a461f5caa690ec8fb3194c3ec4887881246f420391af0806468c010802700321214243848908fa46fc8e190ed236a4edc08d82e101c2221c8c081a3226a1f5c0208131111e4f3c459887f02a51f663ec91c4911f101c8d784032346121c8e1848921da11f48da8021004e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6c160902d1e42075c8258fdb014a07a4224905310fa56a43078eea83d33f6c052844920a621f4160843d03e6075c2f885f509fe417c7ff903520b240b41fe87190e12185c80b959f2a4a11cc7b08ec30d520b2c0f442c1888e02920f4ca0d12ca07a2101c671129907ce5178fda82130b5c18684e6814b080c0f98a0b0252282c5268fdb205a3a0c79080350be217d416080a51d86042426990172b3e510423a90e720b202540648875270d134e08482c103ae412c2fa893715da417c25486552136332a052ca0b149a3f6c8168e831e4200d411181d720960134a928ccf2aea134c27f90170a92417c81a83ff1dd6195438c8131014a416459286b319963ffc132843b26f2414c442889c8d67282c5268fdb2a4a405c7908e83205a0b042fa84a9021e2bb2052c65507fe00d411181d7014a412a160c0350446075c82584d3126e13fc82f90350caa100438c8a4f1d860134a928ccf202e15242408eeb20b204c4052d4950f563f047b086b3014a2524160889d1072253442984211995293e2f885f50936120c82c93e9202d29368168e831e42102c32b844f083a332c132909b01820424522ca451d85282e5058ea2919f227c47688ce94173a0c7908103149a3f6c505844505f6414a526c1031d063c8432b909b1996292e02c8a4784ea2172522c5f10bea11f476e4a43889e19dc35346298c521a9a520cfbb2b0a3dca51fc03504ca306a51ec6531cc528eeac58c56947356147a74a3783ae56448254a358a92538a16dc2db0942503212dc28904b528ce3cc8390945f075c49b904a945b0044a6a4a2b85962ad2514c677086d28969d38ff8944301040a993c3081d079eb59800d03cd286e32a8f4c90371c6438d881b1e31285e2f985f11efe4e9c8084a138be617c47c893a72081208e20a94650365206eac28efc8c1f00fc66a41fb9efe3e042548f7a83af165c3078a131436208c40d8801100617c42fa93e903e607ec5128a2103ae285a512c5f11abd284e5098a1707b6286a511ce03060e343a238c4711a91288661090170aee40d2202c1690809167650f8bed0b3a2f9a50fc59f0b6a380250dc60f0bde17c450cc9f91ac9285e30785ef0be256b2509c60f0627358c65283131a91282650485af164528265f3859917c5281e31b86290dd9183e503860f202d281e2428fdb141211145034a098c1e405c2428fdb0c1e405c23f8a09205a10e47ff4a098c1e405c5048a07088e3a0a504c079083a284c330905308a617d42f784f302063c8401c82b720c22822509c60f202e122c82c460fa882183a508c6610dd9282e7ff84391fb528267b082b91e41281e23f902c940b00447cc460f8be217d49c8905909463b0a2e3c5c70c1d280e02294ae80b7016c8634a01a0ca3dba4ffc1310a5a14023b8c54315c105c63b881710ad927f632d87991d2127e6b138d610b4a35fa316c0270c5a18ec9cc83db0dd916a62a38454831316a40c449f38cbe58924f7c65b0eb527b632c86ea80df01cc03749eb8d3e1a6432049e9816e1b141584931ab1211e436088028533212c14c40ff81fe00b246ac50529ca172cb0a418983124f4446a89308f5702ac5bb4127859e041c01a81270f55278e2a295508ee315ac7b78771067d18d63308a648a0704c428140778c6a19e433b807700590ea61d483e093c31ed43ff49df815252aa4eec5c50c1a07b4a7249db87b6076a4e9c04f0276150c0af46978d86190234ac6970c261a523a9c67b2bd5006600c875293a30064568406b803201aa1bac01906e913f600c84fc817b006405e419d8032067202fc01900bd272e00c949093930064b4549c380325a6a4e0c01928c126f600c96ae93770064a4949b580324d620c8c0190321007e00c801e866f006419b48cb8032232a4d9c0191f6526be00c8f14935b0064a8549ab8032514a4d4c0192779201e00c8806907b006441e49a780324ed24d2c0192621077600c81dc8f6300643d8499380324cd2379c0190de51d7600c875c805b0064016464180321902494c01926c61b0c035491f92da4d9c9e448f5891e12848ef48f387f613ec01e94249187058c1f0483b85e610da11cc1f9047113a6117822b09d10fbe10683ee878b18a41e2402b8c9e00aa0c3c18711e918fe3da8aa8873302ac1cc434d8c7e0d323e3d01b004d19fe0cb88f28977010c25d45d58cfe1752040c19901011da63b494c08e3f21245094003800640aa2f4c5e90e3d0fbe41d94ac878b18c4b19439ba372108a1ccd64f2c110d363b9964c868f210446142ff8b7255fa17dc27d23050bde07f965a805f18fc31687990ea9009e01380df005e24a44de4027804e08b4507891f053645fc06f802f125218b431d86ed1381009e17b89f9004e0bfc507402785ee08bc116802727fa26b217bc0df125200ba179c0fb26a10aee51a8a3109b628820dac5cf0091037e50789ab061228d2017c02f1326278a017c0df0f8e009c9b2802e830f283c18089ae81bf037c117822d004e4ff40128017030e269c4d2839a830f00bc5b081b52666281c501822f045a009c9fe89ff141e18b431d86ed1416061c2688a090b4e1eba0dac02716c208bc11693fd068e29044d989a881bf037c1828a0e830f2134a3940df82061f1c117822d004e4ff45208025002e037c1a38a0080cf07b41b6402f943a2774117822d004e) (ReplayFast.packedGroup 6 0xc36004953485b3002445e42d780121bf2169c00912d10b3e004897c85830024283428b80121192135c0091b39099e0048d9484c30024b1f425b80125a92120c0092d3d08fe0049314840b002446841fb80125ab20f4c0091f91075e0048de28367002448541a780121cc20d2c00929d104fe004813e830b0024a41406580120192084c00927d903d600488068193002445c40c78012269a052c00926c50266004935c812f00249a94061801220ca02ec009040901161b78ef28087270c3d0402b801206dc9ae400b981a1672004cf21001207a40c28495007a195c20888e9114e0b3c796400980163b0c291800903ae412c2f785f1117e3baa005c00b0056414c79081e9030a13341458ccb083a102c226402b814a110c79081e905a600ac13081f31e7d00aea9290171e4207a402194ff11be4d3c9a69097056e075c825802b039a0294022818508fa12a47a58ed90582394479b402b80123baa005ce9d001206140f480a50be217d432b800b1d964fa45638eb9088611f475988231132105425488e112260422005c1e90086195c0eb904b00123a5c5788ebd030a17bc2f88493131e226447282d912da3aac6ff81cf14763b3a004c1e9005614b4004959f288254942ee8f2111321e0473e8eca8013002482f802b026207a42968041030a075c825800b092611f4811946d09f6068c71c94fe8017405c0f4802b0a5a010420788df269a002c0528443030a3ffc7a581f31e9100ae27f8009830a07a40158009092611f42ee805d142d00ae0f48653008214dc20988e512da23a444087370619002600481e90ca6010429b841311be4d3c9a685f5014a002c22181b304be06142f8802b00ba284c7bd93e90cb2285c04c8f4b00c23ce411686bb0cf2190438b89790efa4fda02ec1e90ca6010429b841311ca25b4474888111be1b5400586870366029403c85ef0be617c438d8a3d025e0de4214886d066225e43a183ed1dae081c41b85e926c20fbc71d402ba69a17d4052800b088606cc0c285f30be20c8c9d38a131ff24fa450b8f4b1e8601a412d8f9f04e63c62004c1e90ca6010429b841311be4d3c052800b088617cc2f8802b00ba002411386ad012e0264a92947e8133061426685f30be2285c76c81fb0952289204bc1e90ca6010429b841311ca25b446f86d500161a1c0d983fb0e3628f4097842912f21d0c4a6883704822302004c02b03d2194c0208537082623944b688e91102237c36a81d700121c6c51e812f10da0cc43a18207069d002602e81e90ca6010429b841311ca25b446f934f269a02940058443030a0184acf8a170d56025c3a1861b1ffe12a42348009084d025e02e802b03d214dc0eb904b0f9a290451b81a303a23a9c510405d83d2194c0208537082623944b688e91102237c48d800b0d0e06cc052807902621c649bb8c5716c6247c4ff8979040e1f249b0402b83d2194c0208537082623a4453800b20d2017404c809701921f24063802a819307a432980410a6e104c472896d10361d0a015c0a5088606140f48ef92b3e285c0158f0a812f08940f48653008214dc20988e512da23a444088df0daa06cc0c285e50e3628f4097842910da0d2c1988743040e0fb411f81a5073a23cc04b88c8818f07a432980410a6e104c474888111be246c472800b0d0e06cc052807902621c649bb8b6313fe25e448f81a726c1026602e81e90ca6010429b841311ca25b4474888111be1b5439b80a50016110c0c2830d1ffe00ac26988b3068a4dac50b959f00c328e47ad405d83d2194c02085370826238c9d588e910f206cc04c934105960c6c064400b836607a4020905309ce38d447193ab0016567ca20952500ba099c0f48649030a3be474e80611e61017600595252882115c0c281e90082414c2738e3511c64eac32480c700ba41cc767845b00c31c249a0405da0a6031c00595252882567c0f4804109ce38d447193ab0c9206cc16b805d0d1641647b093411d8501760059441030a07a4020905309ce38d447088ed0c9221f434689790e121c6c509400b8c2e183c82981b304d6394c0c281e90082414c2738e3511c2244c472896d11be4d3c9a6864910fa06cc66580c715e612a479a842710360024005806100ba25e43a1846714421a2c07a84e28c2f3c44307d053030a07a402084e71c6a2384476887d15b917760f48185092a124ca2095251d9513fe0eb904b20be226c81a44fb830a07a423e84930be217d479893e91e21139e0f48185092a2912269cf412b3e3cda0d9cf2103d206cc45288e70cae01040c293bb09f603042698ecb08fa549481144d38bea17c40eb904b27d207a40c282d30182148c29b847d2a5e409a160c1f3014906160f480a5205a112c8298185206a0b0429684d3018e0a2c79044d385ae417a160c0a503ae412c775873d1d863c8408d81cd05810b5e0f4852b0c9241ac47488e5110225b41864185814a40b422590531cb207a403c81d7209617bc2f985f109ea226c578958520be3bac7c480410a6e41ac16b871b11be23a447289790daa22044b687830bd24dac43692e102ce081c71d888303090c360f485370082052420581d7209617bc2f884f526ee315c2aa85dc85af07a40eb904b1136561482f8a3d1f110b060f481d7209617bc2f885db01ca148c15b9096851707a413382d283e701a4145944683d3)) (q (ReplayFast.packedGroup 6 0x35446a984071a9512ae1eb938109552cb69269231093a4922595c25b0add22168c788b724651a4e3498884964b354c5aa83731a652c8e1eb82b4963b31b4a5f8c589637121c9204339804e0ce41db4b13a4ba48d42499248961f050402e4a7f94fe47ca584c00504812c1e005942a960b065c4c742c78046066c16349239aa6248c6a14b038b7216f471b41839c0a2fa40c18dec960349d4944848724c92bfe943919721620bec93749e1900a27842ed433985520ce41da47d78fae34ea57ec6f30add24de98091bf259200e486a45f7a57224dc95483ec8b5b17dc60085ac95f704fc4d548eb8aa204fc4754af98da231922d6c3f70b5a16bc5f64af785ca1b8c20f4af5922e0ba24d4c9a925b12bce3b6887695e348cca06918e95df0e0467a4aed823e045c02e46af8d5e018255ac23b00f601a4885842887df32c455a8ca2878f0f1c1f74aeb800a2b6a574c9c32d192b8e4e1871c95b7270c52087dd00c102d605a847495a710a412c4ad18f9a433a06bc0d101ae00b2563d61719592af614182772125064e0ca8192957716042ec4ab9a15209d48c74ab78482553a55ac3cd17592ab600280a48f872084401419383f208e40c987c284fb09f4556919b04f242d2556c27b050a423a13ed22d231209f48514a4f903e293a131c27904c6427a555c23b04ae042603d8108955345648da92eb25ce561c968402187fe0082500ca0105392a9e6608cc51676331c8908cbc954b4664859827d25192a8e0fa80b913250f2e5de83cb17992a762cd85b317452a6e1e18bbc870716c41c14a938a3a28521dec3bd07922eea283c3b7032e141c1d94a8f87e6264c016805d02820db2546c02d207a0202545d0ab24b609f48c848ff91fe1e72504c5590aaa06fc2c185de8b4724646fe8ded0b462fa248cc91914112a265448b9b0b562e7a544c5af2c752a1e63f85a717490e0e2de8ba486ff33d41c1837f1695145e28b8162950b0fc402e4a83812e04fc2aa4a818de6264c3bd4433886600b253fd1e1090e47b253ec3f30c8223040d3961a94f74424247932294f333d46208c4b26162ca253bd0d9260e470c17d92cc8ef719d43bd4939847601ec12e89390d1929d60aa8a73935a4dba462c779071511a675a846916ba2d92234c469161d1d7608c875c86a323041b4416782ce23141a84a7191820db2537c56500c11d9e530828e864b3f3c192876694db1efc3dd89ea94d706cc9c14a69810e513a1c6c9930719299e00280608ebb044c04b875c94cb194c32b8deb239d23ee1dc87bb11f5298e32d82410ea9132e05684ca94c319e411f4a5f8482096c2aa4a5d85ae1bb24efc04b13bd296e09d87a692e706044b94a59890a4b7252ac82710321e820a2c1452709294633b96a8949f1b1c05e4a4dac3215ba522c7bb077128f640f8a3c9483270c3ce4a3d8d8e230251dc993071528e63e091c88f870b5c3e1445b800a116a375c65f10861baa51bc26101cd28be0cb805d027a0ee20bcc01b02f12896a02825c9443096c9f044af9a162dc46e084af1b6508060f882010241285e312823e8343263c13081a09427086c0ea4a0d903e0e8c1b64a0b821208fa501c379134127fe9b98436934f1bbca9048e18fce23824c7c11d022a01724bec4f10599139e33f84e688b7230403043df87be0cd422d4979902a0ee24b4c84b03f5259668287a692a32ea46338b35191a321cb188c7282e322a40b849498a660fb249bc3ed0a6e4ae2494c14700591dd635b87bb0c811abe35787750c81247e2da8bbe856718dc15949138a6e44c2442cd91110a374a485cd87077223ee3df8640906720cc86c48f3827e4f82470c7f300c111a6234837b1b1923460c090be919314dc29a92ac91831ddc3b98640917f1b0403048bd8f221e5c03048b98d7619020bcc02302f122ce8d191350a6646fa44dd31715b122663f287f100c11ace14186b2910b0dec5b54883900e42c2440c1f1040204a243ecbdb0786368a43ac027136a0eda3cfc9c30f3d21b6ad792288b7f442c2df483da7be4eca156c0ab115a0ab241cc0b5207920de3718614906706048b54823a806114240dc7ad0bb5201e0c091428e6349dc39892628fa308ec03d805d132608fa3e4c84b0ffd1eae0e381bd00b91e06019857c8ea71dbc38e473d8cb21e6c9fb4731a4ee1cc219cc3390c811cc693e848524e51c5e4e180c68dfb1fa412046d581924e6a359c649272d1ab61a995968d570fa44d7468d82120972345c1390059188e3d887fc8c37337ca8f4617833a1642307c34d16b117d600e85208be702e401645f185521b1a2c6c4fd0b1917be09e81788bd31f443e792f68bcb543cac645dd873e5632168c70f05a256522cec6f30ad915de03580428a0f069c19f447b8d8211ea27fc4fd0b250ebe1d782b489f74e04a1d93a683cf193435583ff0aee1c644a8862311f64d1c0f344e7833600b2271c19b032e00b2269c6592ae11256305860903da546a234c3730702365a233c1d729dd11960b7814688b740141d94457817a53ea226c8170c19110e2589402885301c4036805c882b14f4aee440f875601721f6c3ed081e45942989146881f1494293914e87db458c8b8439d816601721bcc47708ea1b042c8434f907a05421a5c05d13960262037c65104650026004806e86630024501432380121d4a18dc0091251) (q (ReplayFast.packedGroup 6 0x1902270c4e115b21d02662c48909424b8a36ec6c1224d0b660e381bd05b117be2f786dc850b09e414291c6998730fc5cb83bf188132f600e87ac996b13f42ca4c6589261204930452ba46214ac922478588de23023a1cf8d20ed0aae420942910821e120c2c1850556319236cc6d90e8532ce3d887fe993f2be493e439d80b259c2057c0af073931960c28c64956f001455b4bddaaae52ea5e7c01d020217da265d26324e6121c94040a7814e132a489c91321c52c5e85d810722292abe58b8bcf16320dec5ee4a51955e124424993028bdf4eb4208456194a2158424f84a124b91586883849d220905ae0b58560881f17bc2074b2b99ea354c1c08b549637327c595849d163532c60aa81b7001200b264fd23924ba12149214c9d8ff650fa64bc7490ea2190264ac0dd01aa2702595d235091648ba528d239246a128c87e46398c7209b205eca510c8202f45954a21a2024e4440746c7948a0b741da42ab8552190213fc0ad05561b1a139c27304fe4242367ca390bbd09b613686ce8f5b176c51087ac99234bac89284a325cd32369a4931a901f203c91c9681246131fe3fa86ee985714142b28c2a98fb1974a0b4c7b82122b4a639c5f7067d0c6e45b9220818f08b418d80c684ab2ae412a827f157131be8c7908324652d0686391b525d62d048f7426384c64752634c99b11820daa633c48725b13196a3a864098c723842ef497b8aaa15642b2897a98bb586c9ee4c5b8cb61a9a62bc42901ad31564f58b478d7e1b0c052437da0ca113a1bbc09720ed0dc60e5896484db09b45a58371168d09b61be83771a59098e131826c9877232c61cc4ed05e530ce21494468983511c00e84c0818f1e543c780c7048227ba12ac273212505d6050825520ca095c0ba96a884db09b48494c2f8bee0d025bcc7a3185d2b6626f84db15b1130e46584c28a4b45248b0852522cd066e0cd8a8e8307060c5bc4bfd85ae054217fc2ff17f930c60ce80b497a7136c2688d6a968b35245df83cd1ac906265e48d7f1aa606246c24b2786aa0e8402e419b8046066c02e4acb8dca2b2a587c7e90fba116a51ec68f1217214416b45838ab2160c2aa487d833a16520e2c197121506ee0e281bb00b90c664138a3c84cf0d041f4826686032c9c18c8b4506022db22fbc13d161d14d65e9887d21a514a652e86ee87db17dc1f685350a512f06427884d0ead294e1c88387109e1dbc3ce43198632294a0f1cbc7179a2f045e581e3177d0f1e61f83c71895234e16188d297d72fbc035462ba64e18ac5f5848521fd30be577805484ef555c13b88b683370db40cd9592985722fc2394c2782be001404b4c25969a0df46a44c23ac561ca4542c141027a2a1419e45838b06148256dc8bf08f119f633e8ada8d7b1af436080c904953036aab8c229713575c5c442c3981a0c641614c2384e65032610ca552c051d6e3ad8c1b87d2090245fc6bd117d306631384769137144c152447b88f63c9c0fd44d990861a3a1e3cc4f078e2e5a26acd5b1ac613546b044d789ae136444d4c1584362582606cd55060233ca602cd83099e35b2601c5371ab930066b38d7109aa35ca577c37f16522bbc6204bfb92d20e1a5fcc74d0f450c3e5cb8c45189a0c3c6254bf7818e226401343cf879e0f246ac4bf1873e0d025f7c6c30d7e22f25f6c5d70a9d13866b18ad509c2358245ac79711692fae99390fc92a30e0c4a848f5a3d223d48794be7a3be479c24690f28f3f212c3cf4be585ae1ba25ebc84b10012e563b489d084633cb45eb823095971b9c56d499189d611d23ded64308ee11d43de88bc835344ac0d4916686072b2c181831917290d0e1d5899106852f8e95791690a6e4c225f0c4bd18f12f5e01d803f21c12f56669887319a12f1681c80932b192b2e5658bda977721444ad46298c6218a25dcc52525f92ede9329083232d2b6e4258ada976b0b945d6c6bb02a12e8e0f881d2973f34346f783071b512e1e102967885030a049d84b838a42153a5c0c8cb09912dfe5f58be109aa2fa2565cb9506022ee2181cb9506062eda549cbeb1b5e380cae88e0894bb197c3f48a5c9457189466446438c6e190a2ddc5bb21062cb250fc52315250ea61d48a1f234a12348744a1f890a122487743a9a1d6467c24f91b08327064c1d448b58f220b5c03542d189020b4202fc02700bd0ef61de961c869f1adc1a747b98b66287a39ec03d14550f1631b83c48bab0a2439e45c7909a171a039c0730ba902063dc8080811f023c044809101be00b2084c23b02111ad645a8f6e85730ae456542058d6a08124ddc22f137526ce01389b296f748cc91f847d248d2c0e58185b718212dde2d68b0317f9120e9239103090648fa5bac10100b9203e5ba8493101d2dd6921847d24992dce05582dd12b22dc60168339832e0ce2596d2ad256614d48a44b13965a2c4a557d2b1253e125c956430598ba2abc1828c3296d736146a983cd17912da66a98b5506fa312a5b3cdd51b5a16dc6e34b6586d2582c4c94b63abbe435a1a8c35104560d925afc5950b2614ec2f14b5d90a6237c209494985d20e7c15a45298a5225249554b5ba14e09d48c64b2d965a124424b9238967b154ca0b439f85d20e7c1774b3ba31a22dc9184b378bc6177c2c18554966b3dc407b96588d2f1a5c03049c1ac162702599c5950a7613fa203cce91a76) (ReplayFast.packedGroup 6 0xea445b8be705e21f6490442d380520b4c51e4d0b8dca1c0c4e8825b0b22153c51ec9b91479339e0808ac3024a10fc27693ff04021a74352828904be040c15b802713a2339c7b886ab0026008c37e85cd0ae20e2c0ac834506da41d450f824e99cf040434e80270cb21ec4561812509da1a9437287ef0d56116c1c5424f99ce22dc8f29293049e42ea673d17b2356093c84943358dca1964352833495b31aac16743358d3a27441c588c1066a572c9f245af8b5e2b62300c20d0c012c3e9ef823e95231b8c1724957a7ca3dc248cc52302ba52c2080c10108aa1ea62788ac28d5f465c84b92648b77504c30845a1a26a22dc8a445818c662c3a1f3cae90721040608088d283134f7c53993b2820317cc1f3885115860404170812509da1b8c35d86e90b020a4c2668201045a1b241b78451280a255c20e959726e6530c2b284f50a12342c3d493c1054e00b40288a730a7e062420f8b448b0317cc08082df05c22b0c1f386bb0d1e049427686e3052646b4321885127be080415b8451280a255cacb93730b4201242c093b28b43178c0ae85ba87cf0404149822d0b420404561829305c2049427686e70d7608b4357845107ce565a357c10115860a4c170812509da46b437186e727be080435d82df045a24643738293056e114454886ad28061abc1da87ef1ee233542ddc41f0b752e5614983852b2d2b566b18eed15a92e0e06a80dd00592dd606d8ac28203040414988d282030404171802708aa1144a028ac3047601ec276811d022a26aca01813f0ec6215a583c7a71577342409a8137131d29162038d48948334441c549198fd219f660d87588b4308ec03d86e50dce19f45ca42ff9232168417f4a3d96ee52fc48c8ce71b5128261ad838a93b73534a5f8d7086b310a41ac8b7491370e1c832836c8faf27443d887348bb3175c4ed41ef90860726538838a832707dc0f781d28203290412182e50326072408087d700a22b0c10093df27fe075c9b7821b1426336c4d685d91136255a3ebca4105ca064c0e4810107aa070c0dc87d704024ffc0eb8cdb0be60e1c8d38957917653f23ebc7d70ae619bc14984b9116b08ec03d47d7aa4e22ec33784b985260e1411f4101848621441c8838b05260fccb37835b04a20d4c16b810100a2272c561936f0436284c66d89ad01fe2aec232410187220a4c1c582512cde0fcc12f82b729c6070c0dc8cd500ba04043ab832d083e3332080c101095f115425c8450839329040e4819302ba12bc2f9c293070a3432257c5e317c227c41808b91060507260e4834b85260e420e4c39105ca29041c5823b00f621441dd836f06a60d6c1f08a390c6601843d48ac3024a1334364845109da1074a01937309ea06220c9c2e51482234c1498193069612bc1c282e5047601ec12188bb116a156450481c9047d12be1ea829307160d6c428823b00f60b5c51e85590aaa1cbc2f9434b8326234c149823b00f60b94520824306960e141f088bb116a2824689434b8326234c14982e514820e2c11d807b06a60d6c1f08a39147a4a620c9c8d3052608ec03d82e51482064c1c2834b038606e4687434b91a6064c5208a2d070a0a4c45d825c83270b944698293047601ec520824306de0e2c98e966f06b6064c0e1815502ae06e402e89ad069611520c9c2e507761b241f08a3903264f7c0928a45077213349e387a91042177c2a784f502762e0c7b7841d048a062658f87d703121c7c00593cb095d1f5e583818883270f84428824304420b5c22a84510fae12dc3dd819300ba255c1a54d15897213ca4abc45512ae1142539c15502ae29ca5f2c35b17c9344e2aa8adf1aad1f5e3eb84549a1f22ec11f4d0dab2e11425c1c643147a177c5c140b1816240f25f6ccd502be264c09c836c95474e04ade8bed1f0917ce319806086970fcc2798451096212e42178aa3069617cc1104a4185ca1fc43fb86e50dce34346878293045629041c54d0f8712061c5204d0d85ca1fdc3f887e50dca1b9c6868d0f052608ac688c63308b5343e3fb87e50fe20e44686d48503f51f5e6858450875b0d541ab83ad04720172368c6d10fae551a488d32b115215421f3c3e7280517ce0ab8155139617ca3e7c7cf062903fe488806081fb03f407f4d0b85ae12dc0304d0186a61cd267fc06d099133f6013804902ae272a679c8b7253d33c626d8d448c7b206431e4a87953a2a1a2e6c8170b9933be08489d0999b12fc6664cd58026556a488c1090e051cbe3f1872f122129be22a93a3089d1606804858114de3352673cdc51a0236843d78db48be710bc25c84b10be533960d9939a99bf009c37387b110010eb602e83ad185d33664c9836c99af12fc8ce940d24d5335612d93e6954b2a94667d199116e499a4dcc5a313712ee66b7859b1ab92b666b88bc30b6635722d1c5a30a622b622d1cbb9256516666678d5f0b32358217fc91905fe168a1d8cee318ea0ec22d7ccd50b5616bc5df4cd5979216e46b043b187660ec439795b48b43168c2d085b91811334e4fc8d8496ef334c6e343f796ee0fda669cd1d1c65333e2d585a11afd33368e2940d2565050e0a1954098e731cc19e83e9061931ce1db850703ee0fa46394ccb8e921f7419189d0999308140a84a85950a0cfa663d0ed234612248d745bb8b76357256cc527254d244e489848922a614dc96f47418646)))) (q (q (ReplayFast.packedGroup 6 0x265e6eb8cf48f4b16cc64340f582aa03d226fcd3109be35c44cb8b508e8728a42274717839a1d0a142c6e50e2d09ee14290dd04f642522bbc9c30f4a1a642bb4b81885a2e025b9cc3f189e0f046204b719816303a502c547187920c619988308f77494c881849f24651ee635287a28d8f1d243ee87e919dd119e2338a0483cf122c0f3402b83f200aa178c7b905e10d0e3dd86c6836b02cc1a14195832a06d20e2c02903891cbe35b872e9677152caf74b3581b63052599c6bf12111a2e117868a917308b445c4b0d845a2dca575c84b15d5068608e81a0949f209c52747d189fa2cca293c22b0fa1079e29381e6805707ac0154931815a24c2201c3fd08050dd632f83748d6700dc35943c9978635341e489da8def1bd437b894c960b208c14a4ae58cb22b3e34e8640957f4a8406091b695430bec8594a9b93960762547c15702aa00b2439c5a7176115a62b4805c89bb13745ea43c3972e305c1e18c3e8b330cfc19e814127b50ef61de8d3b1536328a26fc599177235c226ec4df10e6137456044df957e137c6704a8d967614ae295924e81eb08ec03d80f4937f26fc67a4a7391fa48fa524cb2b152e13742384a439de64fdc1314a419486115251ec08904a205cc17b431b863646223bac775076d288e5a28cd6941f205cb3a49c9867e0ce419e49bf99d20e0459f497fa80e35524a2c5f706750bc6b2382f092330fcc1ab82d69217242cad648d9a9922362485c59b0b662f1a479c6a5087a2e5244dc3852c6e0a4a415caa1113620ac5ed489b863a2c3244cc447088a0a4a418d1e30059158e3b0816912fe158a24ac81d0a76125240ec56b0ada205ca6944e789ce08f2408c90b0dd10c5e007831719151f660a681668f5b17343eb473582761672381d2e725da149c97246d58c7a373a35ac28d11a51abe44c88ba8d57353467683071ae50bd650782f514390e8e1ab83a300c1184607e84f28bab067465a458599e646d2145c28b03a5009601285219586024604888d28a370a1c46945178fd2332a25fc3f1160911b61838d6288af2134a1143e3944636b21d4c151071b001416b41018a9e09ac290406795ca2b3a012c0251586019c17191dc80cf2b0c0128027043e019c08086592842445c27888bb2ae2373c2ea82bf28c60bcc0948a69089e26b421b881107150e2629e957680cf0094a178066866f2fb41c54067804a2134a10866f004a2134a1081010d3a037c4e886a50512009442686e50cb20e2c46080670fea1ca4b3a836c80cf037c19b851902ba213437286591182019c4864345803e2a3a033c6b50c22287c0334337909a1b9432c869d0f62116c27586aa830b00140644025804a04041698101004a061456182e302a2036c17082b70d4a21441c5884307e60b5c1ab93570da224643574335838232c2178ce050b4e39320c2c101030a0094169c38707e63322127ca6d076906160128101030a093c151c7991cf1093e080802515860804127879b0f262ff2127cac3024a04041008025087e21445fe831f0cb255c40c282df0512040c12f82b705a659641c5834506ae0a8c2918a7320ea093a151c10305e212fc907913123f60a8c95942f18206107c66381cf1eca014412789ad122604b495988ab24250b4e0128851158608040808bfd063e22ec9ef818505be19641c583e106ae23ea0c2c101004a2ed205bc0272b1a02dc5b840258dca040432c8ac3004a0f6c06d9659004e080409293df01ee4c7c7b887e30fde0612012c2f105a60b8c01380251586040419a879913922f5a19ac2e3004e0364069938f27360e3433b867510be113c08e8115151e0e22178c2d3158600941788100864b195443042f18dca196417888270ce61c0c27683872c32113c217833711350bc63f787e305c6009c372865908b64f74178888103661b52178c2e3004e1f8c3f786590dca116c3fa80d901a602ec276843f1cd6115c1c48793019227ac1f1883105e214fc39a42d3804a2b0c37281010cb2080409293ff27be0b4c4a283d70f6e541c9f28185102e1e6c3f787e9273619dc27686e30ae2509c9d3854f13722f820c2c1b3278a0612169cac3024a080401286e50202196427682d30f261a643818bf685a7080432c939b2c0619d444c82cf1ee20b9405b841f06410096012810107ae25141448334804b2b0c01283db01b62cd2135d6670ab107fe00288f2804b0b4c080869d004a0b8c01389d105122b0c35286e50cb207fcb0c826b192e153c2e687332af509ae227888122160b8c01389d10f620364069825f02061b9415b83a91cd61c0c2c986fd05fe1734192843700a6007428d89b904d64ab21d4d61922160b8c01380d305ee26ac28b846d0c660bca0ffc2d302021a7401282e3004e274432c87b105122b0c06c80d304be1b94276811d022a10fc381845703fe325c2ac8cdf103a0262135c8b70b0a424a0ffce6b056e0ea442f81f503fe164c37e826b05fe26e495688b7237d0ea6171802701b2034c08182b713562a3417f83a900f6001c7918cfb1d090ea637e813f0bee173439a42f18bb60204546885f03ea07fc3d642d38fde040434e802505c6009c32c87b10d4a1b94520402582021a74144825f15861b9415b836f040204949ef84cd09da339c1dd82df0fee1fec3f287f10e06342c012903d0b260b4c29182f1141e26fc52442f1941e) (ReplayFast.packedGroup 6 0x2ce92f8681004e13c40598103056e0094149866105661b94358838b263a094c1ad87d70c821ec4276843901fe1fbc9fc89370b5e142c48546b18dca19840138ae285670a4c01293990c861aec1728115023a036c21c82b326ae1b4444d4219842608645a546af820624da340d25f09e202cc171802505264f7c9ff8661081e0e141ad84ed032e5a14408440f8456009433082df081e00740eb838b290a2b2c374864307c23db40ef440fac6e097434086ae85670d4c54241b5961e0a4a0cbc22b004a198416f838b263a094c1ad88fb07c21fc43f286e501fd049e1aa82b300b902ce278925f0de6049c08e811501b602cc1c28b9505ce0a4c0cb82b715be1f2448f810311361b4404987d0832f06d44a281710852103a059c6f305ce049c06c80db056e047408a82930456133412f836f02060e2cb37825106b6263c4d5819d032e20b40598851100a176c541843912f61ac46a246f3a4be13b4093811d022a0a4c11580d901a6240c03a8683086e2a84379813f054a215a481c12707760a4c12f8a4501b60adc266836f0206240c57f891f126d2bfe06d83e105ba177c367819f06be263a481c2b70776040c38e91f50b2e240a522c12701b2036c15b82930456133412f836f071659bc128898f033a25ee081890b12071ac44814127824e2416177925e9137040c57f46b194ee56fca73870b2cda142602c92ca87df177c0058b02824f049c92f8293263a0fbc1cf83e12d6e117c425889b034d049e92f93df052614241c28127043e213c56f8a0a824f049c28483ef05d24f7c149822b06de2e541dd86b108a1240e6aa942b1b051ac615b84cd020613b420b86e315be1ac438e891f16be1f462ef89368d631dac4e187d10552242c522942b2c811426278850905260e2c1ad812707de0a4c12982e927be08ac31982b708721ac2449cb7118162ff2439d58d20720f5c5dd46b1820613b420b86e30fa2242c63189368a130a4c1c5835b024e0ba49ff93df04560144358821f09de04848d68af5135a01840a3850f0a1a180c28481008d630a4c09383ef27fe18cc1c5835b08a213b45dc855911c225ea093c2e9024e0a4c1d3c4ed2359049e0938b95070a0fbc14984f105d20adc9ff93df06de0e9c1eb8b5a874f0f84ac6884b15be020cb448cbd0d19049e319829307160d6c1f782e906de049c1eb83a700c213c4428412785d20eec9ef83e12b1a2384a138127043e21340908af500c1049e17f8c81226e43948439155024e45ba1f7c2e927fe4f7c149821b26de284c1ed8b3501ee2bd44168bd90c5e08fc25c835b07de0182252d557158e0636aab8abf062621cc2528903120a24bc449818d0d62324c1838cb890e716cc4394baf8e2636f255fd557157e2eba647c0d301b60e2c4c98b37131d322e1f68f129913002c9424c87aaae57121d1c6330745321627694fc87c70f8ca5f8d488f0b1e1418c4c81a27e255261fcd731aea1b4c6ae4bd9966a512a51fc0252c951ffe40c88210ffd0f3e1e78493147e470a28ac9090a2a0b0251fd0d9147e47e25eac84d0ffd2df614e9505086d2bd607b8af481931a645ec80c8942f11145c58a17052523d647a899510522df25e9d08923412ece9928c89108a32125bed07d17a92c765be8b1c975719445e943af80b22d8a11cd2b50e164ada059c0b304721b0c1d747678ece0a5a55fcbab176527964f28abe94cb29948d44aa1845601d40164a8ba4e24a345509198938b125c4e24775804e1dd24c1c9831f5d0b5616a86450c9a4aea13dc27b1515303e01387b117ad0ace05983ab056630ba5f9d21f187e43e25e6d1ad00c128c65f98c0e945357e4957491f923e28a45e6491f9aca247c6b04a1d943a242c51884d52855317e50e94bf14613166a3791c294b3127452c43ef8c0621421e5c3cb07dd161e2c380b4987f3314247929a987b00941744c1791621f22604c817103e52342a587fe94f729ec88746538ca64e2a461d50f11852d8e32a88d6957b2af45b1430386060c842d989f097a72f4c8e5864d2399301667b8d89060e35625e9c64b0c8e19148e7486190c247025e6cbcd0b66361226ac4d517a630122c6c8bb03ca1632439ccdd10e63342485c90b181130564d593fe982301740dac5f7036930265e48d7f0b4e35820cdc3f303352ff62d38e4897ef26ac0904be985520b9a5f3c1cb1a110df60f9837c91bb259c46e47af958e1eba0c6ccb71976063465f458d8b1a002a5edc49d090e45525ead0bd216e123c83c4bc78046142457e4aa792ce2a9a0b8cf6f02e11d06002874097871a9422a4b678cbe2d9a1e7d0bb234628fc8f243cb879e0f2a5dcc28910451ebe6538ca5191e32ac3d78ca0976b1ae4ac7847697630de42c74ba9aa522e1a3a0c2d70e812d9e50387589633328ca5f8cac842b085458c44c38c8655c426146cf8d9e0f821c1c38319a52d6e2f1818316072ec449b427384e62d6a558c439126d2a46025815e94332ac4640831d18bd022614b8291011227e6084825c8b0316041c549cba9720b92494c445088e0a5a450c29108960a3a3d2cb9508a5169634184508b37272c494452da2b2161494f852d25c90e0e50c89f90b363602178c3830f4a2ea2005c2f100162fa460885a5181116b68938a9087ef228462c418387ee16b45b38b0303052ec686a8107225528a62d885bd1791)) (q (ReplayFast.packedGroup 6 0xf8a17bc995116e23d2168c0b323b904de059813702490ae610f91f0826f04dc92f41978d860ac209bc0b300ae4f7c09b80252b522b8402784ed032e01244328f850a164f7c17286bb12ae1ba20cbd3ff27be015c149822b0276065a09bc0b305de02cc02b813702ba335439c83db2cb20f54278885105260ba457a965d016d04de059964b27fe4f7c02b81370277075cb2c80f7151d04de05982e9052613c41dd93df056e133402b836f10ca04dc1eb838b2cba0d6c439891711c2164c09d8439055b242c581413b93420f8a09bc0b305d20a4c278805710a204dc29f85df07160f84235835b0966256a09bc4f110a2015c05982e90526592c9ff81370cca13b48d6854f1772114412d913d0aca1a5a09bc86527be0adc4e984ed08722ec41f740b780c20d6c34640b380ae012c0598027026e0a2405b910b2c3204ec156896508ce1bbc06881cd151e173419b42ad8cb2009c02580db004a3e14ac0877108761a7436a82cd08461eb42c68680827704dc05b96192216015c059802700960ae44b2846701a2073434580d7151e0ab409d95210d46505c4dc8ca8857304dc05b828900ae02cc351869d0096036c3d3813b004e28b47c282e7178a17540ae961922160e2c1b68343102e207c60486d1283e10d46444137a4be0ae405b80b3004e015c02580db0a1600941498a2d1f0a56a43b8813708a61a0c12e87ad10a22f9215cc0b70166015c02582b912ca277c10d80d1039a586409484670d16145445688052a423bd43368cae857302dc05980570096036c3d38a2d1f0a04ec229910b05260b9c341838b26e60e645e2883a826f13bc695838a816f02cc01380570096045408e8b07005601740688a3a8167015c0e58b070396259416e82e30f4e04d409b815d145a0e941dd80bb06de0e2c05980b70d0e0a242c4836d0ebe205c8fa863f0b2e2c7c67a88dd0d8102de0e583a502ba1e9c09b896505ba02cc09d83bb06de11542a488c312164c04973871315cd02ce10f941f23e22054b22405781661a9492f80b300ae02dc0d5c125035311140124183830653dc0d44183a28644340d5928480af02dc02b8904816f02cc02b80b705121a8c34e82b924be009c06d80d9004a0b84222843b2972442cb0c877510be26ac0c189d108be58840a38b3d07361cb456c4183888a009c0a8957109861adc5af84350de502de92f80b300ae0b9c06c80d305721a7435180270512060c3ff8cb30f620e2c40b899305a20d1417b80b705e50d16144867a85a303640698115023a10fc1a241838166015c15c818307161a74351828905a228f433d41838166015c17384ed0dc60ae41d180d901b60adc351802704be0dbc64785591446060c4d443a38d3a1a8c14484450876586442f82d1a2160b9c06c80db04be040c1c583432b1a1b4416842b980ae02cc92f84f1221613bc34e86a30512097c06d838b074639ac4b18775294a1b4493a91db2516465c8a182b924050e8e06c84f12216087c534834301b60b9c4ac86c317aa1b4427786e307450d0e173802717d226ec1a18640874713c408182d196824a2493a82d1232d0ace9f280930bbd0716aab8cc11936338202bc2b300ae049427881c4856702cc02b812509da111401282e90dc62994144825f0206144a0e2c4cd07760dbcaab8b1880af497c3b480b30d461a9433f828905ba0b8c06d82b701761a1c12f836f071607141eb80572c32113c20e82b307464e0450a85af0b422ddc5cf84db17110e8e1b691f50b5e19ec2ed82bb0f090ace53283bb020612ac2ac829d0b2e172c67a82b316824c9446e83cf111e35e202bc2e314ca0eec2668115023a10fcb2b83a300ae317c57d43a387762a0c62f89aa838b02cc352838b0ed21a74351828905ba036c1f08851038a442cb0c8a0d074507161c582dd01b60eec1b78115023a10fc2768b272cae071451c8a1d13551da6059821f09e229a4b0c910b0d4a0a24a52858880af040c02b86aa87470e8c1dc46c197be354a356c20b040e2d2a33fc0b305c61114352843b0cfe529405982890c66108c33d467f81660a2422296190876217c352910b0b1119ee08184d51681162616e80db07160f8450683b90cfe08bc4d545138c2a0aca287c5130bc113be10f80fb09de04a2286c48b252d08f637686b9187502ce0598125047a126606d925e868f02aca54423da4be08f4059829304560d1c24c8adf10961da467787c889330a4c115910b28c60e2c98e825104a64f944d5846508aa117e3e8880505c2272c28789d0868f0a4c11e83d7068e4c743b4845e868f08f417183bb052602cca528347070a565c2294347852608ac885836f071609444d5846519ea12648b986ab1b062d5c1a38bca89331434485917315cd08f611e80b305261ab4229423da4be08f401380b328c6034c149910b2c3219ec1c2825106b626ac23287d710a2247c24c86810c66018417986c10b124dfa3ebd10b059a507c40a83b508aa1f4629d80ff2972189ca2e467b871623e456f891f076a1b4494284550bc614ec33d8452847b0f94059910b05ba0f8411e8a3907724dfc40a8821283e0bcc36786f380161a0626a92e68cf7051c55045af926a161202bcd932102015c845885d2101074e10d939f03a5142e330802485670acc06091e5213642ea159d1a322f654ac84940e98cf603a207fc53b282d) (q (ReplayFast.packedGroup 6 0x2ec06d80d5152e11c44c985ab046601e40478111031e03ac3d5805d25f207044db4233852a11542289403088612bc3d5819598ce4c0a0b5c05f2049021e02f83db010e01dca9c816b0326001c9fd819517c505ae67a819300be54e40c48077285e2cac1bf83db056e1e0c119816b2516450c9448bb705b6528c2998487221a4a14abe9274846722cc8e281958b9e31d49c295dc82d71dfc3c18649285e04dc27a8193056e1f140d182331a0e2294451897f11ce233420883d107a616ac12683930702250c9c0892b124e4e1429c8b5302d64da20c4c05f0326001c67a8a2912fd02361ed805f010f0374177407796a233d41c08d4c80bf0f6c56180db00ee20f410d808d010e017a03bcac301222b0c06d83db03121fd403b418983122b0c1ed80db19aa009c00386e70dca064c012879f032a3dc4140829707b231e45778c752d31062656180db07b6009c0c4419387b60b3c56180db032656a44d98049088e4f7a0c9c2cf1586036c1ed81930bb254c4b2c42cf87b60b3a1d2c02710961a6c3508cb2800f0f6c00382cf96ea0bba0fcd60729f1074ea7d8bc70865001e1ed80070fea069656180db012201de98f9658800f1b94373800707b6009ca178ac301b6065404881892cb20494100883d00ae4c7c07d84cd0d4a2b940a487e30fde36ec22d825b16b208d426f401b902e27d2003c00701b619ba003c3db000e1964177400787b6001c2eb85d9263e4ca40ab81551586024467e801b00ee1a9c9c48c0e800f0f6c17781f90d4e19d4b018629049618fc0e983db056e0094561819527ea069416482cf074a001c77f8983212d069604881a483f32b0c1ed8027204a1b944e181d3004a212c10d87a11096009c3fa87dd134a07640fc81b28c7f18fc42583db03b6074c01390250dca009416480428c7f0f6c0ed863f0d4e580c33a82cf05dd18fe0fc8ba283a72dd41ed8449158611144d9958103a5185e3288c8c8be718bc31394a30c4517b68a68bdb2296122c8a245038716007c1c842918522234a256c20100ad0bde413882f0c7a297417b441b883626c2231d55f0837522420d40f1826200cc334934d12361bdc4a68f9d0a06118c07884ac8b770ef443645af8b5e015c47f83908b5f0fcca93838a8b47067c51c835f00b9163604885148b13064446943ad875a2a1228ac29705f1144e0ed8183157d13268a0916d22d21e8c36644c79152543ca6e44c3a446489c9158c1f2441127e24f84c286ef07341bb44c389d610ac26394970991127e275842b103216ea23bc7b905f111ae35c85ec88cf0214469445fa8be234a207d55716050fbe3a1845487c70734583402b822a00ac4c7415f832e0182014c0170052057a1e7cc251885081610289ec86e733e41b98b42854f0ba417682a707c10f2e7898c87029a2afa1d2cf57059d0ab6156931287470dcc6974371800a2d1a1a2d2a3252a122c9504343893a2732060d103246648fc2449233231e31bc06082b704be0be219bd32d24a50bde40c87c2855b0ab4aed92b085af4e5497542d182ae07540268550855b127c24e912e8433171428289dd0c1a207cae9421180c20d5c186407f806a01fa09dd59719fe0972073d0e322a612248a440978ab21cbc2aa4057812e049402b80b30276025c108838501ce086c06d81cd036e1bbc5158c0f047e1a8414940e78096219407380250d4a23cc2294211824a0b8c1b841b59396009204bc057016604ec1688211004e025c156821b070a086451581b4855b02cc02b8a2d02760b441088027012e0864515838504ba0a4a10cc0250a160b9435d86b10dd1025e08a811d160e06dc04b8c570525084602b80b302760b441c2821104320ab4515821b03690b4635087930f36111416b80250dd90ab602b813b0166084410c83850dde1fc4516893905250866059838527be4ffc2078292827702cc352813a8423072c583413b81661e9405985f30276086410880b300ae274c56f87c9222e06942a4941d200233542768c18834b086c9ef81d8827702cc2f9821100ae073c10c813b0166013c56f9689055a505ca53815f0c4e402c48481a4855b2b7c0e796890f8e013c53a42198422086c02b804b022a00ac06881cb012e009c0168429052504ee10880db27be015c10d964b27fe04ec0598385142e17ca108c0570166084488b8219160e009c0ae8c1715be0f2c15684ed05a214fc9ff8293054a2ee2168c0570166084488b8219004e057460b8adf07960ab4276854f0a46097caab8293199e2ee4282800a855b009c516815d0206274c02785490872185c0058a8a8433015c059821102ba28b41f283dd10961edcb4a87fd0a921c743b58c84842308440598057160e17cc0ae84ed27be0adc43289d30a9210e45d882ac842302cc02b8b0727be087c427879d0ed612e209bc21916aa08446a940b3816604dc092844505a2009492f42d180ae04dc0598125088a4ffc9ef836f07160b4410d81d726de336c07b82f723ba1a8c34e843f1ede0c4caab81c50c2a1b8c49e847508ee18dc31d8a8f27ce3c4c5d890370b46538c46c8ef5154d0bde09b80b305a24ffc9ef821b19b6015c092844504be0adc17782e9147e0f6c0e786e30276268466642d1a4be015c0ae8523026e02cc092844514ca0a2412f836f02060adc17482d1066e13b437182f6866f0bbc1dd8125099a) (ReplayFast.packedGroup 6 0x2b0c048829706410f363308635077f232c17943ad90ca1a2a1d1c2ef16460ba21cbd57d0afe18dc0d6851f1ed604fa04dc4a101350e4e002805686ff16ec67a409b806e026a1b9c79907150d26325955728fa2b7219bccd906da03649ff4325870a19ba077c54701dd0c4604884450a46555c12a888486070c0c84691932316162c8ba4303862222dc852882923a501862b4806085b7015c1c842cf85f2024402981c704020632120c7f10b5d071e029809101661fc42d780b300a60b8c2c6418d80ae0a5a059c18d00f6173402980910e3a071c14988b50165071e2e68866831b014c060c091017b0a5c469405380f6196492f805f017a0b8c0608053109623dc60740c1804e11141358559145a26aa029c07b24be02f406980d905c60304170863d004e017c37280910a32442ca83818d04be1a74572828f2c420d3412e813b00a6071c23486932ad22abc26d85b325e2432419291b6838f4fa492381c7247e11fc929418d8122586432c82cf031a290c2118b8506064922060c0270dca19640488025088a220402b80c113d60e4205ed25f012206ac05e40c18c62303c31440bda4be017c03d80910482030405e8815024a4f7c27684450a9e0b6cb10873327d20ed431581c685b702440928445004e1b9457287bb064102f603d80c10c7a009c92f86e50cb2337c4008631104a1ed405e42d981f62e0205ec091024a4ffc22280bd02010306120925f00be024409284ed088a3274432903d0181090692f805f0dca196403d809104821fc41eb812527fe111464e826b0a9e05649c0801706a209362bb8b588483497c372865900f60244013824119be15dc34e93ff0319090603d85cd004e497c37286590122212c09293ff088a153c0c6869d286655620c6c659271e31a203dd25f0482063403d824d088a13b43fd87ef0cb21f8c08480270a460adc37289d10aee4fdc12f81f1110901ee11d807b0fc61fbc08487fb004e0a246728b870f26274401283870a763402126d25f0ff61fbc1208659031a1f8c08480270b96174404886e513a215dc9fb9463024a034c1a68b592b2e0e6c26a9246848306340488241049a09c6229829720c909363fd80270fc61fbc0c6810924be274437386e504820244276829702122aac1f48a7c83e32d641f4845a831b09c412685d70b96174404882d9051e1b24048805703e20fc444082012676133405d82db2c0a063216dc09100ae0fccaa942d985f209c613888d2831333c40c442d58fde16ba138c09104f2009402b889911010936126827104f302441474271849a1fec01382cf17f2148c0488aef04e256a417c826f056e2212138c7fb049a009c1678bf915de175c048827908720be416a83f100f63ea47378f9504e2330a16ac6e50ff6009c3f787e30646274425b8a5e859f196433b8c2127360be4a9b828484f3093420e85d70ba202445fc8279085609bc5c2899684f32bbc58f91b3188633d46248b29189631340b4876109b65282126c7ef0122093402b83f307161a942d7424d8fde09340488025087616ba126d529170e09063f78233812216ba0d3c1a70759074e2b78436838f062491441bd89c64f6a0c7c84b13c106266a48bbf077e34f20b5c4a1273904de13c89728223040c15b89ab00a6235a075c65f2b4a583445e86ea819b555c08788d68197192c46795a681371c2c32295570d6618642f74087972e0f34620403d81d6021c02f8193000e0f6c15b87c503463e9492b8fa1246649543278137031257dc881803d0136044491f925303b6257481b9251066e267c39e816b11be23a447288e323fe491c48d887912764eacacc80cd019617042e186e10dbe12c400696870af2211430e86f5247624fc280855d12a5062602f808701d604dc0039255032648cc92b800507b6037406a81890f1612742439253247e173c3f581bd038e073420a88fd035a289c23a8479096209047d38c2f2282494448791ff0d5248ec9088721044e100a0c4c193010e48cc02f9257000e495415b87c50e161b7c4b588a711a6097c25d918e82d7193c0c4413780aa04dc0b541898e1213da0b5c00715e6064c91992570c9e01541ed82b72bee440c088948d2652076c2b787270a8a1d6209bc00715e60f6c01380dd01aa04dc2eb948d03a504dea51875903ba1c9c57e40eb800e0f6c02f88052a7a021c0c992572466496416a80eb026e57dc0e691410a6e243209bd259032648cc15b811122060734601914082231f140d1809b247e23f420d91fe8137026c777948928f103ae0c9923324ae0adc3e281a30206036cafb9103019600f443c948b12d647fc7778a72810f017c00383db010e2d6442589fb07b6021c5ac87450e9603ac31787b313920f64425805f1006165ca178b25101621142f38193000e2dd417588fd022213340b58a7b07ea062409b8d3b19d234b42ff83eb072e1bec1a493ae83132fcc385921721f6122490a416b9a920c1c1b9411198e235241d18b4c81d7017c0438b590e960f6caaa8007004e077443b408780be064c1ed8027010e175ca9e8751291a1d345778f0701d6094c3d888030222037406a80f516ca568c016411187b6017c2eb948d0326009c2ec932902ae0da44188aa281d73254994836a811b036c16c4087800e222c03b942f16562bbc1f9805f0326001c1ed80270312021c9b9808d02d6))))) (q (q (q (ReplayFast.packedGroup 6 0x504438c8689006603c48af40b784a609443d880b6872f0a3c17c4005800a0e5a02bc00500ad0cee002833a815300140544061800a01820f4c00503d10636002818c85b7001416d4377800a0dda046c005011902be00280ae81d70014075402b800a00aa102c005040914de00285a2842300141084127800a049a0d3c005034d14ce0028b26816f001405b4531800a19f2297c0050ecd032600280c88a5300145f54525800a2b4a28fc00518210a160028284851700141454335800a0cd228bc0050a2d14760028c728a1f001453543d9800a0f62283c00518f514060028c3289ef001461544f5800a30ba063c005018d139e0028ada89bf001435e44cf800a2fba0ddc0050375132600288be898b001460d44c1800a1ef225cc0050a5112de00288ea8963001457644af800a23820d0c005034112b60028a628943001451b448f800a2982244c005131d10a60028428801300140044331800a0cc2191c00506450c36002830c858300141604261800a098211fc005047d12160028cda8903001438341d7800a075a0d9c005036504fe002813e80cb00140324099800a026202ec00500b911fea7285052bc511e629282bd03024f8a20dc21f10a108b6002822d18a90fa6299841a84b700141f4825a84cf00141338023179d100e20188d280430014010446d88320142234d55715722bc21f9c3f30a1e15ba230c4f108bd1176675846d1a91110e1bd8452886700541998b64884b00143ad4109800a06cc0848294814b001432d87f50592373c35b80a509b11086acb937328050d0e1a192d5090a4bba20dc53122d910560278f848413001410443ffac260c1cb1742158de2463a107c1451541057e0028b3302bd014e029820f0429051e2a0814687f319e462e429b800a22f20c4c1891245087607e84c4842f15043c642038a9a1d5a0b0c3fb00b22d72020c0410a6e05820bfc0590ce209a4aa5417b821e2b020b2cb2d119214cc98241618ca60fe20a5c3fd040504be4a386008147009c2ef85db11621d3403d87c8813f2d2459f829b167100fe03d86ee801b4b6c247912d25b6121c95792db090200349744021957641da006c415009a001400691690a920582006d1c1082a555caba9309009a088c96d83ff007e25c444e88a5269a21fc437802125f614ec07f844702ca189421c90d725960164006809f10a61174499842523ee156c9f0851d157a007490e82171155027e86b92cb007e052c55e8d8a801b4704965805925f64d3401f904d20a2088c96d83ff001a214c096812f27c248747b7833e801b0164006809f08ba028c4908425084e05fc0bd8765279a2252010d1c125b6087429784610e3204c401f822307fe25c4010889d1236214c280842108724b2a20ad2db09164c0219dc1f503da07f42fb835527b60cea0b0c1cd15760582054c56b26e616742b68817103e02a40f68a0a88231d8c7eb440f8c061fac2f1421d8c9a1c64297821d124a246c45389750db225c2201c0050eb906f601381bc82b7013c0ad407b8fea01ea1f1c00507c50fc61f88a2e8687124c1a143f3802a2f1a1f5c22b0d8d082e426820a87cf0e1446941ef9d2207ba1ecc4b9052d0f4e3df84e686b30fcc1ac43d189824f721e6cb0d12010e9e12f8a42866b012c19a402980522fb21bdcb95052d0d3e1f885068643009c54d424f804e093a0b3c37b02cd0c4e0028b06818f196c06342e18e9a5a2216fc2ef05630064172420b8f6a2c42104c0af0561080651884db099e2fd20d5c6a3159d06a650386ef29720f3415c8ac680a7081c104820b1531006692f8091003213c4029405780ae0e1a00cc0910032497c029c2e10249006600c86bb24be0b8402986e902a2142c0488201031a2de2029d25f05be0064373805f00a620bc31e809109da01ec8d681a90356015c45041a9a90a06a452a41ab82ba580c1c890a1188e2ca45cb814d0991014e048801924be0b8437388d300be0b7c100818d00ae4f7c147834f0cf222e4276892900a6077437181ab0fde2bda0d5c80104b6206a043c087189d012628586e8803302440d580490cbe1aec11683130fba1fa483082e1024a08040d989d1003218a437e83a7051d0c4e5d680488357012418982e10355012632f906106420a0414b95bb05c24f7c35d8125059201243d4868f01661f7427685ad0b262a1c15b81031562107a190c2e127be0494add865f0d7608b401282c90d1e064c3ee8321282e1ea42768439002640f42c982ff081d0c863ee88af0d8e0d2a189c65f20c1077618980b38dca2b0c0488321004a02cc22281dd297204920eec0530fee1e643a4802715ca0e42059c32103ba02cc56180910dce1b941e887f704810f4601383e681672b0c04883d105c602cc01386c705250f4656180910dce1b9425687f70e9a009c2c041dd8642009456180910dce1b94a0b94b9002e0f441499463095a080427687f70fba1fa44e581dd17990f4656183d101222af21e8c321004a1b9c5c58c6b1586017c5cd8b2f01224d946368b9105ab1fd416a432186420f44352825f1586024415b847107a60b8c1ec43d395860c841e886a508e2024412f82b707a60b841ecc125088a2bc21e9cac306420f4435284710dca0244b118ae500be0b9406c80d3051e0d3411d83d3177e35246ae8b4d19ea34bc10587d887a72b0c363805287a3) (ReplayFast.packedGroup 6 0x1e5411742918fd2299a133d43306a109963288264845f1e3c264847e844324bc1fb41dba5de1f3497841578fbe1fac53340d78436523c01380d703b6055c1904209882e188a100ca050fea190a0f5d08527d643420b1c59102c615cc27e419188a2198c0c841a785de0ba41ea81cf2b1a03c20cdc3e1073e0f920afca6709fa139a0a0c3fb07fa4a4a093d1c3094643b208fd37f032904663e58616822f127424991b682271b8c17380e281bb0374028410786860d12057c19508b9022e997808b21da424c8d191c32356041c29c408ba81a42ec9588b1725261944525406f865e01ba042c01d0e5208bc0b680af0c4e196c3a587510cbe0e2c98e8391032e0d5c1aa80850116044c08b81410335045e045815d045e0fa44d682212aae0bac19995d52286457429a4113845e12c408b811f136a13d2057c01d0226049c39487b70682008ca3b833d2b7a08bc3d987df015e0b9c1f383910356065c08c8208824f00740578127028304640af4127803a049c4258197015e07ac0b681a7024a348c1c88729263a1d643f588190226087c11787c50356497c15b94b705ce598cac694ed072a0802093c113003a200c04882670282049a133c1a7024a55d422a41a7815e07ac0f68489003a057a0cbd31d06950506394822f0f32143caa781b307160d8464b86bf14cd044e05781ed03d60074394822f0fd21f7400c8599076e0d5cade82110e8226bc0cb87f50412046422940af803a1ca411780af0fea1fa43ee8019034e147419d835712321d045338dbb028201741db95bd032e0824089845284130b7c28941978912057e16f925e82830d4c00c822f03ee050427a815f27be595c4d586ec82bf21d446940af803a1ca405784f518460d5402e83ab024f0b9c92f40afaaae02bc394801d02da0dbc117873701f203dc07d812702be045408980d913560b9c3718f85025a065c1c5931d07221d641ab833304be0fa429182b92cba51dc3438a670fd6117406785ed0812248c67a861b09aa07e20cbc79908a9057e093801d05bd049e0fb9557015e05b400e8729024e16649ed83532b7a057c0cb874d0f320e14aea88090786450a0cbc729270203ec07b81f70eb2117450185cb04cd057e39481f7003a049c9ed8341002a05b40fe84a0824f03ec07b81fd2aae02bc394801d02da27a410482c1032e133c1c583910eb20d5c12f82ad02be1faca1d8291022a2b1c5ff89e4815f555c00e8729067e049c9dc95630716147c05787b710961e446d8815e824f0cfc0b684150f8a0d4c093957520fe02444d1874d07224cec14986e3088a080626a8aa8830708045bf4127867e0d54057835702da105400e82df157e049c0af884b03050cfe00e833b02da0b9c19f804d09410f9e1c282f8867f05b400e82e7157e1ca42cc841507ce060e00e87290eb2151c0c141a7845e232c07d81a6855b2134b34429187161174156826786ae1fac27386148443008c19982b4803b125c23d874d0e521fe43f687f70fc205b41339563067e24441eb8023003a088456289f9024a0e2c222829084cf05b424b847b0e9a1d443fc87ed0fee179c2f982f907ae099c4ce822128462bbc1d38c43150e494a2f9c47b0e9a0e422f3c49708f61d341b086330b9d0d861ab8361051d125e3fb809108f60884133925e88f7497c39483d7068200542f5872907ae0d0409e80230ff2267419e8acd0fda1fdc3f0822f08f607ec2f983a30bce12242fb937f05e511ee39483d706820074011833d27024dcc3fc899d0fee11ec32d8bd10122179c24b447b8e520f5c1a080230ff2267419e87f7045e1d64465847b01e217de3948341027a007419e938126e62b342f3848901220fba255d2ad281a46fa24bd34501e1099e1eb95bd0955088639485f7067a099c2e783610fda1f8410882210521099e39485f7068200542f587290bee0d043a6833d003a04f413386330721099e413836b0c664262110c7290bee198c3f6816d045e125c4658267088a1fb43fc86090441125e39485f7067a1f843f687f90bce07ec1088499088a146456a8c911492494c24b92568bef0f5c17e45ef888a14522f3c16d0bce0f5c07245e78e5205b4ad9447b8fda1f840fd89bd08f50ca62f580150651000e00188968baf000c4cc45cf8fda1f8453345c3852e0a4c14d8a0889332ab455b43db8d162d920ecc56108b905b6561849902da064c92f416d8b8650bc2f381d90b9e175c0e7816d26de0b7c0d680fb07b6162630a845c87b7165c00c87e311b2555c3d7416d8bce07640e780270bae170c469811702d9076610d83db004e4c7c0ec858926dd179e048883d07b70f6c92f45d998e211722e1c49908bd0fa6089829282cb2cb40b283e922cd0656286819488ff196c58486408007000c561857709e22c2a132c03504ca4c6a10cc219102e11fa2e0c56b141e15b22ddc65f0fd21ba223fc81508fd168e3f786ee8b3b117c561458b838e52e22c0c64f1ecd09d6aab8275263515de2768ac28a1b296428692b0832b0654956456984da027457740cd80b203322adc4452bee11a229cc05902d50f066a68d3f078235d2202c5d3285e1d5a145c02505dd064683f845082db086c0c8811b051505a61c9828e81e3268422e4033842605a43b0883f2b925284a088943127e01644c0890702d21d8410994a102da20fca78887b080a)) (q (ReplayFast.packedGroup 6 0x42b4223844501420e4c2e184b881432fec1c8409d812e111c2f74097817a02e4561803f1176090c32180910aee0adc01e80c105c6039c9ff80970436075c1ea8a1326de3c0c07b80b1013a2a3c297826d04ae2b84315826315e1025e56180910182039c05e80b9007e22ec121864300320adc01e83e101421964222843f135e29b4ab884ff11f605c4556809702020572050c0c1007e0f84561809105c64ffc07380bd017222ec1218643003215dc15b803d018a1e8c9ea829713e60dd41dc800b01420a9435780ef887210dc516855081434e9c05088a8818302f405c8ac3007e190c04882b7007a03140d280c10f460a5c77b8523123e09ec04380ee818300f401f8ac30c8602e405e8243003211140a889af0d6e2ab407f40bd81722b0c04880bd007e2b0c26c80c10172006401e844501ff0adc17280db0626025e2ac809681df0c04552922b21664cf440340c1807e190c9e38ac30122039c062803f017200f406080ef0cb20544ab886b70b260e0a077c2e307763bcc0c68aef22061174246923f0d720cb4b2c8950818302e45618091007a03040c68aef24a50306561809105c600fc05c82b7007a19642229571074e107c25540b9807e009406280b910a213642228233158502e65618091007e142c6e780490d6e0a6c040c39311a500fe37386e5007e00942228081282e005c0608aeb01725212060c03f1586024416d808101731fdc0604081807e009421c86e515861b9c0488081010a1fdc1f5874d004e0e2c5389657014b05bc60a4081807e00942228ac30122071c12082de807f1b94561805f0dce02cc04881030aee0adc01e803f05c61f943f887f727fe020405285590a9e09ac077886502b2099c81e8017049a18aa052c445087224a45fc8aef231e495491d80392151020601f87f70dce2b0c04880e700be02cc0818577056e00f4062815d012e111421c94171252004c81e94270101025e0b28be1097a1ee403b8884807f00f404b80a50172111401f80dd82ca1aaa01fc0b9088a009c3728ac30aee16ec01f40c1804e1b9456185bb003215dc4e5803f807e13144e840b981822b0a052c097004e1b945618091007a029422280bc814b02e42ac4097804e2b0c02f8019007a025c06e80a505c903763728ac300be05742a780b9807e325a052c0210a8a071a04bcac300324cf42c582e4810324dc7798a86807f02442dd87dd01dd00f6561803d010200fc03d815c807f00fc56180dd01220204062803d0bc614fcad485df1176148c2a58243012e19642698cb507c64f7a04bc2b709da024408187a308a20a5c061826f060628b44ff899a8103037401f803d158613b400c80c5017202043fa85df0bc63b8c2918547014a14f40488451056e040c14b80c304de0c0c57c88830601020605c8ac309da00fc04b86e50b5a025c01f80b9004e2b0c04887ef0fc6006403d89cb01de274401e80c50bb613b406e808101fe4f7c12d881a81ff009c04887ef0fc6006403d89cb01de274437286e7056e034c06c8fcf01fe048412f87b903e2096c11a8884824327443738c21050a18a207fcb0511a503be0d9832308a1025e06e80971252234a04bc0c5007a177c2f18097158602e40138091007e2cdc25a8435056212244d5807102d2234a05cc03f007a031417187fb063e190c45d80b909ca079425a40b98ff6031401e85df0bc6025c5618091007e0b8c236831f01ce037400c84350b2a26b405c802d01de0ee445488d306c23c1a077c03d2a89025e35b87c10d1e4e6404b40dd807e00f45618091018a1b242858025088a037403d85470a76177cab88393122a2af41e340e785c64f7a06ec2d50bc500fe561809118fe168c01f8393175216ba01fcac3007a00fc0ae8ac3007a4ea463f80dd08ee0064062803f0bb63b8c1de94b100ee48a206ec4770032031401f85db1dc611141bf403d81fe06fc561821b012200f406d86431176037409093ff01f2039c0778edf014a0a9464240e781ba06fc3dc88d281bb06fc01e84d91586036c06e81cf05bd037656184ed01b6086c048812101624f7c06281bf007a214445d8243056e068c00c8597099a1b2441e83bb03c6097c14b8929075203743af89ad025a41d422e8cc701ce301467a8231114a21fc0a9814f1226103439d88d083c70afc57785251de627c4a158327185906fe56184ed0122133407f8025088a18b40df820105b506fe02f80490d6e024469b80252b52086c06d89610a160dbc14d839300ae1dbc0fd883505be017c45d95710122036c10d8597018a0eec0df93ff0a4a0db44049381196a0c044f882130bfe50ac110893e81ff05b437740c595860236046809128424d94278821f102e20642298455059a19840f2939905e618bc31d86ef01220494534804d01a610dc07f8afc811b0234a108ac2811b205c427884d0dde2b0c3d4841b04860afc19d809109de0494b0c8a69011a26ac1f983ef04020e4c32c868706762b0c048801928424d94278821f09de20d440b88bb0dde0afc092910b2c3229a4046946305c6034c3ba80c5047e0a3a062c0bb048655c445d85970d922d9436893810baa078c60286ad289a03146a0433da6ca2b0a19dc97d15850ccea01856508410cbe17380e486431f2c93e417baaae1c3c0bd42eb8e160032160c63b01be0ae62769126855b126c22e422f98b6) (q (ReplayFast.packedGroup 6 0x12c17480110026013c02380c1017a06e407681b3035906e692f804b0182011c02780150c621ddc5f883670cf21692076c0ed037202f40dd81bf95de01f20ddc04b24be005417482ef1fd61e8a0dcc0bd018206e43b7961a8373011c0768ef3099a497c02582ef077602f453c84f10cdd03b600880130096011c92f80c1017a005407681ad84b225241b293ff0cdd03b631b8bf104b203b412540bd8182497c023804f0096005c00982970d4a1a8c31981ad017a0ba40dc86c50b1106e617782e9122e116c1d1885083671b142ec40bd8d4a02f20d6c04b0f5216720d2c83708b9060e6298588818303041c581830d4a011c0c1804f06f61142060c0c103070e1c0c0c26d00f903060088047052e0304147417f9aa235642bd8bbc82f70aa41d94179a90a1bfc380806a82d7294416b415594ce4f5406387a0829f1dbc4e0414da222083ca7d403188aa03cc09296192216087c02e83e908aa0b34aba9421102e445c529961906d6266c01840f3901253b45c240418f8a087c10d942705fe31d402080f3030630040a6914b22aa11f422e4041a542456c978921b0e3601020a0c6d31065048e1c9807c82432d6403e4049871a0122047d45102aa023a087c43d088e1124943926f0cd249ec8cb928710c60d22058c54d0162080a04fc7dd0521010e0c0809e807b1fec01387ef0fea048437286e700860484372803d012201ec3fd807d004e043c22a8a6f0356518c22f80d30c1d048603e87f508ee2f72087c0191395042e0ae96768137057404d40cda97601f204dd5d529764502046c2db00f900c60188091215101f60188521215100c603c809b04aa555c018808d00fa491c0508ac280fb00c49199557231e01e412a84bb114a239c32b809b099a263445b849116f6494c35c82c92afa08d2018c03124aa01e403e408da466495c4428af10a460e3c243849d011a033491f409b8136042c04bc0970b3902f605e859c8137440c018925524ae026cafb807908d1042e018925500f2043c92b855b0215043e018925508ba440c60e923f09061114b3e410ba48e117c0bd40318d0e00c2066d253000a221c15e403180622b0a03ec10b099a42a421d923b00b2463c01a8255021e033403e86130ca221ac92b934d084e129c254923f158639ac092410b888a491a04dc445055a491a046c031012242a4081843f014213b4222923b24ae48cc02c8037011a440cafb858102d623a412f887905f20adc195901f274247fa046c031088a48cc05092570c9e0244854843f247601640a084ed0206117424e848724a648fc2c391270dc64e4424486a923fe15fc05f822724a2475c193826902fe19c44348f8b267e13e44a74031806201560488296806300c404882f924aa42a402a80db0136491c085925705c60064046910b004e48a4779918f0e2627dc5c2864b02221dd46c382d88217491c384809121520a0c626409b81220be406d92552152015408184cd014213c427692570e160a0c22e8ba71662320c63b82070b6617ec929893f120e026c21c941d24761e048a0409ba1524954141870b099a114420e9119186d00c604892552152440c01884552466028404d92568063440c92a845f012242a40188103014210e492b857d247503964d58122818319e412e40bf83e6497c03881fd03da07d433c822b047e2b0c0b78bf6816b06e40e1805c80c3053c090849f018a02fc21881a500c2445caf0884f2a121d3c3a3876d15ae037c29e810b0c8215bc21f841103ea1174162852903be0f84368832f14f5018605f81a5018a018405a80c10a8a14f42f6845c818301849b980c10a96054a060d3730716031405f81a5016a4dcc5ac8b1b08b902d60a78121093e06ca030c1bf017e048424f8149018256c405a9123035a018402e86030ace05e2060c0bf037e10fc22081bb034a03140eb845d03c6148c0ca8ef30ba614f407282b7110a030445b8c588183468c95390bb01824aba0f1c45d017e0694062838b26e614f40ca41d7817e069406285888217042c05a9123035a01820dfc60b0a7a4dcc1c5860b0a7a4dcc05f81a50242127c062845d16b228820ddc4f12842024430588170a7a29320d9c84308e506962a384390c1502fe0d9856b103e170440e85470ba602fc0df81f503763dbc94e814f0242127c29181a5108611cc22e8b59018a0e2c86280e510aa0cc4b3982b7058e097c36883e1063506ce7b78121093e03142a0853d2bc206cc22e41bf8ada15c429e844c837713c40488495089d05e60bc860a834b14f42a3929d017e505422841798b8210e42a8414f88ba05e42e881a50aa2268c0f6913d029e03143a6884d0242127c0d98f6f09ee06520d9cb59071615849c88b1a834b268c0f6913d02f2053c28c85d1087215042e041798a321744a178121093e0314189886508ba11d43ed89a303da44f49b280df0a32174442680c50c4647d420b8571087e19920a9cb592ac9053e9b280df0ba2213406282092b9d04c604884548243171410c41018b22163c41080ad08460de207fc0d1132606ea073c35308c90376130966f02f103060989132817315d49bf40a1812e028421f858c816305b40ae40a1812e027450380a101220be422886a52a9e024417c84510d4a2f7418840a1812e1bbc16780970dde027401e816d02ba037204ecac3013a025c50886b70dde) (ReplayFast.packedGroup 6 0x1a1c36480c510a21a9407180dd288e3e6c1be40f581b626ca071c6a50d0e024406e8175288e0fe427d8a2d0aa5037648f84d5213a0c3a06ac6b70c6e2ab4a70409f82a2010604880a128aa00f4372809f01aa010204fc0910142515400c80d122164f6c06980d9007a115c05986e5000e009c32c88190c7a19cc4d78c97134a17ac62d8727069a05740b1815316b224c426182ff111a492426d89228083024405094550032034488593db01a6036401e86e5000e009c04f81c70b160574469869d035605a41a6813b091e41bc5da80410371035601388170cea11fc2e640d18142117a05ac0a108be1fdc0e39430815702d451640a7903e170a033c4cb18ca49e423e9268806700cc0b6808f00ce16dc18b406797c2023c05385b100ce02ac630406780660344a84806681a3542457740a791de023e463808f0b6227c2047c597006613c479e40338b2e00cc178897d011e00cc2de88ee806700cc05389f081572acc18e8c82814f029c42685a70b7202aca108a18815702ac27885c681571ed418281fb15de019a053c033174a21342cb9423011f2e9c5cc831d153d019e1c8807c8067165c2d98a9d0b562a243da8b1500ce0b8448e8ba709b6029c047891d162a27544ec8033174223542e4807c814f2e9c18e8b9880cf2c545d384db00ce2b0a047c3811731019e3da80671742141446a85912272209c122883880cf040c5d386c913aa27644eb8067173a0a8417c86870dce1b945748b99123a0e040194067812203ec276818305f227443a4936d038e4e7a032c091052e11542298125009a034c032814f037d019603a8683154201940a2843680cb02442768270805b18e4577402985121a8c53840238bca40e200fc1c1036e01744698065003e0a1c1448023005259bc13084eb06b100a60e6802327ae0e2a011c01f038206dc21480650396009c025814906de008c547802d2a7200a41c5876302da019a014c1c1036e007c21481cb004e008c0258a8f2a7205b4032814906de4dcc033402391a6007c14481c1036e10a4143806500ba098406e966f09e610acb1b80a6803f02ac06a806500ba072c01381c10096034400f83351a2a309a00fc0d10156035403288d300ba072c01381b70382007c27986a5004605e4047868507b1008e0e580d100ca05b4013804b02920dbc548802300cd007e469805d0096007c0148c7d01c500a600f80d100ba13340e581cd036e012c1c594a706de00a40b695390eae207c4dc83b50782276a00fc0d10156035403288d300ba072c01381cd0382012ca478a8f011e0e2c308801e81a3234c02e889901a1038e223829281a3017427581cd015600940e0860d102a01940e5804b0226510c0e681c10c1a205ca1793d70156035403288d30396009c025838b0052336419a808f02e20a4c9d389fd0a9d02ae055805d088e05b4377804b00ca038c0e680ae81570174025806501c6234c0e6816d05261bbc22280ae80cb234c02e81cb004e06dc0e0804b01a2122408d8393026a264c016842906e60a4a02ec0ab0cde02ac0e581c1039a083ca478027036e017403280d797060bf202ec20f00ba035c07a829281af0bf4055c05d039607040e6820f036e035c233800908a5017610781cb039a070410b805d0d6a056c02581cb03820734107948f10b2009c0558a8f066a135c07e86a50a0502ae0b680d50156269c26e405d8d6a056c02581cb03820734107948f10b2009c0db83870412086402e833502da02ac26e82052a4108660e581cd0382085e53480d680bb012c0e081b70396009c0e6820f291e0e1c02e86b502b6216426b405d843a03f4056899300b9082606a80db1326017407e84d682b7056c1c8838705f2036c192415b8512072c0e081cd041e523c10b844f02b6150c1044217aaae097c29194ed0b09083e10782af0cde083e10785210d4a110a107c04b2a7221640e68391041e05b43ab890d09c21c0a107ccd50396009c201839302da1d5a104d179236a49ec86392e725da1c0c97280350f9d019e22e8ac9152a019c409890d0b56506a011c0230e69080ea788c510bf9080636d807c83f7174406282e083370aa40cd41b38d7606ca0f8c7bf0be1052e112814a830718940c1417b8f7e05ea0f1c5410651077e3a6847a83af00d413a401d803a3a420e1c023086506ee331821683731b9c3d641ad8fee0b3a0d2c2cb08c5066e31d83d2830718c45c0402b809600aa076ca2d00220eb2053c0a709e503260b683dc8183195432892f6817b1afc361818480a71d1c116401783060ba200ac2df1585004692f804f017a009492f804f0096069c00a925f00960ba417780bd018200441c2876f008e013c00b80130336245c500866f024a13b419b80c91045005692f804b05d20bbc0608011002e004c0b683d710960574458965d03f5004605e8391035a02f4025925f009e0a2c0098c3d122e011c3198a670022049427882db0b9e2142008c0bd0096497c027828b002630f448b81ad0c66299c41a8025034e030400a80ed008e052402981b90696094c00841838dc603c2008c0bd24be013c0258c3d004a030402380110306340c0d241b99026216c1b7868705120a747398ac8835b497c027804b017a009461e80c1008e0d6c3b98777035a0a4c3518b6f0b1106b61c880bc81db2fc431b8948817b497c025809724be)))) (q (q (ReplayFast.packedGroup 6 0x18c291858508ba065403382b30311018eb0c94a3039100be519825f005e0adc29184e10b0900be519825f056e007c3cc865b0eb2057439384e10a59007600e925e8047004404c401d8f320e2c32d801d07220a2401182dd0d3a007c031836d03ea07b401788fb0c660282017c63b01be00bc99d8dbb0b9d018e17a8799102e209c25683d70ff2207c24c838b06ba1c8c32d801f0d6a008c03182dd009201ec06b843b088a08dc0dd910b0193040406440d78aa2050c01484891585018e024955d02ba1534189802982d61172011c65b00921e6400f838b0d6a0e44144802905d2007422e802300c60f5cac689a1088a0a7a011c79900924cf44f180231341018eb2587550eae0a9c391846d19b100a6b25801d00c61fe459d80510eaa0a9c3918cd8803f1e6400f8405146605b442886330959007e32d879901ba05b43aa872710861d5c017801d07160e4401481f503da07f40b9816f05a2007c79480ff01ad007e3cc80dd02da1d5c1c8802f1086196c00e838b005207f435a80490a9a007c9b781a705f903763cc865b004e0e44144816d03de4ca400f89c681ab2a5442d86211591034604289fc81930e6c9c840b3978214c2002c53d000902ae03e86a50d3e1a64024818704da1ec44b4876f1842586c3a2822d03be0b9a003c0b503e619e4064825d0ef202cc11588c10092006c8fa825f0156001c15b80d101aa0b7418c83ef08de0cf422e85db00fa148c039858481ab06cc17440d188ba19e4064825d06c602cc11588c100921ec406882e90d8a1852068c8c10092006c8fa882704fe0b7418c80d10aee13cc2c3848881a3082c4c840c9816a02ac062c251024102d69ee80ab01660a649fb40b3816602ae14488d280db01b405540b380fa1a8c577829904da1a845ac404781f6087c1bb81e9008e5262051c15d111a4502050c5cf07c1027e1118229230902760488392813715640b28cec812f212c1d289fa811f0f5c9f2407b949e0c643bd4073a812136c5954065820e117202fc523281e26e2024c0191585010e385830a808300cc22e403f81220b6a018c5c509de11d2012c8832451006601280a1008200c400c802513164cf404e8091024a555c64381a92bc9006622e809d0062197c012803f01220064a2a80271396167488584530a8e036c28b897d00ca0a5c14088bb0c8644740478775008603cc64f40318122012404e910b004a497c0488049013a515401f8031052e198445d80190eea01cc06d828115f2017a039c09724bd017e3d1827d10da2472024c02501420102021c66103ca30ea018c03109da01042c5859c808300fc09840318122497c01894550dca02cc02f8025007a00fc00c859d2216162c8939507052e0a04661873080630284012c025006200fc020809107261d4c1c840318122010402b40258dde024401f8025013a114c04880410726010c2858dcf20ca00940f28c39013a1174062841d007e00c48658c4b165230a4627803311e23112018c091007e00c2021c091004a0274020858b0249010601f8091003201043fb80270086009404e89cb0a2e114a021c019008202143fb87dd07661fd40b6803f0122010c276809d145612e4235845100e601eca778049086e159489c407b812201043fb87f5140e28ac013807b27be0dd203dc04309da12e4048809d007e114403980410fba1fdc3fa82f70536281c042838b00f60d6c3bc85f516f901ee0488043013a00fc22880410fba1fdc3fa82f7053613b4515816d16ce0e2c9b980ee809334140d04043807e024422a863508a601043fa87f705ee30e43fb84b900e61fd417b83330fba0a6c042816d267a0e2c5be94ef0a25010607584d90f221e5c024403f808200fc02187f70545010e020809107260b4c021858b013a117a021c04101220e4c0128ba8807f010432c801900f61e6426c80430fd205b43fa808504be115c9fe809b09da027401f8531077a148caab845d157e07142d98cce8137009c020807b0f3213640218085071600649fe87f508ae1a740b68659012258648858125005202ec31b86e50d7208f41ba83bd016a1b2420584a480f70104048839305a6010404883930cb2010c34c8c0f00f62ea402080190369010e1c880418082027c01e84570146034460e80430c7a071c61c80c902da162c00c815d077a1edc1d88bd707da026c60080770791032602080d1183a028c04f803d0086162c050873103b9010e020809f014600f43f487dd00860bdc24c4043813e028c01e845702da01040688c1d004e028432c809100321d2461d94ef12ca010c1de910b27b5010e02181bd083202d6398845c8087450c26a92252402010c85740a38142117c04f80a3007a028402087f7035a02d40488019183a162ca1d910b2d3a31d464540a3813e0104064409f8dde010605086590122006408182b728aa0104051809f102e19d406a939b095a097c0b4801522161ba4ab880db28ea30e4368833301ba508426a40dda4da4a0c85783af23290356051809f103e205c050804101225154013865900321a9406289c30ede1ae413693dd069e30e426a909d16e64892051c0410cb2373a04fc0410cb2027cab88c3901420244a2a80190d921ba41d480c510a2028c06d845e81471a94343809101463b8c1e880dc813f010404f86b9071a30e406a80a10122515407a80410cb2) (q (ReplayFast.packedGroup 6 0x6421c8a770832151c2a0806902060244222801908724cf40318a7709da1174251803921ae44b49659391015a1b7402c8f53157a59944304039820602442228019087229dc99e95570e1600e48609085157a032c849403981224cf40818445003210e453b804300ce117403184f10e16224c32284a309da0a0c01c911b015a0b041bc8199022246aa01cd557020600e4906857c80d3040c0488445003210e499e854700c6003622e800d0916454c8618781257d019e10d965901b607dc0ea4033888a0244019851480c743548b3930126061e04964403388ba198c21c84ed00321114048810312520a04626803320fe0ba437182eb14ed00ce22e8929088a0a0401984390a8e0adc04886ae80b724dc53b84a3024e44b483d80392235013e2a385e2807b1bbc01e8456809b0124402854903260572023c047253e00d4024804d267a016c1909282809b4a0499e805a808f4a7c02395a925d5011e94f80352b52009c3e2804d00c61524027941d039a189c2f185e10e2e507c0238dd126ea2054893887c809b56a40268067267a01a421d926d0f9a4b12034c06924fd019e979843b25850136ad4804d2b024bca026d5a900ce4cf4026810f089201a63e692f480cf107403c958108a5018e177804280b717a40ed403b804e26ac16f4035a53e0b0c01d805b00c6012428d91b5218e4cf4976803525d64ba4322955722e6075c44f88ed0d221a5430c877d0232185c97387c52d4e152461f4063a53e4cf494f82c30076016c6eb87a319e90186034807508a5016e02d807100d9016ea2391b50d4a02c4aab8449218e10ec960805925da2d8c0818be71da9014e3d18297123901063858c4c80774a7c01d933d25d900ee94f82c300a6027c4e9804900824ba48f79219236a4bac323866b146a4b94200871b0e6e4b9c38187cb03ce286c18a92d112ea00ec48d894d224a3c2435480b880a7274c0248041009e04e497491ef236a4b949758647044a19ac51a815926aa4b9c0d1912519221f2c0f3803b25a206942ee920a808328d4029804125cd014e0298449051d014e4e9868706de012400e805300b646d497692eb25ca00d451a870325ce1f2c18a40538892007402489d307221df421d8c4d2aae46d48f792c125da431c97592e50182099438c889d1146052c4b686cb0e7d01368668ad1215d012e05e824f056900be885852e800b0244002816880430c1c5a581411ab1005eaab8c9880230f2cafd400f82ca285450f81772a26099c12381f0800b00741474003888a112c21f801d000a000c3ca878f0d321a9417c804904aa022c174861509660552002c01d000a003c02581cb036e000c3ca878f0d321a9417c804905ce055402994a70731003e001800502da007422586a505f2012406d807d04aa3134007845d02821c42002c445089610fc00e807d0cb6000c3c786990d4a0be415b8049009a095400890bb21b222dc606849d090e148c86a90c3004200140f5401185f20adc024825500fa0c4c0308c0d097600cc452886f11ce005c01784590022454495f8137000a4b1a008c4bb114a21bc32b88b700fa01647278d690206454c06f8005002101869589293073a4522026c003009211148d191c308ba127424391bf235e289c05681af1559000e00e800300f900be9648d6922cd005e9668d6922d50046291807f0cce11e48a9840f144e02b40af4003805e19e411d8445089610fc00e865b04aa4fdc02480170eaa3a443ab87270a46555c02690931e3646ac8e191a3230e46f401b80590c9e3e2c114813308260434082816111be23a404a891b10e254ec7848d690aba157c0c585a1000600442a5834d237e55a42bc87050e1a175a026d557116e4ac485d929324264a9c328805911ae33d4037866700fe04340b34017a8122d644df825104561ec40b695570c660c2418394bb152e13c42768471002e0bbc17382ed01b226ac08a811d079a264c29384812cf6066c203401784561fe42e78017032a0d8c06c8c31091100be00e88a115dd00a65c78b93171a1d84155401f901e02b4880401d805e00743cc865b0d6a018c00a8067003e13c4026869d1481007e00e804900c60b9c00a8067005e1e6432d801f09d6117437181950c0618141c886330166268c256401f803a012403182e7002a019c05d8799005e1ad422780290b2e107400f836f0e6e1a1c415885b10261e244c38891125a2224a8a8ac900f6018448681b103c2252a03dc02f0cb61e6400e86b5089e19dc0148813083a216c39b868706de1e244c3892d2a2a2b245208633004e181c23f86c3118a299a014c0490051019e01784452aea0b3456140638d6a00bc031844505fa0b34aba812480c70be434e865b0f321ad401782fd009b13c49b284ef283e0b3410f844f2c32205c1c48a6903a500be92f801d004e007c024801505da28cc1468289005e013499e80e101a2111421d96192216217cab78147135500be017843f003e1e6403184cd06de1cdc58f838b1ede0352031c02f087e1334519869d051a007400a804905ce009c00f879906de196c39b868701a213b408a8bc519ea11743c4850d130e26244c2894711b625bc2fc8d8317922d546b5883f040e1be438a86d31b0a1ec42818d531356211c19c8922805f28cc144828d04be012400e82e7056e009c00f87990cb600bc068910b178a) (ReplayFast.packedGroup 6 0x1c048803b09e200640068665000602442668391074e00e2009c00324be13c404884cd0026036c00d803300460a5c1408039810e29e2011c003000e1cac00d94150066497c009811501b6047401180d301b213c40208aef04922a041888489200e00e2020c01b0066004c08a811d027e497c0489623051e03145fb40338036001c3958827103e000c04882db072250542e1401b800e205c048801b0f221e4c2d7401b800e497c0098115023a04fc469876d0e5607fc06d8023001a02443b6876f103e205c044852f0f1e160a009c04100262bbc00d40138026024402082db0066001c40f8817001a0a5408480430ef213b45824043801a2892020c03300260244003803b8ede015c3d14033800e00cc3b7879303021a94019c0190026024416d81bf04be001c33a925f0e560034013c2e90d462dbc21f86150115006e00980910119004e003872b0006004c3c7941480270244003801500260a5c136876f15dd0056413881f0f22170c1c840138122000c003872b002614f400c800d03b1004e413881f0eae27bc3c8876f0b860602003c00d0032001c2c4925f000e006427686e305d1002600c800d01e1001e4698027002618dc08e81150006497c06d800707c20b7431d87bf07e226ac0048091052e0054352801a802b000c92f80db000e0f8416e8115023a004c31b863b0f7e0fc44d58009108600543ca84c8804f0104001925f01b6001c1f082dd022a047400986370c761efc1f889ab0012034c06c899309120e8401d8b648013000c1f084f10122177c367819f0a6e2a1400496568027497c00382dd0006036c1f08115023a008c00684f10122009c2ef85e30d9e067c3ea848900260f145424027a4be001c16e800301b60f840198026808300340488057070e007468682928077000c92f80db000e0f8416e8033022a047401180d301b2003404889930a66122425f8cd909c62a841288a01007212dc00e8190807300342ac816517c100ce92f8091033e1f5451c84890026131a013d37f0029006e92f80db022a0474011925f01b600342ac8165013601dc05183070215005600c800d015d001e92f80db0006006400684f1000e005400d8b45004e177c08f4027a4be036c00186d1023a0454013819f012612241aa8c2280371174003800d00320ae45804015800e497c08a80db023a008c00a801b01220094b28401b802a497c08a80db023a008c0018019001a13c42668b6b168a1c7c01385df26fe006c2f64027a4be036c00186d10122067c049848906be0a3c131808680372d145b58b1f0bbe002c9bf85ff163624fc1fa892f12aa155c0bf401581220202003d25f022a036c08e8023000600640488007002a210c00d82e705520dc426786d1186a0094594401b800600544218637022a497c06d811d0032003400d8797070a1324542817b0da22c0422e401b80060054421800701221b5a00ac8d3000e02440b440078c5e497c08a80db023a008c06980d90006006400684f1000e0b9c5f486c50da2149c22e8b370811001e00188430c6e18bc92f80d301b2047408a801901220b9c5f484cf0d7e031c27a829716ca095a001c007000600740068091002a114400d837b070d006e0018007002a0074006809108a21e44042925f070a061c832801306d9005600380152946000c1c8838b003a497c00c80910c66029c2e782ef24be034c06c80070006021400c80910b9e009c009833709120944271900c802b000c1c8825f071605b4003801d010a0dbc39b925f056e006400684f1012213342918633002a173c0ab802700260db4177825304a20364015848900760b9c64b819b08ba067409686c50bda10240678d45124633d4485861b03f209dc11c401580060e440038633003a024405340038006234a007c76f0301000e003800300a9001e007925f002a0dbc0208aef001a024414b8007051d003e02080150122497c577836f2c46006c009800f00320034783836b06d200cc0e1931913562fc2019c16d01da4bfa00dd25f002a0dbc01c8b58801f00541b78019001e006c5ac809704d9006e00c800f02da13c40c78019001e006c013801502da05741b7925f001a0244577807700260da450a80332701003e00a816d02ba0dbc92f8019001a02441eb804115de2d6403b96230026003c8fa962907d9003e00a804106de2bbc04887e70fe60424021801516b21de4413809124be2bbc1b79623002601dc0b6815d003200342768b05000e1a8c0078364808718cc2574041802a0dbc92f803981561e8a019cf07038600ea00ac8d30122048a009c1730149004600e8392801b11140488abd0122111400c800d0022005400991c100660852009c019001a11140488439002200545d581030072004c86b4039803200342228091002200e486d878300fa0274adf8c4c80730244222801908720034008801502060bec967878300fa00ce04e8040802b1df416d8200802310e400c84450122040c53b800d088a006421c801100fa0274048810317562af462695bf29ce1c2c009c509148d0046048836f008a014a006c039006600443cb81030122111400c843914ee4cf433184ed09e217ac83f801327be4ffc99784c1010600340f18937103605b42124011a67a198c21c8019088a0244081803920fe4cbc22e805b2bde005441e8011195d00e60818091088a))) (q (ReplayFast.packedGroup 6 0xc5b580230cda2ebc1f082dd0016065c51c4021801a006c6c140138012003c00e800d01220e4c00d80490002008400987510cc62dac01183e502562714947402180060094007801f01f6001c1a38009001a02441c9801b00921c943a483df16d6008c095891f251d004e00780250012000c0488011000e2d841df8ff30025007e00b838b0011005e01280090122003c0088393000e000c009933d0a82114c216801700422d8200bc0090006005a006c0910012003c1c9873700220dbc0008003003a0094006845d09b6273c5908453085a00ac10685b316da2e344248203002e2e4a006c01f003a00340138cf50012024400780110726001c024800317861d345a2933d0a8219b401083e4804f0244004800f0726006c1b78e070e9a2a4a006c01f004a0024048800f0022000c229842d004e00042d984db19ea003c00e809100120e4c1b7874d2cbe0032013c025003a0244004800f07260004001845d09b6279c609801780d61e443cb874f0e8e005a00fc0250122002400783930e6e00441b780010006009c22e84db08a600ac20e801f180d009e4208213004a0244004800f07261cdc1b780270bfa080c4a18941130225dc3c48787005200ae00480910022000cb4740298052203442080910012003c1c98737000235ec26d87090fa637ea014c025003a0244004800f0726006c00087510e920aec465824508ba136c6bd4027804a00740488009001e0e4c39b801106de000c2d985b50b3e114c216842b083a007c6fd8df314ae1d443a4864108de0efa012c01b09aa000200fc8410ac500760048091001e00441c9800719c6004a007c0090722007c048817d05f20024024801d000e003c17380030122442c1c380d306a6012a007c01f10124194007401d803e00240488003004a0074404906508a5009617c800705ba000c048910b00120e1c00f802907c20094404802706a625e2012c02907c200241c3800301220be4003961909d20b74885801f00560d4c33c906511f61974012402b812205f2014c84b0122007c01380b502f9009e1198008804b0244001844e8047006c0048091000600740278454802b000404880030029007e0008c4d003e136c22e401f9896006e00194a500060b3400188f9003300240488003007e00742d48756802f13241df4015ac32442caab8485158d0026048807d00120f3cb0884708013002400a8001002e2da426d8c4d0122095200bc0912c21005603980008013005400c8091043e000c00b9597000e08ac14b961909de10ec352826128060ccc0a6955701b2002422e4019800e005c00a822b043e00040488003294a507c40b881908460064a3180db01a600bc0948ab5135a0f6c0e186d107c2009422e8b4f09a22d5a00cd5570006087c56b80cc802f005410f80910006442c8328501001d005603e801704f2000c47c899b2842205cb058014802f02441cb40158122000c1b3836b02e604f4072400f8122000c229400d92ce3552000c00124bd0026a5d8091043e000c6578007007a2c4c407801f025213bc018832d002e4e449258f130c6e13442e3857f0a2214aa002c0050525000604880010006431a000c00d00061174000929f0122006408182b7089e00245e990650cae20a453f4009802a000c048800d089e19dc0008009000e003c00d80d3056e06bc0748023004e0244001839115de09cc5464027802a00040018091001a113c33b8009000e003c00d80d3035e03a4011961901b20adc0c28273151a009c061802c804f000c048961901d20614217868b0ad1008e5568c5a8037000c048910b000e034c06d80d9003201941bc80fb030e060c01180e9045e006a011c0030191006e02f854f17c1003e00380db14b500260008015000e000c22e800d253e00dc06980190012003c00e92a5126a104c47488a703ae46ec5e9811709be3f52007c0010006024400740098002000c0488009001f5794180400980020054006801d142a003a000c00104be001c001800d253e036c15b8009116e148c0ae4001802a0244008825f0006003494f8103056e5794000861f113e12ec8da4015801a004e048800308a9003600380db01b202440018013002a003400d87372aea17ac2a082cd00425794147829729d62e3c343962301521a94014820d1641008600180912216034c06c801108a60a4c55080610d06039c12e401b80260054006800301220274af28b56801b002415b800c802b000c205800701b64cf401a8047009a49ec1ff8d5880270b0c15b8c4d00120036001801925d6000c16181030ca21c2c46b805925d210ec9604009800646d2003c091024a000e003800900061e4c3b786a50301000e0488007104e000c40b8009095a0b6c03e925f000e002400c80910026097c33a800d16b21dcc01380190122001c4138003102e002425682db002626fc1479409017e00ac01084708027024400388270006205c00484ad05b606fa007c55517c100260038827103e024400485c30319002600380910012006c00a800f000600240488007003600541408087189a13c439b8b1f0ebe1334577891d17664ce44af8987173204bc63040098026001c413881f102e497c00c800d09e20244266821b01b659649ff93df2c960b7c17480f701f2141c1dd83d52b1a202400481cf00a2166c18682110ede00b48628b1c8037) (q (ReplayFast.packedGroup 2 0x4a1780090122000c02e80190b7d002e000800308c2074416640058006024409280010436036c00a400188ba0074012800f003e002404880110726006c02480010006004c8858021001602143a88749011e062433687ed000a08ac46580b68017003c0108009002e003404880110726001c00d80490002) (ReplayFast.packedGroup 0 0x2b0c00091170009000600280070016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36155 : (runProg 6 (evenMask 217) (s36155,get4 s36155 0) p36155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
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
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h44 h76 h82 h87 h88 h90 h96 h100 h102 h108 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3226,Z6586,(R u1 Z3 1)⟩,⟨(R u79 Z754 79),(R Z4270 u96 96),Z7437,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5177,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2479 u44 44),(R Z5810 u102 102),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R Z166 u36 36),Z3420,Z6738,(R Z166 u36 36)⟩,⟨(R u24 Z988 24),Z4696,Z7716,(R u24 Z988 24)⟩,⟨Z1927,(R Z5304 u120 120),Z1927,Z1927⟩,⟨(R u113 Z2635 113),(R (R Z6011 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3670,Z6975,(R Z349 u87 87)⟩,⟨(R u24 Z1187 24),Z4889,(R (R Z7843 u44 44) u108 108),(R u24 Z1187 24)⟩,⟨Z2107,(R (R Z5457 u87 87) u96 96),Z2107,Z2107⟩,⟨(R u127 Z2849 127),(R Z6190 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z579,Z3860,(R (R (R Z7197 u44 44) u82 82) u108 108),Z579⟩,⟨Z1413,(R Z5031 u76 76),Z1413,Z1413⟩,⟨Z2327,(R (R Z5580 u26 26) u90 90),Z2327,Z2327⟩,⟨Z3082,Z6424,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3254 127),Z6623,(R u65 Z27 65)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R (R Z4386 u26 26) u90 90) u102 102),Z7633,(R (R Z810 u76 76) u96 96)⟩,⟨Z1785,Z5203,Z1785,Z1785⟩,⟨(R u49 Z2522 49),Z5831,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3491,Z6776,(R u1 Z211 1)⟩,⟨Z1045,(R Z4753 u87 87),Z7750,Z1045⟩,⟨Z1943,(R (R Z5328 u26 26) u90 90),Z1943,Z1943⟩,⟨Z2688,Z6043,Z2688,Z2688⟩⟩,⟨⟨(R Z400 u88 88),Z3703,Z7012,(R Z400 u88 88)⟩,⟨(R u24 Z1205 24),(R (R Z4918 u76 76) u120 120),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2135,(R Z5495 u87 87),Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R (R (R Z6216 u44 44) u82 82) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z669,Z3885,(R Z7250 u82 82),Z669⟩,⟨Z1479,Z5067,Z1479,Z1479⟩,⟨Z2353,(R Z5656 u96 96),Z2353,Z2353⟩,⟨(R Z3120 u108 108),(R (R Z6473 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u63 Z3270 63),Z6668,(R u1 Z44 1)⟩,⟨Z926,(R Z4470 u96 96),Z7663,Z926⟩,⟨(R u100 Z1851 100),(R (R (R Z5224 u26 26) u90 90) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2540 113),Z5859,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z263,Z3572,(R (R Z6851 u44 44) u108 108),Z263⟩,⟨Z1081,(R Z4796 u120 120),(R (R Z7777 u44 44) u108 108),Z1081⟩,⟨Z2022,(R Z5369 u96 96),Z2022,Z2022⟩,⟨(R u113 Z2743 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3759,(R (R Z7113 u44 44) u108 108),(R u65 Z449 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z4955 u76 76) u87 87) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2170,(R (R Z5527 u26 26) u90 90),Z2170,Z2170⟩,⟨(R Z2989 u26 26),Z6264,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z708,(R (R (R Z4068 u26 26) u76 76) u90 90),(R (R (R Z7284 u44 44) u82 82) u108 108),Z708⟩,⟨Z1504,(R (R Z5107 u26 26) u90 90),Z1504,Z1504⟩,⟨Z2373,(R Z5731 u96 96),Z2373,Z2373⟩,⟨(R u127 Z3166 127),(R (R Z6516 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3326,Z6690,(R u1 Z103 1)⟩,⟨(R u24 Z971 24),(R Z4608 u102 102),Z7689,(R u24 Z971 24)⟩,⟨Z1880,(R Z5264 u96 96),Z1880,Z1880⟩,⟨(R u113 Z2573 113),Z5955,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3633,Z6891,(R Z295 u102 102)⟩,⟨Z1112,(R (R Z4850 u96 96) u102 102),Z7813,Z1112⟩,⟨Z2050,(R Z5412 u120 120),Z2050,Z2050⟩,⟨Z2778,Z6139,Z2778,Z2778⟩⟩,⟨⟨(R Z510 u90 90),Z3799,(R (R Z7158 u44 44) u108 108),(R Z510 u90 90)⟩,⟨Z1382,(R Z4987 u76 76),Z1382,Z1382⟩,⟨(R Z2212 u44 44),(R (R (R Z5555 u26 26) u90 90) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),(R (R Z6332 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4142,Z7355,(R u15 Z731 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5157 u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2399 u102 102),(R Z5792 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3210,Z6556,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3233 63),Z6595,(R u1 Z8 1)⟩,⟨(R u15 Z760 15),Z4294,Z7449,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5183,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u108 108),(R (R Z5815 u102 102) u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u100 Z177 100),Z3437,Z6747,(R u100 Z177 100)⟩,⟨Z1005,Z4716,(R (R Z7725 u44 44) u108 108),Z1005⟩,⟨Z1931,(R Z5310 u120 120),Z1931,Z1931⟩,⟨Z2658,Z6018,Z2658,Z2658⟩⟩,⟨⟨Z366,Z3682,Z6982,Z366⟩,⟨(R u24 Z1192 24),Z4893,(R (R Z7847 u44 44) u108 108),(R u24 Z1192 24)⟩,⟨Z2113,(R (R Z5462 u87 87) u96 96),Z2113,Z2113⟩,⟨Z2871,(R Z6198 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z622 15),Z3864,(R Z7227 u82 82),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5039 u76 76) u120 120),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2338,(R (R (R Z5585 u26 26) u90 90) u120 120),Z2338,Z2338⟩,⟨(R Z3095 u44 44),(R (R Z6432 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 Z3258 127),(R (R Z6634 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4396 u26 26) u90 90),(R (R Z7638 u44 44) u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1789 u36 36),(R (R (R Z5208 u26 26) u87 87) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2527 113),Z5839,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3498,(R (R Z6824 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1058,(R Z4765 u120 120),Z7755,Z1058⟩,⟨Z1978,(R (R Z5333 u26 26) u90 90),Z1978,Z1978⟩,⟨Z2700,Z6059,Z2700,Z2700⟩⟩,⟨⟨(R Z404 u88 88),Z3716,(R (R Z7022 u44 44) u108 108),(R Z404 u88 88)⟩,⟨Z1251,(R (R (R Z4923 u26 26) u76 76) u90 90),Z1251,Z1251⟩,⟨Z2143,(R (R Z5506 u87 87) u120 120),Z2143,Z2143⟩,⟨(R u113 Z2947 113),(R Z6222 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z688,(R Z3992 u87 87),(R Z7256 u82 82),Z688⟩,⟨Z1483,Z5072,Z1483,Z1483⟩,⟨Z2358,(R (R Z5718 u96 96) u102 102),Z2358,Z2358⟩,⟨Z3124,Z6482,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3274 63),(R (R Z6675 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z938,(R (R Z4518 u96 96) u102 102),Z7669,Z938⟩,⟨(R u100 Z1860 100),(R (R Z5229 u26 26) u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2544 49),(R Z5863 u120 120),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z270,Z3595,Z6865,Z270⟩,⟨Z1085,(R Z4807 u87 87),(R (R Z7787 u44 44) u108 108),Z1085⟩,⟨Z2028,(R Z5382 u102 102),Z2028,Z2028⟩,⟨Z2753,Z6095,Z2753,Z2753⟩⟩,⟨⟨Z459,Z3763,(R (R Z7132 u44 44) u108 108),Z459⟩,⟨Z1345,(R (R (R Z4967 u26 26) u76 76) u90 90),Z1345,Z1345⟩,⟨Z2180,(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),Z2180,Z2180⟩,⟨Z2997,(R (R Z6276 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z713,(R Z4090 u76 76),(R Z7288 u82 82),Z713⟩,⟨Z1514,(R (R Z5111 u26 26) u90 90),Z1514,Z1514⟩,⟨Z2378,(R (R Z5735 u96 96) u120 120),Z2378,Z2378⟩,⟨Z3188,Z6536,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3341,Z6696,(R u65 Z117 65)⟩,⟨(R u24 Z976 24),(R Z4616 u102 102),Z7695,(R u24 Z976 24)⟩,⟨Z1894,(R Z5277 u102 102),Z1894,Z1894⟩,⟨(R u49 Z2597 49),(R Z5963 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3641,(R Z6907 u82 82),(R Z299 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4857 u96 96),(R (R Z7824 u44 44) u108 108),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2055 u36 36),(R (R (R (R Z5420 u26 26) u87 87) u90 90) u96 96),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6151 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z519 15),Z3816,(R (R Z7164 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1390,(R (R Z5007 u76 76) u96 96),Z1390,Z1390⟩,⟨Z2235,(R (R Z5561 u26 26) u90 90),Z2235,Z2235⟩,⟨(R u127 Z3045 127),Z6343,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4180 u120 120),Z7360,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5161 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5796 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,Z6564,Z3214,Z3214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3242 63),Z6608,(R u65 Z19 65)⟩,⟨(R u15 Z764 15),(R (R (R Z4316 u26 26) u87 87) u90 90),(R (R Z7573 u44 44) u108 108),(R u15 Z764 15)⟩,⟨(R Z1735 u36 36),Z5189,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2505 u108 108),Z5823,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u100 Z186 100),Z3456,(R Z6757 u82 82),(R u100 Z186 100)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4733 u76 76),Z7730,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1935,(R Z5314 u87 87),Z1935,Z1935⟩,⟨(R Z2670 u36 36),Z6028,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z375,Z3689,Z6993,Z375⟩,⟨(R u24 Z1196 24),(R Z4901 u120 120),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2121,(R (R (R Z5478 u87 87) u102 102) u120 120),Z2121,Z2121⟩,⟨(R u24 Z2877 24),(R Z6204 u82 82),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u79 Z646 79),Z3875,(R Z7234 u82 82),(R u79 Z646 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5052 u76 76),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2344,(R Z5604 u96 96),Z2344,Z2344⟩,⟨Z3101,Z6444,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3262 127),(R (R Z6654 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R Z885 u26 26),(R (R Z4406 u26 26) u90 90),Z7645,(R Z885 u26 26)⟩,⟨(R u100 Z1799 100),(R Z5214 u87 87),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2531 113),Z5845,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3519,(R (R Z6834 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R Z1072 u87 87),Z4779,(R (R Z7761 u44 44) u108 108),(R Z1072 u87 87)⟩,⟨Z2004,(R (R Z5339 u26 26) u90 90),Z2004,Z2004⟩,⟨(R u49 Z2717 49),Z6066,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3735,(R (R Z7030 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R Z1260 u26 26),(R (R Z4934 u76 76) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2153,(R (R Z5514 u26 26) u90 90),Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R Z6228 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z693,(R Z4006 u96 96),(R Z7268 u82 82),Z693⟩,⟨Z1494,Z5084,Z1494,Z1494⟩,⟨Z2362,(R (R Z5723 u96 96) u102 102),Z2362,Z2362⟩,⟨(R u127 Z3151 127),Z6494,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z3316 u96 96) u120 120),(R (R Z6679 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z951,(R (R Z4542 u96 96) u120 120),(R (R Z7673 u44 44) u108 108),Z951⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5236 u96 96),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2548 49),(R Z5870 u120 120),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z275,Z3613,(R (R Z6869 u44 44) u108 108),Z275⟩,⟨(R u24 Z1089 24),(R Z4812 u87 87),(R (R Z7798 u44 44) u108 108),(R u24 Z1089 24)⟩,⟨Z2033,(R Z5386 u102 102),Z2033,Z2033⟩,⟨Z2765,(R Z6102 u82 82),Z2765,Z2765⟩⟩,⟨⟨(R Z483 u26 26),Z3769,(R (R Z7140 u44 44) u108 108),(R Z483 u26 26)⟩,⟨Z1366,(R (R (R Z4972 u26 26) u76 76) u90 90),Z1366,Z1366⟩,⟨(R Z2184 u108 108),(R (R (R Z5537 u26 26) u90 90) u96 96),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3008,Z6310,Z3008,Z3008⟩⟩,⟨⟨Z717,(R (R Z4112 u76 76) u120 120),Z7321,Z717⟩,⟨(R Z1525 u26 26),Z5125,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2386,(R (R Z5747 u96 96) u120 120),Z2386,Z2386⟩,⟨Z3197,Z6542,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,Z6710,(R u65 Z128 65)⟩,⟨Z980,Z4646,Z7701,Z980⟩,⟨Z1912,(R Z5283 u102 102),Z1912,Z1912⟩,⟨(R u49 Z2610 49),Z5990,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3647,(R Z6915 u82 82),(R u15 Z315 15)⟩,⟨(R u24 Z1130 24),(R Z4871 u102 102),Z7829,(R u24 Z1130 24)⟩,⟨(R u100 Z2074 100),(R (R (R Z5427 u26 26) u87 87) u90 90),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2804 u102 102),Z6163,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u79 Z551 79),Z3830,Z7169,(R u79 Z551 79)⟩,⟨Z1399,(R (R Z5011 u76 76) u96 96),Z1399,Z1399⟩,⟨(R Z2240 u108 108),(R (R Z5568 u26 26) u90 90),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),Z6406,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4212 u96 96),Z7380,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5167,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5801 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3218,Z6571,Z3218,Z3218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3250 127),Z6615,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),(R (R Z4374 u26 26) u90 90),(R (R Z7613 u44 44) u108 108),(R u15 Z768 15)⟩,⟨(R u100 Z1753 100),(R Z5197 u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2514 49),Z5827,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3465,Z6767,(R u1 Z200 1)⟩,⟨Z1023,(R (R Z4740 u76 76) u96 96),Z7744,Z1023⟩,⟨Z1939,(R Z5319 u87 87),Z1939,Z1939⟩,⟨(R u100 Z2681 100),(R Z6034 u82 82),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z390,Z3696,Z6999,Z390⟩,⟨(R u24 Z1200 24),(R (R Z4910 u76 76) u96 96),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2130,(R Z5487 u87 87),Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R Z6212 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z657 79),Z3880,(R Z7244 u82 82),(R u79 Z657 79)⟩,⟨Z1464,(R Z5062 u96 96),Z1464,Z1464⟩,⟨Z2349,Z5627,Z2349,Z2349⟩,⟨Z3112,Z6458,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3266 63),Z6662,(R u1 Z40 1)⟩,⟨(R Z889 u26 26),(R (R Z4420 u26 26) u90 90),Z7650,(R Z889 u26 26)⟩,⟨(R u100 Z1845 100),(R Z5220 u87 87),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2535 113),Z5852,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z244,Z3553,Z6842,Z244⟩,⟨(R u24 Z1077 24),(R Z4784 u87 87),Z7765,(R u24 Z1077 24)⟩,⟨Z2010,(R Z5360 u120 120),Z2010,Z2010⟩,⟨(R u113 Z2732 113),Z6072,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3745,Z7058,(R u65 Z440 65)⟩,⟨Z1280,(R (R (R Z4938 u26 26) u76 76) u90 90),Z1280,Z1280⟩,⟨(R Z2159 u44 44),(R (R Z5520 u26 26) u90 90),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2968,Z6244,Z2968,Z2968⟩⟩,⟨⟨Z703,Z4034,(R Z7275 u82 82),Z703⟩,⟨Z1499,(R (R Z5099 u87 87) u120 120),Z1499,Z1499⟩,⟨Z2366,(R Z5727 u96 96),Z2366,Z2366⟩,⟨(R u127 Z3162 127),Z6511,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3320,(R (R Z6684 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z966 u87 87),(R Z4600 u102 102),(R (R Z7681 u44 44) u108 108),(R Z966 u87 87)⟩,⟨Z1873,(R (R Z5259 u96 96) u102 102),Z1873,Z1873⟩,⟨(R u113 Z2568 113),(R (R Z5934 u44 44) u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z285,Z3618,(R (R Z6876 u44 44) u108 108),Z285⟩,⟨Z1094,(R (R Z4822 u26 26) u90 90),(R (R Z7808 u44 44) u108 108),Z1094⟩,⟨Z2040,Z5404,Z2040,Z2040⟩,⟨Z2773,Z6118,Z2773,Z2773⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3793,(R (R Z7153 u44 44) u108 108),(R (R Z506 u76 76) u90 90)⟩,⟨Z1375,(R (R (R Z4977 u26 26) u76 76) u90 90),Z1375,Z1375⟩,⟨(R Z2188 u108 108),(R (R (R Z5541 u26 26) u90 90) u96 96),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3015 u90 90),Z6326,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z721,Z4123,Z7340,Z721⟩,⟨Z1536,(R Z5144 u96 96),Z1536,Z1536⟩,⟨(R Z2395 u102 102),(R (R Z5751 u96 96) u120 120),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3201,(R (R Z6551 u44 44) u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z6721,Z141⟩,⟨Z984,Z4680,Z7710,Z984⟩,⟨(R Z1922 u102 102),(R Z5295 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2624 113),Z6006,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3663,Z6968,(R u79 Z331 79)⟩,⟨(R u24 Z1183 24),Z4878,(R (R Z7833 u44 44) u108 108),(R u24 Z1183 24)⟩,⟨Z2086,(R (R Z5434 u87 87) u102 102),Z2086,Z2086⟩,⟨(R u63 Z2814 63),(R Z6176 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z562 u76 76),Z3848,(R Z7181 u82 82),(R Z562 u76 76)⟩,⟨Z1403,(R (R Z5025 u76 76) u102 102),Z1403,Z1403⟩,⟨Z2301,(R (R Z5573 u26 26) u90 90),Z2301,Z2301⟩,⟨(R u127 Z3063 127),Z6414,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4258 u26 26) u90 90),(R (R Z7390 u44 44) u108 108),(R u79 Z749 79)⟩,⟨Z1659,Z5172,Z1659,Z1659⟩,⟨(R Z2475 u44 44),(R Z5805 u102 102),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3222,Z6580,Z3222,Z3222⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3227,Z6587,(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R Z4278 u102 102),(R (R Z7439 u44 44) u108 108),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5178,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2494,(R (R Z5811 u102 102) u120 120),Z2494,Z2494⟩⟩,⟨⟨(R Z167 u36 36),Z3432,Z6742,(R Z167 u36 36)⟩,⟨(R u24 Z989 24),(R Z4700 u120 120),Z7717,(R u24 Z989 24)⟩,⟨Z1928,(R Z5307 u120 120),Z1928,Z1928⟩,⟨(R u113 Z2636 113),(R (R Z6012 u44 44) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z353,Z3671,(R (R Z6977 u44 44) u108 108),Z353⟩,⟨(R u24 Z1189 24),Z4890,(R (R Z7844 u44 44) u108 108),(R u24 Z1189 24)⟩,⟨Z2108,(R (R Z5458 u87 87) u96 96),Z2108,Z2108⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6192 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨(R Z588 u44 44),Z3861,(R Z7200 u82 82),(R Z588 u44 44)⟩,⟨Z1414,(R Z5032 u76 76),Z1414,Z1414⟩,⟨Z2328,(R (R (R Z5581 u26 26) u90 90) u120 120),Z2328,Z2328⟩,⟨Z3086,Z6426,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3255 127),Z6624,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4388 u26 26) u90 90) u102 102),Z7635,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1786 u36 36),Z5204,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2524 49),Z5833,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3493,Z6818,(R u1 Z212 1)⟩,⟨Z1046,(R Z4757 u96 96),Z7752,Z1046⟩,⟨Z1944,(R (R (R Z5329 u26 26) u90 90) u96 96),Z1944,Z1944⟩,⟨(R u100 Z2689 100),Z6044,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z401,Z3704,Z7014,Z401⟩,⟨Z1235,(R Z4919 u76 76),Z1235,Z1235⟩,⟨Z2136,(R (R Z5496 u87 87) u120 120),Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R Z6218 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z671,Z3886,(R (R (R Z7252 u44 44) u82 82) u108 108),Z671⟩,⟨Z1480,Z5068,Z1480,Z1480⟩,⟨Z2355,(R (R Z5660 u96 96) u120 120),Z2355,Z2355⟩,⟨(R Z3121 u108 108),(R (R Z6474 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3271 63),Z6670,(R u1 Z45 1)⟩,⟨Z934,(R Z4502 u120 120),Z7665,Z934⟩,⟨(R u100 Z1854 100),(R (R (R Z5226 u26 26) u90 90) u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2541,(R Z5860 u120 120),Z2541,Z2541⟩⟩,⟨⟨Z267,Z3575,(R (R Z6858 u44 44) u108 108),Z267⟩,⟨Z1082,(R (R (R Z4799 u26 26) u87 87) u90 90),Z7780,Z1082⟩,⟨Z2024,(R (R Z5370 u96 96) u120 120),Z2024,Z2024⟩,⟨(R u113 Z2744 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3760,(R (R Z7123 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1287,(R (R (R Z4957 u76 76) u87 87) u102 102),Z1287,Z1287⟩,⟨Z2171,(R (R Z5528 u26 26) u90 90),Z2171,Z2171⟩,⟨(R Z2990 u26 26),Z6272,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z709,(R (R Z4078 u76 76) u96 96),(R (R (R Z7285 u44 44) u82 82) u108 108),Z709⟩,⟨Z1508,(R (R Z5108 u26 26) u90 90),Z1508,Z1508⟩,⟨Z2374,(R Z5732 u96 96),Z2374,Z2374⟩,⟨Z3175,Z6522,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3327,Z6691,(R u1 Z104 1)⟩,⟨Z972,(R (R Z4610 u102 102) u120 120),Z7690,Z972⟩,⟨Z1885,(R (R Z5265 u96 96) u120 120),Z1885,Z1885⟩,⟨(R u113 Z2575 113),Z5958,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3635,(R (R Z6896 u44 44) u108 108),(R Z296 u102 102)⟩,⟨Z1122,(R Z4853 u96 96),Z7815,Z1122⟩,⟨(R Z2051 u36 36),Z5414,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2779,Z6146,Z2779,Z2779⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3800,Z7159,(R (R Z511 u76 76) u90 90)⟩,⟨Z1387,(R Z4989 u76 76),Z1387,Z1387⟩,⟨(R Z2214 u44 44),(R (R (R (R Z5556 u26 26) u90 90) u102 102) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),Z6334,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4146 u96 96),Z7356,(R u15 Z732 15)⟩,⟨(R Z1550 u96 96),(R Z5158 u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2400 u102 102),(R (R Z5793 u102 102) u120 120),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3211,Z6558,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3235 63),Z6596,(R u1 Z9 1)⟩,⟨(R u15 Z761 15),(R Z4302 u120 120),(R (R Z7469 u44 44) u108 108),(R u15 Z761 15)⟩,⟨Z1712,(R Z5184 u120 120),Z1712,Z1712⟩,⟨(R Z2502 u108 108),Z5817,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z179,Z3439,(R Z6748 u82 82),Z179⟩,⟨Z1006,Z4720,(R (R Z7726 u44 44) u108 108),Z1006⟩,⟨Z1932,(R Z5311 u120 120),Z1932,Z1932⟩,⟨Z2665,Z6022,Z2665,Z2665⟩⟩,⟨⟨(R u24 Z369 24),Z3684,Z6984,(R u24 Z369 24)⟩,⟨(R u24 Z1193 24),Z4894,(R (R Z7848 u44 44) u108 108),(R u24 Z1193 24)⟩,⟨Z2115,(R (R Z5463 u87 87) u96 96),Z2115,Z2115⟩,⟨(R u24 Z2872 24),(R Z6200 u82 82),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z633 15),Z3866,(R Z7228 u82 82),(R u15 Z633 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z5043 u76 76),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2339,(R Z5589 u102 102),Z2339,Z2339⟩,⟨(R Z3096 u44 44),Z6434,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3259 127),(R (R Z6635 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4400 u26 26) u90 90),Z7639,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1796 100),(R Z5210 u87 87),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2528 113),(R Z5840 u120 120),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3500,Z6825,(R u65 Z226 65)⟩,⟨Z1059,(R Z4769 u87 87),Z7758,Z1059⟩,⟨Z1990,(R (R Z5335 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u49 Z2706 49),Z6060,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3719,(R (R Z7027 u44 44) u108 108),(R Z405 u88 88)⟩,⟨Z1254,(R Z4924 u76 76),Z1254,Z1254⟩,⟨Z2144,(R (R Z5507 u87 87) u120 120),Z2144,Z2144⟩,⟨(R u113 Z2952 113),(R Z6223 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z689,(R (R Z3994 u26 26) u90 90),(R (R (R Z7260 u44 44) u82 82) u108 108),Z689⟩,⟨Z1490,(R Z5073 u87 87),Z1490,Z1490⟩,⟨Z2359,(R (R Z5719 u96 96) u102 102),Z2359,Z2359⟩,⟨(R u63 Z3127 63),Z6486,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3291 127),(R (R Z6676 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z939,(R Z4522 u96 96),Z7670,Z939⟩,⟨(R u100 Z1863 100),(R (R Z5231 u26 26) u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2545 49),Z5864,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z271,Z3596,Z6866,Z271⟩,⟨Z1086,(R Z4809 u87 87),(R (R Z7788 u44 44) u108 108),Z1086⟩,⟨Z2029,(R Z5383 u102 102),Z2029,Z2029⟩,⟨Z2755,Z6096,Z2755,Z2755⟩⟩,⟨⟨Z463,Z3764,Z7133,Z463⟩,⟨Z1355,(R (R (R (R Z4968 u26 26) u76 76) u90 90) u96 96),Z1355,Z1355⟩,⟨Z2181,(R (R (R Z5534 u26 26) u90 90) u96 96),Z2181,Z2181⟩,⟨Z3002,Z6280,Z3002,Z3002⟩⟩,⟨⟨Z714,(R Z4104 u76 76),(R Z7290 u82 82),Z714⟩,⟨Z1515,(R (R (R Z5112 u26 26) u90 90) u120 120),Z1515,Z1515⟩,⟨Z2380,(R Z5738 u96 96),Z2380,Z2380⟩,⟨Z3194,Z6538,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3351,Z6700,(R u65 Z118 65)⟩,⟨(R u24 Z977 24),Z4622,Z7696,(R u24 Z977 24)⟩,⟨Z1896,(R Z5278 u102 102),Z1896,Z1896⟩,⟨(R u49 Z2598 49),Z5970,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z300,Z3642,(R Z6909 u82 82),Z300⟩,⟨(R Z1126 u88 88),(R Z4858 u96 96),(R (R Z7825 u44 44) u108 108),(R Z1126 u88 88)⟩,⟨(R u100 Z2061 100),(R (R (R (R Z5422 u26 26) u87 87) u90 90) u102 102),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2801 u120 120),(R (R Z6152 u44 44) u108 108),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u15 Z525 15),Z3817,(R (R Z7165 u44 44) u108 108),(R u15 Z525 15)⟩,⟨Z1392,(R (R Z5008 u76 76) u96 96),Z1392,Z1392⟩,⟨(R Z2236 u108 108),(R (R Z5562 u26 26) u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3049 127),Z6344,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4194 u87 87),Z7361,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5162 u102 102) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5797 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,Z6566,Z3215,Z3215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3247 63),(R (R Z6610 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z765 15),(R (R Z4328 u87 87) u96 96),(R (R Z7592 u44 44) u108 108),(R u15 Z765 15)⟩,⟨(R Z1736 u36 36),(R Z5190 u120 120),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2509 49),Z5824,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3458,(R (R (R Z6759 u44 44) u82 82) u108 108),(R Z188 u76 76)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4734 u76 76),(R (R Z7736 u44 44) u108 108),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1936,(R Z5315 u87 87),Z1936,Z1936⟩,⟨(R Z2671 u36 36),Z6030,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨Z380,Z3690,Z6994,Z380⟩,⟨(R u24 Z1197 24),(R Z4902 u120 120),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2122,(R Z5481 u87 87),Z2122,Z2122⟩,⟨(R u24 Z2878 24),(R Z6206 u82 82),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z647 79),Z3876,(R Z7235 u82 82),(R u79 Z647 79)⟩,⟨Z1447,(R (R Z5054 u76 76) u120 120),Z1447,Z1447⟩,⟨Z2345,(R Z5606 u96 96),Z2345,Z2345⟩,⟨Z3106,Z6446,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3263 127),(R (R Z6655 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z886 u26 26),(R (R Z4408 u26 26) u90 90),(R (R Z7647 u44 44) u108 108),(R Z886 u26 26)⟩,⟨(R u100 Z1800 100),(R Z5215 u87 87),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2532 113),(R Z5847 u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3524,Z6835,(R u65 Z237 65)⟩,⟨Z1074,Z4780,(R (R Z7762 u44 44) u108 108),Z1074⟩,⟨Z2006,(R Z5341 u96 96),Z2006,Z2006⟩,⟨(R u49 Z2719 49),Z6068,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3737,Z7032,(R u1 Z426 1)⟩,⟨Z1273,(R Z4935 u76 76),Z1273,Z1273⟩,⟨Z2154,(R (R Z5517 u26 26) u90 90),Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R Z6230 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z694,(R Z4016 u102 102),(R Z7270 u82 82),Z694⟩,⟨Z1495,(R Z5085 u120 120),Z1495,Z1495⟩,⟨Z2363,(R (R Z5724 u96 96) u102 102),Z2363,Z2363⟩,⟨(R u127 Z3152 127),Z6496,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z88,Z3317,(R (R Z6680 u44 44) u108 108),Z88⟩,⟨Z952,(R (R Z4544 u96 96) u120 120),(R (R Z7678 u44 44) u108 108),Z952⟩,⟨(R (R u100 Z1869 100) u108 108),Z5245,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u49 Z2549 49),(R Z5886 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z276,Z3614,Z6873,Z276⟩,⟨(R u24 Z1090 24),(R (R (R Z4815 u26 26) u90 90) u96 96),Z7799,(R u24 Z1090 24)⟩,⟨Z2034,(R (R Z5387 u102 102) u120 120),Z2034,Z2034⟩,⟨Z2767,(R Z6103 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R Z484 u26 26),Z3771,(R (R Z7147 u44 44) u108 108),(R Z484 u26 26)⟩,⟨Z1369,(R (R (R Z4973 u26 26) u76 76) u90 90),Z1369,Z1369⟩,⟨(R Z2185 u108 108),(R (R (R Z5538 u26 26) u90 90) u96 96),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3012,Z6312,Z3012,Z3012⟩⟩,⟨⟨Z718,(R Z4120 u76 76),Z7333,Z718⟩,⟨(R Z1526 u26 26),(R Z5135 u120 120),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨Z2387,(R Z5748 u96 96),Z2387,Z2387⟩,⟨Z3198,Z6546,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3372,Z6712,(R u65 Z129 65)⟩,⟨(R u24 Z981 24),Z4658,Z7705,(R u24 Z981 24)⟩,⟨(R Z1918 u102 102),(R Z5284 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2621 113),Z5994,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3649,Z6922,(R u15 Z318 15)⟩,⟨(R u24 Z1132 24),(R (R Z4873 u102 102) u120 120),Z7830,(R u24 Z1132 24)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R (R (R Z5428 u26 26) u87 87) u90 90) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6164,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z555 79),Z3831,Z7170,(R u79 Z555 79)⟩,⟨Z1400,(R (R Z5021 u76 76) u102 102),Z1400,Z1400⟩,⟨Z2241,(R (R (R Z5569 u26 26) u90 90) u120 120),Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z6408,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4238,Z7381,(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5168,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5802 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3219,Z6572,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3251 127),Z6616,(R u65 Z24 65)⟩,⟨(R u79 Z786 79),(R (R Z4376 u26 26) u90 90),Z7614,(R u79 Z786 79)⟩,⟨(R Z1763 u102 102),Z5200,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2515 49),Z5828,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3467,Z6768,(R u1 Z201 1)⟩,⟨Z1025,(R Z4745 u76 76),Z7745,Z1025⟩,⟨Z1940,(R Z5323 u87 87),Z1940,Z1940⟩,⟨Z2682,(R Z6035 u82 82),Z2682,Z2682⟩⟩,⟨⟨Z392,Z3697,(R (R Z7004 u44 44) u108 108),Z392⟩,⟨(R u24 Z1201 24),(R Z4913 u76 76),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2131,(R Z5489 u87 87),Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R (R (R Z6213 u44 44) u82 82) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z658 79),Z3881,(R Z7245 u82 82),(R u79 Z658 79)⟩,⟨Z1465,(R Z5064 u102 102),Z1465,Z1465⟩,⟨Z2350,Z5643,Z2350,Z2350⟩,⟨Z3115,Z6466,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3267 63),Z6663,(R u1 Z41 1)⟩,⟨Z917,(R Z4426 u96 96),(R (R Z7655 u44 44) u108 108),Z917⟩,⟨(R u100 Z1847 100),(R Z5221 u87 87),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2536 113),Z5853,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z247,Z3555,(R (R Z6843 u44 44) u108 108),Z247⟩,⟨(R u24 Z1078 24),(R Z4788 u96 96),Z7767,(R u24 Z1078 24)⟩,⟨Z2015,(R Z5365 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2733 113),Z6079,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3746,Z7062,(R u65 Z441 65)⟩,⟨(R Z1282 u90 90),(R (R Z4941 u76 76) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2167,(R (R (R Z5521 u26 26) u90 90) u96 96),Z2167,Z2167⟩,⟨Z2977,Z6247,Z2977,Z2977⟩⟩,⟨⟨Z705,(R Z4040 u120 120),(R Z7276 u82 82),Z705⟩,⟨Z1500,(R (R Z5103 u26 26) u90 90),Z1500,Z1500⟩,⟨Z2367,(R Z5728 u96 96),Z2367,Z2367⟩,⟨(R u127 Z3163 127),Z6512,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3322,(R (R Z6686 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z967,(R Z4602 u102 102),Z7682,Z967⟩,⟨Z1874,(R Z5260 u96 96),Z1874,Z1874⟩,⟨(R u113 Z2569 113),(R (R Z5935 u44 44) u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z287,Z3619,(R (R Z6877 u44 44) u108 108),Z287⟩,⟨Z1095,(R (R (R Z4823 u26 26) u90 90) u120 120),(R (R Z7809 u44 44) u108 108),Z1095⟩,⟨Z2044,(R Z5405 u120 120),Z2044,Z2044⟩,⟨Z2775,Z6130,Z2775,Z2775⟩⟩,⟨⟨(R Z507 u76 76),Z3794,Z7154,(R Z507 u76 76)⟩,⟨Z1376,(R (R Z4980 u76 76) u96 96),Z1376,Z1376⟩,⟨Z2189,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2189,Z2189⟩,⟨(R Z3016 u90 90),Z6328,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z722,Z4126,(R (R Z7348 u44 44) u108 108),Z722⟩,⟨Z1546,(R (R Z5145 u96 96) u120 120),Z1546,Z1546⟩,⟨(R Z2396 u102 102),(R Z5789 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3203,(R (R Z6552 u44 44) u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z162,Z3395,(R (R Z6726 u44 44) u108 108),Z162⟩,⟨Z985,(R Z4682 u120 120),(R (R Z7713 u44 44) u108 108),Z985⟩,⟨Z1923,Z5298,Z1923,Z1923⟩,⟨(R u113 Z2632 113),Z6007,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3665,Z6969,(R u79 Z335 79)⟩,⟨(R u24 Z1184 24),Z4881,(R (R Z7834 u44 44) u108 108),(R u24 Z1184 24)⟩,⟨Z2096,(R (R Z5445 u87 87) u102 102),Z2096,Z2096⟩,⟨(R u63 Z2815 63),(R Z6182 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z567,Z3849,(R (R (R Z7183 u44 44) u82 82) u108 108),Z567⟩,⟨Z1404,(R (R (R Z5026 u76 76) u102 102) u120 120),Z1404,Z1404⟩,⟨Z2318,(R (R (R Z5574 u26 26) u90 90) u120 120),Z2318,Z2318⟩,⟨Z3068,Z6416,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4259 u26 26) u90 90),(R (R Z7391 u44 44) u108 108),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5173,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2476 u44 44),(R Z5806 u102 102),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3223,(R (R Z6582 u44 44) u108 108),Z3223,Z3223⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3228,Z6588,(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R Z4280 u102 102),Z7442,(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5179,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2495,(R Z5813 u102 102),Z2495,Z2495⟩⟩,⟨⟨Z173,Z3433,(R (R Z6743 u44 44) u108 108),Z173⟩,⟨Z990,(R Z4710 u120 120),(R (R Z7723 u44 44) u108 108),Z990⟩,⟨Z1929,Z5308,Z1929,Z1929⟩,⟨Z2645,Z6014,Z2645,Z2645⟩⟩,⟨⟨(R u24 Z359 24),Z3679,Z6978,(R u24 Z359 24)⟩,⟨(R u24 Z1190 24),(R Z4891 u120 120),(R (R Z7845 u44 44) u108 108),(R u24 Z1190 24)⟩,⟨Z2110,(R (R Z5460 u87 87) u96 96),Z2110,Z2110⟩,⟨(R u24 Z2863 24),(R Z6194 u82 82),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z590 u44 44),Z3862,(R Z7220 u82 82),(R Z590 u44 44)⟩,⟨Z1429,(R (R Z5033 u76 76) u120 120),Z1429,Z1429⟩,⟨Z2329,(R (R Z5583 u26 26) u90 90),Z2329,Z2329⟩,⟨(R Z3092 u44 44),Z6428,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3256 127),Z6626,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4392 u26 26) u90 90),Z7636,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5205 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2525 113),(R Z5835 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3495,Z6819,(R u1 Z213 1)⟩,⟨Z1048,Z4760,Z7753,Z1048⟩,⟨Z1950,(R (R (R Z5331 u26 26) u90 90) u102 102),Z1950,Z1950⟩,⟨(R u100 Z2693 100),Z6050,(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z402 u88 88),Z3706,(R (R Z7017 u44 44) u108 108),(R Z402 u88 88)⟩,⟨Z1247,(R Z4921 u76 76),Z1247,Z1247⟩,⟨Z2141,(R Z5499 u87 87),Z2141,Z2141⟩,⟨(R u113 Z2943 113),(R Z6219 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z676,Z3978,(R Z7253 u82 82),Z676⟩,⟨Z1481,Z5069,Z1481,Z1481⟩,⟨Z2356,Z5688,Z2356,Z2356⟩,⟨(R Z3122 u108 108),(R (R Z6475 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3272 63),Z6672,(R u65 Z62 65)⟩,⟨Z935,(R Z4504 u120 120),Z7667,Z935⟩,⟨(R u100 Z1856 100),(R (R Z5227 u26 26) u90 90),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2542 49),(R Z5861 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z268,Z3578,Z6861,Z268⟩,⟨Z1083,(R (R Z4802 u87 87) u96 96),Z7781,Z1083⟩,⟨Z2025,(R Z5371 u96 96),Z2025,Z2025⟩,⟨(R u113 Z2745 113),Z6090,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3761,Z7129,(R u65 Z452 65)⟩,⟨Z1341,(R (R (R Z4963 u76 76) u87 87) u120 120),Z1341,Z1341⟩,⟨Z2172,(R (R (R Z5529 u26 26) u90 90) u120 120),Z2172,Z2172⟩,⟨Z2992,(R (R Z6274 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z711,(R (R Z4086 u76 76) u102 102),(R (R (R Z7286 u44 44) u82 82) u108 108),Z711⟩,⟨Z1509,(R (R Z5109 u26 26) u90 90),Z1509,Z1509⟩,⟨Z2375,(R Z5733 u96 96),Z2375,Z2375⟩,⟨Z3177,Z6534,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3328,Z6694,(R u65 Z115 65)⟩,⟨Z973,(R (R Z4611 u102 102) u120 120),(R (R Z7692 u44 44) u108 108),Z973⟩,⟨Z1892,(R Z5266 u96 96),Z1892,Z1892⟩,⟨(R Z2593 u82 82),Z5959,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R Z297 u102 102),Z3637,Z6897,(R Z297 u102 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4855 u96 96),(R (R Z7818 u44 44) u108 108),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2052 u36 36),(R (R (R Z5418 u26 26) u87 87) u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2788,Z6147,Z2788,Z2788⟩⟩,⟨⟨(R u15 Z517 15),Z3810,Z7162,(R u15 Z517 15)⟩,⟨Z1388,(R (R (R Z5003 u76 76) u96 96) u102 102),Z1388,Z1388⟩,⟨Z2229,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2229,Z2229⟩,⟨(R u63 Z3035 63),Z6338,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4158,(R (R Z7357 u44 44) u108 108),(R u15 Z734 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5159 u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2401,(R Z5794 u102 102),Z2401,Z2401⟩,⟨Z3212,Z6562,Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3237 63),Z6598,(R u1 Z12 1)⟩,⟨(R u15 Z762 15),(R Z4303 u120 120),(R (R Z7481 u44 44) u108 108),(R u15 Z762 15)⟩,⟨(R Z1733 u36 36),Z5186,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2503 u108 108),Z5818,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u100 Z180 100),Z3451,(R Z6752 u82 82),(R u100 Z180 100)⟩,⟨Z1016,(R Z4724 u120 120),Z7727,Z1016⟩,⟨Z1933,Z5312,Z1933,Z1933⟩,⟨(R Z2668 u36 36),Z6023,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u24 Z370 24),Z3686,(R (R Z6987 u44 44) u108 108),(R u24 Z370 24)⟩,⟨(R u24 Z1194 24),(R Z4898 u120 120),Z7849,(R u24 Z1194 24)⟩,⟨Z2116,(R (R Z5474 u87 87) u102 102),Z2116,Z2116⟩,⟨(R u24 Z2874 24),(R Z6202 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u15 Z634 15),Z3868,(R Z7231 u82 82),(R u15 Z634 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5044 u76 76) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2342,(R (R Z5599 u96 96) u102 102),Z2342,Z2342⟩,⟨(R Z3097 u44 44),Z6438,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3260 127),(R (R Z6636 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4402 u26 26) u90 90),Z7640,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1797 100),(R (R Z5211 u87 87) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2529 113),Z5842,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,Z6826,(R u65 Z227 65)⟩,⟨(R Z1070 u87 87),(R Z4773 u96 96),(R (R Z7759 u44 44) u108 108),(R Z1070 u87 87)⟩,⟨Z2001,(R (R Z5336 u26 26) u90 90),Z2001,Z2001⟩,⟨(R u49 Z2707 49),Z6062,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z406,Z3722,(R (R Z7028 u44 44) u108 108),Z406⟩,⟨(R Z1257 u26 26),(R (R Z4926 u76 76) u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2145,(R (R (R Z5510 u26 26) u90 90) u96 96),Z2145,Z2145⟩,⟨(R u113 Z2953 113),(R Z6226 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z690,(R (R Z3996 u26 26) u90 90),(R Z7265 u82 82),Z690⟩,⟨Z1492,(R (R Z5074 u26 26) u90 90),Z1492,Z1492⟩,⟨Z2360,(R (R Z5721 u96 96) u102 102),Z2360,Z2360⟩,⟨(R u63 Z3128 63),Z6487,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3293 127),(R (R Z6677 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z940,(R Z4530 u96 96),Z7671,Z940⟩,⟨(R (R u100 Z1865 100) u108 108),(R (R (R Z5232 u26 26) u90 90) u120 120),(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u49 Z2546 49),Z5865,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z272,Z3602,Z6867,Z272⟩,⟨(R u24 Z1087 24),(R (R Z4810 u87 87) u120 120),(R (R Z7789 u44 44) u108 108),(R u24 Z1087 24)⟩,⟨Z2030,(R Z5384 u102 102),Z2030,Z2030⟩,⟨Z2756,Z6098,Z2756,Z2756⟩⟩,⟨⟨Z472,Z3765,Z7135,Z472⟩,⟨Z1356,(R (R (R (R Z4970 u26 26) u76 76) u90 90) u102 102),Z1356,Z1356⟩,⟨Z2182,(R (R (R Z5535 u26 26) u90 90) u96 96),Z2182,Z2182⟩,⟨Z3003,Z6298,Z3003,Z3003⟩⟩,⟨⟨Z715,(R Z4106 u76 76),(R Z7291 u82 82),Z715⟩,⟨Z1516,(R (R Z5114 u26 26) u90 90),Z1516,Z1516⟩,⟨Z2381,(R Z5739 u96 96),Z2381,Z2381⟩,⟨Z3195,Z6539,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3352,Z6703,(R u65 Z126 65)⟩,⟨Z978,Z4626,Z7698,Z978⟩,⟨Z1897,(R Z5281 u102 102),Z1897,Z1897⟩,⟨(R u49 Z2607 49),Z5978,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3644,(R (R (R Z6912 u44 44) u82 82) u108 108),(R u15 Z308 15)⟩,⟨(R Z1127 u82 82),(R Z4868 u102 102),(R (R Z7826 u44 44) u108 108),(R Z1127 u82 82)⟩,⟨(R u100 Z2063 100),(R (R (R Z5424 u26 26) u87 87) u90 90),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6158,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u15 Z531 15),Z3823,(R (R Z7166 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1393,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1393,Z1393⟩,⟨(R Z2237 u108 108),(R (R (R Z5563 u26 26) u90 90) u120 120),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3050 127),Z6346,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4196 u87 87),Z7370,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5164 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5798 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3216,Z6568,Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3248 127),(R (R Z6611 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4354 u87 87),Z7595,(R u15 Z766 15)⟩,⟨Z1737,(R Z5193 u87 87),Z1737,Z1737⟩,⟨(R u49 Z2510 49),(R Z5825 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z194,Z3460,(R Z6760 u82 82),Z194⟩,⟨(R Z1021 u88 88),(R (R Z4736 u76 76) u87 87),Z7741,(R Z1021 u88 88)⟩,⟨Z1937,(R (R Z5316 u87 87) u96 96),Z1937,Z1937⟩,⟨(R Z2672 u36 36),Z6031,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨Z383,Z3691,(R (R Z6996 u44 44) u108 108),Z383⟩,⟨(R u24 Z1198 24),(R Z4904 u76 76),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2125,(R Z5483 u87 87),Z2125,Z2125⟩,⟨Z2880,(R Z6210 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R u79 Z648 79),Z3878,(R Z7241 u82 82),(R u79 Z648 79)⟩,⟨Z1452,(R Z5058 u87 87),Z1452,Z1452⟩,⟨Z2347,(R Z5620 u102 102),Z2347,Z2347⟩,⟨Z3108,Z6450,Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3264,(R (R Z6656 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z887,(R (R (R Z4410 u26 26) u90 90) u120 120),Z7648,Z887⟩,⟨Z1808,(R Z5218 u87 87),Z1808,Z1808⟩,⟨(R u113 Z2533 113),Z5848,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3525,Z6836,(R u65 Z238 65)⟩,⟨(R Z1075 u87 87),(R Z4781 u120 120),Z7763,(R Z1075 u87 87)⟩,⟨Z2007,(R Z5349 u120 120),Z2007,Z2007⟩,⟨(R u113 Z2727 113),Z6070,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R (R (R Z7048 u44 44) u82 82) u108 108),(R u65 Z434 65)⟩,⟨Z1274,(R Z4936 u76 76),Z1274,Z1274⟩,⟨Z2155,(R (R (R Z5518 u26 26) u90 90) u120 120),Z2155,Z2155⟩,⟨Z2961,(R Z6232 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z695,Z4022,(R (R (R Z7273 u44 44) u82 82) u108 108),Z695⟩,⟨Z1496,(R (R (R Z5088 u26 26) u87 87) u90 90),Z1496,Z1496⟩,⟨Z2364,(R Z5725 u96 96),Z2364,Z2364⟩,⟨(R u127 Z3153 127),Z6498,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3318,(R (R Z6682 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R Z964 u87 87),(R Z4550 u96 96),(R (R Z7679 u44 44) u108 108),(R Z964 u87 87)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5247 u96 96),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u49 Z2550 49),(R Z5887 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z281,Z3615,(R (R Z6874 u44 44) u108 108),Z281⟩,⟨(R u24 Z1092 24),(R (R (R Z4817 u26 26) u90 90) u102 102),Z7801,(R u24 Z1092 24)⟩,⟨Z2038,(R Z5394 u120 120),Z2038,Z2038⟩,⟨Z2768,Z6108,Z2768,Z2768⟩⟩,⟨⟨Z492,Z3773,Z7148,Z492⟩,⟨Z1370,(R (R (R Z4975 u26 26) u76 76) u90 90),Z1370,Z1370⟩,⟨(R Z2186 u108 108),(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3013 u90 90),Z6314,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z719,Z4121,Z7336,Z719⟩,⟨Z1534,(R (R Z5139 u96 96) u102 102),Z1534,Z1534⟩,⟨Z2390,(R Z5749 u96 96),Z2390,Z2390⟩,⟨Z3199,Z6548,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3375,Z6713,(R u65 Z130 65)⟩,⟨(R u24 Z982 24),(R Z4664 u120 120),(R (R Z7707 u44 44) u108 108),(R u24 Z982 24)⟩,⟨(R Z1919 u102 102),Z5288,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2622 113),Z5998,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3651,Z6935,(R u15 Z320 15)⟩,⟨Z1141,Z4876,Z7831,Z1141⟩,⟨Z2083,(R (R (R Z5429 u26 26) u87 87) u90 90),Z2083,Z2083⟩,⟨(R u63 Z2808 63),Z6166,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3842,(R Z7176 u82 82),(R u79 Z556 79)⟩,⟨Z1401,(R (R Z5023 u76 76) u102 102),Z1401,Z1401⟩,⟨Z2295,(R (R Z5571 u26 26) u90 90),Z2295,Z2295⟩,⟨(R u127 Z3061 127),Z6410,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4242 u120 120),Z7387,(R u79 Z747 79)⟩,⟨(R u24 Z1617 24),(R Z5169 u120 120),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5803 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,Z6578,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3252 127),Z6619,(R u65 Z25 65)⟩,⟨(R u79 Z788 79),(R (R (R Z4378 u26 26) u90 90) u96 96),(R (R Z7624 u44 44) u108 108),(R u79 Z788 79)⟩,⟨Z1765,Z5201,Z1765,Z1765⟩,⟨(R u49 Z2518 49),(R Z5829 u120 120),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3488,Z6772,(R u1 Z206 1)⟩,⟨Z1038,(R (R Z4748 u76 76) u120 120),Z7746,Z1038⟩,⟨Z1941,(R (R Z5324 u87 87) u120 120),Z1941,Z1941⟩,⟨(R u100 Z2683 100),(R Z6036 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z394,Z3699,Z7009,Z394⟩,⟨(R u24 Z1202 24),(R Z4915 u76 76),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2133,(R Z5490 u87 87),Z2133,Z2133⟩,⟨(R u49 Z2929 49),(R (R (R Z6214 u44 44) u82 82) u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z659 79),Z3883,(R Z7247 u82 82),(R u79 Z659 79)⟩,⟨Z1471,Z5065,Z1471,Z1471⟩,⟨Z2351,Z5648,Z2351,Z2351⟩,⟨(R Z3118 u108 108),Z6470,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 Z3268 63),Z6666,(R u1 Z42 1)⟩,⟨Z922,Z4454,Z7660,Z922⟩,⟨(R u100 Z1848 100),(R (R Z5222 u26 26) u90 90),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2537 113),(R Z5854 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z261,Z3560,Z6846,Z261⟩,⟨(R u24 Z1079 24),(R Z4790 u102 102),Z7768,(R u24 Z1079 24)⟩,⟨Z2016,(R Z5366 u96 96),Z2016,Z2016⟩,⟨(R u113 Z2738 113),Z6080,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,Z7067,(R u65 Z446 65)⟩,⟨(R Z1283 u90 90),(R (R Z4949 u76 76) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2168,(R (R (R Z5523 u26 26) u90 90) u102 102),Z2168,Z2168⟩,⟨Z2986,Z6256,Z2986,Z2986⟩⟩,⟨⟨Z706,Z4048,(R (R (R Z7278 u44 44) u82 82) u108 108),Z706⟩,⟨Z1502,(R (R (R Z5104 u26 26) u90 90) u96 96),Z1502,Z1502⟩,⟨Z2368,(R (R Z5729 u96 96) u120 120),Z2368,Z2368⟩,⟨(R u127 Z3164 127),(R (R Z6514 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3324,(R (R Z6687 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z969 u87 87),(R Z4604 u102 102),Z7683,(R Z969 u87 87)⟩,⟨Z1875,(R Z5261 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2570 113),Z5947,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z290,Z3620,Z6878,Z290⟩,⟨Z1110,(R Z4827 u96 96),(R (R Z7810 u44 44) u108 108),Z1110⟩,⟨Z2045,Z5408,Z2045,Z2045⟩,⟨Z2776,Z6136,Z2776,Z2776⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3795,Z7155,(R (R Z508 u76 76) u90 90)⟩,⟨Z1377,(R (R Z4982 u76 76) u102 102),Z1377,Z1377⟩,⟨Z2203,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2203,Z2203⟩,⟨(R Z3017 u90 90),(R (R Z6330 u44 44) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z723,(R (R Z4134 u26 26) u90 90),Z7350,Z723⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5146 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2397,(R Z5790 u102 102),Z2397,Z2397⟩,⟨Z3208,Z6554,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3417,Z6729,(R Z164 u36 36)⟩,⟨Z986,(R Z4684 u120 120),Z7714,Z986⟩,⟨Z1925,Z5299,Z1925,Z1925⟩,⟨(R u113 Z2633 113),Z6008,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3666,Z6972,(R u79 Z341 79)⟩,⟨(R u24 Z1185 24),Z4882,(R (R Z7836 u44 44) u108 108),(R u24 Z1185 24)⟩,⟨Z2104,(R Z5453 u87 87),Z2104,Z2104⟩,⟨(R u63 Z2826 63),(R Z6184 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z573,Z3854,(R Z7185 u82 82),Z573⟩,⟨Z1411,(R (R Z5027 u76 76) u102 102),Z1411,Z1411⟩,⟨Z2319,(R (R Z5576 u26 26) u90 90),Z2319,Z2319⟩,⟨Z3071,Z6418,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4260 u26 26) u90 90),Z7412,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5174,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2477 u44 44),(R Z5807 u102 102),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3224,(R (R Z6583 u44 44) u108 108),Z3224,Z3224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3229,Z6594,(R u1 Z6 1)⟩,⟨(R u15 Z759 15),Z4282,(R (R Z7448 u44 44) u108 108),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5180 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2496,(R (R Z5814 u102 102) u120 120),Z2496,Z2496⟩⟩,⟨⟨(R u100 Z174 100),Z3434,Z6744,(R u100 Z174 100)⟩,⟨Z1004,(R Z4712 u120 120),(R (R Z7724 u44 44) u108 108),Z1004⟩,⟨Z1930,Z5309,Z1930,Z1930⟩,⟨Z2647,Z6015,Z2647,Z2647⟩⟩,⟨⟨(R u24 Z365 24),Z3680,Z6980,(R u24 Z365 24)⟩,⟨(R u24 Z1191 24),Z4892,(R (R Z7846 u44 44) u108 108),(R u24 Z1191 24)⟩,⟨Z2112,(R (R (R Z5461 u87 87) u96 96) u120 120),Z2112,Z2112⟩,⟨(R u24 Z2866 24),(R Z6196 u82 82),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u15 Z621 15),Z3863,(R (R (R Z7222 u44 44) u82 82) u108 108),(R u15 Z621 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5036 u76 76),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2330,(R (R (R Z5584 u26 26) u90 90) u120 120),Z2330,Z2330⟩,⟨(R Z3094 u44 44),(R (R Z6430 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3257 127),Z6628,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4395 u26 26) u90 90),Z7637,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1788 u36 36),Z5206,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2526 113),(R Z5836 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3496,Z6822,(R u65 Z221 65)⟩,⟨Z1057,Z4762,(R (R Z7754 u44 44) u108 108),Z1057⟩,⟨Z1977,(R (R Z5332 u26 26) u90 90),Z1977,Z1977⟩,⟨(R Z2695 u120 120),Z6052,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z403 u88 88),Z3710,Z7020,(R Z403 u88 88)⟩,⟨Z1248,(R (R Z4922 u76 76) u87 87),Z1248,Z1248⟩,⟨Z2142,(R (R Z5503 u87 87) u120 120),Z2142,Z2142⟩,⟨(R u113 Z2946 113),(R Z6220 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z682,Z3986,(R Z7255 u82 82),Z682⟩,⟨Z1482,(R Z5070 u120 120),Z1482,Z1482⟩,⟨Z2357,(R (R Z5717 u96 96) u102 102),Z2357,Z2357⟩,⟨(R Z3123 u108 108),(R (R Z6476 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u63 Z3273 63),(R (R Z6674 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z936,Z4511,(R (R Z7668 u44 44) u108 108),Z936⟩,⟨(R u100 Z1857 100),(R (R Z5228 u26 26) u90 90),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2543 49),Z5862,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨Z269,Z3593,(R (R Z6864 u44 44) u108 108),Z269⟩,⟨Z1084,(R (R Z4804 u87 87) u102 102),(R (R Z7782 u44 44) u108 108),Z1084⟩,⟨Z2027,(R Z5372 u96 96),Z2027,Z2027⟩,⟨Z2750,Z6091,Z2750,Z2750⟩⟩,⟨⟨Z455,Z3762,Z7131,Z455⟩,⟨Z1343,(R (R (R Z4966 u26 26) u76 76) u90 90),Z1343,Z1343⟩,⟨Z2179,(R (R Z5531 u26 26) u90 90),Z2179,Z2179⟩,⟨Z2994,(R (R Z6275 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z712,(R (R Z4088 u76 76) u102 102),(R Z7287 u82 82),Z712⟩,⟨Z1510,(R (R Z5110 u26 26) u90 90),Z1510,Z1510⟩,⟨Z2377,(R Z5734 u96 96),Z2377,Z2377⟩,⟨Z3182,Z6535,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3331,Z6695,(R u65 Z116 65)⟩,⟨Z974,(R (R Z4612 u102 102) u120 120),Z7693,Z974⟩,⟨Z1893,(R Z5267 u96 96),Z1893,Z1893⟩,⟨Z2594,(R Z5962 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R Z298 u102 102),Z3639,(R Z6902 u82 82),(R Z298 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4856 u96 96) u120 120),(R (R Z7823 u44 44) u108 108),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2053 u36 36),(R (R (R Z5419 u26 26) u87 87) u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2797,(R (R Z6150 u44 44) u108 108),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z518 15),Z3813,(R (R Z7163 u44 44) u108 108),(R u15 Z518 15)⟩,⟨Z1389,(R (R Z5006 u76 76) u96 96),Z1389,Z1389⟩,⟨Z2230,(R (R Z5559 u26 26) u90 90),Z2230,Z2230⟩,⟨(R u63 Z3037 63),Z6342,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4178 u120 120),Z7358,(R u15 Z737 15)⟩,⟨Z1553,(R Z5160 u102 102),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5795 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3213,Z6563,Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3239 63),Z6607,(R u1 Z18 1)⟩,⟨(R u15 Z763 15),(R (R (R Z4314 u26 26) u87 87) u90 90),(R (R Z7482 u44 44) u108 108),(R u15 Z763 15)⟩,⟨(R Z1734 u36 36),(R Z5187 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2504,(R Z5820 u120 120),Z2504,Z2504⟩⟩,⟨⟨(R u100 Z183 100),Z3452,(R Z6753 u82 82),(R u100 Z183 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4728 u120 120),Z7728,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1934,(R (R (R Z5313 u26 26) u87 87) u90 90),Z1934,Z1934⟩,⟨Z2669,Z6026,Z2669,Z2669⟩⟩,⟨⟨(R u24 Z372 24),Z3688,Z6990,(R u24 Z372 24)⟩,⟨(R u24 Z1195 24),Z4899,Z7852,(R u24 Z1195 24)⟩,⟨Z2119,(R (R Z5477 u87 87) u102 102),Z2119,Z2119⟩,⟨(R u24 Z2875 24),(R Z6203 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z645 79),Z3874,(R (R (R Z7233 u44 44) u82 82) u108 108),(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5051 u76 76) u120 120),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2343,(R Z5603 u96 96),Z2343,Z2343⟩,⟨Z3099,Z6442,Z3099,Z3099⟩⟩⟩,⟨⟨⟨Z35,(R u127 Z3261 127),Z6648,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4404 u26 26) u90 90),Z7644,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1798 100),(R (R Z5213 u87 87) u102 102),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2530 113),Z5843,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3517,Z6832,(R u65 Z232 65)⟩,⟨(R Z1071 u87 87),Z4777,(R (R Z7760 u44 44) u108 108),(R Z1071 u87 87)⟩,⟨Z2002,(R (R (R Z5337 u26 26) u90 90) u120 120),Z2002,Z2002⟩,⟨(R u49 Z2713 49),Z6063,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3733,(R (R Z7029 u44 44) u108 108),(R u1 Z414 1)⟩,⟨(R Z1259 u26 26),(R (R Z4928 u76 76) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2146,(R (R (R Z5512 u26 26) u90 90) u102 102),Z2146,Z2146⟩,⟨(R u113 Z2955 113),(R Z6227 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z691,Z4002,(R (R (R Z7267 u44 44) u82 82) u108 108),Z691⟩,⟨Z1493,(R Z5077 u96 96),Z1493,Z1493⟩,⟨Z2361,(R (R (R Z5722 u96 96) u102 102) u120 120),Z2361,Z2361⟩,⟨(R u63 Z3140 63),Z6490,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3296 127),(R (R Z6678 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z941,(R Z4538 u96 96),Z7672,Z941⟩,⟨(R (R u100 Z1866 100) u108 108),(R (R Z5234 u26 26) u90 90),(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u49 Z2547 49),(R Z5869 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z273,Z3604,Z6868,Z273⟩,⟨(R u24 Z1088 24),(R Z4811 u87 87),(R (R Z7790 u44 44) u108 108),(R u24 Z1088 24)⟩,⟨Z2032,(R Z5385 u102 102),Z2032,Z2032⟩,⟨Z2761,Z6100,Z2761,Z2761⟩⟩,⟨⟨(R Z480 u26 26),Z3767,Z7136,(R Z480 u26 26)⟩,⟨Z1364,(R (R (R Z4971 u26 26) u76 76) u90 90),Z1364,Z1364⟩,⟨(R Z2183 u108 108),(R (R (R Z5536 u26 26) u90 90) u96 96),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3005,Z6300,Z3005,Z3005⟩⟩,⟨⟨Z716,(R (R Z4110 u76 76) u120 120),(R Z7292 u82 82),Z716⟩,⟨Z1520,(R Z5116 u96 96),Z1520,Z1520⟩,⟨Z2384,(R (R Z5740 u96 96) u120 120),Z2384,Z2384⟩,⟨Z3196,Z6540,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,Z6706,(R u65 Z127 65)⟩,⟨Z979,(R Z4640 u120 120),(R (R Z7700 u44 44) u108 108),Z979⟩,⟨Z1911,(R (R Z5282 u102 102) u120 120),Z1911,Z1911⟩,⟨(R u49 Z2609 49),Z5982,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3645,(R Z6913 u82 82),(R u15 Z309 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4870 u102 102),Z7828,(R (R Z1128 u82 82) u88 88)⟩,⟨Z2065,(R (R (R Z5426 u26 26) u87 87) u90 90),Z2065,Z2065⟩,⟨(R (R Z2803 u102 102) u120 120),Z6162,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z550 79),Z3829,Z7168,(R u79 Z550 79)⟩,⟨Z1394,(R (R Z5010 u76 76) u96 96),Z1394,Z1394⟩,⟨(R Z2238 u108 108),(R (R Z5567 u26 26) u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3051 127),Z6348,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4210 u96 96),(R (R Z7378 u44 44) u108 108),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5166,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5799 u102 102) u120 120),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3217,Z6570,Z3217,Z3217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3249 127),(R (R Z6612 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u15 Z767 15),(R (R Z4360 u87 87) u120 120),Z7610,(R u15 Z767 15)⟩,⟨(R u100 Z1752 100),(R (R Z5194 u26 26) u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2511 49),Z5826,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3463,(R Z6761 u82 82),(R u1 Z195 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z4737 u26 26) u76 76) u90 90),(R (R Z7743 u44 44) u108 108),(R (R Z1022 u82 82) u88 88)⟩,⟨Z1938,(R (R Z5318 u87 87) u102 102),Z1938,Z1938⟩,⟨(R Z2673 u36 36),Z6032,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨Z386,Z3694,Z6997,Z386⟩,⟨(R u24 Z1199 24),(R Z4908 u76 76),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2128,(R Z5486 u87 87),Z2128,Z2128⟩,⟨Z2912,(R Z6211 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z656 79),Z3879,(R (R (R Z7243 u44 44) u82 82) u108 108),(R u79 Z656 79)⟩,⟨Z1454,(R (R Z5059 u26 26) u90 90),Z1454,Z1454⟩,⟨Z2348,(R Z5623 u102 102),Z2348,Z2348⟩,⟨Z3110,Z6454,Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3265 63),Z6660,(R u1 Z39 1)⟩,⟨(R Z888 u26 26),(R (R Z4419 u26 26) u90 90),Z7649,(R Z888 u26 26)⟩,⟨Z1817,(R (R Z5219 u87 87) u120 120),Z1817,Z1817⟩,⟨(R u113 Z2534 113),Z5849,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3547,Z6840,(R u65 Z239 65)⟩,⟨Z1076,Z4783,Z7764,Z1076⟩,⟨Z2009,(R Z5352 u96 96),Z2009,Z2009⟩,⟨(R u113 Z2731 113),Z6071,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3741,(R Z7049 u82 82),(R u65 Z437 65)⟩,⟨Z1277,(R (R Z4937 u76 76) u87 87),Z1277,Z1277⟩,⟨Z2156,(R (R Z5519 u26 26) u90 90),Z2156,Z2156⟩,⟨Z2965,Z6236,Z2965,Z2965⟩⟩,⟨⟨Z702,Z4024,(R Z7274 u82 82),Z702⟩,⟨Z1497,(R (R Z5091 u87 87) u96 96),Z1497,Z1497⟩,⟨Z2365,(R Z5726 u96 96),Z2365,Z2365⟩,⟨(R u127 Z3154 127),Z6503,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3319,(R (R Z6683 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R Z965 u87 87),(R Z4598 u102 102),(R (R Z7680 u44 44) u108 108),(R Z965 u87 87)⟩,⟨Z1871,(R Z5255 u120 120),Z1871,Z1871⟩,⟨(R u49 Z2551 49),Z5915,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z284,Z3616,(R (R Z6875 u44 44) u108 108),Z284⟩,⟨Z1093,(R (R Z4819 u26 26) u90 90),(R (R Z7803 u44 44) u108 108),Z1093⟩,⟨Z2039,Z5398,Z2039,Z2039⟩,⟨Z2769,Z6110,Z2769,Z2769⟩⟩,⟨⟨Z503,Z3774,Z7150,Z503⟩,⟨Z1371,(R (R (R (R Z4976 u26 26) u76 76) u90 90) u120 120),Z1371,Z1371⟩,⟨Z2187,(R (R (R Z5540 u26 26) u90 90) u96 96),Z2187,Z2187⟩,⟨(R Z3014 u90 90),Z6318,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z720,Z4122,(R (R Z7338 u44 44) u108 108),Z720⟩,⟨Z1535,(R Z5140 u96 96),Z1535,Z1535⟩,⟨Z2393,(R (R Z5750 u96 96) u120 120),Z2393,Z2393⟩,⟨Z3200,(R (R Z6550 u44 44) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨Z139,Z3378,(R Z6714 u82 82),Z139⟩,⟨(R u24 Z983 24),Z4678,Z7708,(R u24 Z983 24)⟩,⟨(R Z1920 u102 102),(R Z5289 u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2623 113),Z5999,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3661,Z6944,(R u79 Z328 79)⟩,⟨Z1142,Z4877,Z7832,Z1142⟩,⟨Z2084,(R (R (R Z5430 u26 26) u87 87) u90 90),Z2084,Z2084⟩,⟨(R u63 Z2811 63),(R Z6174 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3847,(R Z7177 u82 82),(R u79 Z557 79)⟩,⟨Z1402,(R (R Z5024 u76 76) u102 102),Z1402,Z1402⟩,⟨Z2300,(R (R Z5572 u26 26) u90 90),Z2300,Z2300⟩,⟨(R u127 Z3062 127),Z6412,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4244 u120 120),(R (R Z7389 u44 44) u108 108),(R u79 Z748 79)⟩,⟨Z1629,Z5170,Z1629,Z1629⟩,⟨Z2454,(R (R Z5804 u102 102) u120 120),Z2454,Z2454⟩,⟨Z3221,Z6579,Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3253 127),Z6622,(R u65 Z26 65)⟩,⟨(R u79 Z793 79),(R (R (R Z4380 u26 26) u90 90) u96 96),Z7630,(R u79 Z793 79)⟩,⟨Z1783,Z5202,Z1783,Z1783⟩,⟨(R u49 Z2521 49),Z5830,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3489,(R (R Z6774 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z1044,Z4751,(R (R Z7749 u44 44) u108 108),Z1044⟩,⟨Z1942,(R (R Z5327 u26 26) u90 90),Z1942,Z1942⟩,⟨(R u100 Z2687 100),Z6042,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z397,Z3701,(R (R Z7011 u44 44) u108 108),Z397⟩,⟨(R u24 Z1203 24),(R Z4917 u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2134,(R (R Z5491 u87 87) u120 120),Z2134,Z2134⟩,⟨(R u49 Z2930 49),(R (R (R Z6215 u44 44) u82 82) u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z660 79),Z3884,(R Z7249 u82 82),(R u79 Z660 79)⟩,⟨Z1478,Z5066,Z1478,Z1478⟩,⟨Z2352,(R (R Z5654 u96 96) u102 102),Z2352,Z2352⟩,⟨Z3119,Z6472,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 Z3269 63),Z6667,(R u1 Z43 1)⟩,⟨Z925,(R Z4458 u120 120),(R (R Z7662 u44 44) u108 108),Z925⟩,⟨(R u100 Z1850 100),(R (R Z5223 u26 26) u90 90),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u113 Z2538 113),(R Z5857 u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z262,Z3561,Z6847,Z262⟩,⟨(R u24 Z1080 24),Z4795,(R (R Z7771 u44 44) u108 108),(R u24 Z1080 24)⟩,⟨Z2019,(R Z5368 u96 96),Z2019,Z2019⟩,⟨(R u113 Z2739 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3758,(R (R Z7102 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R Z1285 u90 90),(R (R (R (R Z4952 u26 26) u76 76) u87 87) u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2169,(R (R Z5525 u26 26) u90 90),Z2169,Z2169⟩,⟨(R Z2987 u26 26),Z6260,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z707,(R Z4052 u76 76),(R (R (R Z7283 u44 44) u82 82) u108 108),Z707⟩,⟨Z1503,(R (R (R Z5106 u26 26) u90 90) u102 102),Z1503,Z1503⟩,⟨Z2369,(R Z5730 u96 96),Z2369,Z2369⟩,⟨(R u127 Z3165 127),(R (R Z6515 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,(R (R Z6688 u44 44) u108 108),(R u1 Z102 1)⟩,⟨Z970,(R Z4606 u102 102),Z7685,Z970⟩,⟨Z1879,(R Z5263 u96 96),Z1879,Z1879⟩,⟨(R u113 Z2572 113),Z5954,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z294,Z3632,(R Z6884 u82 82),Z294⟩,⟨Z1111,(R Z4838 u96 96),(R (R Z7811 u44 44) u108 108),Z1111⟩,⟨Z2046,(R Z5409 u120 120),Z2046,Z2046⟩,⟨Z2777,Z6138,Z2777,Z2777⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3797,Z7156,(R (R Z509 u76 76) u90 90)⟩,⟨Z1381,(R Z4986 u76 76),Z1381,Z1381⟩,⟨Z2204,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2204,Z2204⟩,⟨Z3018,(R (R Z6331 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4136 u26 26) u90 90),Z7354,(R u15 Z730 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5147 u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2398 u102 102),(R Z5791 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3209,Z6555,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3418,(R Z6731 u82 82),(R Z165 u36 36)⟩,⟨(R u24 Z987 24),Z4694,Z7715,(R u24 Z987 24)⟩,⟨Z1926,Z5303,Z1926,Z1926⟩,⟨(R u113 Z2634 113),(R (R Z6010 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3668,Z6974,(R u79 Z344 79)⟩,⟨(R u24 Z1186 24),Z4883,Z7839,(R u24 Z1186 24)⟩,⟨Z2105,(R (R (R Z5455 u87 87) u96 96) u102 102),Z2105,Z2105⟩,⟨(R u127 Z2846 127),(R Z6186 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z576,Z3858,(R Z7191 u82 82),Z576⟩,⟨Z1412,(R Z5030 u76 76),Z1412,Z1412⟩,⟨Z2326,(R (R Z5577 u26 26) u90 90),Z2326,Z2326⟩,⟨Z3080,Z6420,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z752 79),Z4266,(R (R Z7429 u44 44) u108 108),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5176,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2478,(R Z5809 u102 102),Z2478,Z2478⟩,⟨Z3225,(R (R Z6584 u44 44) u108 108),Z3225,Z3225⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36155 ok36155)
