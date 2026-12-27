import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35689 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490079) (lf 134155183489116) (lf 57349)) (node (lf 8117414155484147122316) (lf 702640711002193936) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916332482716) (lf 94565516607532) (lf 103916332482716) (lf 103916332482716)) (node (lf 15906676933) (lf 6936741458422261956616) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 127555966140476) (lf 79791760605864921497911300)) (node (lf 3825541129) (lf 94562832187416) (lf 3825541129) (lf 3825541129)) (node (lf 44535523139655) (lf 102259413696564) (lf 44535523139655) (lf 44535523139655)) (node (lf 130307833233580) (lf 97865930522636) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11745222791) (lf 837759150552727568) (lf 11745222791) (lf 11745222791)) (node (lf 130853629149326) (lf 136347495825432) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327135158341) (lf 12482838586) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896983) (lf 111060607123476) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691175955) (lf 13086752820) (lf 3691175955) (lf 3691175955)) (node (lf 66524279136297) (lf 783718698971414568) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767837) (lf 14227996756) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007735) (lf 107764085456946) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1335435) (lf 3326251) (lf 108863597101106) (lf 1335435)) (node (lf 2214830105) (lf 9664102416) (lf 2214830105) (lf 2214830105)) (node (lf 11953940565910847266882) (lf 94565516771372) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033517067) (lf 3162467) (lf 8707809066472044118084) (lf 5033517067)) (node (lf 10994736881380184383498) (lf 4295393304) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1071970524325265550) (lf 7516782644) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1076488969238724782) (lf 114358605185036) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 114909770817677) (lf 10939269144) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089973376620322978) (lf 95667980976156) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206549) (lf 8322089024) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872528070710259515496) (lf 9003074038853966594068) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10330428900450345598984) (lf 107214598537270) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 136351858475176) (lf 7600878305864728363048) (lf 136351858475176) (lf 136351858475176)) (node (lf 1585337444088905760) (lf 954876378217087054) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 8658034785) (lf 120958627840056) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 8707746009480191049784) (lf 9463472261)) (node (lf 3557138473) (lf 9664593936) (lf 3557138473) (lf 3557138473)) (node (lf 98531217821732469624815622) (lf 9150593961442522431532) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 103363220307976) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 24740957921293) (lf 3408241) (lf 129755660517446) (lf 24740957921293)) (node (lf 1417261) (lf 12482723864) (lf 1417261) (lf 1417261)) (node (lf 14027440272) (lf 119854284357684) (lf 14027440272) (lf 14027440272)) (node (lf 16846332147) (lf 114359142055956) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 819744752848519196) (lf 12013707411) (lf 12013707411)) (node (lf 4094074901) (lf 85766739329052) (lf 4094074901) (lf 4094074901)) (node (lf 135254360342678) (lf 1117015860944044096) (lf 135254360342678) (lf 135254360342678)) (node (lf 1121531563521933496) (lf 101166210285606) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8043618171440365453450) (lf 1597512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 1008898681950765096) (lf 138001260109995) (lf 138001260109995)) (node (lf 13060808272824844976194) (lf 136347764326512) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3457287) (lf 114362363281476) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13355786375) (lf 3457353) (lf 8560172059089269456956) (lf 13355786375)) (node (lf 96218610196615) (lf 85766739034136) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120437257) (lf 113261375242286) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 8560199052099731406856) (lf 15906726059) (lf 15906726059))) (node (node (lf 774704907278172292) (lf 3187075) (lf 134154512400466) (lf 774704907278172292)) (node (lf 129754989961386) (lf 14227767320) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605361361107) (lf 100063880216630) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187077582389300) (lf 7674674278363839266836) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801187861) (lf 819749701120606252) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 10469900316) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 1008922871206674504) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019293) (lf 111062083518506) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121506572230797) (lf 116561319788628) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860077) (lf 9150593959243499175976) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 7305577260705321746440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178773) (lf 134153975529546) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 6936804531906789441586) (lf 155659)) (node (lf 221207) (lf 92368640737296) (lf 221207) (lf 221207)) (node (lf 11806492703664571351072) (lf 102266124582956) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 7047274567) (lf 8560054936911655288840) (lf 7047274567) (lf 7047274567))) (node (node (lf 756683911430455428) (lf 3359067) (lf 9003002003250161090620) (lf 756683911430455428)) (node (lf 101716168335497) (lf 963864884028997656) (lf 101716168335497) (lf 101716168335497)) (node (lf 12322920481182758518798) (lf 4832362548) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1957999) (lf 114358605185036) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 954852740864573456) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 756690503600504860) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 116560715481146) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 8117504222524730900500) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 117660831105076) (lf 14429642899) (lf 14429642899)) (node (lf 66524816023605) (lf 8264925063722461151272) (lf 66524816023605) (lf 66524816023605)) (node (lf 123709890977949) (lf 14362214486) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105595) (lf 1458226) (lf 2105595) (lf 2105595)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 127555295051826) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 79172353818640) (lf 2214797329) (lf 2214797329)) (node (lf 125908377182341) (lf 116559775957036) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129454243881) (lf 7453286321284087955464) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13624254603) (lf 3309923) (lf 129755526299716) (lf 13624254603)) (node (lf 102815948431499) (lf 123151745187864) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535523123217) (lf 14362001460) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323242088) (lf 127552744914956) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 936828446616682632) (lf 548888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825639475) (lf 10469408796) (lf 3825639475) (lf 3825639475)) (node (lf 1098999269653364884) (lf 14630469696) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13872528070710259417144) (lf 101166210285606) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3959660571) (lf 102265521045562) (lf 3959660571) (lf 3959660571)) (node (lf 32439015923739) (lf 837761893963087912) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890896033) (lf 113258020077646) (lf 123709890896033) (lf 123709890896033)) (node (lf 8657838145) (lf 107764756545596) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 114361557975096) (lf 13221601413)) (node (lf 1315079681447624708) (lf 8043735258429244735504) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 1035945575865442498) (lf 837765192095268910) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 9002857859474782650376) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 9887652997285959254020) (lf 3506545) (lf 127556905664586) (lf 9887652997285959254020)) (node (lf 33538124898317) (lf 123151745286168) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 100060390490166) (lf 1728595) (lf 1728595)) (node (lf 16577880243) (lf 129752305074196) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 1008913529384468508) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337364) (lf 85770228989980) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 13825065032) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615731) (lf 107763280150566) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537050976269) (lf 14228676692) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450858) (lf 113260972589096) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876163) (lf 7305541231908302716936) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 127556503011396) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355901063) (lf 3342667) (lf 8117459208518689669180) (lf 13355901063)) (node (lf 100617059360903) (lf 92362466721816) (lf 100617059360903) (lf 100617059360903)) (node (lf 12101532530700077006856) (lf 7822347324439237607470) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16846250155) (lf 8560226073697495678984) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 3416479) (lf 134155183489116) (lf 1140973575)) (node (lf 129754989961356) (lf 917528) (lf 129754989961356) (lf 129754989961356)) (node (lf 120410953375891) (lf 12214829110) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205973) (lf 8117414150532183326740) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670533) (lf 11544059948) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986675685277862) (lf 954848890426392604) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 990912328639266970) (lf 117656066375752) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 68727329366077) (lf 120957688315946) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682645) (lf 1117012567442522202) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311925) (lf 783720897994670124) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 8559955857719852957704) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 134154378182736) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 7231970451485188653106) (lf 1204357)) (node (lf 1319067) (lf 774698304234946576) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 1008900880973955116) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463))) (node (node (lf 92368641532036) (lf 3318163) (lf 108864805060676) (lf 92368641532036)) (node (lf 101166412513416) (lf 95662343831576) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 123151745286196) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 129751768203276) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035389081661512728588) (lf 89619862257680) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11289920813158069854226) (lf 756690507627036700) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 121510330785989) (lf 981886980865081402) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880247) (lf 8117513229723985657876) (lf 16577880247) (lf 16577880247))) (node (node (lf 963870385950048390) (lf 10939760692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023593) (lf 11274715176) (lf 66524816023593) (lf 66524816023593)) (node (lf 1008927827197329564) (lf 14630748250) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056431) (lf 134152364916786) (lf 2056431) (lf 2056431)))) (node (node (node (lf 73733) (lf 3424567) (lf 9003056040948131495986) (lf 73733)) (node (lf 6509830161) (lf 1008885487811166224) (lf 6509830161) (lf 6509830161)) (node (lf 1026937276495052932) (lf 11543642156) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642313) (lf 7305739390291907379208) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 13624369291) (lf 3228009) (lf 9003056050843736145988) (lf 13624369291)) (node (lf 129205167055019) (lf 100059853537304) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192777) (lf 16643981364) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577380161132188991568) (lf 8707610881700160389140) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 1204243) (lf 123156241842200) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 85770228891676) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 1015872) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 1359910) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10537361547) (lf 119857706909760) (lf 10537361547) (lf 10537361547)) (node (lf 11585104750433446215706) (lf 927833887450071080) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752589652128) (lf 1008922872280514644) (lf 140752589652128) (lf 140752589652128)) (node (lf 3187075) (lf 115461338054716) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 120958627840056) (lf 2617319431)) (node (lf 1315106070263595012) (lf 8265123208911926280208) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 8486466157489704943750) (lf 981880382318608430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080077480) (lf 8560172030501967134728) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 95118293049483) (lf 3309941) (lf 127557308317776) (lf 95118293049483)) (node (lf 7315365933) (lf 589848) (lf 7315365933) (lf 7315365933)) (node (lf 63228026183699) (lf 100063074844726) (lf 63228026183699) (lf 63228026183699)) (node (lf 9224480056519836713138) (lf 7231925398996240449556) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 774711505823563816) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 85769423749148) (lf 65424633258023) (lf 65424633258023)) (node (lf 12765696388745191374874) (lf 15033172040) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 8255135803) (lf 134151559610406) (lf 8255135803) (lf 8255135803))) (node (node (lf 85835946946058649289785356) (lf 16644333688) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 123156577386536) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 8707493781512778776584) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 1622086) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 111063291478076) (lf 13745036271623)) (node (lf 8486285992611741450374) (lf 11274616856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129207314800843) (lf 100060390408244) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 129751499767816) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301723143) (lf 3359103) (lf 9003074085033454960744) (lf 5301723143)) (node (lf 1360147563759878182) (lf 113258019799064) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 8043744303020015894674) (lf 954863184077553718) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1117027414004498644) (lf 107762072190996) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558232961156) (lf 981891932693938220) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515577) (lf 6862963506918730334248) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 136347764326472) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 101166478721066) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386137229) (lf 10939760752) (lf 103914386137229) (lf 103914386137229)) (node (lf 33538661785629) (lf 837764092583641132) (lf 33538661785629) (lf 33538661785629)) (node (lf 893029) (lf 91268592222216) (lf 893029) (lf 893029)) (node (lf 3375389) (lf 129756465823826) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204359) (lf 3162411) (lf 8117414167024857743410) (lf 1204359)) (node (lf 1269903) (lf 774698309066784784) (lf 1269903) (lf 1269903)) (node (lf 1614019) (lf 11543314476) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 114358336749576) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3473761) (lf 114362363281476) (lf 5033271307)) (node (lf 1044936279962468488) (lf 963865983540641816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1071971074416656582) (lf 589876) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040943791) (lf 7453367388276404027404) (lf 16040943791) (lf 16040943791))) (node (node (lf 114908697059469) (lf 107213926793240) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213631667) (lf 94568469331996) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 117653516124224) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 129752305074196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 981884785264377910) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136901614297257) (lf 92367298658344) (lf 136901614297257) (lf 136901614297257)) (node (lf 123160135106716) (lf 16643981424) (lf 123160135106716) (lf 123160135106716)) (node (lf 8658067569) (lf 111063023042616) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 7305793459875714990136) (lf 4630618117)) (node (lf 15100813457) (lf 79173159288848) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 954857686519414828) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487820840) (lf 7231970428395444469768) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 15944059559947) (lf 3244397) (lf 8560226107782356140102) (lf 15944059559947)) (node (lf 8633913991695816810658) (lf 1008906378532012056) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12396716465226540187664) (lf 1008922871206674484) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7986896947) (lf 101165002326036) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570256915) (lf 756694358065217564) (lf 5570256915) (lf 5570256915)) (node (lf 4094107701) (lf 837755297430192156) (lf 4094107701) (lf 4094107701)) (node (lf 118211661586583) (lf 1117009263874179136) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956185273) (lf 134151559610406) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14698111123) (lf 136352529055808) (lf 14698111123) (lf 14698111123)) (node (lf 103916399583387) (lf 92367298756648) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 1008926170815397978) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 129754989428796) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79187223900077411688054791) (lf 3162439) (lf 7305793462074738245692) (lf 79187223900077411688054791)) (node (lf 56628003266567) (lf 1116971880747565072) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729796874311) (lf 1116988373153087534) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 108860778528776) (lf 7181262891) (lf 7181262891))) (node (node (lf 6346382602072256233604) (lf 3424633) (lf 9003002014245277368400) (lf 6346382602072256233604)) (node (lf 130304812884139) (lf 7516782616) (lf 130304812884139) (lf 130304812884139)) (node (lf 102158438020456222074355730) (lf 927841584031531062) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 8560090972305744085012) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 981877088682983464) (lf 29139004497941) (lf 29139004497941)) (node (lf 101717107957911) (lf 116558702215196) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 954876376337989704) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 101166478721066) (lf 16846250171) (lf 16846250171))) (node (node (lf 86322065875085) (lf 113260637323342) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311931) (lf 8265069178910537269288) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 6567707497755597504520) (lf 1925283) (lf 1925283)) (node (lf 3440913) (lf 114362765934666) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 9002947960054632546364) (lf 40133852274697)) (node (lf 3825541159) (lf 1116985074618007576) (lf 3825541159) (lf 3825541159)) (node (lf 981897982089117834) (lf 1008906378532012084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144620) (lf 9003056017858387312648) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745239183) (lf 3506559) (lf 11745239183) (lf 11745239183)) (node (lf 131403384971431) (lf 116556554731544) (lf 131403384971431) (lf 131403384971431)) (node (lf 1744981) (lf 102259413745722) (lf 1744981) (lf 1744981)) (node (lf 8121147507) (lf 108861583835156) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910035) (lf 1116999921515298860) (lf 1677910035) (lf 1677910035)) (node (lf 35737953558569) (lf 774711503206318120) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 13825441870) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 129753781469226) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6936696433977169445004) (lf 79169132363792) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399599773) (lf 927836086473228332) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906709733) (lf 9002758780282980319240) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 1933420) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3522847) (lf 129757942218856) (lf 90117)) (node (lf 8117414157133615890572) (lf 85771570872336) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684984476) (lf 94566321913900) (lf 12684984476) (lf 12684984476)) (node (lf 16443547845) (lf 7453250292487068925960) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869319544422404) (lf 3473751) (lf 129754989428796) (lf 79791760605869319544422404)) (node (lf 7046897705) (lf 11543085080) (lf 7046897705) (lf 7046897705)) (node (lf 61028331806795) (lf 12482723892) (lf 61028331806795) (lf 61028331806795)) (node (lf 15906717868) (lf 101164465455116) (lf 15906717868) (lf 15906717868))) (node (node (lf 13892706439) (lf 89619861864464) (lf 13892706439) (lf 13892706439)) (node (lf 130853629116558) (lf 8322416664) (lf 130853629116558) (lf 130853629116558)) (node (lf 46734814781461) (lf 1008908577555415098) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986798679) (lf 8707773011286746021908) (lf 7986798679) (lf 7986798679))) (node (node (lf 5838659591) (lf 1335348) (lf 5838659591) (lf 5838659591)) (node (lf 66524279136281) (lf 95668786282536) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057693) (lf 136353669906516) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 111062620389426) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1597579) (lf 3359023) (lf 9002902918560800620594) (lf 1597579)) (node (lf 2214830097) (lf 927820693310439440) (lf 2214830097) (lf 2214830097)) (node (lf 11953940559313576148996) (lf 1116987273641525292) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870068535266164902) (lf 129751499767816) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9597722763) (lf 3195235) (lf 9002956971651933814852) (lf 9597722763)) (node (lf 102816082665643) (lf 4832264216) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712209) (lf 8322089012) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 8117504218126684389388) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114909770817673) (lf 13086752792) (lf 114909770817673) (lf 114909770817673)) (node (lf 1089971177395601554) (lf 837755296490618908) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470204565) (lf 13825065024) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445950943288) (lf 6936741474914936373286) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10330428900450345582600) (lf 102265520652346) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16644513960) (lf 8264961092519480180776) (lf 16644513960) (lf 16644513960)) (node (lf 12987084341976316379168) (lf 963883578277150798) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 8658034753) (lf 127555697705016) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 9002893914660080746552) (lf 10000343173)) (node (lf 3557105669) (lf 9664692240) (lf 3557105669) (lf 3557105669)) (node (lf 127008023109831) (lf 1008900882853265452) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 8117414143935113560072) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 9887580933094851559428) (lf 3441009) (lf 134153707094086) (lf 9887580933094851559428)) (node (lf 4094009387) (lf 4832362520) (lf 4094009387) (lf 4094009387)) (node (lf 123159329751184) (lf 123152819290164) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662547) (lf 1212436) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 89620667170844) (lf 14161191059) (lf 14161191059)) (node (lf 7852236853) (lf 10469507100) (lf 7852236853) (lf 7852236853)) (node (lf 135254360244374) (lf 136347495825472) (lf 135254360244374) (lf 135254360244374)) (node (lf 1153058410315186360) (lf 8560118003799113007142) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1286173) (lf 117658683621448) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 92366493515816) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 5460866824533992112136) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 115461874925636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 9002893916859104002108) (lf 11208351879)) (node (lf 127005338443943) (lf 10469212184) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259970569) (lf 116559910174766) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 8707773004689676255240) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907479523460) (lf 3219847) (lf 9003002015344788996178) (lf 774704907479523460)) (node (lf 129753983303820) (lf 14362001432) (lf 129753983303820) (lf 129753983303820)) (node (lf 120410819158163) (lf 116560447045686) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434528969722038816768052) (lf 101165002326036) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980840614172431630340) (lf 878301994438541356) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135801968418983) (lf 136349911810076) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 116555749425224) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732019261) (lf 114360618450986) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719730843) (lf 117658683834454) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860061) (lf 1116985074618597416) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 7453151213295266594824) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 1704016) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 9518817189505810874372) (lf 3260709) (lf 7674674294856513683506) (lf 9518817189505810874372)) (node (lf 221199) (lf 8264898028930557345808) (lf 221199) (lf 221199)) (node (lf 1441222253865304096) (lf 94562832351276) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7047274535) (lf 8707628889501600137224) (lf 7047274535) (lf 7047274535))) (node (node (lf 79174032212100) (lf 3391835) (lf 8707908141265799938108) (lf 79174032212100)) (node (lf 128105521160359) (lf 1008900880973791256) (lf 128105521160359) (lf 128105521160359)) (node (lf 12322920480632667160590) (lf 524340) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7584211051) (lf 1146892) (lf 7584211051) (lf 7584211051))) (node (node (lf 9346855575561) (lf 963859940119330832) (lf 9346855575561) (lf 9346855575561)) (node (lf 30240126951443) (lf 756690504137375772) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327672045589) (lf 119859250413626) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 8707800032884510294036) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 119857706909748) (lf 12282159239) (lf 12282159239)) (node (lf 31339638497305) (lf 783718701655769128) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733455517) (lf 14362312790) (lf 121510733455517) (lf 121510733455517)) (node (lf 2105591) (lf 120958225186866) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1089541) (lf 3277107) (lf 129754318340146) (lf 1089541)) (node (lf 4362346521) (lf 79173159125008) (lf 4362346521) (lf 4362346521)) (node (lf 125358554259650) (lf 117659287601196) (lf 125358554259650) (lf 125358554259650)) (node (lf 66527500754985) (lf 97865662087176) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11476787339) (lf 3342691) (lf 134153572876356) (lf 11476787339)) (node (lf 129205167038635) (lf 7516618776) (lf 129205167038635) (lf 129205167038635)) (node (lf 62128917192783) (lf 14630469684) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992464) (lf 129751768203276) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 936836693155233932) (lf 1597464) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339638579221) (lf 954848888547082268) (lf 31339638579221) (lf 31339638579221)) (node (lf 1098995421161226388) (lf 15033172032) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710125199416) (lf 103365233573926) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 6107144219) (lf 1335360) (lf 6107144219) (lf 6107144219)) (node (lf 67623924949035) (lf 837761897989619752) (lf 67623924949035) (lf 67623924949035)) (node (lf 141302345375905) (lf 1117005965608026190) (lf 141302345375905) (lf 141302345375905)) (node (lf 17249018081) (lf 108864268189756) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 8707800052675719594040) (lf 13221666949)) (node (lf 1315106070263595048) (lf 8265096187314162008080) (lf 1315106070263595048) (lf 1315106070263595048)) (node (lf 963883583311200390) (lf 95661807009838) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108541542568) (lf 7305793433487435923464) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9887652997286160605188) (lf 3539313) (lf 134153975529546) (lf 9887652997286160605188)) (node (lf 59927477723179) (lf 7516717080) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618231379) (lf 12214337590) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315731) (lf 134150351650836) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 10469572636) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 14227767368) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615723) (lf 8707745999584586399782) (lf 8389615723) (lf 8389615723))) (node (node (lf 51129237020685) (lf 14362632278) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126003273486450842) (lf 116559507521576) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876131) (lf 7453115184498247565320) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 129755526299716) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3359055) (lf 8560181066288524214332) (lf 13356032135)) (node (lf 127005875364007) (lf 819747494782369816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 954858786031042606) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 115457848393736) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 3441021) (lf 129757942218856) (lf 3154255887)) (node (lf 1433647) (lf 16643981336) (lf 1433647) (lf 1433647)) (node (lf 133605092909203) (lf 8265069186607118663734) (lf 133605092909203) (lf 133605092909203)) (node (lf 1117027414004498644) (lf 8707709960891962720276) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85771907383428) (lf 11543273516) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107986675685277846) (lf 954848891231698972) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1126020867820241050) (lf 1008926169741606984) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 68727329235005) (lf 127554758180906) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 103914654638221) (lf 123156241973344) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 95669054717996) (lf 35738221912093) (lf 35738221912093)) (node (lf 860261) (lf 8707529810309797806088) (lf 860261) (lf 860261)) (node (lf 3424537) (lf 1720402) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 7305757427780161077298) (lf 1335429)) (node (lf 1319063) (lf 774698305040252944) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 94565516705836) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 103363220307976) (lf 16577798375) (lf 16577798375))) (node (node (lf 1138699) (lf 3375457) (lf 8560181070686570725444) (lf 1138699)) (node (lf 127555698237606) (lf 11677319192) (lf 127555698237606) (lf 127555698237606)) (node (lf 131405666967751) (lf 7516717108) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 134149814779916) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035389081661512728584) (lf 89619862355984) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 11289920815357093109778) (lf 774704901304713244) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 134705007206611) (lf 589888) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781975) (lf 9002956945263654748180) (lf 16577781975) (lf 16577781975))) (node (node (lf 13745439023113) (lf 13087244340) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023577) (lf 954855485616848936) (lf 66524816023577) (lf 66524816023577)) (node (lf 1008927827197329564) (lf 15033303136) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023663) (lf 103366441533496) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 7674692312553558081592) (lf 4630585349)) (node (lf 6510092321) (lf 79173159223312) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276495052932) (lf 136350985551916) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 8560117987306438590472) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13624500363) (lf 3309929) (lf 9003074065242245660740) (lf 13624500363)) (node (lf 129204361715851) (lf 100060390408216) (lf 129204361715851) (lf 129204361715851)) (node (lf 53331750363153) (lf 1015860) (lf 53331750363153) (lf 53331750363153)) (node (lf 1990771) (lf 93468420816916) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 10939662360) (lf 1812111379) (lf 1812111379)) (node (lf 3557187605) (lf 819740898920677404) (lf 3557187605) (lf 3557187605)) (node (lf 1540295949585891350) (lf 1008919572671742016) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141303956283625) (lf 120957419880486) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550643867) (lf 123156241842240) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 1008898681950699560) (lf 103916399648939) (lf 103916399648939)) (node (lf 1153045214430625952) (lf 9150593983432754987092) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3219847) (lf 1540156) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 127555697705016) (lf 4764803079)) (node (lf 1368103) (lf 981863891926204432) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 1008901980485484590) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 8707745983091911983112) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3342709) (lf 129756331606096) (lf 86321394720901)) (node (lf 7315234829) (lf 113254932742168) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020456222141603906) (lf 1116992771199598646) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2007157) (lf 7305712375291212873748) (lf 2007157) (lf 2007157))) (node (node (lf 46730922074131) (lf 92369916002344) (lf 46730922074131) (lf 46730922074131)) (node (lf 11437512781245968695318) (lf 1116978477548503068) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696388745191309338) (lf 917576) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846315739) (lf 8707854085975643488294) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 1335420) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026805) (lf 11275206696) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 6124985639985762959368) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 127556637229126) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133315338247) (lf 3539279) (lf 114361826410556) (lf 40133315338247)) (node (lf 8486322021408760414342) (lf 927833887449874456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 120410416439435) (lf 12214255668) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930661) (lf 134149546344456) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3383707) (lf 5301985295) (lf 5301985295)) (node (lf 1360147563759878158) (lf 1008922871206674456) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 8929188018558074372242) (lf 9150539923744552026166) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134706416615636) (lf 8117450179329202356244) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 954848892909928580) (lf 1008900885470511148) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558581) (lf 774711499179786280) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817045) (lf 116562057658446) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 107763548586026) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572181645) (lf 136352529088632) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810925) (lf 94562295382060) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 6789149491433807593480) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 134154512400466) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 9002857882564526833714) (lf 1335431)) (node (lf 1237135) (lf 819734300642934800) (lf 1237135) (lf 1237135)) (node (lf 1630403) (lf 927836086473392172) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 115457848393736) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3490145) (lf 8560226106682844512324) (lf 2885804043)) (node (lf 127555698237576) (lf 1008901980485435416) (lf 127555698237576) (lf 127555698237576)) (node (lf 936862535504150670) (lf 113254932742196) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040911055) (lf 107761535320076) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 13086654488) (lf 114908697059465) (lf 114908697059465)) (node (lf 133602945163411) (lf 7822194192156302082076) (lf 133602945163411) (lf 133602945163411)) (node (lf 134704470319253) (lf 123151745351744) (lf 134704470319253) (lf 134704470319253)) (node (lf 2039929) (lf 134150351650836) (lf 2039929) (lf 2039929))) (node (node (lf 10330320810210796666888) (lf 1008906383028650038) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416630952) (lf 819747495453573160) (lf 12416630952) (lf 12416630952)) (node (lf 1843297) (lf 1015920) (lf 1843297) (lf 1843297)) (node (lf 8658067553) (lf 114361557975096) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 172037) (lf 3440955) (lf 7453367412465659838520) (lf 172037)) (node (lf 1368227) (lf 113259361976336) (lf 1368227) (lf 1368227)) (node (lf 47833655336967) (lf 954857687324721196) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807456308923179341512744) (lf 7305757404690416893960) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 24740957888523) (lf 3342701) (lf 115462009143366) (lf 24740957888523)) (node (lf 8633859947400709554314) (lf 100063074762776) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12396716473473078722576) (lf 116555749425204) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8255332403) (lf 103364025614356) (lf 8255332403) (lf 8255332403))) (node (node (lf 5570453523) (lf 774708756574732316) (lf 5570453523) (lf 5570453523)) (node (lf 3825639445) (lf 102265050841116) (lf 3825639445) (lf 3825639445)) (node (lf 135804116066455) (lf 116556554731584) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284712) (lf 6936777503711955402790) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12550627467) (lf 10939760704) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393259) (lf 11274879016) (lf 138001394393259) (lf 138001394393259)) (node (lf 942181) (lf 1117015860944175200) (lf 942181) (lf 942181)) (node (lf 3318163) (lf 134153036005436) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 7674728343549600366652) (lf 9597689991)) (node (lf 10847144907794660253702) (lf 756690501989793816) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535120453641) (lf 95665833639982) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 8560181037701221892104) (lf 16040960235) (lf 16040960235))) (node (node (lf 702640716170477700) (lf 3449251) (lf 120960372670546) (lf 702640716170477700)) (node (lf 130303739125901) (lf 136347495497752) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410953392339) (lf 1008906378532159542) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 8707664924895688933396) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 92369916493864) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669491) (lf 117658213859356) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 963883575726948424) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 103365502009386) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 113260637421646) (lf 103914386186389) (lf 103914386186389)) (node (lf 33539064504349) (lf 927833889731887144) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 6789068426640514777096) (lf 1990851) (lf 1990851)) (node (lf 3457297) (lf 1654858) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926016521) (lf 3342675) (lf 115461338054716) (lf 40134926016521)) (node (lf 2751782921) (lf 92367298560024) (lf 2751782921) (lf 2751782921)) (node (lf 1053955576127045770) (lf 100063074762804) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788191944845590572) (lf 81373255860236) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892722831) (lf 3539327) (lf 13892722831) (lf 13892722831)) (node (lf 131403384971407) (lf 123152819290136) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995625029) (lf 12482773050) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147495) (lf 8117459186528457113620) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910023) (lf 94568939749420) (lf 1677910023) (lf 1677910023)) (node (lf 35737953558553) (lf 783718697629237288) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 117661971955796) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056891) (lf 134151828045866) (lf 1056891) (lf 1056891))) (node (node (lf 8117288054694580748428) (lf 9663873040) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916332482716) (lf 954857684640104492) (lf 103916332482716) (lf 103916332482716)) (node (lf 16443580645) (lf 93467615510536) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 1998964) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 134155988795496) (lf 90119)) (node (lf 270359) (lf 756683905725431824) (lf 270359) (lf 270359)) (node (lf 1441187618913452064) (lf 100067101294636) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 1099008067021611204) (lf 93467615510536) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 92918464454791) (lf 3490135) (lf 134153036005436) (lf 92918464454791)) (node (lf 7046766601) (lf 927836086473162776) (lf 7046766601) (lf 7046766601)) (node (lf 44535523139599) (lf 102262098051124) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307833233580) (lf 103363488743436) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892968591) (lf 10939924496) (lf 13892968591) (lf 13892968591)) (node (lf 1071952929991475342) (lf 136347764326424) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327135158293) (lf 1116994970222919738) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 9002920916466635718676) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838921751) (lf 116559171977268) (lf 5838921751) (lf 5838921751)) (node (lf 35737953542185) (lf 7600842277067709333544) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718556701) (lf 14228095060) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 114361155321906) (lf 974959) (lf 974959)))) (node (node (node (lf 1335443) (lf 3522863) (lf 111062620389426) (lf 1335443)) (node (lf 4362346525) (lf 954842291477315600) (lf 4362346525) (lf 4362346525)) (node (lf 97926681115941660810297348) (lf 94566322077740) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 134149546344456) (lf 1908841) (lf 1908841))) (node (node (lf 10403029131) (lf 3228003) (lf 120959433146436) (lf 10403029131)) (node (lf 96218878664843) (lf 426008) (lf 96218878664843) (lf 96218878664843)) (node (lf 53331750412361) (lf 13825065012) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 115458116829196) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 10939334680) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376418857106) (lf 85766202359836) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098999269653364932) (lf 14227767360) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710259515448) (lf 8707628905994274553894) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1269787) (lf 927843788759089210) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 819747498674798632) (lf 1531963) (lf 1531963)) (node (lf 1585337444088807456) (lf 8265123242996786741326) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 8657969249) (lf 129754720993336) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 108863999754296) (lf 13221568645)) (node (lf 3557138437) (lf 7822347307946563190800) (lf 3557138437) (lf 3557138437)) (node (lf 118211393151111) (lf 1116987273641852972) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899561) (lf 8560136001704948105224) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887652990688889487364) (lf 3457393) (lf 9003002008747719229510) (lf 9887652990688889487364)) (node (lf 3020251149) (lf 524312) (lf 3020251149) (lf 3020251149)) (node (lf 123159329751184) (lf 123153624596532) (lf 123159329751184) (lf 123159329751184)) (node (lf 16443662515) (lf 120956211920916) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 10940022812) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299797) (lf 954848888547180572) (lf 64325524299797) (lf 64325524299797)) (node (lf 1108003719927611542) (lf 8322416704) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153058410180968632) (lf 8560136018197622521894) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 15944730714125) (lf 136350381572168) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001260044443) (lf 1116985074618269736) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 76974940848136) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 1605700) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 7674737350748855124028) (lf 13355835527)) (node (lf 100616656707719) (lf 1008892084880637976) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874249) (lf 123156980039726) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 114358336749576) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3375485) (lf 127558113624156) (lf 1171471)) (node (lf 1062952877763674252) (lf 14630469656) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133604958691475) (lf 123157516910646) (lf 133604958691475) (lf 133604958691475)) (node (lf 112434676543674628493180980) (lf 7674692292762348781588) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371454885892) (lf 837764099630121004) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135801968418967) (lf 10469998620) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407855771) (lf 1117009263874179144) (lf 138003407855771) (lf 138003407855771)) (node (lf 70926889558125) (lf 115460130095146) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 88521223348365) (lf 117660831416406) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977645) (lf 783720896652492844) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 81372987424776) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 127557308317776) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 101167015591986) (lf 1106053)) (node (lf 188431) (lf 756683909751963664) (lf 188431) (lf 188431)) (node (lf 1441222253865271328) (lf 11543248940) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 7449927719) (lf 9002776794681489833992) (lf 7449927719) (lf 7449927719))) (node (node (lf 92368171745412) (lf 3440987) (lf 9003074060844199149628) (lf 92368171745412)) (node (lf 128104447402121) (lf 95661001654296) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912858300615) (lf 116553870213172) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211047) (lf 120955675049996) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361882121) (lf 981874338628845584) (lf 44531361882121) (lf 44531361882121)) (node (lf 63225610018867) (lf 92369446043676) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135043605) (lf 12483264570) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 9002947938064399990804) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 119859854393396) (lf 14429642887) (lf 14429642887)) (node (lf 66524279119897) (lf 92363272126504) (lf 66524279119897) (lf 66524279119897)) (node (lf 123709890928797) (lf 123159932829786) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105583) (lf 127555295051826) (lf 2105583) (lf 2105583)))) (node (node (node (lf 872488965) (lf 3424565) (lf 134152364916786) (lf 872488965)) (node (lf 6509830169) (lf 819734305340571664) (lf 6509830169) (lf 6509830169)) (node (lf 116561454579844) (lf 119858310889516) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454227529) (lf 9002812823478508863496) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624270987) (lf 3178857) (lf 9003002007648207601732) (lf 13624270987)) (node (lf 129204227498123) (lf 136347495333912) (lf 129204227498123) (lf 129204227498123)) (node (lf 53331750412305) (lf 15033172020) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323242064) (lf 134149814779916) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 936836693155233928) (lf 117658683621400) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864371) (lf 1008892084880834588) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 917568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775554793) (lf 107763280150566) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6107389979) (lf 548928) (lf 6107389979) (lf 6107389979)) (node (lf 11585104750433446281258) (lf 92363809095720) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 140752589652176) (lf 8265105231896812109908) (lf 140752589652176) (lf 140752589652176)) (node (lf 17249009888) (lf 111063291478076) (lf 17249009888) (lf 17249009888)))) (node (node (node (lf 882786900221427845) (lf 3547567) (lf 9002947957855609290808) (lf 882786900221427845)) (node (lf 1315106069726691332) (lf 954842293356625936) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1035941177349128326) (lf 95662343880750) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 7674728314962298044424) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 86321394720907) (lf 3178869) (lf 115462680232016) (lf 86321394720907)) (node (lf 59926403964941) (lf 136347495432216) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033483997203) (lf 954863182198341686) (lf 50033483997203) (lf 50033483997203)) (node (lf 16846315699) (lf 6789203541226405904404) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 89620667662364) (lf 14161436819) (lf 14161436819)) (node (lf 31339772796967) (lf 954848888547246108) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 14362001480) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 108862791794726) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569877) (lf 15033720928) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126003273486385306) (lf 117659019165736) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1925351) (lf 76974940848136) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 134153572876356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3440975) (lf 8707755018878469062716) (lf 7305658333200028598407)) (node (lf 6715398561535624495238) (lf 92363272028184) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175328513094792527882) (lf 1116988373421981742) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 120955406614536) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301739535) (lf 3506557) (lf 134155988795496) (lf 5301739535)) (node (lf 25841409253391) (lf 1015832) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361344659) (lf 927841586313281590) (lf 133605361344659) (lf 133605361344659)) (node (lf 136355885498596) (lf 9002857866071852417044) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 954848892909928580) (lf 963877534184423468) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685179542) (lf 9150593952646429409308) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1126020867820175514) (lf 1117015860944044104) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 68726792364093) (lf 129753781469226) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682637) (lf 1117015865977405536) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 8264925065921484406828) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 9002677715489687502856) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 120960372670546) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3309863) (lf 7674692309255023198258) (lf 1597573)) (node (lf 1319055) (lf 94567664025616) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 1116987273641459756) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863))) (node (node (lf 1812045835) (lf 3408225) (lf 8707755023276515573828) (lf 1812045835)) (node (lf 127554691580040) (lf 927837185984806936) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912858267791) (lf 136347495432244) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 7231952416195958210572) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389081661512712200) (lf 92369915805720) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 11289920815357227327506) (lf 774704902110019612) (lf 11289920815357227327506) (lf 11289920815357227327506)) (node (lf 121510330785941) (lf 113254932742208) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781943) (lf 120956211920916) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 100066497396790) (lf 18143619751945) (lf 18143619751945)) (node (lf 66524279021593) (lf 1008898681950601256) (lf 66524279021593) (lf 66524279021593)) (node (lf 123160135155868) (lf 136354475212896) (lf 123160135155868) (lf 123160135155868)) (node (lf 140754267586798) (lf 107764488110136) (lf 140754267586798) (lf 140754267586798)))) (node (node (node (lf 1409392645) (lf 3211577) (lf 103366441533496) (lf 1409392645)) (node (lf 10805813393) (lf 9664266256) (lf 10805813393) (lf 10805813393)) (node (lf 1630279) (lf 11543740460) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 8707691939896383438856) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 114362497499206) (lf 7453250302387237781643)) (node (lf 129205167022219) (lf 12214255640) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843385361) (lf 1008919572671742004) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679251) (lf 8707628896098669903892) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 136352529055768) (lf 3422724115) (lf 3422724115)) (node (lf 7852171315) (lf 100066027552796) (lf 7852171315) (lf 7852171315)) (node (lf 1540295949585793046) (lf 113257214492736) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 141303956283577) (lf 127554489745446) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 10939662400) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 92366493450280) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589553824) (lf 116556554960980) (lf 140752589553824) (lf 140752589553824)) (node (lf 3227907) (lf 120958896275516) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 129754720993336) (lf 4764852231)) (node (lf 30239724216359) (lf 1008885489690476560) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259987013) (lf 100067235512366) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 7453376393276635529224) (lf 7315742795) (lf 7315742795))) (node (node (lf 95117487743109) (lf 3252619) (lf 134154378182736) (lf 95117487743109)) (node (lf 59927477723149) (lf 116553870278680) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438002440724053245970) (lf 100063880151094) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 68727329415221) (lf 7674647256766074994708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 29139004465171) (lf 11275624488) (lf 29139004465171) (lf 29139004465171)) (node (lf 11437512781245968597014) (lf 85770229055516) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 121510733439179) (lf 16643981384) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 9003056034351061729318) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 136350717116456) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 6272559592575707807752) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 129755660517446) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133315338245) (lf 3293521) (lf 8117504244514963456060) (lf 40133315338245)) (node (lf 8486322024707295297670) (lf 1008898681950502936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 927841584031383604) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930605) (lf 9003001974662858768392) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 3408255) (lf 9731956875) (lf 9731956875)) (node (lf 1360147563759845390) (lf 116555749425176) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 8929206032956583854226) (lf 1008906379606097974) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136355885383892) (lf 9002893894868871446548) (lf 136355885383892) (lf 136355885383892))) (node (node (lf 116558702747780) (lf 94568939651116) (lf 116558702747780) (lf 116558702747780)) (node (lf 31339772813337) (lf 774711499716657192) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 123159127523406) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 8117504234619358806058) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730837) (lf 702640708586242064) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810909) (lf 94562832252972) (lf 68723570810909) (lf 68723570810909)) (node (lf 958565) (lf 6936723444023752441864) (lf 958565) (lf 958565)) (node (lf 3473693) (lf 1802332) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3260715) (lf 107764085456946) (lf 1597575)) (node (lf 87971266216078) (lf 79169132593168) (lf 87971266216078) (lf 87971266216078)) (node (lf 1663171) (lf 954857684640268332) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 1114120) (lf 16577781959) (lf 16577781959))) (node (node (lf 2885902347) (lf 3514795) (lf 115461874925636) (lf 2885902347)) (node (lf 1400875) (lf 1116988373152940056) (lf 1400875) (lf 1400875)) (node (lf 1071971074416656526) (lf 116553870278708) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911023) (lf 8560172032700990390284) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520417976457) (lf 100066497314840) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213598867) (lf 8264916049926136627228) (lf 133603213598867) (lf 133603213598867)) (node (lf 134705007206597) (lf 7516782656) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393833) (lf 9003001981259928535060) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330428900450345598996) (lf 100066497790006) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 136351858475176) (lf 819747495990444072) (lf 136351858475176) (lf 136351858475176)) (node (lf 70925010313297) (lf 16644014200) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658067521) (lf 115461069619256) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 107764488110136) (lf 4630683653)) (node (lf 1400995) (lf 116557896908816) (lf 1400995) (lf 1400995)) (node (lf 56630687883271) (lf 981879284283686956) (lf 56630687883271) (lf 56630687883271)) (node (lf 108807751456828358694338600) (lf 7453331357280361742344) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 15944059559941) (lf 3285391) (lf 120959567364166) (lf 15944059559941)) (node (lf 8633913990596238000266) (lf 1116992771199516696) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573265) (lf 116556554731572) (lf 123709085573265) (lf 123709085573265)) (node (lf 7718199347) (lf 107762072190996) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 89620667072540) (lf 10134659219) (lf 10134659219)) (node (lf 7852204085) (lf 7822257242551085383708) (lf 7852204085) (lf 7852204085)) (node (lf 135254360342726) (lf 117656066375744) (lf 135254360342726) (lf 135254360342726)) (node (lf 9445854497302812360888) (lf 8707664934791293583398) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 1335368) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393243) (lf 927833887450136616) (lf 138001394393243) (lf 138001394393243)) (node (lf 876647) (lf 123153624727648) (lf 876647) (lf 876647)) (node (lf 3326211) (lf 108864805060676) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134560903) (lf 3293511) (lf 7748515319844572790844) (lf 10134560903)) (node (lf 10847144912192706764806) (lf 774704900767711256) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 57729259986953) (lf 11677532206) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846266603) (lf 8707754990291166740488) (lf 16846266603) (lf 16846266603))) (node (node (lf 774698310208405636) (lf 3506553) (lf 127557442535506) (lf 774698310208405636)) (node (lf 130304812884109) (lf 8322088984) (lf 130304812884109) (lf 130304812884109)) (node (lf 133605092925651) (lf 100063074910262) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 9002812830075578630164) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46730922074117) (lf 94568939159596) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107859607) (lf 119857237147676) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 1117005965339246664) (lf 121510733373595) (lf 121510733373595)) (node (lf 1130536563082215610) (lf 107763548586026) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 121506572230805) (lf 981901280086278228) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860085) (lf 963862686750916648) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 6936642379230459625480) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 120959835799626) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 9002956967253887303740) (lf 40134926082057)) (node (lf 7046766631) (lf 94561490010136) (lf 7046766631) (lf 7046766631)) (node (lf 1053962173196812426) (lf 1116992771199516724) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906717924) (lf 81373255860236) (lf 15906717924) (lf 15906717924))) (node (node (lf 11745222795) (lf 89619861766160) (lf 11745222795) (lf 11745222795)) (node (lf 96218677297294) (lf 1117015860944044056) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327672045651) (lf 954865381221597242) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147479) (lf 8707754996888236507156) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 11678277678) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023607) (lf 6715398561528040243240) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605853) (lf 119860995244116) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 101167015591986) (lf 1056887) (lf 1056887))) (node (node (lf 8117414157133615939732) (lf 1008885487810838544) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12685099180) (lf 963864884029063212) (lf 12685099180) (lf 12685099180)) (node (lf 15638241477) (lf 6567806576947399835656) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 127558113624156) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 134156257230956) (lf 155655)) (node (lf 270351) (lf 756683907067609104) (lf 270351) (lf 270351)) (node (lf 1441222253865304120) (lf 7896026213243641315372) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 1892455) (lf 8117333079141820743688) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454789) (lf 3539287) (lf 8560280145480326545468) (lf 92918464454789)) (node (lf 10920940896786378440712) (lf 954857684640038936) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920481182758551566) (lf 102262903357492) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 15906668716) (lf 107761535320076) (lf 15906668716) (lf 15906668716))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466419) (lf 756690502795198492) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 102262903472186) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 114359142055956) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 116561319460916) (lf 12282159251) (lf 12282159251)) (node (lf 35737953542169) (lf 7895990182247599030312) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709890978005) (lf 123159664394326) (lf 123709890978005) (lf 123709890978005)) (node (lf 1720445434587955310) (lf 115460666966066) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 1597587) (lf 3162419) (lf 9002947954557074407474) (lf 1597587)) (node (lf 6509830173) (lf 1008885487811067920) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 113261241024556) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454243913) (lf 6936777487219280986120) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11476770955) (lf 3260771) (lf 127556503011396) (lf 11476770955)) (node (lf 129204361732267) (lf 116553870114840) (lf 129204361732267) (lf 129204361732267)) (node (lf 62127843434569) (lf 14227767348) (lf 62127843434569) (lf 62127843434569)) (node (lf 111225898279995991999184976) (lf 120955675049996) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 7674566190327676371080) (lf 1335320) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8929061901273685835922) (lf 85766739230748) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 990909030104334484) (lf 14362001472) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13872496543863466164280) (lf 97867675353126) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946378259) (lf 1008908582051905594) (lf 1946378259) (lf 1946378259)) (node (lf 33539064487979) (lf 9150404808059149271080) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345474257) (lf 1008919574550937678) (lf 141302345474257) (lf 141302345474257)) (node (lf 8657969217) (lf 134152767569976) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 8560181064089500958776) (lf 10000375941)) (node (lf 6778429485) (lf 927820696397660176) (lf 6778429485) (lf 6778429485)) (node (lf 127007486173319) (lf 94566322405420) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355080093924) (lf 8707709954294892953608) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9887652997286160605194) (lf 3482023) (lf 120959835799626) (lf 9887652997286160605194)) (node (lf 7315234859) (lf 116553870213144) (lf 7315234859) (lf 7315234859)) (node (lf 15034097808) (lf 8322416692) (lf 15034097808) (lf 15034097808)) (node (lf 16577880275) (lf 127553281785876) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 954870333855924252) (lf 14161207443) (lf 14161207443)) (node (lf 7852171285) (lf 1008892084880932892) (lf 7852171285) (lf 7852171285)) (node (lf 1794139) (lf 136347764326464) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 8707709970787567370278) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 14228414548) (lf 18143888187405) (lf 18143888187405)) (node (lf 846779546229620890) (lf 92367298822184) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1990885) (lf 7231754255613330292744) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 120959433146436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3293515) (lf 108864268189756) (lf 11208417415)) (node (lf 127005875314855) (lf 85769423388696) (lf 127005875314855) (lf 127005875314855)) (node (lf 12101532530700077023240) (lf 11677958190) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16846250187) (lf 8117504215927661133832) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 3391869) (lf 129757136912476) (lf 1140973579)) (node (lf 1062952877763674252) (lf 15033171992) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 133605361377491) (lf 12214730806) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 103364025614356) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525670547) (lf 94568939257900) (lf 117108525670547) (lf 117108525670547)) (node (lf 828762948696850582) (lf 8265096193911231774748) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020867820241098) (lf 116556554731592) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 68727329366109) (lf 1392682) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 103914654638229) (lf 119857707090010) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 783720897457799212) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 8117233999950018412552) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 129756331606096) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 9002839868166017318962) (lf 1138821)) (node (lf 1288047087359016974) (lf 756683910557270032) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1597507) (lf 954857684640202796) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 97865662087176) (lf 6912794663) (lf 6912794663))) (node (node (lf 92368641532038) (lf 3490139) (lf 7674737355146901635140) (lf 92368641532038)) (node (lf 128105521160329) (lf 95661806960664) (lf 128105521160329) (lf 128105521160329)) (node (lf 131405666967755) (lf 119852807749684) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 127552744914956) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389073414974177288) (lf 1008895936393117712) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11289668611578937106450) (lf 7822176177757792567324) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 12544308438262509879364) (lf 954865383906115642) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577880279) (lf 115458653700116) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 123158389325876) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 92363808997416) (lf 35737953443865) (lf 35737953443865)) (node (lf 123160135155924) (lf 14630649946) (lf 123160135155924) (lf 123160135155924)) (node (lf 2056439) (lf 129754318340146) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1409359877) (lf 3359031) (lf 9003001997752602951730) (lf 1409359877)) (node (lf 4362346513) (lf 9664200720) (lf 4362346513) (lf 4362346513)) (node (lf 125357547602052) (lf 123156845821996) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129454227497) (lf 7231952413996934955016) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11476885643) (lf 3211625) (lf 8707908145663846449220) (lf 11476885643)) (node (lf 102816082649227) (lf 8321925144) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843434513) (lf 917556) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323209296) (lf 91269397528596) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 936836693155217544) (lf 117660831105048) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4094074931) (lf 85769423585308) (lf 4094074931) (lf 4094074931)) (node (lf 1098999269653250196) (lf 16643981376) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775554745) (lf 114360350015526) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 1597504) (lf 10537361555) (lf 10537361555)) (node (lf 11585104750433446281242) (lf 11274813480) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709823778976) (lf 963886876006727764) (lf 123709823778976) (lf 123709823778976)) (node (lf 3162371) (lf 114361826410556) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3178821) (lf 115461069619256) (lf 1105927)) (node (lf 1315106070263562244) (lf 954842294161932304) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1035945575395639430) (lf 11677368366) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093864) (lf 107761266884616) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 95117487743115) (lf 3277173) (lf 120960238452816) (lf 95117487743115)) (node (lf 4094009357) (lf 8322023448) (lf 4094009357) (lf 4094009357)) (node (lf 63227623530515) (lf 1008906378532094006) (lf 63227623530515) (lf 63227623530515)) (node (lf 16309182643) (lf 6936777493816350752788) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 107212853706780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1008892084880998428) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191374922) (lf 14630469704) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 8389615675) (lf 8707773021182350671910) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 1335408) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126002723126591642) (lf 119858042454056) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1990887) (lf 8117197971152999383048) (lf 1990887) (lf 1990887)) (node (lf 3260685) (lf 114362497499206) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3457359) (lf 9002902924058358759484) (lf 1122313)) (node (lf 8486322024707362447522) (lf 92363808899096) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12175328519691862294538) (lf 100059853537332) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 3154239495) (lf 3539325) (lf 134156257230956) (lf 3154239495)) (node (lf 61026049810471) (lf 954876376337989656) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056162730178) (lf 8265096208204882935862) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136355885498580) (lf 7748515297854340235284) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 116558702747794) (lf 981879287706239020) (lf 116558702747794) (lf 116558702747794)) (node (lf 1107986125593821334) (lf 1116978477817331740) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1126020317460381850) (lf 123153624596552) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 114852675792889672658419804) (lf 134151828045866) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121508719763613) (lf 123158389555296) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 819749693805723692) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 6272640657369000624136) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 127557442535506) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138823) (lf 3424553) (lf 103366038880306) (lf 1138823)) (node (lf 1269911) (lf 8264916043329066860560) (lf 1269911) (lf 1269911)) (node (lf 680003) (lf 94566322012204) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 111059801817096) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3440993) (lf 111063828348996) (lf 2885787659)) (node (lf 1044936279962468488) (lf 954858784151683096) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 131405532717255) (lf 8322023476) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 101164465455116) (lf 16040943823) (lf 16040943823))) (node (node (lf 79724190736521) (lf 94568939094040) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816619585683) (lf 774704902646890524) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470319301) (lf 116553870278720) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577650871) (lf 127553281785876) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759285257) (lf 927841589735833654) (lf 31337759285257) (lf 31337759285257)) (node (lf 94300641436780481642561560) (lf 92366493351976) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 121510666338460) (lf 15033401440) (lf 121510666338460) (lf 121510666338460)) (node (lf 8658067577) (lf 108863999754296) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 106501) (lf 3359035) (lf 9002857885863061717048) (lf 106501)) (node (lf 15100813469) (lf 954842291477479440) (lf 15100813469) (lf 15100813469)) (node (lf 47834058006599) (lf 8265096202707324796972) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500509225) (lf 9002839845076273135624) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1155085) (lf 3178861) (lf 8117504250012521594950) (lf 1155085)) (node (lf 6862972516324592599178) (lf 954863182198259736) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192721) (lf 113257214492724) (lf 62128917192721) (lf 62128917192721)) (node (lf 7852679219) (lf 97866467393556) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 13087244312) (lf 5570207763) (lf 5570207763)) (node (lf 64324987412501) (lf 837755296893321244) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 113258019799104) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641238713) (lf 129753513033766) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550627475) (lf 136350381572160) (lf 12550627475) (lf 12550627475)) (node (lf 138001394393267) (lf 1116985074618204200) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 1117010363654537302) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 127555966140476) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 134152767569976) (lf 4765048839)) (node (lf 56627600613383) (lf 79173159616528) (lf 56627600613383) (lf 56627600613383)) (node (lf 40136939708425) (lf 11677466670) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 7674737322161552801800) (lf 7315742763) (lf 7315742763))) (node (node (lf 95118293082253) (lf 3375481) (lf 8560280156475442823248) (lf 95118293082253)) (node (lf 103915460059277) (lf 123151745351704) (lf 103915460059277) (lf 103915460059277)) (node (lf 102158438020455122562727954) (lf 12214403126) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 97866467393556) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801122323) (lf 11274838056) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957927) (lf 113260167282716) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 1015880) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 97867943788586) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736230924) (lf 1008919577168183374) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 11275305000) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 81372987424776) (lf 1925315) (lf 1925315)) (node (lf 3408145) (lf 134153707094086) (lf 3408145) (lf 3408145)))) (node (node (node (lf 22541666230281) (lf 3162451) (lf 8560226102284798001212) (lf 22541666230281)) (node (lf 1384489) (lf 92366493253656) (lf 1384489) (lf 1384489)) (node (lf 1053962173398212802) (lf 954863182198259764) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13429788193594314408036) (lf 8707908112678497615880) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9731956871) (lf 3473791) (lf 9731956871) (lf 9731956871)) (node (lf 96218744414351) (lf 1117009263874179096) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 1116992771468492854) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 7453376399873705295892) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1116987276527599660) (lf 1237015) (lf 1237015)) (node (lf 66524279136309) (lf 94569274638376) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 13825343566) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 127554758180906) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 121508719730829) (lf 79168327057424) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 11543150636) (lf 68723570745373) (lf 68723570745373)) (node (lf 827461) (lf 8560036922513145774088) (lf 827461) (lf 827461)) (node (lf 3490077) (lf 1900648) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 9002893911361545863218) (lf 1204363)) (node (lf 1318945) (lf 79169669464080) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 1008900880974020652) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 120955406614536) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033385995) (lf 3539297) (lf 8117513256112264724548) (lf 5033385995)) (node (lf 10994736874783114616842) (lf 100059182432280) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1071971074416623758) (lf 123151745351732) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040714415) (lf 108861046964236) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697043081) (lf 107214597963800) (lf 114908697043081) (lf 114908697043081)) (node (lf 837769598262853778) (lf 774704906136551452) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330671253) (lf 136347495497792) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528306077753) (lf 9003056024455457079316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428896601853558792) (lf 100066497888310) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16644513974) (lf 100066832859176) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401323032608) (lf 8265096221399022469198) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 8658034801) (lf 1507384) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 565253) (lf 3350935) (lf 8560172056890246201400) (lf 565253)) (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 1008900882047959084) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487591464) (lf 7674692286165279014920) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 24740152582149) (lf 3375473) (lf 127556637229126) (lf 24740152582149)) (node (lf 8633913991695749628042) (lf 102259413696536) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15034097870) (lf 1008923970718318644) (lf 15034097870) (lf 15034097870)) (node (lf 16577896691) (lf 108861583835156) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 107212853116956) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864341) (lf 837755300919853084) (lf 64325255864341) (lf 64325255864341)) (node (lf 118211594469526) (lf 123152819290176) (lf 118211594469526) (lf 118211594469526)) (node (lf 1153058410315284664) (lf 7231952430489609371686) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698373275) (lf 589891) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 963862685005971496) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 1117015861212676192) (lf 942187) (lf 942187)) (node (lf 3408135) (lf 111063828348996) (lf 3408135) (lf 3408135)))) (node (node (node (lf 11208302727) (lf 3424585) (lf 107764756545596) (lf 11208302727)) (node (lf 100617059377319) (lf 85766202163224) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 954858784151896110) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 111059801817096) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907479523466) (lf 3539321) (lf 129756465823826) (lf 774704907479523466)) (node (lf 103365704237196) (lf 13825064984) (lf 103365704237196) (lf 103365704237196)) (node (lf 118211795902611) (lf 1116992771199664182) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434676557187077582389332) (lf 6936804515414115024916) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46732801155093) (lf 107213926858796) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802102669479) (lf 123155772080156) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 113258019799112) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732084845) (lf 108863060230186) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386186381) (lf 1008922877850550356) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064438813) (lf 1008898683024703528) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 7231790284410349322248) (lf 1597603) (lf 1597603)) (node (lf 3522833) (lf 129755928952906) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 120958896275516) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 94562295316504) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 100063880069172) (lf 1695823) (lf 1695823)) (node (lf 130307833233580) (lf 93467883945996) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892706443) (lf 819744752043212816) (lf 13892706443) (lf 13892706443)) (node (lf 130853629149350) (lf 123153624596504) (lf 130853629149350) (lf 130853629149350)) (node (lf 51132995624981) (lf 102262903406650) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147447) (lf 9002902902068126203924) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 10939269172) (lf 5838675991) (lf 5838675991)) (node (lf 31339772715033) (lf 783718698434543656) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725987057749) (lf 123159530176596) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056879) (lf 103366038880306) (lf 1056879) (lf 1056879))) (node (node (lf 8117414157133615939724) (lf 79173158895632) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685099164) (lf 1008900880973856812) (lf 12685099164) (lf 12685099164)) (node (lf 16443613413) (lf 6789167505832317108232) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 129757136912476) (lf 3473695) (lf 3473695)))))))
set_option maxRecDepth 524288 in
private def p35689 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44360dd910c973b2e7428285011de12e76787850d21390dfe1bf920f14de0dec5ce520f871e483a1bfcac319920dfc5d644f3883e13ca84fc505213d1fe642687f899a708cc6694ab1835a1d44265855094db0ac41e44431808a10c2535c89711b3236c46c438187022ac4536837d14d52ac61c9838317350e061ca838107222ac2911c0d70401438e30b8648957b3c74856850321c513ce36784f294f32af453c5221883e1064295507d9dda41f428190629fe73f3476585031fe513ce0a684f299a71ea42d091a108152e9e20e866b0bc12b362e8801d04e5208641f8820957b2af41c7837b174d2af65db837f19a529e655e8a7906f22b3290fc14309e948761938029055e06ec1e6521b80be09ca90cc61f0c361e5290bc2a3079148562818e4ea427107c0a184f2a423107c279520f95660de4561520d91661f1e44887c6a4170db40c5808ca2733f5c7f084811fd1208e89c8822a41303ac17a52078cd602cc15e52058f2e1b643b95203846a035c09542cb9cfe3a141658e90a23b17a431e50a785fe325634e86990bc131f604b82a0955b2ab4853845d212120661668818955b118c22b90be953f447454f8aad18de0e4c63e4aad86f60e0c64a4a9fa23a2ab454f837d154148063c787890e8547fe6c78d9b0aea364a8fec7990ee547ee36086c5079d44de20a8659226e47da8fcc03923e947de05082a0a3eb17bc21348198bde195c208809700720a8440c842690ab224442a51f3826e00ec1a3850522b645568aa81628fcb22443f248798bea21e443b88bd11c2202c466824f072a1b8a8cac5ff0dd9458620881cb22c2465442b87e7907e1f9a8f8c5cd0b9e1d728f7c5c50b8e1d72891c621224547b625e91eb81f612728f4c69101d60bca460c8e711d223028f3c0f9025547961f6840aa3c71e7420450fb81ae034487d80630051478620885ef0845477e2f88657012e45c414f91dd90ca20128edc23901c5476639887390f29475e18280ad020a11ea8eac0a1053d209e4708826825f30bc33a8d96825304bc10a8128a3a703ec09351d18bea17c485951cf829a13da3e1c7c310a147360198422a397106c032810508a14726014912b06360daa8e3c0a908f147163438029035e08728e1c4b7095628ea8e0c841237f23cc41151bd84f63aba8ddc895237323a43f940e381f204b206fc0df001e038a138c23b04e146de054847aa24708ec89151b58bf61cdc32451b3841604428d8c1ab0aa546be34886aea277041489d51ad815211f28d5c75309c215aa8d4c5f90cbe1a028d3c0f902514696119919f2347168c8d0c8491137227444d519f846610328cec047227a00a28cdc751035a0eba8ccc58d0b61465e3ad8794885f012c21742038d9e05341914201840208441015195866e143409a8164a3270e3c1bf8ccaa32317ac127518f84f64636126918b8102462640387c391c61f0a8c3c04702d546160a08744a307070c2cb51818386151c2cb4745808e07c40b547418e8a1e2c3a044b988ca12e28bfc8b9101145f643f88f30fd112e608686a5097145ee142824ca2f300b408680c4a2ef1ec442751758b92170c22651738ece142c3725171806e0b4c128516f8caa19e28b6c3b9043922e646a88b8a2d70d0c8b3c7690dc920668b38818a2d31c5c0c7836a90c7218c8b3c8e1109d459600b800f0115458e43188e1100945862f9803d0a1a109a8afc6cd0eb60c928aec505026e05928adc5f5068e09428acc717031e15028abc16522ab202c3f1c8bd0fc5454e43188e10f95454639687330f29453e024842ea29b05fc37e81a122971ca40bac7ed113a23720b7c21504260c0c3c9836c81b305d4008816e8123029c06c408f812200340475143883a450a8a4c61705160d740338272a28f44f40b551458caa19ea8a1c66b016611ea8a0c5e10d421b043ca513f8b7a18ea89ec13f027a087289dc69f0939445e34f84a0a1f707640f280d1043a04f411d80db005207640f290fa90bb08fc88b4815902a224442e513991e622fa42cc8e110c51ec63d88858a2671064899486591c22062414c82910c91ede3db8878915f182421f47b38f6622ba42dc5fd10cd20ae3db882a90531ecc42d48139026238c414513788da1eec40f513591c6204a899c6030a4610ca433c419085d1eee3dd8866a2631e7c392481191c2204240dc8d5103544be44c87db918e1f6a896c23501a607ea343c189031a00a2341c6870b8a1a0a895c18b030e00a2894c0fb01ee00a4271856b0ad2199c23d5127836a15aa892c0eb0225448e0358272a2430504191511f810a021c01446f5854a0c02377c6f50b8e1bba88ed11d223e0e341bb8ab0a23f44746698375159944761c48373070e2af288dce7f05a63db288cd03d09f6413a88bc1410d8a0c8a88ac213042e07fa889c1b1036a11f20f4c1dd03d20872888c215043207fa887c45508c63962882c357073d0c6611d85cf063209d2807d00f220a0cf4194901aa21b1e2415483cca01f0ce480751078672441a885c78903660f2a884c3351efd4416882900f86860cbc807510786863e9a882d009066a40da880d1011aea440e6a884b7146935d625884a71ae944066c98a410966354a87fc387071224d287ec06321f7019c10e50f9809210ca87bc04702e543d6018803b006e370a16ac2d5059639fa879c2330811) (ReplayFast.packedGroup 6 0x211420653118cd61272987c61d089d4c360da858903fd4976119925ca61705040b8530981ea04aa97dc2a925f54c1e4458894a60b102c0ea93038fee2122980d2b7084945ce34780ed22e54bfe1688fe6a5fb1e4494852fb862e00a297cc1af0362447a97bc0d323894b4e0d492d2a5eb06bc0d88028a5a70f8c96952f382fa0682978c36106451fee3ed87faa43b18d403d921ca5df06bc0b381fca477169491d81a291771f4c45d52ed8e1e1e52975c695090d4ba63aa83cb25cf1b243ca52e58d2a0bca971c7b3100d4b660d992d8a5c3018404552df8eb20f3296ec3ef0f3a102a96dc5830f36168a96cc2a325224b5e3c883cca5ab06a4969c74f07614b4611987a90b494b3e3ce92cd88164b2e3ba92c9919e210a430c86111314b1e4408534a58b01e408952c3a49a1ab2960c23100f24afe2d2923b03414af6024842ca51f1e9c94752bb85fa0c0c34c82bca5731fac3ec52b7901e215a897d12f0b494ad68df87d4a567021c06a8128a56310243f681a0a55f44ac1b652ad81e61222955c75b0add4aa60d381d2a54f03540678028a54b15bc2b684db0b314a8e21b92a18e0a061429a525b8d1e496a94fc0ed09121174357529d81d64a6e205926302214a5e3aa9296a53303dc0965297836e0c741e752958d224a3a949c0f925230a8c180528fa4d64a3692986ac91df22243f847fda3721ff23fcc7f911dd4a2e07d812ca51306b43a883b0a50f06b42a95285857e0b8a941c0f924054a0602f8270a36746cc0ea527f8c2e09c293ec601085549ee30a8498a4f308dc2da5277836a15b293ac621089d49ce10c8126a4e306ac2be926f8e9a154a936d17f0cf51dfe8df82f28d6306fc3ad856c8d571ac43bf86aaa4d708949325269a4be499e424889b0b4949963d3840aa4c71f74424526181f20c0292fc7a9081546ee8dd81d4a4bb1ea48d1840aa4b703b42435259918a1aba92bc0a901c1495634784370911494e42588caa4a308e42d8524f847216d2926d2490b491fb63f68848a49708dc2d8524991362322923d16b022548e634f83009fe71a5417a4b9d973a3fca917c5fd08554876089916b0d5d214e3db8852a3eb1d342a851df919e22528ebc849113648928eac821100120667d28f591f2a206474151cd80b6017410e518f841e229a8b9c1110d5a45ae3ef88caa2c317cc917515b81da044a89bc0fd05f944a60a686cf06494496006801902e543ee47587eb034129e611f921c91f7011c87d48f981ea44a247bc5ff0cf923d611d923890f30cf443c48f3883a475a478c031231d23a63d085a091cf17b48b948e38bea45aa470c0a1226d0e061c08a7891b710448fa48d585a6477a463c411239922be01e9160913b19648ea4891882622ba447c03b22b5213611791248883104c220446d882a11b2211c411084510862088420884f104421344d5882e135221fc413087d134e20b84d289b3105c26c47c1909a1f02425c84d109520ce4268832904b213441247ef909a1fba3efc84d0fbd083e44e820e8fef22743fb4871913a21c241fc89d111d1f7644e87dc8fdb22743f6400b907e002a407c83f101d1f4e41f87d28f9320fc3e447b991221ee243ac89110e91f4644887d08f7b231c3de48c5918e2312437c8c710dd2186463886090fb236c43e482d91b620b2440c8db1101217e46d885e919f23a4473488b91d2222a41cc8e91071229647988a48f7f23cc3df488991e6222243fc8f310fd21ae479886a906f23cc41b482f91e620ba45ec8bd119d1f3646a87cc906b238c41a480391c2200a3d7c8e10f5d21de47088768f0f23dc3c348ab91f61e1a454c8f50f0d229e47c8786914b23c43c345c1914e1702451c8a50b81228645185c0900722842e04801915617023ffc8a90b81083e400820e8ff71ffc10747c19006083a3dfc7fb041d01663df80588f7b1f0402c400b8f7a002a3dcc7b900151ed63da800a8f5f1ebc00547f3844e168c44a88e90fe606a40e988e70e9e1dcc44988f3106e0cdc1d7522b8096147c219446f882a11ba26bc41709ad48a620c922aa44b08cc9124431883210c290dc23b243543e620c90f8974f08f45d3521f883e487a8cfc7a9233d47de32c91f6a38f10748e351cf8d9e473a8d6c41d235945c62f89170a33308dc8cc515f847e457a8dbc41d236d10be20c842ea29f10648a742b7847a0ada15dc23d05750ae611e82b8885b10642164433883210ca215c419085511e620e847888ef107423b5121847e4482277c41f09dd09ce11d827284df08ec1374275847609d215ec23d05790c7e11f831e864708fc19144f7883e13da278c41f09e109b611d826c889f106c2274327847e0c9a190c23f06410c9611f8324857f08f415f445188361142226c41b0899112620d84488897106c225447b883a11ea23ec41d08f913d620f84f4a22710748895207883648a2566c23d240d177e2ef8acc840708fc10152458092216a8a4c23b2291490e0259132a48317ec376523f825a018c138523d833a48ee44b87eb91b61faa91cc26d04e6186c1805237828605ca3fec7fd041d48d601e8424a467173c376481791b6205a442c89d110920c646d8830a46306cc0fc522f8dc6109442a88d0a45b1f94468522b8c0210ca914c06b0c421142913c10101fa00a2212c411084948963d485a0a41f3b147da81c91d19)) (q (ReplayFast.packedGroup 6 0x3ab2a45c60908ba18f271bc4bd0899383687785c70bc600ac0089493194e0b4c19983411c5a392471b83251bf20e941d9827d2916383271bc33b06460d5c71b5493826e178c015841729220b4c142824d100a20343e8949529264352a4ac0990f5e03140398d4aa927352c22e90cb2912430aa48c4651a95523e1ab832291231174448548d9e2e43b409b85e300561ad48758ea91cde0b4c1a3948d111e135c406880b0a8e1f9445e915d11ce070c2cb90e4a91b0d1c43d87e7101e058c127807d1a95522e32b824d23ba31f28aad15522e14e0638b9380a91317142e1848d089a005c23d5487807e09426e3c0370062371a40ec2a903760f1a2ddc03b074e04d4150881d10ca20ac40283130b760942a42c01f01c1214e4298426a26b093c12e9135100d520e3d18409290351c4392547f803e0372a3ec5f50d6e093c1888827100951ee96e87bf10814c161129304a8f304ec35e84d6a8ef17fc379547587b22fcaa39c7a30e4a1034a38c84b11bd51be33782e0a8db1ebc3f0546b8cae19e2a34c01701b9519e0209404a8cb004400f80daa8c717e43235461803e0c7a8b3c5050d6a459aa2fc5d506415176169824ca8b715242375459849645fe8bf8678a8af182435284590c755156040920d0c75514e9f3824ca8a3182431d4829905211b2a27c81f0fa24f82a26c24f256e108aa25ccc90706347aa24c5d5057d511e01984250f860202a22c2e905be198415f54438cb247548fb54418b9a19f2a1fc1f502d950f62ff86eb2877175433e537f82fe4dfc0bac17503394f069e08823241150e632f91b6a86300fca18824ea86f173c13754358baa1bb2a19c00d003205c2a18c807285f1ecc9ea542da602093aa15c321063e173ca14c01904e9509e05382bea84b07dc1705423812e0312a10c66b01660afaa0fc031066a4642450c8a10c79507632b8802a83719642365419802210caa0bc5cd08f550568c4824ca8270ebc8fb541188fe0424260540f900a1ec4448540d8d7a200aa05c62100d609d2a04c5f104a245fc8a254078bfa10baa02c08b2807005c06d5401900a203440488590fa222e423680c5095e19e29ffd30303a54ff617080e0a7f7026440687d101914fe6030844ea7ef028432c846ea7eb026406453f18c064fc2370c80b117a1b829f9c6c30dd54fc628e90f8a7df05343678326a7db197c33e53eb8bfa43e29f4c24927cf4f7406253e5917e1aba916c163245a1b8a9f1c6c50641321e1eb8c86a7c3025c06453df803e05c29eec7cd10114f6e2fd86f0a7b307cc87b4b23964a2c8c1ec8b30a7af029c15b444188ba182402984408863180c21853d588aa182488e53d38c2a113a9e8c6bd027613529e7c51b279b050c0b853cb98e22a8c1bd8c88a793094437193c7917a202a9e2c04510cd4f0e35b86e2a7831a4435653bf87d2478a67cc74f1149320667c8c8907b2320267cc3dd07d233e29dec3d9030a1c14184837306a6478c9ddc82f10814a6e3d3822f25354ee695b824ca76f08f411d82fea5cf1b3497353b59dc20d1c82646f58052489c37a53b3807609229d8c603229d4ebe1808303054e098c2f053ad8f16150a9d5c691096a1aba9d4c78d0b694e9e2da821509394e96330867ca5d703cc97553a38dfa05fc29a53a1837e1d6c2b5539f8f561cfa9cec0f501ee00a29cdc58d27331eac9255397a4c610329cac71506dd4e4e3d584c10b690d56382818506a914ce0bf86fd0a6520ee418883aa72317dc212489f9c220a147d148338b4a4e24419889ea71f1a1c2a1519d814e08f48ce538d814e03828ddd1bb0b414e2e41b92d4a7130e0c0be86ff06a94e1e1698e82825f04bc6c953859ff20b4c74553838cea1de29c0c18f0a894dfe37e8724980f05f40bf8c06a6fb052c0a3821ca6f7138c2ca5379808a02329bbc4db0a794dd625084bea57f08b495f4d118e9e1d346885373801a005c070536f84564dba9b8c2370b1a16ba9b7c3e90f3a0e1c204536d836608729b5c1b307994da603c92f2a5e30c64978531185761a5c98853678d3e041424f53659d0a0b147ad5335830a4cd29b1c1e722794d861d88839108546ce6cc91b31b294d7e053935d8cc20aea92fc23324bd4a1e3a89286a36712c46aa4651845e47a43d391bf10821032327c64f0b8619428b9c2230fba1fdc8d947fb8f4a08c48b941118ff60442897c231225e044a9adc4db0a814d2e9a581b9063d4d66028825ca66f1a7c99b535785fa086c1b7535580f206829a5c20326960c829a9c66905794d460ac822103a54d3e3a68774a6574cac0e9534d866a38929a5c6cd0ad54d26021808aa68f061c1b341af835e059c0fd53458612466a9a1c309075d477e2bf822d23bd4cf60c2933ca683050418f533f831e150a8efc5a123be1dca99ec70506120d4c41988aaa677489c1815339883e10742b45337820a0c0a99ac70506a54cce89d8acd24714cc6045932f803205aa963c6dd02c23c72436d2c710d94cb63fc81d4a6571fdc41e4091808e02423f9c5830fe522863d988a0a653097c17f82fd0f26086c1b6532789b64562992c2a32473041491c52a98fa6215a0aac15525514c8e3d98850a64301bc129862505314c7e1e583c70eb20aea914c04924514c7602191cd00514c6e8428ee70a1a417a98cd1df0b414c5e10c812ca62b011421653138fd6) (q (ReplayFast.packedGroup 6 0x2ee02282c51c4601143308dfa80b313e4022802b00b217d40e48259101e02ec4478e47058a198470042598bea0d1c02280590272173432986b509f20024015841710f6234c40084d50dc61c6c0788609087a0964447824f058a09dc3268e770cc2382212cc5cd100a1ebc04c8e6328c63982078c00d0b9a14c422780451cb102ee01585f509f207241a380590ca61ad420b87e7101e45740b1888f049e071c0e582c50176002c0bd80f10b8222f43db86e50dc6135c3a68797072a43ec3ba40f184ee17340048045001a095c07882590d2637f4a4b8dee8d273bf471142599bfe3bf471a40f18d6a13e4022802b001a21e426a8531087a113c72c40ef8132516a02cc5ed0ca61ad420b80ef00b2200a077c80505a6223a02cc059005617b41a281390b9a1ad427c8045001a105c42c887709ae1354298844f01de03c43d7843d1caa060e16985ed111e203478587d11b923992078c0991c5238f47018e55076610e468040ef90b2466c3a881ad107a20fc07787af0132154c1a381cb1e0903be0c1843d1caa0d1c78288d1038e03c41074059805617b41a286530d6a13e420b82cd01de016440140ef859a20144474059812e219463e829f082e21dc3d784d709aa060c0778259087a466c41c80588273376418380110056012c022800909f2206c335865f0ca61ad420b85f50f7a37a409b8139100a202c6f58dd510ca200c45e82d311c6235463e86e50dc61a4c3a787970df622a441c83ae9bb3011402587bd027604dc6ec47bd89f217d400680110056012c022800910361ad432f866b1bd2202c45e86e30dca1e5c3298417100a200c43b85cd09ae1354298874d089e382c70287038e06025c46a87af0d26060c0778259087a1ef43c34e0b9c16397404b843d0f5d37a68b88251058a382a40dc81b11470cd41a38dd89037175435a8417064a0c8c1d2866b0cce198c32f85cd0ca60d1c2fa833d1bd637546ed82d329360d5c432881b1ba62014451824d0c1609dc6f490e7a3b219322dfc5bf09ad3c8633e85cd0cba196c8ec94629e17026432a94008fc7185422641c9859e07223e7c7e30f9d3c168ab91709bc3113c6f04f0387660d5c18f48e791ce381e022804b1bc9239e4738e07085138362a48d7c9c0f141435a81370012011401583471c1a3c0c8ae87e10fc621dc40584d7111e0b0416286850cc2197c70385491c053c0e7068045039639b277ec66105b21a12706c02b1c1a223c77bc2c10d053b6e33086809c1b0d1c28286b5026e38320e4c3410392455c1284eb58cbe11ea473c045005610a44738e229c1b201440688770fca135c8c0915c9ba30aec2e682709b9f19ac23e48e7868e14144734dc38bca515c268d2e3049910a60228e7280130124022804b0c06180421485fd09a2003400780110056370c0044dc991a2504425c4dc38a0a3fea25cc0990189002678b8de50b8e17142f185c31cfa370c6e480091e0a0a14169847b049a11fc402880d0f6221d48b38eff091a12e478640098b8a178c2e180091e01372e2c781b50b3113662c78599036a15ba004c47d08f60a14169824d100a1ec423f91670a8e21dc35a800909b214c42278ef880130a14169824d100a1ec423f916700123be414282d3049a20343e89179091a3c1a6e4cf211e061ad41428dc908fa11ec402880d0a8e11fc3d888770f8e459c77e844f091a14c478584d908ca043400380809b87370c78c4dc9850a3724a0f8eda9b87195404c828505a60934402880d101221643e888b911a211bc8bc80c5019219ec23f85470af204240e184c10b2e3c2233cc6550c571a9433c44d180560044007800d291a18ac6e18e7b09a23c626e4c24d059e0b147758eb509a70ecc19244d18b8e17142f185c31b92524414282d3049a20143d884d31e1a1344782847b091a11fc8b38efe89a30a14169824d101222e440687d1100a216420b80990caa52546e784d108dd134e14282d3049a202445c8805082e1ad42698dcf2932372a6e7c655100619e43138d4a9b97132477b844f1123456419144d38d6a0a14169824d100a21dc3d8847d08f6151c23f84d709a6001c298844f11223be26e4c5e31b922014142945c9b93178c2e282d3050a093440687d11dae21dc20b813b28f252542a3847d1e01370e2e385c50bc6105c6f58ded1b860b4c35a8dc922e22014406880b10ca21dc3e888bd0dca238c3b38ddd1bce372c6ec94790a8e11f42cb8de303864fd26e5c325074a0ecca4d8dd49b93171c2f1833506860cf46ec8ddd1bb60c8c1928357074a0ecc6e98dd50c16195c8ea949a8c5717142f185c30056003c0068e0d21ce1ad409b8417068e524c6e8862b09aa135c2988547089e11f46e48dcb0c1219542a485c11b9e1f8c8c1915c8c570d1c43d87b710ee203c4669191111e1b94371862b0ce21702a49ce71068e239e35a813722e22014406880b10ee1f9445e84d722ba239c2a381c30b2e39b2873c6b5026e17142f1841729260d1c142824f100a203443b87e50fa2135c8ae85470386072c23e859721ce431c1699494a2cf182422e8053087d234604c865508d90d161a29167039223443f2915ca937195c1668c7ca93311746a554938d6a04dc1a38285049e2014406880b10ee1f9445e84d722ba1b942a381c30afa524aa4bc35704e54d663059358a927165c7534e0d9c1a) (ReplayFast.packedGroup 6 0x1bd29d7cc95275d48ee116923aa393176c8e44db1806e36c236fc5ed0dbd507619a947c83071e5c0c143458bda0d12315c5e50c554f0634893c0a70717a4a1852f180ce4bc29b4c79927051fee25787faa3bf1e6c8ef52c784524da294ac7a725294a76117929ca583161496344b389664b023f9c3dd0fe540c63089030907317dc41c4e638bd6398aa0cc03728b945762f4915ca28b17bc8a246798bca19e296cc3f925b149562539254a7eb17dca0c5359859a4fd272bc18b1cad376e0188ddaa61b09fc9ac4dc7807e371a96ec22525b94b6e11b930ca3f3089c96d4a6d8eb229b2208c41123f143ce3d490f2a6bf0b6c9af5419807e108aa09c211043204aaa08c3fd2803100c0d983ce9bc317a46f052578092495a9fac0970cae0a7a9c5c55508f94cfe89e8172a267010c89952e58c0610ca96ac717267d4b3630886130f294a7e2fe93c4a4b3162c92c52758dfe0d4a939c0a701460c0292cc4db224d48d611b85aea17317442e48646a13701a42255093a126118422d9090a12739642298e4ea11f085c10981faa063196c2fc85e09cd318642264e5b80ca087251fca3f096612c45204a3f947e12d46c94e5784ca0db2245c0f30d2a122a728c341065e3b5a726c23501ee0872725ce4b1c9a39a422e8e5a9c9b392c72b8e4d08b23942725ce4b1cd240c472d4e4b9cae392a818ce6908ca423a72dce5b213539a62308e68a047408c1998347204d408e78683351da93bfe811833506663bfa811ced3068e408a78fcf1f20620d1c76c4f1f866a0ccc78f4e6988c6115c85c4e5b88ca116c8494e579cb639a422a8e569cb7117c2298e5aa4374b9c19251f381f60872497c22b033924b6496892f0bc127d6112822f045627d28ebd1d723e632340ac8ac6a3e705840ad8aa0a3af297c592815f168947561848348a1b31a3c0768849108e1f7443888c5253e044a784cf09068e43628e7c6970bc146963c8849ca3371ea48d251918cea1e6435651838162157423e4839807e20e28c0c0a7057945ee11381d2a2f312046bb51678d6e0c428aec4552469455e16d80dca29b1b0c27b50fb8d8a523a785c6c50dd93c1601d9157049d3bf62f5863a9b630b4c6e14da190fe235a526cda11b6212b452645bf8a9216fc077489d911e477444e4e778c0643e2731c285049d3986144921a9cbb17542e386849cab00fca164e3d814e0aea706c4fb1c1938d61ab83209c5318048a74e0b8bca5072704c3871c0f0674702c7ed0811380e991911c8dbf1d9c36f4e01803e05ca6ffc01f02d537f61ab826c91e301444784def828205aa6f5c481087d37a699184249bc721644684de188c6231a6edc5eb22f537662f5824c9bab19644014dd384661ea48eb840c9b934aa4211454d8bd2118c142863c8a9715342a5918e98fb010c1448a6b80be0232474c8690fa6030a473c54928f1239636288e382820c9246dc5ff1df923562fb948689a71b1426948a9a7c24aa446d443f80ae183c21f487b94d61ca243cc17f045a1e6c91e85a0907b171ca0c4839884e4adca43481f874a0ffa40dc6c506491fa62558ae88fcf4b243b847cd87660ff23dec03f2772109a3dcc36f073d1ede07992e48f6b1a4c2064765a4921aba3a8d2a909711c0e3e687b48dcb1e9c2034693a4b2211a326d2c90ee50e861a583a08c1b0d5c1cd44d7883e473a26ac347049d10f6030844a88531e6c3bc43198dfa05fc3d18393081a21143f5888111b2068412dc53508ba1ca212cc2dd01bd095e3ce874d2599072611d8292838f01ac93a41838afe1b5c4748a6b0e4902ee991863a80b30844939405586ae0c64191400980b210a435a88e709f200ac2fa80bb1c0e0d1c0e48009060e060c02a82c5111e2014406880b10ca21dc3f288bd09ae457437286e3038a072c3cb874d0eea23b4472883f106e504c2a94183868e1ad427c80450056003c8b8880510ee135c2a3847d068e45c440288590306397a02ac02b017610a42fa88e709f2381c0e483470d6a105c12b888f23e62014406880b10ee1f9445e84d709aa457437286e302fe071c0e281cb0f2e1d3437e877511d623b4440883f0a6a154c04c87b900aa083a12bc009005602ec21485f511ce13e470381c900b2011400782c11c0a0af41d98e40801302ec21488e71c0e0164004804504ae0b0416986851ce1095e01585f509f207241a386b5008a223c8f98805101a202c408882710ee1f9445e84d709aa457437286e302fe071c0e2874d0f2e1bf4715831306220e0c8a681a10fd220bc41b887f0f7e22941aa92d50a6a0bb4306827d0273015c12d40f18c2e525a05dc04b008a02ea02cc0450096016405dc1371bc9016647384290272175432986b509f20114025802b0022003420b80591bc617d404c80f1100a02ec4518343067a0c941918ddd1bb60e941d983571baa374c1628c7d049a510c40f82570f7103c62e68653082e21dc40187af09aa14c421e8de0817745c41288deb058a19846ea40598852239c02c83370ca61ad427c802b082e17d40e480bb22e23c148aa88051016071c4138877100622f4189831109ae135437286e30ea206141c1876503421c0c9c587e8817710a42fa88e700b20cdc32986b509f200ac20b80bb111e47cc402880d1016209c43b88030fca22f418884d522ba1b94371838301e2071c3cb86092299)))) (q (q (ReplayFast.packedGroup 6 0x564611283e70811563e11d829089cf139c368558d8b9e1754350558b82b20f9c0ce425b82fe1bf411587a307de478c95888451102236412d419d84420674204558982b608ac1f7858523c6067642288490fd61fdc0ce47f983a61fe4902417582fa1bfc0ba558784261502ac2c6ed201d560e10d812cab03086c095548187264dbc36c9480833301bc0cc557f89ba1502aabc5852aad16863cb82270b4155f606c8ee6aa1708ec11f8368912b199471e45a187ea16820ced50b033916862c186d9112a1682abdc6110c8d55e6018918b1bb555de32d8680a39f1a6c8e75575870e381aab9c3f51629381e1158e06aa730dec437496d86e654e24b1c41f083625b49c089629c0f05641f38e06aae3097c1cc8298aadf150429e818d089955b620f841b0a7955ae11f841f0d9e17820b7c25f02dd25e648b89190bc125de4bb89790bc155a60068017163707840704a878082023252ed15907351df611e823b293d1cae58d8a7d150e058452e47278e561df439355678dfa1ca2ab2c57f1869225644b889511b2233c39287812409558e1c38cb09107150c441853caac302ac15d555f9ae2359c36d8ca2aabb367436d8cb2aab7434484c845521692c3e0af8b0eaab32f2c0af8b908b3f08b40be859e90db03cc0c2886caaaf1dccaaac7f903a5554e0bf92b0aa9f1b7465843ad8e9e0eb2a5dc3ed0726478a95dc8d9119e4aea98cc39329754aee36c954e90db10dc382886ca47f05f43cd92bea47b1c7c86851dfa50248fa381c17f0335060e11681830dae1e048ef40c98e0603220bac1750e49167e91e859ea3f3063c1b7517b82b20fd48fc8583112e22543f591b9033608248bd4429a63210a25b4d4b725752cbeaa98b69165d554e0ac815b19752da60af8b689637554c58d8b12aaa705640ad8bfaaaa3097c149554f8ee21e0439246a78c621a9aaa6c3a31f3d552e108856a90db21b42445549846a47ca8bed17d0341551e2c183ef29595516116949caa870e7c1494883831213d2437c17d086e1c1429a8883110e21bc3f79255040e0682aa0c21706dd468e3d491a321e520ce3d0822d106554fe3d285a4aa7b05f40ce553b852a097c1cf829aaa730f9ca58510f841a1222556caad221d52f6a5e821caa6f00fc2135535a27a0642699c4a71a6554ce3c9836f2a630efc10e552f897a493aa96c6ff07061ca2a4ec7a5293a1692a95c7a9257d3816115815907ce38140cf552982920872a93c7a509624afaa92c38706f62fbaa91c7a925611d7e3af88a4aa4342d422b9098aa3f06fc0db84f4aa3b00c46ed845d00a6462aa8dc18f06d9546601f824eaa2f006404555158dae1caa65bca29095232daa86c03f2a1904e63078138aa27084c2da50299e2e0ccc81454db8292536aa88c22507de478aa6ac12529aa04a2445c88b1085543e9be84f4aa1b4ee49fa532d806e4cb4a1153dd806e031c996d3dd049938b60d5932d269d37b673890a908ae4302451c8a31bda0ccc71653a984721e342d8516384724ea2237d16308dd081601d824c8347128c2da419f834608140cf550b8412074aa84c3470a1a20e23f9c79b0fe5481e90391cb05f9541e226810105f94476a70806b0d3e39a2210d11d26461082a82ccb7145212b4661550395a2344c1c98d54aa0306dc88f54ff953e3e7aa7ec1f7080553ee3d192b0a9f3019c13954c78bf6531aa7bca77176a0dec5d252b184564ac2a7ac0a901b953ce894836ea9e30114045454580ba1512a77c11f270953b65c78a6f02b22c2aa75cd810cea3612a74c6751a61539e33a8d56a9cb06fc1e754e38092511aa70c06b04e134d669a84a51a7d530e03394c2a9bf19d45eb514b8dfe452c96354b781fa52da9c4c7a304564e22a6ec6db02be3c6a887ce6f221e393aa5ec219297a0bf2a6dc3b50649536611686ff02fa1e842d288970fd620c446c9275033a0cdc39254d7846a12fc09654d5847212faa69c78d0f261d0aa68c7970db21c92a67c00f002e0232a55c22b094a52aaa66c05f00ba0dbaa65c7a1299308b42d254c78e7e193aa62c00d288d530e1ae8272a9831e343c9873b073d52fe249806b0899511e05281df01c14eee0299446a7134e249dd840890c321842d254bd877202bc95d487b8f4221eaa5dc22b295552e60fa80d8a96f029c17e54b5a47a1692a59c4370a6907460ce820903a144de2479143226d52c611994aaa95f086c09254ada44a468487954ab8f52499c879520da41a0202a54d37d09ed529e3c687930e7521ee43d85a4a94b097c1b654a387262a0a58dc15f1635032e2479142818f032c00180c68f8700cc3e148c780c21f8a3a8c0390ea210423e1c0810f86231aa50c09301891a9e3cf86ff0d4e1ca446c88c2a93f03e417e549d9132526646286a696035264a4e8389070e2c02a4eccb107262aaaa4ccd4319260e34565549585f21a825b8cb7316f20f645b8549381f2524611a812ca91b029c06e5487986a30241ec8c0ca8fb084410c8124a26f1a8489b847aa8eb0514191545d879a4dac0dd80e097e3300ca3a8bf0a8b7047ca2cc04101b9515e11a81f8a887123c8db4ba997720f845d4543180c211328f0c45f23c102ee05d8422a85b08d40925167826a459a47dc23b11f523e610c88f8a1b312d486c51558be251622ddc03722a90cc619885baa83f1054a2146f5a76e) (ReplayFast.packedGroup 6 0x14c8c556d194e22ebc1bd8b9ead9f056c0ce56cda0060a147114f7997a212ac5e44eab9ef20b1475556cb8c32124c35056c9a4a65942b63c0f9024d5b163569264ad8701f40d0431984560c62b2dd65b1aa51ab692986aca8370284a0d530191aa17dc01f9300ad8329c45ea8393175d5afe1408df0ad7b235495b93f49e8717d48034df78bd643c26f9cf431be60a0c13c8df69be737cc7194f4385020a1413d8f42ad7717ac2f885f7215d5ae630d8270ad6f401c2868ec89be709f46f956b58bea17dc7e6568f84f65a3ab59cf67058e3fe2b58cffb0a1a3b0aa42c2831c413d1600894849beb3d14722827d1be93d1613d82851e895abe431846cad5b388c6fdc2c71bf55aae6b18d5909563582b54ce1d04f63cc2b53cfd11f8a115c70e568bad163f8ab52cfe7058e3d8ab51cfd11c3a11747fb56a19c3a3fdc13f8f30ad3f1844b4ec5f90c955796af2969d08be119470a569d9c4211847e4569bab064c5c09691f32b715a6670e82851fed5a5e4e684b1139d5a5634b91ad2bed5a4e2538bc8ad2318dc31a8d98ad1f01448c5511b858e446a875d0eb21a61194738568d85f256dab45ce1d08c23f128c5c0312316093ab0fc23f2c3d5a26169926cac371b3cb0d53e9812e0b149f44ddf8076377ab43c5ef23a15a167ca8f9708ae3842b41c2d31d1145e67fc8fd11fee3f8c7ed86a522f15a06b2e967f9fa23f1422a8ff6acef1a946a95675acee59d2b3ecf6b058e400ab3dc2c71eb959e61638f5eacaf556cb2b8fc908a63f4ab3bc2d105863db2aebc6650d410b567ad82cd1f710b2616482d51ed95756aeb95d4aceb3d6c1638fb88ecb1e943b256739a5a34ac2588d12ace31e9c349926aacdf2d842538b56acdb15dc6be4175870605d2af6cd810b022d82aead5ed2ba959ae1eb83eb181151c63d19471081959a69be84f0accf004c01080e0accb54fc3188764acc718c43574f118f261864ab795ca95af08cc1158ad69a6b3c442808ef29a6734d42588d32acc33a2c7fb8f670bd64cb2b2fc7a7081959767e2950d8bee5432b2dc4ab1a91337609a941c8d5b1e9c3564cd999ba12ac66c56599fea3f147ed8e0d1fd5595e22c845f1f7933d667a837b15f559562f993dca4cf499c8cf56539f3e3fdc38f8ffaa5871e94961526984661ea493456518f4e1aa2b27d25324c94cb6162932cac9b11946e6564ba10a1c7c84056498426086c0935647854a033c1715645829a14aab21c74d035615f42a856418f2258fe0db9611079d5556aaa8774ac7b107c00a8419004e05ac293563ba6b61652afac1b92be958e62708598ac6f17fc78556359dc60ccc806563388ae3a6a93ac665057e581c055821c875f49d410483aeac631624925562f87ba33eab16c3e71dcd51c6a388726ac5751c4a685629847a0b7ab13c05704b90f6e1ed83dd169158962c492768ff30fd43fc5623a29e2ab20ebc15903ad567eacf8d30ac430a6c1ae8294a47b0d047864a01845608845005049a09248f486a50098cb619f276fcedf06664022b0fd61100515876a329186ac37053427a44458082022a036c44500d90746110815903a1505622b90c281075054041561982861492b0bc0130042036aaf1ce652bc64122a01c00d28055856971824a9cfb00dc73e5613a08a414c22a903cac230514a94560f855202d2a80c1bb2a01583611c80fb097a04aab05c36b2c130a241b75607815e5482430c86108cd581601f803b1de1580e11f8149223d58068ac839ea04f0cbc8135015a02a0cd483c55ff81b2053aafec1591dcd57ee30c8450abeb57d42b755f98d8a0c8aafbc0fb093534fe3d087a31a7d57d62b684e30b3157ce07b806c89db13b436855f18f220b5c1e59520a31b00c48c64f4d80a601447a645a1871a1682af7cd9b0b062d8272cd5ef2be2119422c8e58abe339bc22d90beabdf399485a845d21a157b61198227045a297aaf5ceff1146115caf4d0ab066a4072af3d08120be118c72055218cca0afa849d0932a423992af2ce652132118c86855e3832e3c1aaf0c5fb2af5577e2fe957aabbb08d406b8124abb7494425f55cb8c321122a57c213295d4e3e07b818b00d947262e195caa1ff006c00b800d04ca44ac0365037a06e3b7c19b90089373395c8e44981aada4e3a491c92321fe32c41c9891a924726044dc838d12452cfe1e983e707d22cfaac1c2132b05576617182e907f20afaaebc22b044a08cc53255d5959208845a34e0782fe381aad5c6c52b55574e11e82e2ab23199417141d787ce564498181d6aba334b469584ab1a45573e3c8878d2b9b4b34abd95cb8b8a1a82ae4c57d1b19571e2f787c289cb1e443c985db0da2139401455c58f221e34ad955c3879e0ffaae0c66308f556fe07d84beab7b0294051821ca97b0be417d94bca2db5684ab0916cab7705241da831eab730194226510f8dfa10dc88785349637029458d55b78cca0aeaadac0af043956ce90c8274ab63184430d8298ab5f076407055ad8bba13d298bc211262d56aeab5852aab5308641e74d1589023452ac0c2132b01096e1c9825aab4f0e4cac455a582ee0dba3fcc74d0afa06ac3fc55a38aea32aaad0c6650571567e2be8d28ab3b19d4659559b894e35e25c9c15b172556660bf94faab2f15c42965357847a08ec11f9356a97f1864a5f55958c22192aac9c01b0899)) (q (ReplayFast.packedGroup 6 0x4b54a70951aaa53061ca9497ef8e1a0daabf6d2f503f15fae24688c6a2ff17c48bf94188c77182c31d57e9a27a5f9e021817093fb3c64854850321bd21b6115822f13f919ee34a886c839f195c33d41cd839e39ec0e68e84afcb2d646c285831afd025e04b87ae8f9f1f3c0b156afad5e4fd295dc79d0712478c42292bb108510a63cd8428afc7430c28090baafc318049f657df8092036aa45c1b9029d20be2f582851bb64b8ca4543af86ee0c2437f874f075e235ca6843af905e20dc1d757dda9c20414bc057db8ee21e0c35457d9aea64684b2f57d780f2066abeac70b0a795f4e37486e70bc146ee11391baaf6f185422441bd837a5edabcac0412f295f462ea86f2af9f17ec32357cd847216babe5d5810a815f26964840aaf8f056465c57c5af661784238856caf871b043619126af8316649d057bf837e1d6c1e541d7870e075abdec61527f15eee34d8443093d5ee6301842aaf4710742ff97a2af6f06e40144dff801e37fa8d2c217043646942b751d3846a474a8a5c3832295561e946870b2b0d4b2e9658408ae9f5d3c2f057b5a78a04a2955c1bf25555ece3a987570bc15ec607d849eaf5f012c21957ad816211f2bd5c0fb240538060078e00af53184c38785e0af4f012405480daaf4b1eac2d657a38cbe1782bd0c23502555e7e3d59758af3b0184046579b8b1248d2731c3471cc55e6628a921eaf2f04748f95795815200a2bc9c0a3015212723d8c143005111063d8844086231af418845a38f4a168a65ac4b7095e32d28d1c233234550ee2ff943b23295e46a10849caf1f1c343ca57458f4e5d126e7c0b31b9d5e3629c91f2af0301acbc0547f802251fabc5c01300420372bc4d0fd04e95e1e1a383351da15e1674d8e9f08aa3aa2502ca0500f229a2bc1caa300ee287abc0c621089947768ee8250aeff01f403d89f6aefb1c4c2a1535387764d4aaafd2e706413596aaf954f193a1b646b253c98bea4f22995c1a926564b4aaa7c6d72a9d5dee16b80deaef31b2c3638794aeef361465386d91b055dd63008866aee7352c6b984371af55dc630b8272aedf088411189faaedb28d45dd807715a11afe36086bf0f295dae14590e2aed308bc8f2576782ce05a49134ff381e63fcabb2c7850e51499e3d382330962499abb1c7090e0e17828b5c4b50f4e21348b593aaaec3103410688450fd64d52bafc22f06f64c4c9635397845e4e5abaed04f20ae140481e575b8e2e53cabacc70b0e755d5e25c915311a14e5e9cb811286170c2c1a9524d82fe1bf43d1840d108a1fac44088d9125e14cc2828724a35f49348d7535584524d523f6c7ed2cbd5d4e3d29752aeab1e143575753846212dc2d257518726467aba7c02108f95d3607d9490a01b403419a9056ae9714e4034844eae931c2c2a1533d86e64cf2ba3c3871c095d1634880eb24395d0e2e185c72ade220c27a801908995c0670e8ff708c63f12b7dd6fb05065c02ae5c4492b965d0630e8794ae7f4b34323572fae5e193ab9acc812e69505685594151ce55cf60e383030d3e572ab9dc7ab0b6132de9db8029244e017c181430584760c12511ccb72e76287c2538a22ae7712d42578c9a996f32dc6505739845e5b128a6c52f229a149ab9bc22f08155cd669083d31a0d5cce11787a721b2102a411c69105ea208cb31c79f2cc5443e347879f0c621abc46188c9110221c488757318d8613bab97c2910c2e191ab58d6b11f89564e2e99592ae5b5cac5fa8c0b07d23092b95d72919120fb4651572987ca0fcc69057278b9e56e2b6dd6db1f8e40042868ec4ae4b14247e156fbadf63e8ab91cfef1f92140c7634fed9f8e3fb42818ec4ae43088c1fb80c11c5944d61c3837b22695c7e025842cae3b0fa43ce864d26dd5c6e3338476ae33197433f57178d1e129c35756658f3e12c4b3254f3831e4b548ac94e129e55c56a1382e0ae271e243c7873aae2308cc933528d8f5616d2873c7a7251a101a3ffc6150c951eee2fc85cd0cba439a267c41708da21a43dd800b099e1ffab87d0ed08ba430a6e5cdcb28ae16620e7c1cb039e3aeab86c6010cf92ae61c7837915715c2e3d2879b1a895c262869300ae0f35bc68d83ef169d5c1631a86aa868b00d41a252f1828a4bc2a4ac66529295a1e3379686940308a4500557f8e1e55fa69fc79f1a7d4ab634a92ac9cc700c473154198be25062a8dc7172a35538631094e0a887198ca214f218bf23c8290ec4b5243915160308544ae070e3c60647658eca54fab80c2791e69447630d911ca417482c1b680412b015bfe2498e68adf709f479456c1ad825bfcb7d8d2eadff0e441ca8ac4adfb08e42d956fb871e2baab7cc01100320232b7bc6110bfa192ab7ac55903815b9e08f82e8902f309c61784ab18610a1e1438817108959ae606966b163135d6b738d75094a35dab79c01300360232b78d08108be417ab77c0611cd15bb630886a0add73fdc13e8f30add317e434056d99ece3fec7618e8b2db23f6ab73cd751b255b96229845f20d55b8e30093c4adc306843f68404adbf186424b9430adbb085c2b5566facde2d2aa26c5f7007e513288dd11b1f6d3de67bc8bd2adb75b6c76585071d795b6e28585091f995b66162889ca23709f47954eaba2363aaab6bc239097a474ab6ac0f902495b26b64965e8d5b1ab4b2f54958c365252b69c5eb08ba) (q (ReplayFast.packedGroup 6 0x2c410e4cd187ea33fa63dd55914e12aee63d8abb070e3342c13cea50a023ab2c12c2bb056e608e33483cab04318743858450b03f00e4211581d8e1a0dba2aac5990b2a1554295537ba6f61662afad5f50b29606e07d80f508f5606635b8312b02f49cc070581585d2029c170447588ea127272ac5f71ca945f60bf917d2745604e3d5870b0e85604607c8302b01f1c2c2a045a38356168ac06c7ab2a5d602ebe99758a35f18d43d284b1235d1aa646086a885930f4416482cab0130b441678e90a3f31c5c8fc4f919f220ccc7654e0388c6380c6f0544fa89e526ac03c2ab268b1d641e7483b87ba0c249a2883b26695ff628997fc8ab7199c2ad847cb00b1234bc058038b9e171c32358018ab65c6abffc51f2e3d5226a44848d10ce00340079417089916ee1a385baaffb1b0cbfdc55509e95fe619a8343068e3b3a76ecedd06660d0480d4edd9dda0cbc76e526384be0c0a353d263021d0e0e1c186a6a60f0dec3564e2d8afa38b22d1c2270aee168c9838550afa31714be852f386f64bcaa8ec2852a392cde29180d896472c8c59f83db166d5fde2fc867cafeb13e406c96daafe7171c33e57e3895e5b129c5c52f271614aa916c6b5026e48b20dcc1b909c615a2be5c51d25c947b6054916323d91ec611a81fc822b010c3d8410f821e081c08a57558f3e211442388d9118a5d54394579b82fa1f023f4cae70fd22b7abc3c21707954d863ce81ab0afa4c12935c3d724d606a49b048bf8b86173c37943a18e360e821d7c3dd075d1dfe103877f117d5dde082950faef2543ab78c2b72b6b02acada56bf84f209ec7085655ad7e3ca2b04c70d0e8556b62ab84eeaabb5ddcaa7955cab3726bc4d58028925724ac4938028aa87550cab18aeaaa870e241c98aa4a627067c1159312862304ec18855358bd6092a926c22b249941865628ccb06ea322a82cd06120b6116482c54f38c8619142f0543daa6a087278fc5d90b961a126e4c03908464aa406145b58ba6172c3234381a46a0e040f982372f3637222a2c545186a0f64604454587da0f5468644f18d064e121cec23d1d5625a21c0c237251a48d42c6931507021bbc34196b11e823fe21c0d79b246a163411b85b50f160e04278928d2506151478f839d01ae56021ced56d0a82150cb0d8061073a052cad692f4873b150c06b81f923e60fe4463839d22d25824a79439da816550c1ce8a9f1d0543c682995d29e3f035cbcd9235046e37262da878b070213c40ee95810a821bac2ee97988dd755b42a0821d02864e722a2c6eb246a163411b928d287a1bbc06b82c12f3616d43c5838109e24c5408481c3006e43c4acd85452c1a56042a085432c36231c8118dc91e3d566e06b81f505d11516ab6901f047e586c2a2854122b25fb40c483f9063d1bae91a858d046e4a34a1e86ef01ae0b04bcd85b50f160e0427893152ada1e3408481c320a6566c3759655006e231cac0812b0a824e74b0d81431e3e408c6e4901faf0e407c1998ef49b93117c6e4565581ae5832acdc5e327da19f48f685cd0baa50c4441554d8bee17ac81f543daf3648d42c682370b6a1e2c27893150f1a4a34acd943d2a9a178c2fb85f50bd64fb433e90b123da17544638882aa9b00dc160810903865532acdc037058248d42c68237262a4a3408481c321e25536128880d0fa2031a878c5f70dde47422f9c5ef0bd217cc87854ebad62329aa51c539043937266e480c6a61340f482785031dc542e6b60954c9e8353ac6144d8bafc64242324c5d30b961922278c381046e16d43c692352f364a3427880d7022e03340f08683239a0874bf997b108f22a1c6c58f41225642e414794fea1731a0c8bc4f418ba6172c32391789b171a0c85c917889e30e0411b8f412612414c27896f9273a04aa278d2351e82414c98484f1070208dc2da87890b1a4a34b06812b087a362c9ce50538bb2172c33e4d8b825603d413b943d05824c5408481c3294607d46c5905321324354b2a8ea0a0a7566cb7890531d355bc62f9845327ba3a7aacdd0ab08a6430aa51d4132506515c0a083cb28894c262eb85c90cf9482e2e1844e9e8313c491a858d046e16d43c6878b2f364a347a08dcf23da10f43779581058204240e191790c9e0a3413b828f06da2a7c74b905720a717d49ee4f4185c613c611b979b09e2583498484789af33034a518c3290df17342e2864689e348d4341858d046e16d43c6878b2f364a3403791ed09e2193c146828f2b020db49c28c051856309c6068c31183230cc541837d10dd13c621e93151af213bc27886c30286595c6c5d6b11a9535e63418d7903ea362c6a68d4b1832354c6a794e70996437a6c5cd8b2ab63d04b788d9b07da34b27a0d55b2de2566c25383ed1a4535e67a0868320a635e46c5cc271b1630c2829cd811ae6362e253955a9af327f46bc8d8f1aee36242658437217535e633a8d8b1b3a35e4acd910e9e831a0c6a58c191aa6355c33a89fc860b08f41824381846e034c8f380d32c1a08dcbcd92350b1a16d43c580d307021bac00894310b9e13d4be546ebab02150a1c0c087046e4a343278045001e00342da878d0f1648d42c6979b2fe65fd4375920b04de0e047a090532c2609f45dd57f5810e0e8a905c087008a0034375827124151bae32785c30b9e1bacb6090572c263592bf9c44b089e47b42e6847cafe3) (ReplayFast.packedGroup 6 0x1bfc3f5882d106e19c4b43971d0ae214b40a8892f069208240bc82c70b820ec4415831490f31e742ed85c90bae17444af891912ee21e4a4049719eb20b147414963935e0fa41f6895e928f03e493148e78b16445a469c2531fe5233616080ee90f31bf437f896290a7106c20f817f02fa2682427c68f2fc51b8e25f84c7084f03ec250441d8f3a4e5a1a6c43725590c4e3d386ae86230fbc9a8930326dd0a0e9ff9736848f09ec7074245844a06ac0e9413b8e9a1e743b940579ece0b14745401d8506091400e80570832107c65889872ada149c4c48151132658f448d91172736263443c898e80af009c00a84f902e2106420f88e71fda13fcb92401d848e03bc20f813b059e00dc4b885f7003a13e44f294b920f61404842401d884e619400e8419002a106c02b808d051e59fa02bc41f10a6015a09dc41f048e214c213824501de0b04c3280230bae103c20c85d108361074427834d2122425c84e90ab027617d437188cd104e0c44189834b074a398415e8f491ee6183c6ea434d884e0914c32841b083e17dc01f89c104ee0a3ca8c834d100e42eca1790dc909f009c20c8015083e13e44f2816d03e6609c74d4057884a213c42b882700ad214e35e86b721c1015e213824501de0b04c3280230bae103c2e8841b083a107c8b090cb21c2430c09d831106260d2c1d28e61057a3d447bd80570142002a213c2450506106420f903d209e415c2fb86bd0a021b8c469880f0bbe09dc4e04247848e0a0c7cf4247804e0054a1f82451d86107c658986d0e6e091c7f5434d81de0b040118419002a106c1a6842513c20374bc2434db0ca17444278857104e203c18885df06963984b754247848a619420c85d108363f147e88ff727064574b75884f1cc2209c1a58310848b0a0c07785db0b92106420d8245065e09041238333066a214c2138947069a3bc47718ef930da1bb439b8f1708aa37a49ea4947804e005499c8f1a884f0ccc21388e78832107420f8ef10a4e3c047878f150a9213ec4a34427883e27747f584191f8a03bc1228247002a009c0b884f9084e213c43b88e71fe9214e0138419002a107420f905f20f642148388ee702e213e4290907f10a6239aa1fc52102e14ce60fa816a85070ca4141434d8a4250fa141c34d04ee17242e882830c963fda2efc5f72a310d364b898650836107c7f58fd10bee4e0ca8c8ff7100a209c188834b069a3cc414685dea18f09e479850bf8e1a0da2431c4530902607c43188d09d4f06cc1e34ea5a0ce115484049e1b0ca106420d9785023e27824e0d865002a007404640ef92e203bcc32801d002a106c045808d021209dc4ee89c10bee00fcc30880d0fa2215475284b91d3d3a9620f841b2176009c21384f90a064f6477c49c1938225c42298ea51d4e3f8a752cea513b93a9ec32801d002a022c08f8e8a9d4b619400a801d011a09dc045810912e200e404c80c50fa22034c3049e1aab6114c22f90be93bb10747ed497188323f12077d865003a0054077808a8f7b17dc3de40ef82123a9c4e09865004e007420c8015083a107c04682771d4a425c84e8549218e251c293816b0386445c4b880d71d364f7406385b90f9621640774947883a107c4ee9339222e159c4f082110f1216c44a350c7883e106484e8027002a13e427f81711de13a96c328015003a023413b8109004e106c20f85f7007e09344068855084e13e427d850921763c3c229816d219a070c08f93dd1d493a9e4e09865004e106400a841b083a429485e90c70bee00fc22990cf30de042408f8ea7013203143e98857084e13e40b88fecb0df619400e8015011561b62ed85c909f21bcc4f24c8786860d0478d4b3f990e2cfac35c59525560ffac34c17113c9619e20c841f0b1a149280ec329203950fe0138015287d21e62ba8878b0cb106420d96a71381618e19a9160b0c317dc126585f8db23feabfcc78f0f121cfab13c60f2c4d48862e485d70d01279620c841f173926864d0938113c93e2e0fa852a9dbb05ac91049dfaff23b723fec17d0ffa4d424a4cf8b066a40024a3c9470b0a160c4ef4947928e15fc4a4555782c21b74aab556d8e1655b286dd0db214a14048744fed8832107c7f65117836a4ce26d0c105222d1c9695e971f03f514ce37e83930a663684392584fb09e2f42beed7dd0601321e1f78b22967f2c8c59f8c86872b16145af4391872a0e44567504da09a0ce483c585d8aca47ba846ca3f17753bae77583472119616e99b8e69060560be151982eb0b31e542b09856ac7758ec2cc4eb5891a3ad2c2bd77909e961561fc9230b0a761341b65851aa8e2c2ac27cb0d2a8e2f5ac26c61d0e2e4fe2b07c1bb2c1d612e2558bbcb093426486a850d1e0d3a6601b803f1d31611e30e870b27f1611633483bb057d610e5bf92ad1761610611c928cb07f196c32e8794b07b08e42b885aea883170ca2053b98bee4ee2214c6dd085160ee78d83351dad10a62bf842895570d84a984a67965e299c0b08aaab0731e243685837a5ea08d410e812b019a44aac1ac65b0cc24982a1ac1f324690bfe99b95c105fd49e62e2943485670acc34c926085ff450c17f4acb8f5649e255dcabb15960dec1ba8c92b067137cc18c189301d60be1ff82e8b05b1b0c27a447581fe11d29dcc03f27721092c15c23902552b2e5558373159560a699b9142aab3))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c198897b0f3a09540c2823f04760724312891704560eac85f896112ea0dec348965f1f265b247948f7d10821d8c1a888a487570cc44ae85dd047e172cac243a7847e4422173c25512ce0b9c1d389a31312250c012801312fe24840b595fc875308fc11d83aa874f08fc11d83a7132a0ea41d5c399217d0ea64bf89bb0bba172c4db86ed0db23eea1d3c2ef061225fa177c23f1efd0b9e4b3962913760b9c48180d712860fd44bf42e793760b9c1d389a285cf0424b1489892c2d095617382551376259c4d182ef074f0f744bf42ef847a0b844a985d904765fdc88d4255847a25dc4aa82e70bba172c2ec823b0ba625ec4b282ed0f3a3cac13c84071092210412a822b12f10bb64e9896684ab061411f823b047a3cac7ad8f7f04aa0bbc17683a912c233e410786f72b490cc611e897685cf0b9c4ad83a7133e08fc11e83c7036625340c28255137608ec79583e713210b9e11f823d078e06cc173833112860fa449e4331830a08fc11e83c703660b9c1d583a70a96095442983ef07ea26c42be87fb20a6214c1d2823f0b9608ec11e8f3d1e4a3d4c3248f4f0cb202848fb833110ca3ac4402922b11aa3d2a3fdc3ef12ce08f4a374649802a17742e585d90ba65d3a2a5c99507de25021d5c95307de24e2173c18505ce0eac12a854b12a10b9e11f823d078e06cc1e48747074e214c4ca896113322504112857d05cd152e11f823d078e06cc429895312b224e43ce822513250b9e9b082e7259d0eae11d85cb0bb20eac33e8f46875708ec1d28853047e08f41e48747078e06cc7918f3b28de259c4a8896f12760de42be822526c2193412b8037066a17d48ee949a874f08fc11d823d07920f1c3c79540873b1924b50434f8352555a173c66f016e0b9a182c0b7131d06164be823b047a527c0c2897d13420e74261418592fa0eac0c2877d120e243c2568910830b0eac4be8185047e08ec11e877d276e0bf43c987910432086c9ab83cf120608cc47f8305122623f441a8373234615d42bf890926b62432182c90312020f64489418592fa06149db879326ae26544be8185047e4edc3c8823d04760bf410c83cf134625fc1848f84830b0eac4be89a1047608f41828185074e1fec9db82fd0f261a240729357069e265a1d3c305047e08f47c283a71ec50616487818507b227c20c2c0ed046208ec11e93b705fa1e4c34487910432086c9ab899d030a0dec49941858f5243cc8d188490ae221c42448487086a11ac2a1856d13c6279c38281850a950c164be83ab060a08fc11d823d276e0bf43c895a91351243e4d089d8860b2684182925d0ff6269442989d50aea276a3fdd73313790c164d0823d07a20c144d2890f12ca58a417080b70cde1fea487c2cf05a21fea1d5c39d12fa26844eb89eb0d1e08fc11d823d0efa4edc17e890f120e1e4c3c880e504324d5c1e7899b134e26cc1a7c23f047608f43d3822f1f0a3d8c79783a907560d3c1a8918e93bb1e74bb44907873a25f44d089dd120e243a4eec39d12fa268425b84af13ad241e255890693a70f644b249c984560e3c2eb4023845e1e9c0114305847e08f41e383c904321e4418249c1a7360e8a427c22f109d26be1ec97369343041434f8304873b25f43be93b70f1a26bc925905313420e724d7c97d0efa585c4d5d053073b43c41ce49a1847a5094bc54993847a0b8416f866f016e38b24c7c66f2ba5263684483352031262611f823d07f23a9a4c3c7990cea1dc24bbd05305c1258e78f8eaa90a706fc429495f802a03ec0c787172c1647ccb0180a50255253e11b858d03f51dee386839a8ef31e7420347778ef21dec3bb494b886e21ac43f84890f0a52ca49fc317079d24de1e583c7126b19a471e492f8d1e175a496cd6f169e15f46b549238c1617ac13e863c923f32e425b8a24923712dc50a49198e12188a326c79d0c9a101a485c3e916c9239e4e989cd128a26ac2c1919a919b44247dd4879866a4f220e6c1cd241d214e11f823d0eb60f3a41ac8ff120623f44898901277a242a415c5990ad11ed63da83e907ce2daa3daccbd07de2caa37dc1971c39175e3d387b481df005437386e9275d005600a80ee80474364b2f401d84561fb449740158582488400a871b003a0b0401185d72d660af47fc8f8905a20ecc7d946f988ba40e2378c7a92e211a4e16b93528ce338c422a8e328bb7115c23190468ba31a4c20545c98f521a442d2924906251706b5f9654883f213495a9208883720d44034209835651ea013c70d06d9005610489c90412176c01385c9002a1bc4c344175845205d220cc79f0c62452a207c22b2cbd10263d183932d9d0ec611694b48693117429a4315846a035cb6a420981de08244c989f3126e0e3442985db0b921bb420c841f135e1e8c1a4822b07ca253c2048e091092054444d852d0ae2163491289ee841323342ed85c90dda009c00a89af124621e41048cb1123608aca5d884911360c544c798671db90c5691285752a8e2634473893e841326bc43c879d1246258c2e485db0dda082449a936f1092226c1a4894b062a239c4f689e90aea48921a4c0270832005420f81c32b1605acacb4315b0ce252a104c79d04120c54a6888df1096101a18ac5db0b92175c2e8841b083e1bf437f892d2702247a104c6d90f3a103c20c841f26de08aca40884510824aec3c086f90df6) (ReplayFast.packedGroup 6 0x4b5c18051578a6e155c2ac91418f2a396cb7f414d829a1b3ca47512b8a265cc288fc33722cd3c7688e97dd29c13c4e29093d89deb15040c481709ddf010c8a34d359a6a3bd478985071ddd3bd627d84fd1de934d669a8f1ca2375384a05839922d1445e076868f243944268798c18a1ff0d1cb8450f3a9ce354a86ed005050a389285dc47b08f2199c2b550a78242264a84bc21d135e451a848c11d022e411c10e50858f2618748f5844ca0f7147491750718502521282bd7792951413e4d4873ea08f07648a350399cb611320e2c133038a0592818c66105b20ae470386b0a03345dc6f54fed80be0a3493f4f7ba2e23dce01b93e69ec7173c2e3864a8c1f183c4014e0b900e1ecca2846b58d6a382a7adc51f29713d4e07881f51e953d46169950c81e30a2c0784f4f803e0af27a5c00d265d22a616688a88b7f216443b85be9e8f0ba41718f3d85560ffa667c375199d3cee79d838b070a2b0a79dca6f070e2eb2792c04302d5294e30b864a8bbf177c2fb92b72a6d27a611986fd13d12926524857f14a5367e2578d9e9e4708ac5734ce599ca0dcc6564f1faa8634bc562838d19150ec60bf83b09e1f15dc5b2857516b93646576857515c915de2bb85831b2124964928cb29e033c042c0966c9e032d742b98b589df30034a344ecd885a10ac006917494f31a7cbbb49e38dba16143b944b38f3612ca4e8d4e125a92736149808e93970cfc0cb922c936b29e40c4853e925717ec39b8f0a924b568c65640218042260a176c38d06ea0e1c1764921868e3b3248ec7cb27c12456490837312392416385873e873b1d342be864c84ab06ac12a4305aeb21e2492c4021920a24944e88925060a08fc11d8915004247e41cf4021873a24942e5823b0ba600843238294804324ac182891506e206641e8806f004226d4acc89e280431e7c012801b0042004cacd819907a2554c4e54915939a0e241c68920873b249418283a3073a0e344e6439d803608ec0098089073a245275bcf85066a3fa2758ce81066a3a4a492c3050036004c0458924926705f44ac492b804a006c0108013125524960c2823b1df23ac475b8933122a24843488295052208bc31283710bae12d44924eb7833208fc01285cb047a004c7fd8079066a0d1c7ab8eb702d605c40f884f91d020b149dc88671f013ac603b8eb09df308fc74d4eb184765a843128277030a24cc4908691045e3ac41c2839b0bae254425184b704264a3449849cd847e4032182c9cd06093bc611d82950e6e0a4276ec7a50d5d32562be8c94939b128c2ee85cb139a1bb40cc8acb2c2e43c420149cf8f564e9a4e6c9cf120a12dc4e64eb18476170274dd34d1c1d258e424889b2ea50c164e7802112c62414012801b0026566c0c280eb0d2206641e89739060a4a6a73fc1591d85258e11e978b12c625a2730c5fb0de5396e0348e5a9c6715f4b904e31837e1d6c9d084f3079538b64c481fa9c1326bc0fd4e07816619ac15d4de9820a5cf26eac103005135ae10681a099f3034ca2b4cb7a6e604921a7c74f069d32560d591f511165442595c0a722ad29e629e92d50e1e0c8a0b1d3c704950006000800702c528961de83fe93e70294ad749f1a36e4aaa4f7c7930f1a1cf24f6c5870b62084c9ad49eb845201e492396628a33012c0a1851902e1190630b823b0bf618fe39991510d7e19a42f046198c2e0a3432545b78c8216dc31f45338c325d02265c4cb0a6527a61c4962b277d005600a983693cf005499d49e5802a602a08ac0150229278600a94f293b70054be949d9802a5e524ebc0152e9d275600a97c493a70054bd949bb802a5ea20dec015037926e600a97ec936f005465b49b3802a5d9a4d8c01525ed26be00a92f493530054bb149a7802a4aba4d2c0152c3d268e00a92fa93430054a80499f802a4be24cec01521fd266e00a91ce9333005481846f5802a1bd24cbc0152739265600a93ae932700548ce498f802a32524c4c015263925f600a92a692f7005453c4979802a429a47dc01511f525de00a91c492eb00548a0496f802a44aa47cc01511f11a1e00a868692cb005488f4029802a00a22f0c0150bc11dde964877692c305fca9546cb8d96155c27b495d807621e635b887892b70fe40b5495984565b824aad78d0fc5254611f823b303924262e38908929b1e744d7477987da1de2189c6910625218e2f7886292870fbc9b04941897a47b249fc22d235d24ee11997d8861708bcba2418183020c2a47fc7a311fd23f6a5e88fc91ab029c46a48358bba20d249cc1b7127d245e01f986092271b2cad6486d846621b2488c22f2cbd243e3d4970a8d27029c34944758d2e11d2486c01505d6061491344e58bba1392484c5cf2b55241e113917a920700dc9f44901ad2a5ec247fc3931c0d075e11581d691fb19948b648d5abe2225241ac71113711fee14295788ec71e5ca8a4649872653ea2a5c2852da50f6e1e983da87570dec9c443a7a472481a1a8c38d29b10cc611e96b285df08f4b5242c3858639fa176c9b707522652173d25f23820bd20ccc199058208f478f967484ab15f49a84199847e08f4173833112f6066417683ef078e06cc49d419984aa0b9c198897b06a206642ee85cb12ba1bb41d38fba83330dc411d839912c2257448b817d07d20e9c9b7822b05de3eec42283330e6e1fac0cc829486a3)) (q (ReplayFast.packedGroup 6 0x580e4b78029043a05241b751c3a38608728fbc1bd2f5941c62c18b4c9e0356048fb477b8ef61cea5d1ca7517660dec5d14d8d9a4a49a46bf457b9e0236346bf857b16bd227e838889ea49b0e4c9264f8b8d6213d2389c0452f39188e38986228b1f16547c5858eabfb02d44d781bb080119260bf8648abe3613c5d755eba27a4df429540bb807e182c13e80ba85cf03cc17352d784fe4b5a4e5c02f139537aeb5897e51fe920a632c80a1090220a46f555af88063ee2ad6c6690f2956ae5d686f1178156a67c982d11f490dfe1bf8f9ea98b1f8ca629038ab4b0adc8e196f0ab472f449348baeab3752ecb8d5599831e1c5c10e83c50f294c668fc8a69af024b5216accb1171a2e5498c8a68859735446ab8b4b0b06354492e8d1285930b2416a82ca87bf0f7c5915365acf63f2a6fdcfb7050a384a67fce1d1fee152c7e84545a45a37b4b3d84571bf50f86160854519f60f8469843df87d60fdc1ef8cfe99bf0b447fc4adb99be2b6c559837d1585481e7d78f931f523eac903845328992d261f283f107e62d22161d365059e0b0aacbcff708be3f12ac5d65319615616c048e8505a63ee2a25c70b032124b6787892c99bf512c1bd839319bd55e64cb942c93d335346ab8c991a2635544f48d509e8717c47a1556f9a261bc46a8501f823a407a786c33b067a3c32ab6c71106d5556e320873eaaaf1c441b755538a6e1e52aa1d5190521550605782bcaa6f25bc1cd552bac7216529c0c5f92701407e08b913d12c939c61e787551ce13bfe2fd86bf0dd9228e77f901f114657ac9dd55198c2e5e2274fc6bf2ef214aa6e6cdcd2c663a7a4f9c04713e51f863f08794aa2b0be41485511b02254063c9878d0e7d53ee3aa875913c153ce30a977ca9cf1d541e754e593521ceaa6cc65f0941534649c8996936303344d842b98cd20ae2a65c96f073d52f602080a913b21a1c9be8540a9771d6ca7254b58bfe49e433f54b3ab7a03828e1c01723851fe60ac87f8a95345a40e342b987760ae2a42d779242135b66818cdb1ada327aa40cb2f14ce2bd2a3dce5b089d0706a1f95bd038151be11a81faa8d3171443354558f1e0edc1b75451a4325e22a14d429064550be10a942ea87f048408c821ca85f55842e69788a84b1c443ca54018f120f3a976c01725d94ffe5388b0d02b22e429f4ce5b08954f9e5d68bc730a22f029f2cf45230d4f6690c8272936b080c4da53d58a1234d29e3cd350a1a2af29dfc14f0051333e6488ccf15914ce632e87550bc14bb6006933886a335bc1a88d7099c34bb438985e0943b160c594435199462b741a88ce09437491cc1d49f7943a27dc1bd8a1aa77b175415e4429845a10a29d7c4f930ae2e726b6c3af1ad9292652485730aea293a4fcc22d13f14eb694b83cf1ce31d642f044efa52e0f3c3ad84ee948b29142558a4a905720ac73844e793a6139a9d3d77916df4df490843b98772077c2004b6d96de15fc5b64efb8a1a142c8524ef38a6611326f3cefb1de6115c6f347118e2a1c442f0539d85d6061434e86992713276ca5353878cce1e529b1c94f08054c8e3d585b2a1535adc85450958e5e1cd43ca4e539ca6152c84a51cf8cc217828e2d32327a9470e00f8190944f470c5134f05a6c6079c0ed8f04a0ef471482f4cc999920dd4561506b80d2473a832c965132e02d282cd0592dca41dc22a90649c8b1a1c84d4e3ba0d6391471d8e3ea0d74e1c835845b20ed4e1e9c38e3b88b2119471d538788ba41929c1d64b20694e06c1f8684a6df51f4a2b5361814e24dc15b482b832e3c622c8c82b0b214d5e696935186f6339a9a6c21d12de5e2299dc273135e25bc10e5339803226da987c28d261d07f610c821503f94bde99c92f716814ce61f683eb16a94cbe0f681e10439247e48f8cbaa63b0184bc0985a9c6306fc8d58e309e0b064410e40079e0a001c8c5530f80be2a1a981c31d0bc13a867509078a5f71afc2f052f9852a2f4a97bc3f71a4102ee2f480baa5eb0d5ca0552d780a2182ca2a4d1588b23452964c14100511db63b3876d1f754ade11a81b303f54ad618b82b5005131d6b418fe6957306f42b544a595720de41c284a518e933b62588ceca55f0aac33652a793a6159a94dc1450321498e16c80b4a4b3009c1b686130c8d33b62528ceca4933fec4ae8f88868b3ecc7458ffb1ff20d147f55247868e3e42916d6791fa948ae7b482c71ffd13562fa803b09a9489e9c38fa4922b4e84a1042ed85da245225cc03709714896385956e9e0f276c827446f8caa11ba3e5d423012e1f2a750c3471dc916ee86a8f07219a3a842dd90d2a4434b9c19145658aca1e52907c2870819402e4e9856c9ef70f1415f47e193a6415a2dfcec306663e220b2c137039600d42df87e102c93b8604c8f7a8f9f00d43e784b88b7704dc2dd4ed59dc20cec1948ed49dc33b84199900aa40f0ce41948f7ea3ef04aca09814f132d47b60dd91dd836e00a28e7c53b261d4716720845720cd16b62d785ad04264eb28d7c5172f7146867269372a33b595cb7795e4a31f38a430097b4a2f75a6c8495177830e053a8bac4b125a145c6a0083c8a2db0e649945167a9964684ba8516181fe03d42624bd9846a4db2506c4a712964f92505ca0d1416281c5e097b13095282e25884a714165ec45ec4a0d97862f7c50684a52f622f6a8aec2af0376) (q (ReplayFast.packedGroup 6 0x5a545b95869ad624e14ab25709ae122d8248dcc31123630bac33c4bf094261966e797bf284161866198a83181a459c6174db19d163fe47fb8fd11fc65bac6d8585d8f221b444cd58579c0e3aaab2dd65b1aa15f163d69196a1c34e14be24bb189f643825d0ca7317420dec5d856d197062ebc5e98a71260e2e7a4c4c23513112dae013837986f25b425a2cffb1f8a141c7fa4b3d967a2dac1ec8b449b3f12dc6cf585198c636046928ce3260e2b82c27d3ed26e9612e4cd849eb077263c18158379d0e00d475e5827a89a3ea27decbbb1aaa18cc6a94bb78c6a18c45db4f9dad7a3ea2414d6bd1f7a3efc7968fc110523d720b2cf9d1d063e647d081651d71607e5b08d9b07de34b2c0ec66105bd5fce2ea97f2b01720e47e457178a5e14ac2c384f6ae13366c6968c951b1d587e3c9836e874f538431083a6859f3a2c1678fb2ab3b13e4b0f5593990e3eca4b0cc8b195232b44b08aa4a56b1cbcc1f89da981330d46178bf716321fcc60450a7847a4ad24e5c119214d132e28289ca87bb1e8c265434f87ba0d3a4f1c3f513c503be14180ee8413089410443bd877a6172983c22b260d26e60cc89b8a85f56745fb4b1f96922c7a1dcc2d707714ede17b942e9c8b564c72253918cba5fda0e2c0350389279e9db89e6a4b71e9cb8b510f894e443a454c039115124262ea8908932b0a0c4ca4979850625e28aec6cd2e1103f607e915ca26b00fc9c8477d895e496a141c77d0041088e11182828ffb08843fe427984f244d2a27c65f27154c1e348930694cf13e453342cd859a513a8bfc2d322fd5c5e31a9716a6570f8c99547bb8cb61eea4d1c23f13455fb65d78a71070e2e42bf1d6c11f3d015e02b90c716ed5f766978d310dae349266fccdf1f65218e7458fc51ff23f8c7e888631fb55f667e582d31d0d5f4e76482d31cf55f16b5e8fc498df029c16b9427005206dc63753efa7de0aacab557b59d7a0ccc7c057b39f8a3b0c87f8ffaaf5b14ac297858b09ed5ea62818feaaf3b3f341a38ebca76b3f347c0895d1d793c3678693b49dcb41e482d850d1dc95e562ef9098af1b5e3464c519393a6165a1bcd19306f15e366ab8d5516962b446a787f984421fe2bc5d4cd2c0529d6bc58387070a29d2bc5caa9071e2e52bc2c38f154555b659f956cac7b3eacb1e8faeaefb0daca85896eaadb32046904367aada08ec1b353d587263e7a851c2e32ee60afa27fc4ff27aa428abbbc8391f295dce17183b305d15da679d8b8eaecf34ec1fa8b44aa3f1b3ca8f9128a8a716642ca85590a553316197902c997f55747fd4b2d806e514a12dccb1165a32fc6628aa9193e096c64849a7aa16269abb1c56f0a22402a822d77320895d4e1c68d38a18b0e241c38af6a15b491414d4e75a15a431422b8e74aea35de42a0574f8c064f12ba2c2a9079d333e6728cce95674f2c1b9838715655c1e1bd8ceeac672f44a588bae98df066463783ccab1347dc10e52cbac662f048d18bac86f32b141bc8ab4a02f06dca1f4bc796162f1c1f78bac9a372e441f48bd68b07160c6ab4d039f46117c7ca43af875e2c9a5a9c1b712f92bfe68d970715fd0ebe1d78b5295ff35bc49690168fcf35bc6b08d1b1a062b5c64f874f0dba1f9a532caff14c94b066cb8b5f2b1235fa80bc79d25952bfe57f8aa925822bca728ce511dce0ccc80b5741a10239042a59066ae67268484f47e78f3a1f9c8f147238f2e1b643914d6d9ada35ba981cd6f169e327c9608d6099a3274c3684c6f85564c0c1e543db87b633422cfcaa10b3e31bab98cb3f29595c863438540aa3b439485e951d1cd957ce06a80cf0d0e50fcaf9853f029625f259cd14d29592cce1168ac4875f2ce45aa83af16654f1e10e909f815e0afa799ce1f04f63cca55ecabd278e427c69a514d8b365c82293c52726fa4532b92cccb18ae349c689867b1a455c86bf2857f0b022d92911d84505c5372e6e59222ae37533cb7989d308f94a663f188c7253129a6534951aaac70e4cab156bf8246046c10e557398163094b3d4ce199c21e5295dc05f262e43f2601cc032d7e2fca923c151248d2c7e58f9573182d308e11583e92575306eb08831e920f2a0c6178bf7186a241c58c46dba126308c60d8bf50db63072b88cc1f0de2302ab84c3b7064152f63c594bc88a73f8c7e884531f8902c60588478a27343f413846db8db644e2b25c0cd01a600a2ab2c8391f89060eb8481832aca592ab85c4371855486e1db921aae13060ca56964aa18f431c7cf56efa20e3e4c19d8ebaadcb034c4d74bd988062f641fe54d1aac2534291fcc2f150630d491f8c04adc306344d856d388063e4ab67c22508195afe1f78b12ad6f1bc462056958de2310c1f48bfe984b30941f78b16963f0fa41f38b1ead0f3904840846520e5102e3f3840a9c735af471c505d8a1a141482e44078f46101a8ddcc2f24d2303258ad1bb162905b602196f902d95a0e90c826eacab426cb2a567b981652c460f56798b9a46b2b36c53328f55956a7093950891594e95b83fcac97310c5458c41186e569c58e49d193a247e20c1cc11182a29fc60b8183181d5596ab28c28ac7b12047d65639aeb2145cc075633978e2f042c18b0a824f08e4093562b833207fc1008043135d059627f8164ac53085c05a896e964b2d2459283ed1661587e2798b9cac2f0f340db92210791) (ReplayFast.packedGroup 6 0xe3c64545a39d7e0d1c7eb44dda1725bcc80c85a330ee13744ed85fb2b2a186485c87370e6661dcb7c96f3211e509485f915f23e2620c76583b72e0630d45fb8c0d07d23e4a26ec52b0b464064b7c84f91a8642e438d808f0072128c0378ba1270e5be401c81230236042426e83250646621c76592d5031e5c0c10e80612dfe61cc1e191d88b47168c5d19019217200e425189072402534c847978f0f562aacb3f87d32add2aae03781c730a65bec0bb8b9117a22eec5d78a7117a60e1ca934907a1722e8c80c85a3120e59fc64c96f9155657e42df4aabacfe1c6c2aa490786e25be401c808f0246046c251806f087a0e6c25e89610b7e206cc4183591d964db448345a397464064b7c90b90072023c091811b0b46534c84797f12a3645a440d8aab24c1423eb7c95f906f258d40b645a3a1721c2c5d18039011e048c2518735250259fcbea93772e92354c6ab8d4f0992144c847874d0b622d2c2d18d50a50342e439a96f30072023c09180612dfe42541cd91590a2616c425f844313b61d6433492392eb52e8e85c90192df21c6c01c84a300de4a045d1938792120c94c4397172f5a3b2c4835281a1721d04295852f20321c6c01c808f0246046c38584db2b8216541cd818f26da44a45d15019976e42e404790190dd219bc01c811b094623dc80494410cba60d494090952df65b44bc797f10f564fe4c275019adf213e485c808f007214bc295944f248e1eacbac9018a48f529c38d811b097e128403098470d065104160844f2e9658ec26891292d294716b0895f8a2f33b0c7dec3471ff526264c48eb9068e3e9a2accfbd2d222f4c3188bd489ef156427b50e18cc611f280cd7f32e2d3fb619d8ec2915322a47ac4f3b86f23e7a765ceab07665612597d12707fd15566a190e11d86108c19996eb06ae3e22211cff71f8a3f442fb91c5084511eeb6d969487d74ee47d4438b8dde3fea044cb2f15e900e67f183eb008a1c4c94f847b0072504c1c5855501125ec4a6996c08aab08e48e6808c811361c41c5403987d60114389929f0072022402f85549c0b1b143794b4d95aa32740ac8b4c9b631e4c3c694c72b290fae047958128260fac8f982352df23c9423d80391b625f8c7028f9f0fa6114cb6f87ff0bf62624c3a4e059c0a3e7a6d8c08f07d611ec01c97e31b6217e4b4f87ff2f6136c66d887409c0b565c3e94db18bfe4fb21f5c08f2b0211ec1c596c10fa6610422983eb2f02614a1c5c47b1f3d0e161c58385158935d6379958d0d7d198e33193869a67198c34d9388996b13a4c07447b87360e8c386808f2de6533cb7c94132b02196423d984130ee1cdc01c929f27165ac46bf8d81194b12c46a546678582615a23dc03908f61c4c0228a6b0aab5f846d8447b80720e8c04794cf3082155423d808f07365604a0991f3046a0e8c01c94cf30825be41b8806f2ce632d433396571949199e39a870d2dbe4254c2c866722b211f40e3915f06dd32d6b7c94cf2de6023c1cd83a30dd21b9c4cd90952f62199cb8d847d0c42457c9ca455587360e8c386808f2de6533cb7c94132b0219642aa419f82b2067a652cd5115a2354c64c8b4b0f4a38122aac08f2b02504c01c893f2a925ac42aa852f15c22d64bf28ca718fb05647624ba3ad622e86c3492472fa65a52513d69317a5262619d833d1d9524fe6ba965a9247329465784ab1959218ea828cb5144d134611a9854894b248c2f584d087d734cc25283ea90a3352c6bf8d2524ce36023e9d7691e765e14644465998fa19641b740c3afa223da01cc08f0072610485c4039811e00e406187132bee4a7c8bc40c585460ffa061d6e30073030c01c8453203100e601c80c32172023cac080610ffe231c06294cf30ee17e42fd913b23d654041cd836f214656dc7558b77183230bc6188a83127e2faa01cc0c321721c6c7f18fc51d163cc47fb95970072182c2f4842310a21eccb75863c8cb3010c4c48dee87d72aec5d084ab17450b3e1fb83eb192d03163c991eb3041030e04781091fc63f147458fdb007202640618fed2276231c2298fd110c64fd424085f910ae5abc3e98659018a3d9c1608eda81873f1474580391fee565c2f4842310ae1f4c06280c30582070c20182ce9f073e0c19a8fe0b123050c792588faa1a4262c46cf1f1f3d59160a09644a0333f8c7e28fd11fb63cc480c93f4b117126c24c9367042a086c93a5889aa5614aac43d7730649621633486652129620ebb9881ab1033b1c1a39004b0ff198447b587d8e1a60fac1bccaf144212dc65652b58e6a4ad2b4aca1b2d294a062e698352501350e01f9836976f61dcbfb46378c6e2edc6a1587b976e2ed2c3cc783259d30966128c0aa82f1234a0b9430ab831eac39d447bab8211ec23c875721295ff69088b9caeef165c26b852aa8930efca248326ae072a0cb818b768bdf48e45668da082db3e5474180391f4a17bc04781092df2489cbbb84f904a23b844068f990fa2031c0e1816d1d724c2428681cb1f4e5ff47d058778b9a171432558759ff23f142f78e8b0072023c08496f9270a094441c8ee1101a13e47ed87d1018e070c0b696b11d861ccc396850330b23faac39ce831f4a231cbf5847f1f32489cbab57a99f8a5ea476158718fd257441c78f78b0df1e54c089844b0db16042bf8b549417128c505569590724ed25b9cfb32dd6)))) (q (q (ReplayFast.packedGroup 6 0xb2a625c0b307820afa1c6cc4b18b20e345474cf383c616621bbc9d30add0cfe1bb833f07120dcc6794377867e33341bb8d389d9f0864b364395978e4b2a1bed14d072a365a19fccb1191a0df463b432d9dda0cfc1968ece9ddb3bb4195901a984b4ba4b7c8c24a7973e947ca8f511d05377671e9674807b00f40198ddca5ef396c10e903901fe00a2612d2e92cb52bde57b8ac707122a9a37cd8210e8519c697b8c248bb71be42ed867099cb49a46724cc98e125a42559d3cb15663322b8dc49104395c0e24e8d3b0206113aad6cd3119d20dec5765525aa4a303260bcc170de2310a205c79d081540fe7dd8fb90ece3ed2036c18d020601b250bd5ad2301284e50986f1142d1be681f86f91c5d346e68d8baeac53086cb144d41842a26cc0fd4afdae06350457e8ac89a830e341c38d40aa634a6ca985703996232441c98aa895fb0e2457e43e187c2521ab7dc16703b2396c014562f89c6449aa79c52b0a7258ba06dd5bd01b526eea7985e113765d42b7cc2ab0bc1041e2488106934f01ac4d356f5a9761652a7cc1670de94fd696a94f89c3717f4bd74dc58436603a20dc60127e900266e280091c350e5e25084c0849f0e5c20d824e977b281c5d68bbd109e2f0ab79d7172b1a415ab6fd21922715b1e11c96c6861f5e0418756d1ac220c8a835d06b094151ee30a84a08c7f08f431f51078c2a51ea85cd10721720cf47dd46fb9f3e1bec76153c980624f22b57c5fd21c51c46388836c861f546c224909b0c3a0db209ac135061d5a4ebfc978ead231c2c227564dac9a3aa2b2dd2df0bc158be295852f0a6e58eab07ce551f2958260088866abf7005c00c96f51cb55096a128ae8aa4f43f4b2555058cca19a48a854e9a9d234b2a7cd4f90a8538ce33a87991c65537e42388c5270d40ce1a19032a99b07c49f24e038c16380a140c281299a2e42a67c3391dcd53367cf828114e20e1c5d754c786520cf481642819f3e0a0470e54258cea2bb2a0bc60327eb14742155123a2b2448c29e853f0c3e53e29d6c5fb14a54e1e33a86aaa58301e470e523d8d224b0a8eec0f92ac1431eb088324a173441c7c950918646080cc184dbba9be2f4a69dc99b09310f261e483cb055e477268fd65f081a34fc6dd4d0dac5e34c21e9c3d307d234325aac7b52ece32325a0cb551a420fd45a04b2fa7422cba609c6f1182533f66ab8d1307de2d2a319cd1f0c66347259ecd511ba6344a1ebc3d7167a34ec1f18cfc96ab0fa41f38b5499033204b9a8ca29ef3420c7bc9080a0573c64199902a9ef31a948394da7868648f2687d2c115cd0f5e59e83ef07ae343a523ca2f095e348a256d83f2fed12ae25684ab14aa12bc6d344ab895612dc5234a87ac1e00a2104c17f041129ae6928d8507d2329a4bdc16102be298a428c85119162ca41f78cb2876b0d641da821c921758444bd485190a234c41fa8b4290a30f9c485437f8d3e57ea0f7c7ad307d078e0f781e3043900e601c8a8700ba023c020909100722a1c030837f253e4fd21bfd0b90072023c08f984106fd13de29784f70a550dfe1bf90b900722a1c030808f023e045c0208a6b2de64eb47b188510bf61cdcc258fe3218e3de2428c08f0072047c543806108a64dda1bfc039011e047c54390b900ba01840208a6b08a62144013837e90a300e4543806100ba42e4ba4808f023a473408b941706e21cdcb589373270e2142a0bc039150e01849fac08f023e010453593ad9fc63fdc7e896eb08b22eea9c5c5591fed4e2647b82e0a70f07840da8526a6f306f42b7537785825eca4c2ca1b13094a065ce8a1b194d491e3869602a46706dc9d651f193a615aa8afcb6f1739444e0f581df0439423e4c4958a9b7b58449a34da98b8648ca256ca571b7a12b46d45019ac2200a269ad39d30212af63a097e289ff2af469a850b09fd3fb63d5960896e70e8c1cd87ab15571c3439d4919a66e12fa32cc1b50cb1241ec4289da8c6f18dcc3d46598b1651ba30cc26b12310e16c1782e282db0e1430c4039a99e00e2046d83f11ed015e3318476807300e4251816d008629acb7c8171011a018432c89071e4a4e6c02e8aab30ee023c08d812326da12fc99b82bf16e623dc171805696e70184a8084a122264732555c7412df6148cb3f89618fa656aa483d7e30cb305b4b7c8f250072023c08d81230086023402e936d02e25bcc1d1839b0e1a533432c88e511c644a40ee85c7278a149226ed13d02e105b60b690b909ba4a7cba787408aab327c3788c8889bb00e40b6937906e2023c09191cd073605b494f8039278a180c85c9713294e4de402e85c72df25bcc0228a6b2dc6023c251870d299a2aacbc7832529b61eac7658b7282db05b479d839b02db241c26e816d1fda3e7a26ec039011e137485c870d20321cd484796f90e6e241c38d84a300de258425e843d2cfe15524b0c37112c216fc40d988306ae3b2cb758b76a11f048c08d92d5031e456403096ff0aca5afa80cd6b109ba45e46534fd78456175a483c90709ba030a2b2c5652a1d241e85c890717472edc3a0490787362edc85c870d011e5ac426e80390d061cec16094410f5612fc4839417174359fc6a549078e1a1cec3d594a72d621c6c08d84a100c2113c0c791592d7e491ca8f847a82db241c0b64aab8246046c386978b2d7e536c19283bf05c9241e5c88619954a) (q (ReplayFast.packedGroup 6 0x51542d597689a330b7ca228661073e34648ac852f1f151b8635b83350dc1416e2ef905a8dc31b841254a3f947e3f8ac14d7e903f160866ea89d909355f4e010946513b15ece1448038ae7b018422241ed9e4207b2b7dd1f327d139d61a38e74adf32cd45a18a6316c24c1c590565581f248e4a6a407f806201fab0cc979281557fe41c8ebcaa0f0a2c529506f8b52169c0f1821d144a1e52831d1f92ca93926831906f08ae39220f6d70103d925e691c897882035cf40808105089525e64bc97810b86541a9f9c51327e555f679c827b1c4953768ec886e96db0794b7d4a658b320364377914d2fca29445b694dd14c920a6414950d2f39327ea10988a8f7721bcbfb41ed83da327c3dd54f98e6212b264fc1ed05820a2c64f537582324dd2813d6190a5d36fe73985011cd5327eb54965c98e360a4a104a55af120a52419c833193d29468138ca69497243417e45a594a2292a113c2270b49294652a857914a12db65b685810b0a36fa419caa3196220cc63854398d22314aa07c9a3057d40bebbc902ea78f3f447fb882f1c394aa636186c50dce57fa6f0d2a91bc14f064288fb283db2e040f650ff99fa3ea47dd83eb21fe13e4abe41ed95fe07b2892c7ab29c934660c785a70b5256649e34b81a0a62c8a5a0c2392da907b65b981ec958748e49308301098208549464651a66e604426044fba472373c6d044259fd613ec7e241ed83da08f416c82db0ca22b0c50384f915fe04a425182c106e20e54640803f0bee109442b880f04a22d046fd4ac383da0b6c32881290cc22b0cadf942c958723dc2cc8b451a95281ea3e8ac328ad19460f6829d06e234649e08651224a5a82328cbad1786281c3288b80a783346414a912584a619bc51a8d511aa6344c8818c5d0f524f0268cc1ed0546198416c84c711ee346280cc2950732502a640cfc9050a3852630c16929f107a60f49124946f08f417b8261054a406247dd7f3288217fcbd19009094110a69dc8fc487c70d5ca1541ed885250e406b837103da0a54b50908d2b5507b621494392882035c16e819905820dc459188fb03da3204753936b2e2644120f6c4c70cde31841f18c9903da078446683572f1123ee06b88fb03e6050c0b38bb1146d0f8e1f1847f2472503c13b96db07d50f8eb7c83e2a87350e430cc2950c3150e621482dd03322c8cbf98cfd28725eca591d7f328822c8c06157b399324c6c4ef8d4b2c8a523aa1cd7f32882011c8c380d91e9658746f78143021250e413a82712f160e648ca8cc52e8150e691c983524c250e447b87912bea1492bd7d1872f5b587409e813f287d5e2e0e391592815503ea708fab9f6e384c7d58ddb00a6503a630d23909863182bb3c35f073d551e6518c89193e551c59356b98936126408196b8ae4f54347e64979a4725e044bc972705f93cae40e92ca9c073edc7098fa91c063caaabcc25f0529525e50d8c98a7cf09d41cc827098c3440483947e7a8fa52bc094823523e612fa306c29507325e22214c60d05be31841fc83d106e219bc3f38d4b1aae2b442148c9898c3183406c80c318c14ad614a83a29bd752c468b4c618b3237aa5ded44104e918363068aff84ee0b04b2e492d8d221a3c630460d8c32183416f839b07460d744968aff28fa0c54726949695ff0d741e8866f15fe2ef40319496977b078c95a852e95ff48e45de492d87360d5c16f837107fe52ec9f3892d0b2a37e2306c2df20a60e8c3068619ad422eea306c1510c1a5d9ca3e812909461864561c16702d255e230cc39b0cde0dc4aea83ff297618641e789d10e8e2b0c57f576787360d741e8866f2ece079c0b3816903b643f484b8dd517795d9e3068f4b07fe1864a4bd44104e118669ce83010c3208647fe52b58e6a406a7fed713079d2ef65de84c522023f941428e189eab4e7448683009cf354347e34df99ffa0a1470f4c9ba7be05c44b7814106dd019622496552b96426c22585cf00ca525a59fc35906b6525c3ca4b23a56a465250fca1f068639e413d8f54943f0d0c142827d1bf10f8e64d8a1f1912213c65043db87c62c8c59f83da8c334ad41cd86210c313466bf991032ece3262561c90f0de22b0c1d88d188d9f1b3c29248a78d22229abc2ccad0de2322aaa9d5530f29375607f8dd4aed360fcb658794a1334ee484c5103947e440c6a957679a72238c776575193361302b8dcd531a262d2c94a8c5cabb7576c260565b8886188a5c2c6910d1e2e128c1d1832e3533866708540a02b3284b2d8a1f096e327a776ceed20295cd62fc87feadf3440469c53df801e4f7aaa9d2190d4140bebcc85572aa640bab48c0b50d0d59b61ec864ca9472a9c6469167197128de6b08d171ac624ec51b45658aca1e4c29b94848acb60fcb6594850aca528ab2dcaa3189a3284644930718e1589e9a091210d9a4daaac4cc9118f2314c55493071985525e10e83c3218d4b2e4b7836ea1b75d5420750ab8bee17d42f590b0a13b0064a4b502faef2484a750cb0d0b0a2f5a5d8d0db1762141c7504bb1976242aa2b9ccab0ae632b2813ccad0b022ca24c6c17d00390cbe197898c87c732cc59483e31905205640a96268f771eecbfb501b8e5e0232776c343204d0cbe1a1832f205d33164668343198933863c7879319c13a8627e909c9b4f197c24895889a73369c7504c59a94e48844ef42cb99fa) (ReplayFast.packedGroup 6 0x18ca982c97d295d2c4e6008b1317ea2fcc5f28cb10d2218c411285d69a1b30ac6198c191862443c6134ac9843a5844a24486d92fa04923afc6a30ebd08c64368230946321b4564822914612eae15682ab02ce0ffa58ed19706b65efa1e9c3d31a192b26436823115910f561ea83ed17552c5658a8c11260a2c7258acdd316295ae62fb85eb1f91137e00f84df2e4126d696a89b4919b50444665691a89a3f12b2dc25f266d2c966eb83471c490b3e1678b2493f3441450d4231846227e2967c3ed259d58f67fd83351f1158be72a8fc4800f001c75e56159caa3852b00cbf31ba62ffa52fc1db02d527d64fa8a5eabfb07b4b869279219957d6b7a83feab9347ec1ff414f8b32053cafa55c79c865d229dfc04702e1342e3a7874d1a15470e4d793be9dfb3fdc798860b1df93c3e1ed907e8aef15dc7878b5ea29b62242cc5049857e427c05591c29a1f45346878d2aa06741248198cb0aa27322c8d18cac99a31654a958cd0a5cf544c973900e9e570c5c79550d78bd6585431e50b7ac52009a733d0b71cce20bc86b51a1a3423be26cbd4032fa515de2bb8d96a89302bca245233850660ea6cfc7891b3d13ce012923289df13cc2774ee185a63b82acfc69b2cb5312e3358c4a8b17162cb1751e58f3a4792268c0d709a132d60c48cb4a76f08649db42fb8cca0bea964c23f2591473e11e91cea75f1e2c9d75597802e57f2637c23d18dd531630a94c4941b1a3c506533b84764cea0e0c12103814196043906492ab25549e9558993a65d8a9a6c23b2699411e108904693d712d44f54d9f8f22486a526c4612b8d24ce1bd893289df052c2774a45949a367c5225517adde37bc8075513adde44848074e43842e086cb484c138a96390a5f6cc13187d2f9e5f386f117d92d1e4d781fe82cf05a40b3802887e32d1c1f883e718212d1e58e83e5168d26e611b89b8a9f358a41b545ef89f65efc2f754eb94fe1bc454542fb85f655822b9c573194d52f653e8bff22ce2fcaa27c25f2a3548de486898f0601413691b8cb0990732cc64583d9190540ce819833d2099511675097e4a1c7227c87185c0a06740cc826537791c64dda9c1d7e51dd14ce699c83cca06f4e0c658832d865a40da94bc3db1f2540be28a902e903b403c40e9296a6ef403c94bc3db24c74e0c6585237871a0e4c5464d97ab92365a8fbc42f085616341005195954a31cc6458c4f260e32ba523ca471a594226acf8b429d9f08547674ee99dd20d1c84441b1836202d2866c1ed1df644348669194a337127424d869b089d46563d586012e1a51049e2886730fa00341cd827529f20a52886c4c71f5543360f697e1211a0b6416e8ea305d65b62470cf6911c23f72846c1ed1c526074b86450b9d863fec2858ff4829f007c0a784e308f9408e89d94e12d7140566ea899b09393eae8818fe29df71eec77d4f8b9bae3b1c22e8ebe9df73bec1d14f75a11a3f8a795d10d00513bee77d81ed2dc60a522d6cf2b0a2216b2795c53d0a7e1e2ca894cdd9ff63b0c66e8f889df70a2413b8ea3073e0d2c1ab8e1d1ff63b0c7c4802f805e33720f7c1ef0cf93ad694b83fe94935c3c73946f584c21bd22d2ca490b493a9619a8f8c9d4707b402597749c0344047f14dcbac7a3eaa182d0cf21aa13f486641ed83da0c146b2c28f00710c16182803903d93466752905e9957268c1e5878f1e550c1613b830505825a02654c1e703b647325c0c0112a2d10862f4842096730f6c7d94a6586b60edc3ca4a519baa127a1eeccab19522a941ee8c8a94974ee47e449039d46240c7ba45ab8f7a3f1a182c30503da00e413b85650582167e51f965c837b06f41bb458f854a292a2b2c0612dfd0c165c081ed00720a242d59811010e09dc182858f07326104c2380612882414c226844f2f5647ac32f91f71c025604c07963b3122080c29785648b1f16ac0f680390512604418280612882414c226844f2f5603ec8f58d190b1e53ccc4896008b1f29942cc90e921ca42946b290ce8acb286c5288f1521d2429477d85de860b07b4030803906e25104829844d089e12f4246856507320c142c794f30a56267cba596be8b1f048cbf9811b2da2414c08f84a3010e19bc2c7899f1b96498c4bb458f94365624645885116710c160f680390aca0e6409197f302365b440309441089a12f422790530946021c337837102a25fa484b8eef0a720c14292858f0ae23314ac4919b0b3d15960f680612882113424684bd089e414c08d8123023e00e404385651d6a53cc295899f28ae137c16c90649d6b07b40309441089e414c08d81230072021c1cf818f212d15960f680612882113c1cf87ad0aca4562700c0cf0d0e5e5a68cc239249e52f4c154b239c0248dcb904565a6fa159251fd5971fc516ae2d581ed00720a2468c83991646018404580430022611c39d87ab0cde5104bf9844d06464cdc51f910320464052591c02116453466a1d81ed00c2022c021844522ca00e414482770b560dc41cf8d19289e0b0427c852b09925104226844f093a47e499382152252615475a87bd2f393ad66588c99301618c4b844d6588be359268cd4eb26ee5e74c40845f1fc516ae0f685ab308e008426387ab16461cea2d5c1ed00c2022c021801100720a242229165098e5104bf984c11d6a19442278495232a34641cf984d23f2063ca6d8325043a))) (q (ReplayFast.packedGroup 6 0x51f4a5786011b3a2ef41cc835f03dd2ef60f6860105b22ef400c8e4d0cfa5fcc1ff948f26893676abc94c124c133760038cdd211a1a0a6ccc6612e193376003868304720b740f6947d2daa0a54300927d129e08ec66e860d0b9a449266ec23b03da180416c839f220a099c73883fe8e2b0e7c6cc8cdd0e2a11226ccc39f19ba17cc84d836e8be70d642f94cdda3f2063c2f9c5f3043931666588be517e62fd46008a7d0c621a447eb4bef97de2fd260ad6b71829312e6ce86751b31152e4da929a87f74eec9b243b98b861814a71978880d7394c857400787f6048408c8295047609dc084806b097a5e041dc8c4b07321eac2a580d3273610b4855800704c2592c9be9611173a228c5568c9c800f034c21690ab038612f409081190212157462c89df2d622ab4b0a8e55000d31660fb92508a971eac25e97811e8a337420194a718b2605c2a58049155933769b987ab2e2656ca625c3b900d60fec090829504760e7cb108265287e56f4b728295097a5e04070804913f22ab464c43b9877201ac14a871b058212f4bc093c68bdf0b5c75a43b987f6035c14a806b097a5e0411d839f220a5884abc8265287e25f40db83ff05c2277c84f8c990b8a588a035c3fb0242046414a823b0772312c66e8399294e17bc0359019020249cc4d88b1f01c20124af3931b29e644247758c9c8bdf529c0908119052a12fc9ba8de901a6514491c92a50bdd5146b898e072cea5174a4394bca857094cb3a945d2856521c4ef82e69bd32c7ca5e4cdd98960ee41fd829509460e7c66e957906be59d444a89350f5a1e52625c3b907f6048408c829501ae03540678c4b07325144035862120d240649be98311bd21142a28c2e1052a4a9416089df143a0424a5e83db2f7e5d8a952d709183626d487e953098970ee417083fb02420a5411d839f2c4255e4132835f287e25f40db92750f5a02ba411c1190f2a619c625937487730fec0908119052a08ec95283b900d6515c0e343b9a54a0fec0908119052a08ec4119713294e51441309261080653f41dc94d72c9613ec9be856aa8a3048408c840317b2077ca2854758f221a4c93052a587f6048408c829501aa033c16b84bf24724a94834937d2f154a961fd82d7097e48e406b82c10242046414a823b0212208cb8983ff254a58fc4be90fd037e15dca8e54579362100aa28d6210c1a17342e78e3d28ea5042952c0d707fe0b5c2ca95f5037e4bc4a1f4823852a44140848a1b19fd0fee1fd9585052a0ba4a3e84a3254a08e409296d501ca208c1cc94509047094c88289df104632c2952c3fb2b0a0a54174947d28ae52bc2518cdd2e262c7ca5e81c7300a1c2c952963b2e1d52f608495932e81337614a910513be1db6a5e8cb08c3f16543b643fb852a187c8828cdd2b2a03e4a1683fb0766529c9305595852a187c88283e320323b2cbb44cddab2a5dcc1ff461fa95e337430f80f917b1187ebc8839919ba51f414a97c50472183430f95c0af8b286ca5784a306e25e5c75593b717b15e5e5f986f117fd0b9e5f98be518022ffc1738bf8af23337414a825309460e7cabc97910472049407289f919624e14411cbe51802208c5fa5791894627e46589385297951463d5971328a1337666e9595018a406438d82c1278d5da638d93c6818b031417157638b2a547266ec39f069643d413b8cdcaeab5f146e7559585c652bca3e8295046a50b4a37831509a203d469f92752b2a1734bc4860d06be5bec3ca4b17a2122c5aa29c0cf01ae0e7c4b79453287d1db62bb8ff48ed71dac3b69006ae373ffc3b49000ae1f15dc83f4c0398063af27fecffd073d5a26af38d4aac67198cc0d47198a6e18743638718a41b4424b8d463da41a18f2b03d25d19155656268928494ab4c5c52a55438766306aa1bc2192c0e5e422a5c109221219c42a553dba57a57929ebd56130465bc2845c5f12d1250625f4d1091f712c5e58b8c2117d24a54605506d9836448436685d505760f32809c6030e6a621497d45338a66113a69fc0f524452f8ec0193da97c334fc5f187a517c13deeb6096328cf719ec5c14a0d81e62832057c0af0f2a19a47bd501186ae50dca474deb9bd63582713d0111c4e115c80947278c621c9a7dac5d30b96192a7d8d5430535391e0cc9675132e4d8418b93d69c1b3ec47da8fa91c1a3eb24b6cc2f17ee301458c896d1819152e723908b0a9641b299cce3d26c21754b6851d18b86112250bc795078a285a843c5f723a141a611d806b0051304e8348c13210d0b9e34882e6962b30cc69f8b14a167066499c4b9fa392565233dcbc9173e19ec5e64c3798422c5c6058be90ce2442494a4c0f986e49a460750b1987e18c462045f3815e0efc9de90c68abb58442ae45ed820213ea2f3c5f30bce42c42f690ae8bcf17942f390b2ae130efc60d4c039d8e118c6eb4b1f963e300a8c4d5e527a6424a125d6a727a65c0203fc24b231201fa50eccb3143a32b29ddd3bb24595bee2d387acadeb0a5499b886f1c795bce0e397b70529300e1678c028abb5b44ac692208163157405856d983da0b8aa24d47d2df54086b79852a97fb51240944bef97f22ff45f7867b17c92b366008bff09622fd2524d3a107fd159e5248ea5066a38ac22e9020857b4e8456682bd0eae159a675c4a719d5517ebb9945f214556fe3189754a89356fc09246338c6e) (q (ReplayFast.packedGroup 6 0x128c8c08b69218e59d44ef8c5890f74ea4c0847f1805e096c92281ed05c2035c43783710fe221ec29795931a1e551c1dc90ce90f74c5c06a81990472476cb7e812d284e1e2407b83cb1e560e7a3f8c02f04b649140f682e101aa035c067886f30060664145811902421fc425f87ad266e509c1cf896f2a6650fc80b8b1d015e56642bb93af09ee2d5483f47f182420464017825b248a07b417080d5019e21bcc018199051613fc1cf896f077f50fc3f89017077e25f48fc96f3271d1fc684f90c72c3e60422a2d6b11d863fec1a3962e830714bc0c144f585c65dcc15482a3300e1a84c3744d185c652bc1ff8235285a0c5493a8d3f23b10ae6b58956484b700bc15c94af28fa096c5ec8403042a03dc07d81fb17fa1f8c2c6922f03a1096e01782b91e4252bc171825b046a50b418a84d101ea34fc15f927529b9096e01782b902523c8417190f1094652bc1e8828b0c4a09dc1b883ff2ee60eec15182ab09ea0e7c8fc939506de191c37b85e30bfa1514aea8a1b196221ec12d4545809a5dcc8fc834b05c643c4a5782392dae0494a249143132e04c450d90f50212302c0848ded282a3734770941d204913d6017812909460a2c1b886430e6247644f091370d421b44b6b952b0d62286c279c5772a250feeb56854507f50b9e066896f22250ae6173802f05160ff420180d3019a0ae41cc85b510de25bc5ec945501f2534215cc2e7080608d40179245051653f429783fd03661fc41e88371073e190c32287310e7213d4ac194932d3647cc15c9749212624fc279959d1bd513d620180cd046a4914a7e852f07fa06cc1e884a3097e4cdc49c84f3040645745ce91412d4e37aa279c4f31ce252eca7384f5173a261249cc89530dd1fc6922823909fe53140e894fd0a5d0b9e75d802f05ae035c1e883710fe20b9c1cc87310e7224f449c8599131625fc1018b9d2fca329c78496732d1652b4981498b92721664090897f2b76080c8ae97c1173a45042bb8ca71a9639d46f3497f94361664bfa8ca6927314bc29582032be90b9e01785b50fe23aec14582d7293e033c06a82c104ee0e7c4b7893d28aa29941739317079e5674b45842885cf00bc14582d7293e1fc406780d50b6a0e7c4b7893d14ca515449c897d271e5bcc4cb8ebb0242514c24683b50d6214bc50d82e6927b035c1ff47f185ba00bc75d908705160b5ca4f80d7019e03541e8827706e2042411c84ff1dd6190c32283990e621ce4c2085b1094604642b8855d07fe13cca5d859709f214ac81084c90fe241bc7228687114624f44c8898b192a25fa3f8d4bb01ae02dc31286890f220f3c0d28a1b16522a843f88c972ce2331a550c22504422a823f8c1d50fe246e4444884323ea478c6474eeb805e16d406b839f1dd60ffa7a4cdd32ce52996c01839f23f2536c06b83ff0f5a2fc4a2a8a6500da5732775c4ff0472033c06a896f05ae0a2ca2a893912fa265c9c783b523f25bca75dd245005d391e0848dcb9fa238740298f4323192fc616b80d7073e0ffca2a83cf127208fc4be49f9ac2a3d348c5496b8802599c07080a71ce113a6274859689ff08e407d84bd025910163c2887a83a35ac4b538d4a82f3042458c8c0d12d62a0c5f58c31080a1e9c348884510922104aba87eb0fee46fc106817b02f207443e582f287bb2d842588b5e877332b42588cae805f001c017812885cf32c4aae83dd194d053e60d96d103661d5499c83cc80d7482c433402f829e035c3418235000e0a54a49812d00d600bc52a940b276e170c2e696753036453c725972d1b9500be0358007029e08d409694932b064c5c14a80d70d06034c1ab8e4713be00bc9eb83c717e101ae003814f046a524c14a80d70d0609dc0fb82e7073240641dc914f1c9601ac50d814d09fe14b46a542e7829e07dc14a8007046a4c5ca49958301ae0f448f982530d060e7c1fe910506be5f343d682b913f252ec492922b05cd2876b3983e707ca10cc5a549f1814e4c420f7c93f1fc5053e50e89f1029e001c14a8357029a4414c209713294e2c7c34181ef1ef257942958b9d1ac528760a78295029a0d5c00392b313e24414c2094a7143a4bd475a97b110ce24fc2958b9d1a72329a50ec295029e44140039841294e27c41b8929324c20f6c16d8f792b2628746499731198538fe83c93c91c7d3ad62e185c7285127c6201814f000e09dc16092b3052a053488283ff3082529c94992f52f6224fc4f895e51ca527c6433842d0b8a14a44f88594829f053c75a8007163e277c14a802f073e6104b8994a71d7607be3419257009247ac0709817014e50aa0a7ceb513be066400382772566033c14a93172b06053cabc826512fa45dc0f78a1d26f63fd20f7c9df262e5f34927878907960f6cb4381ef263658ba0f7c51103de48a42e29714829f277c1cf98412e26053c75dd5e51931053e1e583db143a219c64c85c51c7641fc0a790689d6b100c003931705ae0ffcc0394bb079e46b43c48791249e47acafa85771436248c8674e559ffa0ffa017c34b04ee3dfc7098ebb005e3eea729d849213137a68c781ec983f18040f64c0ba89a3d24b478e4e91fb307ca568c0a85730ae447e8794886730bc2588c3080d71a0c0848e4b2212513403541ef8a2210ca003c0070d0607bc846800699bb08b41198aa083df001c3418cdd000e0b740f682d9052a) (ReplayFast.packedGroup 6 0x2ab472343f181f26044272923286bf1e2cc1c421f8f421c52036ccdd155208ac648403d805e01b4a03803d0bf207b443786808197589c662403d805e01b401e8129280e128ca57947d01963934a1680f506be087c9c2986086bf01b401e80cb285a03d411a96d505d20b8c1fc886f057d032e017806d007a04a4a0384a31bfe3d2c065821f30c2100cac2421f84725b5cb6a87e310de0aec75596a71831032e0178f4b1bfe0e7c036803d280e0a2c065838510de428c8fc824b13d1032e036802f007a37fc1cf9407295e0a2c5a0886f21460dbc8fc878b01b23d2c928858704965e32036c03d025201b43418cbf073e032c0cc806d007a00bca3e9585140e0a54abc8dff220a4c7c10f425b8cd20aea10fc21f00da128c604421f819600f4036802f2b0a08e4b6a96d70332128c50382952f02087c5568c36843f3d2c6ff947d2dae146428f90bb043d032e01e94af28fa00bc14a823b0196393412d942c8197100c036c02f1d4600f4174802f01965c7c06c803d28fa52bc11a91f3058209dc14a91052f0255740369726819700bc01e947d295e574c0658e4d2bba096e07a8166819700f4171829504b600bc3d683f10a2a16541cf83ff30d60d7c065919687e3096c017803d05c6574c1f88605005e3d2c14a803d28fa0e7c5d582670bc246ac30f43f18a32292430f425b805e00f4a3e94af0472087407a95d301ee059c5a096d7052a0b8c69f94952f02450c10f83f12df6096a1f8c79506be56ca12dc56d155a5e3210fd47d0a32012cbff856925925e34036c1090ace33fa01ec21f007a37a4341403d84b6087cac19317005e00f40cc804700da4f948d08235019a07cca4992c92c96059c8f99361028642ecb3a924525321b6a036c02f01ae096c0238def05163d2c06c82c1043e560c13b9245073e13e41b791f90f161e4c927806c84b7096c341825b043e37a212dc21f007a00bc12d93e5019a08d44f98199008e560ca49812d234247cc964816727ae4af414a96752f02392c60c425b805e087c01e804701ae37bc14a82e104b60a5498b8371073e55e446a986523d624fcbc08eed1cb2155212dc0471bde4c5c27f924f2f021e241e583db1ef238ec6a9421f807a0664017804702320484bd79047043a0334a6541d1886630620a7d0871f521f0c71c403d805e07c4bd781f127ca461c09e813f1e9600f41458bf080db4f4c8c497b1127e426201ec1f1230e4f941cf82dd0582050c13b82952af20424bc58e591b9500be017803d0e621ce4256802f007a1ce4398839904b60a2c1b8806d029e4dbc0b1414f8c8649140e8814f262e560c10f82352d3647cc84983bf927e5cb4839421f963e3ee4b459108829f128c08c8121097e4cdc0b1814f13be5e5cb3a9361112a285a0e8d2450c8608e427f85b102c64e6c0f0903903a1058e58f8fb280db096c017803d0c8a190c1cc871b0516605417480d705c24914843806d02c64c5c10f90932d3608541df818327de2e742958ca716aa16649c143bf85824cdc1518995127e0f6c3598d391dca38fa10fccfd1f65058e92287390e62066425f9337043e124c8ec80af02c5087e25f81210232035c0cc95f31046266ca90914d1c6214bc2bb9669173a329c5aa8ee880db00bc01e924501ae1ce439883990c8a190c38d825b051608e427f98410b62046410f981105462654036879118361b44afd87e2843f1ce4398855d0306575c05741838e72066446a91d902c73094334942680db0b0413b82a307b6306c98d89df1932389c7248163278500f6017806d007a21bcb74403d80da00f412d817985be36640f6406d807a04a4251825b2b0a0ba403695930ed901b612d803d05d2561409484a306e208e4b6a959318b100f60c18571005e21bc922825b051609dc1b883bf00da5ba41f893172b0646843d880fb266e5bd48f9932f2cea087cb008d392f3a287401e81788f6324fc3f18cdf2126394a1f8c39f005e21bc03696e9077e060c2b89803016e096c1458371094604640908939097e4cdcb7a967512fe0d64a1f936d034a5754ab98b1317ce2fb460a8b150d2259941f847158f4a3112036c3bf030600bc437924504b60a2c13b837101ae03540f682e1073e1ec438a9337284e1fc44d1806d2b3a564caa383b92f291c56017924503060efc3d8825b04ee24fc69c87148fe35efc2ca47b184b6066406a94528e2b6124bca43bf830600bc437924504b60a2c13b8109047213fc1df96e9210e0e7c3f88e3d01f21c542f989df0f611fc643796e909fe46dc11c9803248a527cb3a95cf10524a643f84829acea527c1cf823906e2128c08c89390b4e2cfc4bf47f1a12620a23d8d6b12d4e27e21dfc239005e21bcc01825b03320a2c06a81ed05c20e7c1df9317025a038c07b8cab284d0efe06780d512de13fc11c8119077d060e12d802f10de1fc4b749245051609dc1b88985262e1ec4be68b1f2636060cb7a893f1a72416a0c1d3170f622c7cb3a8182930b096c017886f0fe25ba4c01828b06e2128c08c8121130a12fc99b96f52cea0e7c49c897f06b24db458f91ba930b048408c802f10de1fc4b74980304b60a2c1b884ff073e24e44c28e3d0be660443c897872a6526161b8980310de5ba449c839f024204642519245293e59d44bf835926da4dcc58f87e320ee2c5a4bfc9df1d4e2c4a49cc1210232)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21cbd897bd308e60cc35984eb30611ace322864323d603ec095823504ee04244f08ba70cbe11c41718eab0b3215dc0e88b231e12240a34ac0250c8a1cb4399869523d61afc33189e08d2b0094954899a856b00e414780c50aba0a34ac0802701f604ac4d58965056a08d49c2866903a225b2334c2e3302a0aa41ff42b588ea5fda0dec7bd207906467ca8fa11f4e141c3de40c58aba1acc25e929f00720a3c14686430c8a03140c881bd05690eee3c883bb0d9a604485f9048837b08f40de8661135223dc9cf41bd8f5612f4aed811b2dce00e40438085047219a48a1823d0f5601bc0de8965055a0a944d48975273d06f61e88571058236f489e961126fa06f42cb83f90d2a1b4c3b693092b5a2aec83087991a161dcc476883f0eea2b045718ab115c91dd61bd838718e51db66a58d7315c234946718d812a7235ea34ac71b173a5a52334c23d0f564e6c79e8f06856b00e43598645018a047c76d9385018a1acc01c8645051e12f43218191228608f43d5929f023608e41468085010e576c34a85d50cd21994919978f2a0a1dd4ad29057056a2684014943d2bd62e746144695847a1eac3228643051e26a44f08f07273e1b14bf485bf17ed064611e92250e164e7c36195050bc1031601c86b3097a047c251828f051a021c312949f018a06446068a8318622fac613896904561a5418985d711920dec4388c0525d611ac85b41918d063aaa062c039010a1acc08d84bd253e0a34a4f811f05c619bc32287ab2bb60b7c804867d0cba61f404388c727da43c4ae381912fe60f442b884a3047218948a887752d7e078c0d289a10b2e5be406281512e4a1db46748d9b15da4c1c6334191894608e410b8191287a45449be95eb173a61423bac58716de4de23b6c79d044a074caaa87f50f06526468847158f3a1dd236dd16330211acec20855c8d03021c4cb8965014e60aa2b3c28f1f3d1576327828f311914063de8fcc89eb446482844e5811e0a020b9cfc5007e05cc27a80432f6600e4b7589172cba2034b3f8a3f0fa2018404581090246046c08f9661227a3a2c11e94a112c905ce6b28fc502e6245c3de965d09ca202427c96a7117218542ae8ffb168a14047f585670e7240bca1996fe8acf13e42ae8ffb0a023fac0a194631ff2600cbfd8fdb2a9e45122aec73717c505ce7e282772d5215747fd81730ace20e4b5e85012d4e3fac88e902f0c3f1ce432745679ff60d0cb1e8f531f6505ce7fd8fc5168a20e41a1963d1f6603c41ab814d028256ec00690fd0a4a079c0b9455d8c2e46d227ad6992e025972279c58709b627b42d8878f2a951396b45965c89c300dc12640838062020a268cd53146a12bc6a444339d3e5c5a1fdc06126910fc67c682851c1d060e6dd8b7682f303dc65b414f9ffe3f747708e8c818b161caf59020809f5384831403d9f9a38942319004805f00f4094802f009e00f406280cb81ae1a0a062c0471bfe37a4070403d807a00bc02780cb018a06640a781790d05053e08c81212f5e076489e952705290316017803d009e0314065c6450e621ce4a03983f03da1a02062c02f009e0efc341803d07320b64a3e94af052a36745de404f807a0e6401780c50c8a1cc4217804f02524c5cac19841008e032c0cc814f046a524c72680d7019a04b48f986eb25924f5c49f96751dda2fba0a7c0470c8a190c1458dff01b23d2c0708def05c20fc40c140cb8252011cc2081f1230a1d146ff80d901c2409c16b95f4809f00bc01e80c50c8a1ce4398864305160e6413b84a30866013ca3e94af2b0a0ba40b18235285a39345fe96d523e603d471b974917de032cb78982505f64ba4890404f833210bc8438109008e046409097af01ae03340f981d9287e44f4aed8687277e592c99b910709f21494027906d26720fec3f08937290e1e4483b88cd029d10ce01e802f077e10cc11a81f527322ff2219c403007a00bc06c80c5077e1cc46ff873905160b8cc3795d30cca2784321879128fa0f44251864506e2134427a97732dae1b4466884e109e615dc4a443bf83e25eba062c0c5025215742728433046a031401780d703b2560c8f994352bca0efa2aec433018a00bc0f8812889cb0314094803d0866031411a8399292629542e1914e8867031401e802f09ca04a421980471bde02dcc20855d0ae21fc4af283db1aa232647bc890f15b234740eb8b508abb0364813918688670e646ff804701c2461c09f8def086513960628129007a031401780d93082147cb898519009605ac09f856b0aee37bc6ff839901c210cc1e58f0e88670b5c72a40c584ee00bc01e8399018a10cc27282352daa15742b387e7273650cc9ef87ab0e365c4c9cc873b2b6607743839121304a0f2c70182c9290d159e2ae84e5018a00bcbff823528fa07fa2aec0c5007a00bc0fa9399046a2ff4272c0c5046a00bc0238119208e03340f8913d033200a4256d0fd052910ce062823501ae2ff406280d705d2031401e802f03ea4e62062c03d005e031421984ad09c9155626d857689cb5c4c58f84e52bce2fa2272c1991e96036408485190096147c433816b1bde2ae42e198330aee113c1978c12895b03142014433af5e3d2c06c84a304725b5c3d5979f2daa112caed8b1f0a3e2ab490640c5805e5ebc174802f2f5e0a5401e82c1005e3d2c1cc8277018a502c13a85c3085e) (ReplayFast.packedGroup 6 0x9dc01c889e91774f8445d81ce92d3086c8354955a72613124a5ccb114fa30045fa8be50eda28424a4c4f924222ec23bdc02f0ef60e8a49cd537287d24de4cf8038926335e47cf490f8e82423a481cef9088924062e385c3213a523a47ec29b050123b610081cd1631233610193a126951ad620b86b4848f091c79348c7896a1b32457cfa11d723a0c7ca8f7d115e3e9a44cd78f2895225629e88290f29218673496a69053155ca874823ab7e24423fac253302112ce3cd84b3041a44ba3f8c38f08191f860bf93548f6308ac37e839328e51e8603b8773807238723b6c0eb0d2227aa3aac17f2d851d161c990da8d9b08a403c87a307265d849cb46c181da456c4a587d48d6718943a1469581b23b0a2fbc039050117be1fc92848b93021401c456f807204a22aec0390259145608c9047287d1436009802502e113b6b7181ec89d73aac7658f4f063d10ee18f8321003e4ef21ddcacd2f2d0ea689e8a5f28790c7628a93cc84f305b4bf641ef870e2562062c039010e15743228867018a13ac830831c818b09e427584ed087607bc091811b023e128c01c855d0c8a190c1468085010e0a3c1d4951b217e491c01382171a5a54fc4498837018a0b8cb7389a3055a0a7405983d113c255ac1dd856f19f64a2469440c589d607bc21d811f018a3aac60640c5818a13ac01c855d051a0a3ca8d81ef2f7a0ea408d8085010e048c92390bf0876047c05984bf181a4cdc2138ecb2b4113ae276843b063a07bc091811b023e128c01c855d018a0a3431285c90bee24c457d84eb0a1a2a2c17196e70bde0f442ef8a9a8bef17240628d93063a0e1c2e484ed087607bc08f84a30072031414686250bee1a5463298110d1214345ff469589461a442868c2e8bef0c741c385c909da10ec0f781230236047c25180390aba0314146862505c6574cb7383d10bbe314c2f7c085010e0a949238cce8bbf593c18945c98bbe13b421d831d03de048c08d811f094600e42ae86450c860a340428087051e18943d485c9075242fc9238027042e1a541c394c91126226441b88c50bde1acc2fb86c105c65b9c4d182a5053a02cc15683d113c255ac1dd856f18a24a2462446c189463b74344981117d51ace618855d00720a3c1468027042e0ea40f7811b010a021c0919247217e10ec08f86450c860b8cb7389a3053a02cc15683d113c255ac1dd856f19824a246424695823e128c34a8ad90bee13ac548850d293e0a9454046958f52047c251806f15d217dc275850d0d2a218421b86b3266e2a4a34aca990d2a2a22359ca95150a1a56152949e8b9303140f7862500720a3418e84ed0b9212fa2fbc4a30d65172625193370bee172434a45df863a07bc2518039018a0a3414786252a36177c99b8ccf0bee1a54359c3131192226c9684695a6a22ba22fbcc5506f62a4a2f7d80924d11746189925324bd14363d398090ba113b606284748877031421d847588ea3c8c695447584662cca21dc66f063a07bc2518039018a0a3423a843b097e2b1455a933706e6465221dc475063a4d5c23a82790cde0c740f78039018a0a3431284bf266e128ca4e843b0d220dec62a447584f219bc18e81ef094600e42ae8645018a0a3414786252a365ef423a84ed070e32bc25f949d0d124fb421344ed95d219bc251949d09d71a243489811152511d62518d2d293a10ec344869130222a3a21dc4a32a8a1a24348981118ad09e613c8474887334ac5738387195909e601c828d051e546cbde831d018a35446958ae71b0e3f447988fc5007e17dc21d843904f111d618e80c5199d0c7618e81ef00720a3c08f82770212143218ec03904ee0a3c146855d0c8619140f78475010e021408f85df0bde13ac3de84f9047a031418e87911336123ca8086c309b213d2275c47f02123a5401b831d0d2e123c81d9757097241043e888f7101a13ac126431d847a109c31f80b30cd62e9c6388dcf005226a43aa831d09d917be0f785df007211fc147855d0c86191423a811f02125fac34a8e95207600dcbab85ef20811a56bf58039023e0a3c13b8917101a1f4474b810909723e622f7d7f3239d177e0f780c5097d14367b8850d0bee3e52286d32d1d0513ae2fa85f7208511d608f82c112e23b6c91342b58fd257441bd82b519da336215ac7e906f633d46758cda83df0ad406281ee88a717bc20142ed8a1a177a15ac0390aba191432180c5051a0214043828f266e03ec15a811d09d61cb4176801f004a54a49be97212f7a612c24f85d50d821b1423a899f2406235447b890128225f0c22996750ae22accb9688fc88eb009407d984b0d82175447b8f4518de17bc17042ed8aba13ac15a811d0072191432180c5010a021c176896513b260844be964b014a5e4cade80a708ea40544aa8791234a47ec4ed86c509b20f6c4b58e0c85db0ad40cc8745007215741d4823f051e260c176963489d700e4147855d0c860ad427586b3010e021408e86950052176432295012ff25ec48f597bd308e1b344aa856323591b360cc85dd0bb208f42a08217079e1b340fb912713ad1b361ff81988d6708fc4b28695aa025e4a275c03901f6021415a811d003e4df42ae80870c8a009427597b130625ef2275c793134a617215ac0fb0072157414794132b0204ac11a82b50d2a540401c855d2826560407d812b046a0ad434a8025018a)) (q (ReplayFast.packedGroup 6 0xb6416d823930fe198411e94412fe61ecc08d87b9126e58ac2c698288f7303143a08039010e1f041518a370f711f060628741010a021c11e973304ea08749a6836110391ece01c8085010e08e492791e7025656043c5827501ea503cb0546fd818a25fa30cc02f073514eec3f853b0c320314b71868305b237a42bf8741288253fc06287412066031401c92b312d627a4aa8805f05821bf49fc978b22d2268c89446fdacae43fa30cc53b0d060b6c094453bb0fe1984341867d2fee307c29d8a95157914ee30c868305b2198433e8c1f30fe5fdc3a0970d2fe608f401c8087010a048c08d857f097e1ecc21381c70dfa14ec3c787172d7e502c485893713421ee61ed9377206d186633097f70d0619f460f896b2e1a0b0430c85652d01186634182d90cc219f460f987f2fee25acb8682db058252bca3e8a95097e1864aa490b9155a2f1c7ce47b3897e048c0428087047a02cc6d3896f29fd1bf60918087047a071c37e96bf2b6a1504b99814b136d1bf611e8687031e0a94a054685af664cda33cc9f917722e641f38b108c73190c14d461da6be162481892da8c33124cb658b41097d16e607c92328aff07b44bf4575a4720a74935453f9aae15d46a744b99cba46a44cc91ea8933196c350446da6ca117cb3e444781f2265220dc5410a7e187422641c58fd20e1cae841339bfe4b22086ce2903d90376710810d1fc9027e099946d0389026604c869b01ba126430a86210c3102667f1869b0932185406e84470886462404f847f0dfa00ec3dc84b90b7217d42f885eb21da43ac737841b1c524394b2681cb01320434474846c89731a6c24c861501ba1ee401d86212d42111c22191890e3644ec2e685c309720b042bf86852d6512e6303824d101a202440387d111721ecc25c964d1c5243ac33c8ff6897312e425a810d0c7239ba04fc0dd0d36126430a8621052a027a3dcce5f08ca432237ecde508ca3c5a04fc0dd0d36126430a86212d421ee41b880dd0d36127407284990886185431084351fc63fdc7618fdb1e623874232803b082a01445378bbf178a06540c986fd2746221c43f87c111ae027c099800b0f5e22d44028efd1cc644c23dcc0dd0d36126430a86211be60a5c37d8a6f1fc63fdc2328e1c81bb510406e467f8cfe1e9c3ce8d9a8cff34b43cc8d3081bb037434d849d042a12642238615251a47ac222847f011e09dc045802b008a440c7f38c75311e3f947ec8e89101e234207fc4f92ff90376a20869b093a44ec24c861501fe037433f938b0436187430a86210b9a428c3dc82928cff170c9e2869b093247ac30a8a3f162903762e193c50d3647ac24c849d01fe516489d857f0c2a17342e18a3f0cfe037467e8eab08063de4610457f8d36173470395610939037630a86210d36258c2bf9793148a03722bfc9630afe1a6c2e68a1d093a55844ea4a1d8afe28744b1c4430c4215fc2e78b1512c62c5c00f80b308e60b941fc8a3518ba35346a98d4f1aae326468083251a2603ac348874d035a1e644a6822f267a212466b820f02ee4e5258bc5cd2bb1258e221857f0d36127410a8615146a31746a68d530d222c5c1fc8d571a02344c3cc894d0e9e258c4208d51114a1bf49468d54962f354c17d8f78962b111c30a8621088a1862522c0410c31287670389d59d5630622d2d6a1052a2dd22bfd3370c424d9a255ca45095615fc2bc85a51b4a12bc6dc42c5a836454c16248b7a3562752434c04525c111be04c941908de195416984e10afa422a407c5eb10d2216440788b71bb218d48b7482f88ba11022a6c4650a99110614280530062020c126918d105e287411488050f3e4dfc22047c7a3b20a022a6c5eb0d4a44fc8bf425d84ee00e20bac27f0c1601440188dd9100a204412e88070f6620343e385eb08c61534040863b13561e7c0ba4b13888a519c02d805d265d1c3e64c838715a1139e38784e6961f1dac5bc4b07808e037257dd57b28f6191a3b5d03f0ed65c6a212c4251fe92bde25a8c9895b31cdc1cf4acda5960dbc06a94ae9577111402f897e95631e343c99380955308e44149250954303e42ae41f9a30255040fc483b9b0a35f46848ce3107635ea284cec30a123fd254ed60719590bee6ab8d1307d23262055c0ab05f6096c8ec4a9b8366589c1e34a9989320bec24d48f1aa9a4ee471788f11e7d297e09f8a5e952b00bc14d4a91805e0e8a53fc19923da4ba2162c037058a508a252c221044a29fa13ec27d0949256e0a0895b26812a1e11d961115222a1c8634a91847658441b0955900512a3e5478b0f160d2a3e0ac8b9287ab0f545b84a89a5fa485a143c07d04561e9c31a82870fe12a1699b8d2295031494217852894fb25ac30b85c094cb063cb0c4a558bfe5c64abb909529690a361468038943b17ac1428ddb08ba382a50bc5eb050a1174029808294233d2c02d800d208e07948e649f993f20fd41f78b8c93f32c1c1f48b088d4f1a9c48849ed81ae04a21c6d04d071a0e241c38a9c93d72bdc4f590c52ea527ae6588393191927a6251893f2f56440a4efc199140d2766008842c93af0314aee49ab80a209ec04149918bb6352a4c5c079141126165178c571a5e34b43b68ac493070e7c4ce83a291533e9474188a91f2925fe149803892e332c46458aa5195e3264318874492db0664b70911489c300dc9fd84e092d7) (q (ReplayFast.packedGroup 6 0x480c58882a528de128c2b891a31162094c5918b168637318c47f831a962f2c5c57948ff84be0e7c34ec9eb1f3d0c6e0c28d2518c62cccc0887930b1e0e7c34e9337165627ac18d8b372a76021c49f9431130252c46538af316ce36cc47f8dac966f17ec54c431bb0221e4c2c780f9132a55eca9d808712ca0c6c9654b339162318a595c0d916471bbc591839f01f208e44f588b104a609841d589212da25844bf9964712fa25945a048b181f2604445882fc964708e407c82a504be60442c787930d3a2c74abc97cf005d2c7604280872c050eae5538cb1075631da58bccef075636ca58ad70715e52c4626e8043008e049254cc0c5005e193a544c0f92f0225e4c08985b054657ec7884a6985ea47045084a558be249b41264165ac6a0592526cff91d163fd42378fda92433e4419a892094774bb404546bf86ae4572265c5f50995164e9ad84db2db9036e14d85fb21f228ec2fd823d0dde5414399864313c21afc36295151c7a509cb7688d505ae5efc108821703660a441b3940b04ea00342bd952f01b515ee2bd859320fe429473690bd08ae33f2522c2f90c8128ee2fd88bf0c9528de908958d2ef11156194833b1db23b4422a8ed294633e2c75f8ec71bae014c2204a2784524b1250ec1cd05922c62500d0a725bd0f7e1ef966a8d77603435d498f84564bca3ffc98f24c118deaf287ff212518ce3198637175927d62e285f91bba56124f3d01f0071275e110953c92f708b41108b5e880b599431884b1080924763d5955b302523b607c89d68b1f003c2c748bb87f222d615182e091670a0c07c95dd2506021c4cf84ed073e5afcb23896e91631a7ca4a9515018a0a4a456cd2f145e452c66548ab844a2b12167c0f905060b3a152c0f905064ca412f8dbd054a60444b2951490eb2a941b98ab4904b1dd483047edac264c246a547cf888a0b7a3e4c7430c8a3c1a2c7c01f0b1d1f1625a84a714751bd637a89e68f87046c1c0479b83861e6c570897b15491e6e0ac815b194d13a626f84e90a81025e04b891c8e2b004418b977c8d770e6453446b9ab0a23b233bd2cd24320a6231ec1ed14a918ee10c849106ed16de9b38e07153115362a692e3283102ee35280ba89770b1ca3544839bc62012228c5fd0ffd0f360628128859f0a8c18082fd04c21e441678b53079907562be874d0356089442488430fee20fc467824503aa49bc2a88715240a04dc33a87ce882b00dc2f888ba878f08a43f6935485a30a8c1e3821915110b3e15182de856f1cdcaf040aba12633f2040ca271775014602882c12d66477407c811730ee020414880ab005e1754920408185825acc8ee805130ee086c9db828b01025fbc437408181f203ec08b82c12d66477407a805130ee0a2c9db82770b9a0adc07b8119042a0ecc85395a9009245ec0408f1f1f5e609c94681c4810303e410c96b3058203d4c1282b723ba03dc9db90a701a60b3a028c2c12d6647742e6811701f60144adc96a280a3014c07a80f9022e03dc16096b30c7a47743298e07056e0a7408c80fb021201447118e211c32385c16886a5082a384c1d984511c1e0a546f88b8b17b6182c31d87b7090622b445988b1104a200c43a88b90d761ae425d86770f3622aa029c5f10bd6400a028c2c12d66045c08c80530b6e020402884511e6d020608c96b300a616dc0408fe68b6f03e416080f5056e045c08c810905a216dc7d783b308a23e14797968f0f860ccc75b8fc11d8207c459b45b78d4a03d407c80f7058218f497c8451a3ba173407c821504321fc454a860d24f1014e07a80f9022e03dc16096b30c7a47742e682b701f6046410a90031fca0b447db83b30b6e014c0288fd31e6a11443f8911b24f22a5231ec2771ba25a822dbcf8d0212462c5269029066a3f240f880d90a464012040c0312d660424142808123161f143e488b9116a3fe41428031058247742ea85c50ca603e407b811701ea042435292d70b6e19dc38d82c10db21bb454a8dd11e7117a630586b488c75dbc50089f48067014401985e90c16118c31e4a118f4e5b3a503c0c501ea00e40e48964936f09dc4db49f981ae1bfca3749d58a461bba4dbd76d00f601f44fd43a7a2460e9a230c4611a95244e82e907c8c1f13e44898b9c8827104c30747c380a209fc23187c2844f226c11342f58d220bd24d8c7350f59268e0f997ad1e252246bd690f680ff60c44484001800201fa4b4c11f12c728449a447f19542477a237c5f108dd177611587f0859f2d2416744df8022137a273c5dd09cd24de3c9896892170e6401c41bb83765d12118ca310b3608c247dc2d916551836306829a91d3003cacb48d793365c0a468d19f1a3d221e13b90e290ff542ca7c481d808e2db2286c50d1935205682988fa901f406414d46f98fc61be2403c23513611fa614192368fa306645a346e18bea1b823e0d14f23ed1ee611e973289cf173c27343c983320f2231fc5fb0c7d0f4e1e98c82887f205421f47b38472161cb9d478785d20b6416f46ff933e51f230ec7970dfe1e1a2bfc2e9163d14ee3cf87991ae10b6e1cf957907450b66341987f0cc219f4bfb8c1f121e61fc2bf853b0cc219f460f97f70e82227c14d82db04720494b8697f32daa0b6411e87b32222281c30e97992d825d745e547b38e825b0433c8f928aff031434196e30afe07b401c80850a76) (ReplayFast.packedGroup 6 0x4bc93494e885bb50bc6574149a6da431a055c0c52daa5462033c277018a38a40f6829105ba033c06b80d52722052416c96190c2e518c2fc900924c209d49f697f30032019c055931726ea0d7c3d5961707b502ae71482d9216650fc19380ab240d052630b9463033207b416c80c50bf245b441a896f04ca1c344cc85e12fde00a4c1f91510cbe3cac89481492c8a1eacbc583770af50d7e81a80c520ee2aca19fd529133a25f2190c31f107a0c8219bc3e11c190cb63c4941085fb433434142f9a9be277215ac20d144d0ace344849e856305dcba442af83da0ba20fcc9e1240106166b593968273396c3f140fd831225f2044cc63011200e409c8d2501fa13fc6c08ae10f4e177442388c51ae6496c6a540fd81fa03e404480392bba03642cc97e5030a3b1457997c716cd0616bf28ae1027234941c78dd2827302245e540fd811203f45e5405180a204b207ecd811a4a03f40fc8139030907e6119822b15e506166a58d252cbe212444d80fd185245d41208cb881fb30a4692808901fa2a5c6358c5f04560e3c01c965f09fe211c63488c524b503f607e8139871e2b8207ec0fd027207e411581851196212c3bc8af883f3352cb2f8847118a496c6b9418595aa496c577413995ea358c1158185108a1fac09c87551b5d04e607e813915ea08ac0c288450fd6358c03e898f25aa33c209cc0f9027106168f28db482735e0411c803905020e6c0c791f922b2547c10e40fd897a08e455040899a4a061463180fd011104c6403942c81fb04c407e8d4b1f3e04e40fc98112bc20a520fcc28b2f725c0209cc7372d465c044bc829504c60be48094131826203e4bd9808530b6352c21880c52cfd04c67cf80fd86e206dc12f88b0811302246318d25030a0a94159832d01fa0f34098837105620aba098c0f902624cdc17e893f05b231d46074131879a04a4bd98f9b1f4624fc91c82d9244e3e943528c3881fb06146928c63011204c415280fd05660cb409c825f005e0cdcbc081f91f3638447cb845b2d5507e615a81f8866f06dc89d92571f3638442308f94827300bc4584131830a34946318089065a0acc07e80f904ee0214043811d267e0cfc99b985b16d252dc49f89a5074a25947978fe91f0a3f3c7608131066e60644098138867f04741af80f901fa021c99f832d05660a94bd9833f12ca58440db8921197232ec9338c9c867f031493992bd0d3e27bc8ce893f067e37aa196c2b301fa0a948ed832d0db65eccb69435f81f2097cc0894b70f262c72196c0fd05660dc48ed8087018a03e4c158f45302e1a044f79329067d0ace19682b2836f06dc55b8373154d0cb6570831b870e329a159c2b3097a03e47cf802f018a4c5498e8ba085670a94159802f2f662462159cf9f094607e4158c25f2a2227aa0fcd269162903f60fc80fd07f90abe3a0833e83f303f411a80f916220abcc0882fd0d3207e2157c23501f22c4407e82a504be098460d82af056250b40178807257a0cb40808aa7193a06dcb4242b1846a267c08f9828855f08d407c825f1836098c588949326664c5406297b3286241641968c9c81fb08d415280f903660c6c131825f04c20abc07e8b1119f248c401489770d0658441eb910b14da0f2453f878f0bc210b408085e30562524c06286048563042408f802f06be1cfc81b42af8636098412f823501f24db458882af285a51d4403964b2c7e4a6c9be82b1005e097c13182a5021242b408082b30bc6171c1af8991155a2aca1afc25304ee278445183aa85671784368835f05361c1cb9f42af846a03e458884530566033415791e7256e23a491c84770b1212fa229c23501f22c44229831b2f66031412f826304a60a944b2961126fa0f5c93082d926a60ac430285e10da2262438383aa88a7021c21643d7ad1a590218dc23501f2604417e87930f1a0abc16780c5163a530439e869c859f00bc14842a5854a0f941f68cbc854b30ec1f48bfa8113318c0c2808907a20b3c1eb80f9046a0c5406b86ff3051022663180f91a4a0614152831b04be09840448235062a23b406b86ff25b2021cbd9821d0e825ecc07c8c1b16225f4421888f72c8e00a4343937d02021fb455981b708aa2a9a0dbc38706f631da044cc630636098415280f9030a06dc06280872f66022416c94d30601022606280f92c8e00a404483ff25220a8c229811d2c81022606280d91dce5b9c7bc808888a74a44151869913de23dc17141b798c60c6c15280f9030a06dc14584ef08a61e1c1ff95012521114e27780f90c8a2654145826112fa036422996ef194d13be07c8645132a17541308a4509de25f4229938889df51f4ae48786836f0c6c1528c63030a2a540db947d0f0e0ffc15191fb28ee0b8a0dbca9505365f4439782610e3603544be88f725ca06dc16b9688836f035406782c101f248e4180897905c246dc4c083ff2c8206dc277823902421644bf2893f1ccd0c6e1528c63030a0c6c41d9811052a22c41cc82b70c3120ee07c82fd05460b6499b883b07fe21ec49f96e72fca41d23cdc79b16b120ee2c78965010e021407c82fd30221e4499b85990472450c9be93790b2d0c6e63180f9266e480c25f8c6301f20bf406b8315046a061437f88b106e2163cc088087043a1a1c588946f0f262c7415185891076329a152cc6301f234940c289eb063608d445980d70dfe)))) (q (q (ReplayFast.packedGroup 6 0x2594b8040db8f5625141a98b5b0e162414c099841301a4944321864501b648943ca851323250d4e5a58b611686298c1a986250ec60d260bf822b06f61c1420788450fd622041a481a086a70c4c1838a6316c22d0c1158353166a0dec2078981108a175c41886890d220d543fa8b2086a72d2c531817f16861e9c3d590bf04be2c84506952f16ad0c4e5a18a6306260d361c38b2886272d844ba8b4b14c62d0c115840f108a212442387eb10e223141a98b350d762d6c0bf81a100de260418986252ae26034590834d16ad0c4e2eb83130d12251c59049818472128c946435394c62d0c2078845106208ac0be933506a62d6c3c298133082189425185d692eb298c5a1822b0f560dc41cc840f16522cd4422817d10624cd41a98b5b0f021e14c209251094615c42eb86252f3e1b4cb8e8b6491d72c345b08b6316be280c5a58a6300f22d0c475839910a224cc59a48eb94c62d0c3d388eb164225d4baf8b3492eb2d0c38694a502ee2ca41c383c691d7298c03c84b516861e9c075916b272e18941bd87639fda2cd2394c675259d154638d8551072625d45a5455184562d8c1c9965f109220fc42288d90f322d2c31887630632231cadf952d0e522d645ad8a03094659bc59a878101f608e4be6818f22b24c9c10e857109922d740d2855091831e6446188eb2fb50fce8c883f311824da24bacb5f12f6101247ac7a3262521866a78c95169520f616c92608b270504781457b82b6058455144f59bca485473544d982b6057c5934499a4923b0a249c8f52dd5115e10b95bb15924ff215bc0db02f200b425180c5056e2a643278291297e3c7cb42956e856f031406d8179005a128ca808371097e124cb53956e81b700b406d8697097d036e06287910f1a21ecaf08ef10bf600b4308879313b6178436182b7066e036c54b84d8866f036411a8b10856f03ec07c897481b7184406287910f1a21ecaf08ef10bf6178436186c513b60adc0bc802d08ae510c08c80db254e1264aee941122e20cda24cd5e1018a1e443c6887b1de218440168179056e276c14894bf2d4e164a22bc5e10d861b144ed878d09461e44a3e94af28de15acbf78ce1107a15ec1e884f482f300b406295df2dee05e415b8ef12dee12fc34b8ab682f30314b7b95df0f1a1e4c22b402d818a08e4430802d047212f4308878d02f229fc06b85b509325e044c08b9f151216c24c0c0c5059d16d6033969c893300b453f80cf01aa04640bc8239097a18443c980c515de54042da864f3006573c4c0829105d6098456d913d09312bbe0168a7f023212f406b8179047203140178a991f6a3d8c5cf824105d62b6c89e918695b708e456a80892bd65c5a56ac4f922bd29fe0bc8239097a1e343c980c52daa2e7cae78457805e1cfa0bcc0c5005a578415b87910f1a21ecac78611097a08e42d881790bf6402422b8119067e1a86b538ab31f3d115e30880c508ad12664be8457adaa56443504241ae9203f6a57818d01f905e63c6844d08923c4400c8513093100b611c84bd0f221e34062802d02f20adc43d85b108ae090224cd1573059115ea4a829084832ac4b3a94fd1d5505e653f802d156212f406281790482193cae782912a2a5ab47cf93652f02097c56d8457245909063c681790f261cfa0bcca7f005a2ac411c84bd0c220314084802f1532421c5cf973b01f2535424c81792cea52548848f371c463ee4b94968e82f3031430884bd047200bc54c973b14fe2e7c07c94d509320bac7b18ab1210e00b43c9810902f207dc1df8f452d620224b8b910917764fd47118f3704825a3a53fc239018a2186aef96f714fe1cdc0174179818a1134adc94c5285a05e2016c239097a18443c680c50b6200b49228c1909335a9c430903903c205e2016ce1d047212f43c8878d0f260424a3e94af024a3a2c8a080f92c6600b47e8854309323f6c7fc97572e16306255bc6110f1a1e4caef87c9245d2a5e24784be94ff5cec83d9500934f005c4d348ffa806017447f4883afaa1b0c44145938b263fd2284c5091f8929b6b3a9860948b4b2c1cd49ef8f1e1c2c29944db89b614e40f18594934b016c250499185d21ae24c7c4030d7125de1ff977308050246048938492e7450c17094f492cf00c46ef4919963e4dac1f042ed93123e547d382ed1d7123fe02d911281230b0440980912d6506f691381bc8d031a0459e48f1847e5afc08d81231342431a476d105256917ce2f991c491d30564b164317803e0c5c15f48199e3e20621adc35b06c60a42459d609064922c66f988f091472b446aa8d130f62353244dc38717ed21ee2fd92cd0c9520f6249844889eb20f427a8d8c907b3394830483b85260a6c02f95b2906b3aac0f896749027337c0f89384895b0a6c14a90952ecd0d16964977c820f0d1476140ad895a54ecb10821d015a041a3f6c05d26911de617b933a8e7b286c1ab89888dff0e6c7cf46db981a0e1c378469d92e61bc44b34699a6fa2e72343c12b01f624fa340cd510b07160c5a545938b2635bc5a785851ac1164ec3690711acd16462fd92fa89df52a4b0c4461823e5cf21ebd053288226642fd946307ae178222ac4f30f161e242c943ab891a01841d544538b1206d411b81fa87af19748a843c98f5624121d5c4bf3002169c7794377a4c22a54137419b80f2289c95c819a86bf0de4bf796c0864f) (q (ReplayFast.packedGroup 6 0x60a42c681fe835f16340d7432d807203140e48239010a047c08b86b90e221634b2585b302d258441964711823e1ae4c208239018a00e40438b1f08064f9407094b3014a25041aa871120b24fa429c90391b5214aa388c4030aa3219c30185508d73045c08f80c50d060cdc32584030c21192e08f83808c232c7c7738f79290117b65488f9e89d7259408b9610899717ec3254455a44e3e54b4296bc88a329940e3439da2923e7a0edc1db03ce08720bcc1b307c1041e5628aed073a2b92055c58708a90026bb689b7131629c2000c1070bfa4f140008a530b821142000c13100121eac2fe842b020e219c00993c5248a190c78385d502f2132c000823924a251f405594172d2500062fe88670026041c09880090f5610ac3218f070baa05e4265800d09820004bfc873f12ea5e3c4f78ba71b4209d2000c5fd10ce004c083813100121eac21586431e0e17540bc8001085e4914a0b863f22a20b8ca7d83fd0d7105e62fe8867002605e4ba844cb820e17f49e2829088a3041c2fe842b026200243d5939b10ce004c00796f708a261dc52989a9273e505c8d7973b2bb619e410982150e2212841bc847d149240d2004c5fd10ce003c92284c7097e0adc004845130ee109c23e84cb085e10ac2638659094619e4ad144cb8bfa041c0048a53278a1702004c4c7097e03ec15b8131020e00042fe842b10ce004c00693c5248a190c00495dd295e51f4171863f099622dc6e786e327a655fc7a385e08997131c1718787278a52bc25f80fb2bba10ac433800d0a22603cbfc844f084e2e9c38389770da1002609884c70c8612fc07d82b7020e00042fe88670026003421593c5085e491400492392cb652bca16863f09961444c07844f0bda109c2388ba7080626a466884eb2dde2fda265c42f131d002626384bf000217f4922800901f64f14217942d131d002625f84c7056e04c432185fd10ce0034308844f084e003c2ad842b0a22505c2b88e070e36041c00092450946219c9e2842f00120f4448c4009801204bc92e94e92375002600490ef20aa3c6426590de8c2304c426380010bfa10ac9e2842f248a1c2c30885110f8352bc2a04611898e136e4c784d5aca60802231c9851a2504c626a8107820e17f492280010c8e17342e786112ed619443768a99098e219c00781310f82428c217842b09821f1c1e884a30c4a118c50d84da8f8f191c2e68453129e11f410c8afa8f8349142fe842f0856219c08386470b9e184400085cd2ed619443768a99098e04c400782bb0f823aac50d894a8f83536c9b14131820e17f492280010c8e173c3768a99098e10bc17487c1163e3ee4ac982dc820f04c439b85fd08564f14083802f098e4e6c2b0c40302c5041e2fe950702621cdc00088670022003c21593c5085e4914b7b98770f8e194415d85610d72144408345619d561cdc38d84f91b3e126215ec47d0ab6158415e88f28fcb5dfc50244db995e322c2ef8c4e82630b0439b871b000217f421584f910ce003c217924505d20b8c09891d902f2131c9cd8977093104c63c898452a0e1942000cf21000217f4217813108560f7478d886700265fcc4cc84f900560044b8697e10d0621bc37182c10e364e7c386832310f23b5a098c5fd085610bc000886700265fcc00693c5248a18549e987e3092a191c2f0870b307e1eac34184c7295e1e1c098935b0a82136c2bb8f1489ab17f49e2972e800300042fe88672fe610ac1ee84f900224f14922970d1e425f84341944110de0b0438d84d5273e1c341918e2b12ba39ca26ad3c510ce004c21584c7097e52bca3e95492b1215dc2ca8e6c800323ac2fe842b07ba13e4433800d278a10bc3fa8347128a135440687e5176e5c3479093a50d0621bc32e829105821bec000810912eb131c260939f0f5648e438695b2928b09dc13d8a531e6123ae2fa87f587ba3fea3e8cf7328311c4e43481090e2609dc94f8e9100a62cb23b1d21b0f291b066a78b4b0afa355a35dc2351c111ade01782968bbb4f142e193f88b1f4e84a1094370ad115ee0c393048aa31d0458f951724c515369558537232d14f69b38c9e87ab0f545d48b7089c317f4aef927b0c8d0c665788d371b560c646d144d9838e0a4222fc30f1339116e41c8fcc87ef08646a0418d8a8214f40c687e287e74b548ac91572c36274453c931885a717c416984e087bb5fcc1eb40bb88be02ea1c9c58f05fd0e46142854c86ab1a0c5f443538d6e00fcc31434d85ba3fe21a4c72d0cc61642189d2452ee50c1e26c857b14c10ace1c88a7b07262ee20b4c23525de0664b25820102d21f42143c683150619d406d83f72b5d06860bf822900f206820ddc3ef0c91036e5a18a6301b62d942a88b6081b7036c2cd81bb07ba2d2a0ddcb4314c6036c1a686f0834312a436040db96c62d7c5318b6101b606845a58a0316c22d0c3d3838f04560c2c14391171642094c99b8b5683432d0c3d38a630bba211c4628b4b24b660345ab40db96c62d7c5318b61168608ac3d38b0d11d62d2c189830701b60dc41cc840f16522cd44228847061205f43f58881118a2cec0dd8b5b06924a8495181a1086a116c5ab86af097a03ec15941bb94c62d0c2078843119e2d2c11587ab3082603492884a316ae15c434785d70c4a5e7c369941716522d0c4a28b6510a25c741f9813b0e8e2c645ae81bb196a) (ReplayFast.packedGroup 6 0xdc7498e8d1d021d9c370451f807205ac6ff8f4b170203ec09183b889670ba417182c103ea0fe4a10803f1cf23a64743846f1f95007600d850b0946085c1fd890b06e201bc0a885a126921fb47a58ca92e924e6cac28c1729d6284cb8884b3180e30fc00e8c1083ff0f847d94103a94e1a5c34d89da803715440158103018a03ec0ff801b00c20cb20ffc02b0aa2040c07d81ff004a142c01597a102d507fe015850b0aa2040c07d9841018a0cb4c23855d06e2504cac09549312215048cd844f0b9a07fc307851f147e1a02307c44f0b86624454041ffa8265604aa48dff31225ecc99b91330a4218f423e8667149207fa2aec02b0a16154408180c50e82534c90085210a3647ac55c8dcf0aa2142c0158103018a1d0428d80fb065a48e4bc5897e8207040c9708021093e0cb43c9878d0f221a5c34d8d650aba1f2443d45518a1615442d045b3a866022a2d0cb812fcd15766b2950125c2127a081c10301151546285802b01f6152e06c823509b9142e01d8e7c8863529c34b869b13b610c2278d7b1127d13463ca92010c7e1cfa254c74124025ee425f8aad30261eacae5449b82fe007223bc2770a8910fe26887c51aee12a4520443d89f24b9428543bb87760e1c60643bb9862499c60643b9a27a264c4b2812482771e74be4813a8103128c2ae80fb01010eae55f8d070b4234121a8c59b0fe60d420d4c1a926850dce251928b102d0d961998dd686b3600c920419f8582067a1a6c9ff00fa28e2198d1430cd6460a196c49b1a66127a0ffc2e903fd0bbe773833b1dbd0b9e03089a485a70b0400a42c9893a371446b421f89f25b6c90f8bb0835f0c1c5a6412facb6315a00ac1ff0d060054a748ff8802b07fc0cf81af0d0600e4037821f05a608d400a8fa521e604bca1294ab29620cb425895231aee128c4af817f1b1100561698683033e07fc10f82c907fa00e406281c9035e021404382e705ba0bbc251893f077203ec00a8ab285df2a941bd806d00723f9c25f926918f2330cb2d94392d890b9e01c899f010e0e1c1b982e7094612fcb5f8ab512de10e492e85711b2211cc35842e7a84a00e404280871fce24fc56880fb002a0cb466742d3843e07fc0cf868308060b267c98fb9284a0e1c16e421f83fe0f94341834c83ff06bc34181d103fe2a0c36d834c83ff067c0d7868317fe30445458387187e1e9c0e88039018a072403797471632267c621812f07d2412c95881772d7d067e0ff81af03a23f8c0d7821703fe07440cf837100720eec34e82c929d6087c03792bf247605dc0ac96bf133e2c62164d0b1151630446208745187d07fe10b839f2f6606bc3418039010e0b240ff82d2859306bc34194ef0072021c164893f18ea4bfc177811705ce3eba164c039010a021c07d83310029067e10b97b306e206bc341803904ee0214043806f0592128c49f8ad108fe03ec8848f37073e59cc0cf834b15ae08d400a843f12be27148be89c2833f06bc1648ad11696088410b837100de59cc46888450fd6067c64c42c986e206bcb88868329de0eaa10bc683042e0b241ac8365075743cc7f3436580de06bc1ac967315a2242c66b817d06e25cb44ac4359835e1a0c1ac812f1ff10b4e169893f01f64cdc9c289f12d650d661648217121606bc341832d25fe0c9c7f3432d80de12c4b398ae919ce366c1f6893285a731d49c696a48593242c1b881af03a201bc91f421792160dc40d7806f094648fc0ffc11f09e106c619a8f8e835f015c0d8868301b2031458f84031dce1844395811f2b09015e0d8868300ae047c2019585163208e408d8eef163e3b9c5418159035d015e0d8805704721a0c0628039010e610458f8403073e3de4be6858703fe4f9407094b3014e0d64b3a8e51180107feac28b19150630046238c450ff230f20d8c64b00ae08e401c8085010e58343e181b1066e4c5422989b909aa2f640ff8399031e1bbc21e9669173a085a0ffd315066e583402b8683018a0e7c0ff88bf0e5e50c4441912b042e27f4b3f9108842f4c540628ba083ff015c1cf9315066e08e401c8085018a5e7c94d9669250106c601c80850b1a05a49cd87c32c1a015c34184d5073e2f640c788131a19015e01c81b1010e015c216939b3119015e0ff80572c1a450c0d881c3007203143418277010a085c78f87ab0df259fc7f68ab2842f3e6474182d31f4907fe32581b188062c7c01c80870472015c0ff8ee70362036a0ffcdef228e05ac09e821901f24f5a0d8c403163e1a0c0d7815915da0a1c57441af85ba3ee202bc039018a072411c8683010a021c1968057163e100c1648b19035e085c10c90971dce2a0c0ac8bf6835f015c196868308060b2458f83552c1a00e406281c9010e06bc5038f2520ca60ac773872b143a0eac2c38d1928d211da0d7c01f065a1a0c02b840305922c7c06281af02363de461841af80ae100c58f8355065a583411c80c50072021c10e8e450aa2346202bc32d2c1a00e406281c904720214043899f0702046cb5f81ff07fa06bc19b93150d76114c2d3805703624194b148e431c8a58fc90086ef153e183c8224057875616cc02b83650a9506be11c832d007203140e4899f0702046c0ff83fd074a58343418085010e13e42c6939b129e06bc83285b3076e1ae455c851910311ae63418039010e11dca3488188b670ff4acd941083ff))) (q (ReplayFast.packedGroup 6 0x18048a780012dc6131c08482d9023a522417e80072eb22a542ac8f7721920b14754400781ba12fc08e82fd08861804433800d2dfe131c21780012dc6128c337883d08ea1eb43a093e7000e5a845e98b83247a2f4217ec60110ce003408e82d3a882113a08ec0dd0c0210bc00096e309465a8c56886fb06e255ba08bc9ef0e75037671482d3023a18043419441022e191c9e2855901ba3a3a100c1cd0402036a169c11d02120b4c17f82fc85a70b4c17fd27d023a04240108fe30c0223dc37385170b9a196c32f82c9087d0b4e3418117174509666198c2b185230349268a82823b463c08e8fe3141210fc5db97e120465baa08ec683022f463c7f18601220610fc9e290092fc2273c27095fd053502c624684bf016260042d485a71cb63bca086d563160a0e2455740bb8176033c00a40bb81520a8c01c80a906e203140e48041010a00a408e81172a523c7a054c039008204340548d97018a045c042811f023a08fc12c8eef0175096605480e126fa25f42e985d90b9611f44338563043a5d2cb2b89bc847f047411f84ea817704346cb80a90072010407082c11f3e0a2417f811f1bd2031413b82d31fc6014c20980bb1d663db47ab8f65007608143528dc3100a299c2188f5e817702ec79b8eaf1e4e1a9432b833322a902ee029860b1d86081412c88051f0e3e3c35a80bb205a4ec47c042598c1602a4102880510ee09647f884170d7a200c329847d0a8e51e427c8503262a3f2a12cc205100a21dc01d860b1b86195c05d82591f86105ca064259808210b47e88feb09f20962209c0532052400c7b58f351f1a3fbc76393b30cae1af4402841310ee3f4c12c84f9262a5c8a218c87704b10b4e16b986484b34f44a3c85310a8e59e49fc410d8072159c08641bb84b21f3a086cff728ce18940dd810d023e28fa086c10d007206ec57f80de821b06ec01c827708a204347ca819f85a65432086c03904ee04347e5819f2a1904360868682837706ec218946708a3047cb3b8fe288630104a0280390862047c7f184591fa110c608f8085229e172c020842d0bba421426f897d002906ee0dd8625007221a42ee914f0b96170ca18811f023a47ac7cf895f08620e7a0ddcfdb28ce047cafb8e29218238a408f81bb08b2434a0ddc041085a38a408f90d300de24fc240966f1a2a61042d68ad31aba357c0dd8d5a88530bac93f43af8676533a1d5c12928264192161cd2d096a28ba151d061104a21d2127c4c51c01092eb809699085108c611882c1009605ca118c23100860d441488047075600440079773063e621c12f82c28463010c1a8829b0522185c02383ab05c60ba4009800f04621e4c3c686652a2a17bc06c87c9075d08c60218351052208c412f94ff00860d44148804707560b8c11882f7054e0a8c12f829b04ee0ba41e882c1009600ac009800f001a1c6c320864513c25ad41d489a907fe059c18a81f51e0a24742738191306e15cc5598ccf13ee387c92e8079049d08c6021835105360a4430b8625008e0eac17483d105c6012c006827522d20ebcbf786410e1a52bc1d4939f049608c4c1b8c891942177c62643af80860d4414d800d0522185c13a916927a6011c1d5804b2f9e0ea422a824b2a050d460218351113e011c1d58011075e3d8cc4343af808e0eac025804306a2227c2e08617001a132c1d4977122d24f4c22a87d3001a010c025824a86a30d44021804b2e020eba1fdd4a9217d0ebe023804b07561f4c9e543519b62011c1d582e907a20b8c160804300960044006864f1ec6621c1fd84510e660ebc7cf8351171d1146327862507522e3c5cb824b2d165a9c1e484a30fc62e5499b8b8d0ba22dea1fdc00d0096010c327977122d25fbc12587d307390ebe12596a7120a185431f43ab87560ebc327969d0e120fec213c3dd273d0fee1d7804b00860eacb9a96a70bf2294c2e08bc32d3e2f044b084b714150ebe02183ab05220f742fc82c10096011cbf993a505be0ebcb0c91212d4e0ea464c43af808617e4b97900927da4e94bf983dd008e0034386939f075e04a4a578bfd0dc612fcbf7821503ce4f4c23f88e3066e4c9cb1d83a50aee23821d7c0430bf25cbc1489391274a0f7400689751f550eae02580432e02010c44f829b1775091e12383352af90ea6a63900c86a3543480e42c38baa428a10bc3af1ada20cc1a883aa827f1eac3229151209d00761e8857e8037116caff801b10723f2a00dc839111e3efc2418e86802f32e43788c8c8007005c001850b005616cc9cd9330802f000c263801a8007005c001801b0a161bf406280fb024600e404282770e82534c92180c50056152c00a8eef279e3184259978b2cfd005e00b8b810056005c001801b25c200846ea881500421d0426385f90f565404a6c904e802f006c001850b00561bf407d8123007212f4042854b05b208ec3418eef227a425c4d7816720ca0b7c22888152fe611cc0fa83f9064a00dc75889251d19000e00d850b0056000c0b58f4b027e04f4b5f93488007142c00d86850006005cb718d65094613b410b890b0a160dc49a483fb0b4232a49cd8a9b05860f8468c967a802f0b649a4801709da4d72001c01b0a163594bd9890b000600ac38d801d05825bacae982e305d2297c4ad851f1952079c0fa83f90116508407d96bf0a960ea4acf8103120e109c29c85250e26) (q (ReplayFast.packedGroup 6 0x128cbd584a3002a560a0d1c0db2bda1604652416d8b36440a0abc59b0a7e12c48ff40c18182290433a8a4282ab312c6194133b0f25b12083c4b500f2107410683c6812f3d2c118813280eb1f94bc18b8e80e701cc562800b15ce0ddc934407380162b9c57484b115a1014636987990c4a0e243af400b80162b42011c0510251002e5748aed0f3224a40058ae100460b04562810713f612d4117815502da068c5498691154a0fa436e97370bbe4a74b9c88451092210417e8631105a1f748df837115d621348f48073073201d41668097156a055c8ea41a382da041c57489fb096a3f8c2608ac500462bb4b2d932524722ad4560829d07b225344208837075a0c24552416d820e2ba44fd84b51fc61304562822f15da1e6453880090c6a0c2c549933704a609e49074155820e2ba44fd84b51fc61304562802300162b8457683ef0b0a2ba425a92dd109245cc05c8843119e1e640aa89e31549055657692dd108246fc1f78ae9096a0b0449487830e9e1d2c3a4928f2ce22b043398627264a20045498821054247a2083c00b020e12f4b0684ff257a031451f4107958a002c5708aed15d22b7c34784a71fc6055406d858525ba0fbc42181072ce2233c53886250c622bac3d5816d03035c0476696a282db08e4043811b010a4c5499f96b10da647f43a38ef32cfd05565748adf094e3f8c562800b15c205540b68087018a046c98a854b2d6222fca18967e82db2bb40058ae100462b1456f8155154a1b741f480d715d2129c7f18239124e577407b816d13f2615422985711a1619341b88f1f013212a43f196a682db5c7c11893cd084a07d47d9415595d22bb45388349020f496c465884b02da1b92011caed15d22a0c33a800b15c21e64562828707da008c57586d70c62230446c87210f021e143548770804708dc3d581a315da2a0c1f68ae90cea1a0c005802313f6603456f868f020e4644b62922f018a23241038871091210d46f6410795da0fb457486750d1e4644b6290e71192081c1b8887124aa604c57140238f5608dc5768a8307da2ba433a868300162b843cc822f13ba213c17c973910862b7c31287830d121a4446787290ee22a4c2b885790da6141c27e810515ca5e7c0da93a70e4a4282005caed15d2075416489fb158a002c16082f90c622bac9cd82868017008c78f800b15060b244fd8ac5045e07545748aed0f324e6c06d92dd07de436456f8107152604140aa96710f062ba499285751581055657486250c6a1d040778a70820f2b14576939b01b64b7400582c913f62ba418582fd14e1008e7cf800b95062b1416489fb03aa2bb457483711222008c420884715be20dc462837d2736036c1f7810700162a9494792952e0a1e0c549815514e1041e5628aed2736036c1f787ab06e2075457486f70f0a59c431286350e7629c43698399020e2ad4279870515c5002e5628aed15060dc41be939b01b60fbc16489fb15d2008c56f891110821e644938aa5001618943af86a30206041c45285870e8e1d8484a900080172b14576837106fa4e6c06d83ef059227ec5748911108220dc0118adf045e0754b3885df0f062a4c0aa8a710012090c005415587324c9455a81a91581002e56282c913f62ba4576837d2736036c1f7822f03aa177cb3886890f3201cc3d58911108220dc42487f7108a20c442f84f9272e1a9c073800b10ae1044234400b95da24a4410800b26b206040aa92d3156a15f4560870d232e2b92039c07301d24e5a1bec2c913f62ba45628911108e231442288d903aa2bb457586312cc61e143918aa485932b14574837d097a2b7c34781d506ee104c06d939b15d6443cb318ae311962314425840706e25b0454f944f0591104e1bb8ae906fa12f456f868f03aa2bb43cc88ab25ba59c442086250c622bac3d587b324a22b942b8874d0276229436983898dee1cea1bec1d51fc50dde576834987d22a920eac4a3158a07549b880da83ab128c57484b513f66104575823909f22bb496e83ef03aa2b942c385ae85ff12d441142fd896a211c4628841237e21243ee87a70d2248249d5932110990b260558ae515da1d3496e861d01b62ad49b892d52fe2546c13382651c6d059604c988c823b0df4bf2411789460b2449f4099800e045c000929f10b6501c9179245001a13e404c97a530824a34288851d042a561ca8093d3093e10fcaf185ba8133045c9229407253e000404c8733023a578c7868aa4823b0f348814099822e216c0098011001e00349179407253e00042fe811d235e1b9c28e816505fa24fc4cd809906921854164d7b1220502664cd809905910bf6af18ed515490596396881b00fe4e849e990e11f3e34ec21c893f2bc63644867411d8e7e1c3406e41178e82180c9e288fc81bb0a8c7cf40078c0203740008007229e10ac21788670022004c08e87ab022e1d04a6987431fda505c8d786e724421c2415197a302c9045e34180070c0204743d588670026003406e80012dc6406c55594e5219a529c08b85cd0cc22a541bb96a32dd62eea08ec0dd00025b8c08e82c585365f8a08ed43b1df61a0a003c0dd2dc618048a78867001a001c8d7811d0f161e34a2097e1098e1b8c3e0844e823b0374300914f0002047413b84c702120b64b30411d800e0374300800110ce003426384bf01f64e2c04689ef1029001e06e84bf08fe) (ReplayFast.packedGroup 6 0x21ba0ddc04111f60314a0181bb01bd0a86062910305fa3f8a0b3c235043203d407b816703f50a2e1f9839a843b1c1c36841f989ca1d4c3ab81f883ff2e049a48ca91e49069670395b705cd05fec088a3a82ef17c46fb406989460b644bc843500d229dc5da8b8b045605dc25e8239061e2f6c5d280f3255a21ccbcd81a5288240e20bbc2d912f201a45da8a77094653845ef87a92992225c440817729ee3e7a0bbca77086a546c5ee817f0a6a1bdc15082d280d300e425182d912f2538421a866f00e605dc5bf89530d2207fc5d987a529925514449863310d6610c07d8f3b004e0fec1098069043907fe03984bd03fe0c3c5cd41778cde0b644bc8176843b051443641ff89465cd433784bd170a0e0c5ea9813288211220bbc43500e608ac25194e102ee12f45c2830f06f21ab20bbc4a300e605dc1158b890d2229d43564177845645d48b3923d0de24b0c44b8bd506f61e144408b7d004e546c0bb8535170d07067a281c083e717e480441e583b63d2a0ecd6e315290756927878b00b25b5cb2490390a85061e3a7966c82d3248419e8186827b60cc0144131a5ba222c93840d1897e55242cc40cb84ee124a056cb6b2d81024648a8dce802f011c0f281d903e607c40cc8017019604f4048828921fa0a2c06893990b621e240989621015a56f4b128167279a10b4b2c413183e603449cc839e81230244068c13d098e005a048c1f32732032c00b8091026225a414a409183e607942d893990122034409e80cb03e2066402381ed05c205a499b8963052a21bcc0182bf22164c2c0a092c9224220746ea899c82d307cc04881ed03ca16c43c4813d03e2011c4b9962503e607942d8878b27320244068813d019607c40cc8047073e1434965881d12c626d414a84d712561492048c13d03e207cc0f28047012216c43c4948d28ba07fa048c091002e032c230828f043a028c00b8047027a53d40f8819903ca130c0ea8168843b0244a2d801682d3005c34184a303e205a40538a6c82d304f45834091827a032c14a8683248a02440b9413d8196005c0f8819903b2079402380cd287e047c017813d12de00a487e8ad90529032e00b81f103320764023816912720e8c00b81f301950756250810309b905a60f9801707460334065d399098d005e7f19435002e00e406580d703a9032ea1a9102802f011c0f281d903e607c4a1a80170196440c977819902d2265c0428e5b13060cb449f40cba86a07946b28fe3043a035c065421d9fc6011c0f881e503e6005c97794350332087440e910114a227a42db8ab12cea246a10ec0d1014e246c341883483ab0794065c0cb013f008c1b9401783ca011c10e809f002e1cc402381e5065e50d40f881992b7a0754a19839b0a1a4f9c3bc92390fe2093a0eac7312616185c522401786fa0cbc04f80472616005c0ea85cf2426170c01c81f103e643e431b8bb1198a327210ec21b09b90756384943503e207cc0ec81e5008e075410e821b2f76380210ec047279a603a0eac19903aa1baa00bc1d903e2011c985837d03e60794197801701ae1a0c550803922724d84b509675161d005e0f281d9065e50d400b91392dd63dd200bc37d013e529c0f281d9065e011c985943503e207cc1b8821d020a44047768016843b0874a618302802f24340a18305002d0df60f2832f013e50d402388bf0e5e1374a19839b0a1a1fc49f38105049d0cbe04f81e5008e13749ef8171065e22fc39b837d1702027c0f2804709ba4f7c0f8832f117e1cdc1be86d3279a05c4c18943502a20dc41c481052396490c880863d2bca5aec85a90731cca4344b9584408713027c0f2832f117e1cdc0ec860c86fb07c40cc81d903ca279c07c860c865f4f7c0f88199065e279c017432f808e07c498594351fc60cbc662891e865f3f8c04f8047279a07c40f284dd28664c2ca1a81f303b22ec41be8e1b2e26449c1978105101e529c08b437d851e21a47d997130796449c1f0832f0a7a1f3a04fc047279a011c985943503e207cc1d1837d0dde3314658809f306e0c121bed3df03e206644f386ef005d0cbe255832f10c50dde6df8e4e86c70b840f882e286930f9c1f28b1886571dac61a430b894613c2184c759255d09561fa825485fb031426342f989461a1a164c2c113e909fe2f884ba806709fc019428385061ffa103c789040d075610981d4847f08fc01c42bd8b9223fa150c00d134d00fe01f896684430884455401f803e1c52012c02509bd0a1e54396d0813f247ca514095812a027a121c8990f29081e3c8882883ab086c4b641b5808e14520d4c23d120d062691083630ec5061e78d902d065624820b6cf1d2dd5055e0ab816d096257ba0b6c58302af05b40c481a30b3624fc07d81570ae2128c0da823503aa11cc0c397b10f22162c0d485c9025906262cd96971379061e2cd893f094615c40ab816d01f607540d18235036a396c0b48473030e5a5c0b3818903521964896844f220e01ac2c580d70d26510423681d0830f128c2b8859b127e055c0b680fb03aa068c2ce89bd030d075624e879124ed061e6a98235036a396c21a893f2a92128c2398471092e059c0c481a90cb2071c6a6858b030e035c3a38cd7057a4a843828c5d110a229a0d4d64b03a90626aa480fb0312201c0ea41a38b36055c0b681a3036a06a20eac2351c5a474a0d4c93f2a92))))) (q (q (q (ReplayFast.packedGroup 6 0x3ac4bab81b1200d099e04982c101de047c01c8057018a1d043c3811b02460e64aa1931509f21c6c24c41a98e36048cb9d97ff262a13e402b849881df0b0401c808704ee047c084809310ce05942f180ef03864f74745409380ae00e4043811b0246024c27c84dd2d61024e02b82d9047a00e413b811f0236048c084812b2bd6259404982c10f7a06a2077c2d9047a00e4043811f002a0e7c0778372839314ac5ce812a83535f641be413d847a00a41dc869880af04f4bd980570dde13e40e4974f007209dc08f8f1f037904f6ba7811f018a25fc1c480c512fe015c1cf8da92e9e1b4c01c8085047a04f44cf96bf031e113cb3f88a2827b005408d81231dde08f4062897f00ae0e7c93c81c900720214043811f0f0e19a41c2897700521ee49be917681df19a44d0896f2d7d015e02b80ef027a046c09191c50072021c08d812309ba5d3c13b801519320b04a8697b4827b03bc01c80870236048c02b84dd117e0a0c11e871b2e9e021413b811f018a0e64a9489652b6a063c6a1844f084503be01c811b0246015c45f8283047a021406280ef073254a4a698fed12ca02ccada818f089e1b8a077c0150236048c8e28039010e015c26e88bf2e9e021408f84a3018a1e1c1e880ef0a1259fc2b88e37054616fca8940ef8256015e141803903925d3c0438277023e046c062813d097a4e6c02b82c101de06a43dc96bf0cd23914b4041a9807204f402b939b05065d3c04280c50b9a62141558e371fda0ffc1ed82ad02fd04f637386e9050608f406281a929a6099c5d3813d13b50ab61ff83db1a3104f611e8039010a021c00a86e3055a04f49fc4267855e03140d4897f00725d3c06282670c4259fc55942af9f3e06a6141974f0072047c09180c52f6606a41cc98851a6a005415783ad07f20e0c82443ad823e5d3c14197b3018a005415781c90e6a1cbc11e866930de040c25f4389adb200521c1d59f097d0df67e587d11d0d0a0e0e4811f05c600520e4d43b0bfe0b640038039010a03140e497f30506510413a897e839317fc9f68039018a001c0e482d9010e047c386962910fe1b14478437387fe2ce21b4c23127990cbe003829a80ef01dc5bb432d802e461a18dc989230a0ea2182cf89065258ba181c7a50d221abc3bf876485fb190c396873305be08f4a8287c885eb1ef475e42f1884a04aa176c5bf2d210b9e118914685bf1cdc1ac42d384ca53fa0a1c9491762050cb6d41e580c6079215dd40b153e5a12158d475234d0a963d5870b031a2aa43ca425785824ed450d9300847f355c0398d131932308c6aa41318262590c2a482568203596c11f810113ca0e7a11fc263266d07ce46d95c283db0a1476340078d06001c0f641efa95e603a0d1d11f07e104ae6a580731b0a04ac51e8d811a4a329c1c381068257360469287a7034602240398691045604ac1b8840d1092211c43888c5194e07cc535823f01ae58346b984a701e6495495685d72cc635ec21a845d1b060ac40f741f39a4a01cc1158d810f4e04ac1b8840d108a1fac0f980db0f360a941cc89d719c50a966928073045636043d3812b06e2103442288d903e6360c39388f50da601bc017423f9a4a01cc1158d810f4e04ac1b8840d108e2314044869103463d0415d9651094618c4c208d828257349409582a50256360416984a71ae6128c69297ab0f6904ae6c082d3094e35cc07d84a31a4a01cc11580890d22068c11c81f3138e499442091bf05ce4acc16f812b09fe10b4129930f019e595c178823f053a13ba173c2e7041a3494039822b1b02499442388c505a602243488ca71e82594423281ee85cf271c0f981a305a636042538d7301123494039822b24ca21048df82f504a60b7c00a84fe85bf03ec2518239256604ac27f842d019e08fc06289651a064d1c15142d38112068c7f184bd1ae629ac07981a31fc612f46b98d2500e608ac0448d8124ca177c42486250c6221c46c19255302635ea15dcc291a4a01cc1158d8101121a446c28f4107da5b12150c41900e5068e0398d25063635fc37881a31ba5096e257915a83e72f2c6a5877300fa01ca0ddc5910e665f3a0d2c161161505fe5598f9281ff5ef426c401b8542006c0d280ff03764c3c02080c516261114a33817f00ba016c15e823727324db4170886f284d06ee00d82a1018a1e34589924b28cd006e0d282c101fe031494f8d6505a60b8c174847f03fe06ec43795050cd65ac44c4801a8377069407f80c5011e0ba40ff81bb22ca0b8c146929f05a64cdcc2282a11aca09dc010813f3006490478f82ec8377069407f80c5051a0b4c99b82e31aca45943c9866521460da406e41a5818a240c6b281a501fe0314037862522ca06ec34f82d2837756dc0dd41a5818a4594a2c82d3018a0a84146933701fe01bc31281a503773aac0dd41a5851a4cdc062808f04ee459494f82bb04b60694437950526921eacbc782a305d906ee6188c0d17d628548b58c1881ff07cc34180ff05420f745db828f0bf24a7c06297f728824fb4437939f308e06ec10a84a105a7130421f8fe283774e7cc2383c90f565cec94684c105ce12840108b81269210cc2cb94850c7503fe15083dd176e0a3c0dd85f9253e031411b97f720125fcc9d28b8110de197416f87ab2e764e6c1e4978f03ea0c8c07f8169194d06ee0dd82a1018a08dcbfb8b132e76) (ReplayFast.packedGroup 6 0x4422027c04f000600b401782df097a0e7c4769318809f000c016802f0126022411c84bd0f561cbcb9d804f0f2a01442898f112fa901468e48d74809f00bc3d582392e761cbc0f785130aae5d0c6ba402d812608e425e83a300a2019401691d907365d6c96a804f078604e2032c3a304725cec02887ab2f3e2974289828a80a308e41d1973b0126000c0328051005a0b7c8ec87310aae1b2c26b8019028e49fc1b7861880a312f411c83a30f565cec03280cd012601f42b883710006128c55680730cfe029c5dd8c5d1a92344c6a98d4d1aae18bc34880f30456103c31486ad109221048798871237e014424382f3030e507c3a4870111490336ae593e902961b2a03ec51113b228da032c23907465cec03e8065282e2dca032c0cd00fa0e8c03287b32736024c25e800300e6036c5568c5d1a92344c6a68d571a9e03cc10440cd811208e425e8003015f51f49f4407d80ca024c251862505be00042958151014e0e8c9cd82392e7615c41b88093097a128c039867f01b6088403e8d2d303e067203ec92d0d5e175c4618baf1a4e1fac3aa40658256024c25e80030946019431282df00025edc1bb8073014e01f46c58bc9086e2f32053c073019a2eea032c23907461eac04984bd0006128c05380af17762ab4032867a815f000c25e809307462dcc11c973b094602bc27a828500e601f4066cc5d1a26354c34889c8815f52e406c943303ba112c45f9139155a0bec6fa40a7af722dca049c0890472000cb6a408981c2029c0448fb5019a033c06a89390006033405380890c9e3ed425e823901c2001c016861f23b21cc406780d5015e090400096a70232035c16f80930e3616c47b198770abe04f417083bf2eee095a09ec3c50eb902be7da987702725edcbc08e45031a26ec32883bd015d033605380e10112187c11c85b1000212f400180cd2d4e04e4ab487e2819b029c044802d01c2193c8ec861f047216c40008f6330ee0b7c066813d0e36001c27c87b3221219c43ae90071f963ee41db83531f1d04f607080a701120b7c30f8001047216c4066864f1ec600b408c84bd054a224456a8d4a819b005c8cc81f72d62359c1aa8d1707da3072044c003019a5a8c6a9800301c20334b51813d027e0224039413f800e035c09f408981b604f400180cd2d4603840038089027f4424b66408980060334b518d1300060334b5184bd1a9204f43d380a70112000c06696a3016e128c34789c90ab21ecc36080d383ae3262044c2c1027a5bac1298003019a5a8c0708371097a4af444880d30112356468b80f314d1034e003837101a504f600180cd2d46029c5dd40d3ad62056c3698a30819b03841b880a7097a5e04b758bd3019a035c09f813d14b629cc0698a10827f12f405397812dd62eba09ec4bd014e5e04b758bd301c20dc42078bc901a7211c46284a3097a029cbc096eb019a03540678e4500062f4c5dd868f2cc62f543d580d32e02453cb1c91d081a712f405397812dd6000c0c08bba819b12f4bc096eb01c2001c0538119047204f406980cd03063914889936d07aa3ee209ec4bd2f025bac053800317764dcc22685c3229e5c02070c5f7014f12f4001813f215a05fc01680e1014e251c32897810d41038609e8682814f000c09f829102fe00b4001813f2b1e04f430b80a7001a011c069827501c21eac322978f126a53ec4e983df038210041b0967505de2fda070c17f0c2e029c0698047027a189409f84bd0006128cb9797cf01c20b24b778c31163235e45fc8bf3094a24ba070c13d014e034c20140a782fe04f411c80a70c8a0384a59839d08060b246bc40e1827a029c0bf85fb0c8a185c09f81190472128c066934d13e6511cb778970814f05fc30b813d005a000c09f958f023208e4251972f0f56029c066934d16365cea053c6251e8a4dcca5980e10486029ca7d83df080259d46188b19094a30342ef8bea82ff000c14d813f82fe12f4001802f05be04f414a97812762001c08c839f11da0d740da8bd9027d05fe25e8003005e0b7c09e82952f024ec4003811904721eac1cc85b1238a268ca7e813f955a394466f8bf4827b000c09e802f05be0a5425e9781027a000c01793b105be1b4c003837101ae0b0408c823905ce04fa057c0af05c104fe5568a31060e092a09ec0030536073403384bd2f0200b400190ad2b1e035c08c8239027e24f4170813d10de06a40d8413d8c2e035406781bb284e0bac37a82612bd604f4044413f81ae046411c82e7039a019c30b84bd2f0200b400190ad2b1e03540679293269a47b40df845f238e115c18481bb143605fc512813f193105feac7929305c205fc1e28cfd027f04fc15d41cd80060a420d8c17f2d4e55b20bfd07702fd06a6187833e82470e14201411f84624b2205dc0d70175038e98b80e31f61046e06282cf05be0a42077d6ef039a1dac5984087982a5c4420280ef1821015e00382e2800700540d497b300ae031401c811f00060b8c0ec81b10246046c04380852fe609dc14384ef1f3e59fc18241b180ae00e4043811b09f2152cb5841a9823e005400180c505c6053e003897e81df597cadf8c148007000c00a409389f24cfcb58400385820b6411e80570072021408f811b0246031408480ef2e261d041cc87872a86024c0d484bf08fe000c13383b90a325ffc0598b2f036224940a741b19f06)) (q (ReplayFast.packedGroup 6 0xadcbaa83fe811301f409f80cd002600a401680030bf61e1c171838500a20ffcc228dcf01120a6c14a89b102de465a044c0cd002600a403e82e30f0e25dc0018051070a61142fd95d301120e8c1cd9095159a123ca4a40898052004c3c38977000652bc007802d12d60d7c7d0944509f206f203ec13f019a051c2e781630166373c07786f301fa01f40448379028505e61ff9296828713e40018029001e29f40de40898b9e1bb409f8003019a52bc009802906ce025c044407d8b9e1bb46e780b30052004c06695d300061cd41cd807d0c3609ac8cb82be81fb173c37686f3027e000c009844705fa0afc3ad829b052a186c84a40ef82c6373c05981470b9e04fc0018013005a03bc223802f057e56c48cb86390f5903be0a385cf0052004c06695d300060b0400780ef0c2e188407e8143049503be0148003028e058c05980ef0c32173c09f8013019a574c03e40ef8006004c160800f01de0de453e819081df04fc00180cd295e004c014836706da025c13582bf076603ba0b1c013019a058a0a3c13f0052004c06695d3000651f42f081470d8647c46e795c905c9051e09f802900260334ae985e1000651f400781472356373c17283ff1ce255ac04b852c828f000c0668013058200a400780d90f0e25dc0a38a910e3611ea0b7c48f2aa5051e0668003295e003c0b4836b2db6003c6468aa718ee0dec45741398baa17142e680290026574c001947d001e00b48058139300e0f4c0b795dd02ce5f440a3416f87fe5c3a027c0130006013a09cc0290006004c2ea977311c6013e027813882db15dc63e8a9c82c700a4171414b8a5e04aa0a3c21f025504fe0668013005200b400187e71e8d04e61ff8200819b004c09f82d701ae0ffc08c812105ce003c0168003027216542cc95f5037e214ca1f80cd12125b4209cc013027e0b5c06b83ff005a128c0a58577028e0dc40b188e70271058e00982c1001e000c30c839b05be09dcb808e788273004c06b813f07fe0b5c0a5811902420b9c06780d5001e25bc1da943f259647b4134826513a2149c09c414b8026000c0df8853297650fc06688cc828f004c06b811902420b9c00180f2827f004c06b93c0827b01cc70981971f2504e600781258a1204aa091c70d1e7503f62a18013000603f208ecf9f038e2ab4a8140f38df601ca066c18b0af5029e00185ec802700b400980cd01e610e41b8802d094601cc151847504f23c7ca748d2d0e1a395c91e80a718ad03ce0098073070e32cc009802d087203341f684a324d10336039801311363032009c013005a128cab74013805a000c00994af17fa085411a8bd902c5004e066802d002601cc1dd8c2e8027033401480f31f4a53a41f2801281e7048408c8029023a03cc1e880131ff103ce0799674823b005c9f240f39ca217ccac940d182f22c7a066c02d09465e12053c029000603e4994816f1056272c092406d81622ab2034c00f00060d44066406785be00ba014c0290d0500f61519034805303cc00380032b1e01a41ee85f9056e00f416c800f005a5cbc033811b0f0e51f405a83ff27da53ec1e780a72c8a025c0c4804d12121e2c0148e57064501a6003802d0006128c34180d101ae0a6c4b5806900da0e52034c6830006001c14d896b001e1f4c0348aac81a3003c00180d1023a5c043e9411d85b2000c09196550239048e068806d0d060b0401e84f9000e003c001810911610476068806d0d06001c01684a3016a04745e98a6f178253b43d28ee3076208c47a58def177e45a4136411d800e25aa036c68305b2001c00780030bb605b403640d180060cba036c007001e000c03485da807b001c01e806d01861d02036c683007a03cc32183dd0006003c01685b5295e51f425f80d101f60cdcb6d812a807b001c7cf96c1000e3e7c16c8a9f26521bbc003802d1f3e19bc00780030946540c58089eb15fa0e3491e806d045a08cc56786dd0f7600f2079c003000e0a02070d64f0d55033606a804c818f08d40168bfc816b08d4016800317f902be6f080c6814f458405a4013805a128c0094093a19643a42378eac811352bc02782e912ee5fba03ed4af05c616e4aab8317310d01460678668809f08d4aee80d7043207ea009d1bb05820c9a007c001005a12fc027800700a201f49d894170c06490cbdc8867001e004c0819095005a12fc07d8003285a26442018123244501f60278003005e0dc401684a301122f4c03e95aa81130004001969880fb2f449338bae80cb155408e4051809e000c5488051009e00049d89417235e490c1d18007000609dcabc84db05c602445264051873e013e04c800300020b12016c089000651f411c84bd005a04e400096a700a100b6001804f005a0a6a027c04f005a5b0404c84bd06f20c3c02880032d4d01460168d130e1e3e7a027cf9f005b000c016802f05be022411c84bd009e0144a0b8065015e2ab2032c4a3097a024c0168003005e1b4c027827706e201cc6a689bf18ba35246898d530456103c3d8869101e61ab442288491aaa175c2f2883110e20e6424392ad19ae326432a8609266a0c344504051805e0b7c11c973b24a21e2402886ef1b5249e42248065080613544ea8aad221208fa032c00729aa574ca3e981b02ce15b4b51978c80a3001c174802f0dde36a422489df005e0b7c0038b1f2102419c8418e4108ba) (q (ReplayFast.packedGroup 6 0x549a440b38bf65cba048d57d164a0d1c8de4085835e3b0a032c1b3129d015e49f800e806f06dc5638ccd06ea3232013c01500065a2a009c013002b00dc0038015004e00e406280b50c0a0194ae9805705121e1c1e88277010a000cac082c10052450c33580b3072603ecb0697ab2146555c1cf871b012233cc27c87bd1f89024605997f501220454b4a40b5806e001c01c808504ee000c0329581001e02d498a80bb127e03ecafb919b210a15042888a4c81774f142e28015262a019401b80072ba600e402b80032566560411c97cd23ce56d4bff851121463c0205ac039002a019401b80072ba6015c059896505121e1c001958118e20e4c6e7931522865dcc271858f1eb6522a01bc165018a000c51f80c5002a0b04007803904ee02d40628027215600e413b8065002a003c16081092e4e02ec7e48e870e3e0cf401b932d21ae20247ae85bd11720b643158fca817700e413b819e816b3e54681950c804f009c032c0bb0029009e001800f004e24fcc20974f018a28fca8180cc804f00e413b960d018a000cba78a3f016a56040638015001e0b045689673019a540c1bd94d319ae0c2c4a3870d004e071cbc5963b00ca39e2066cf9f018f5d3c00a803905120314b7582c10006167a05ac0031fc608d41c082f8815f202445c880d10aa1a948f0827f1eb9029e29081e8814314449f540898c063c2a01bc917049254d401b8e9c80fb5bdca53406d800e0e12034c5f502ed0136a2f82e30552518201ec9131dcd00a60148d13001e00f4019c0331aa100f600180291a2601cc1158d5324ca21048df89bd2c1a3524026821b01f231743db829d007a01bc2b783ab009e35543248d4d249e5f341c0878b09d1013e0019840807b000c014960d1a92344c039822b1aa6499442091bf009a03e462e8ff304a600f442288d9009e3534c208d131aa61e9c0398d552a06559c3d885590da61ada027c003005258346a48d1300e608ac6a99265108246fc02680f918ba3fcc12987b701ee086c01e884910e2211443e98412a06000cc208d551a9208e40398109249e5f3420d81d50f1a15c46ab84c90b86188c9f984350bce122c050804f0256102436b850f1b923ab2027d3710b0e2182026c003305500f600183cc8067055c669402d800611fc3db893f2d8e3172014c003079a000c51f4013800604a2007cfe30007013c014802d0e5a1c2c30980330f1e1e2c009800f000600f4767844f2bba3d2c0e4403d809e00a401687310e1a003c00186a0805b00a4027879300061e2c77f8a91311900a602787930f1e000c01484ad152900a60278003005200f403e81230052000c027803d00fa25ac33c8bd3005a1b4caea86f709465b045ea8be12262520c46e8b09044e2eca014c033009e1e4c3c7878b002600a4007802d0006128c11a80d72bba0c54a57947d2ba61e1c17180f501ee5b7c1e883f928420afcb75813903ea01348e1955f0e1a3dea01ec04f0006029c0168029001e1814009800309460e8c443806d0cf20b5401e9773075100f600980690636545a019c03301125f8c0198089007a0464090937d0026000cac7829105a621b2044c033009e1b1c3c9878f00062a441d19241095900ce027878b000600cc39787310ef500ce0278793002600f406a811902424df401986f50e161b1c5b780d705ce003c001870b0e1a1e3c3c5883b1f621cb427b4033809e1b1c01e812102321c2c5b784f90f161c34101871b0026035c173878f0582003c001810907360de404496831e523e5470880331f461cb4b4a4089807a004c06b804f0f264a4c0bc403d802600a4001803d062a0e12036c3db07fe000c54896c11f2500f6057803d2d82022201ec02900da000c0578a91007a004cae9947d009e1b1c3c7878b001e0a6433b86050bc202d438b811c816b094c009800f005a000c251871904062a7cbc498070bb608d410b40af807a01b4001804f014f1c3430c8740807b013c053870d0e623cec02780a70e1a080c39880290026574c001947d0d8e2784c0380b507fe0f6c01e40a780521894009802d0946022457e838d16020b8c14e83028113029c036c04f0d8e01b4396924080db000c027807d00da0a6c1bc870d2d8101f63c9878f0e5e12b41d1406d8006013c363806d0a36144c00982c1001e04247718f951d0638447d18fa1039602ba036c7930f1e1bbc730872f0e1a12b479d404f80060334063804e80a30ffc1ed8ee6809f128c016804f00a215c442880db00e639fc54e4051809e004c118831d012e03642908dff00a2156c368802d0b2a3d2c01480cd2ba6000ca5784bf00fa11c4036837106be27843a0406d9f3e004c1188dff1e960364027852100fa01440168a970ab6003c00184a323b201b4165407d800601f2028c0130462013c06c84f9063a03341608029001e00b4084885130d63ea47dc8e850ea23eb2027c0cd00260b04014800f005a04240288089009e08c406c816b09f206e42bb8fdd1f8e3ffc3a88e8c809f036c4288073005a128c02786b102d9022601480132ba6000ca3e800f046a57740fd816706d20bc2028c13f0052004c066800300a2577418a80f52bb101f6548834529fd014603e808901de000c06694af002600a4007878705c60e140288605308a25dc32782b723b20d7c7cf40ef819a004c014800f005a18143c382e30c8a) (ReplayFast.packedGroup 6 0x1424b4c96a910720b7c39e977081230244c4080f11435029606e80810582029428493ff05e9029606e80810582033400380d102020124052843d1fea036c5e5811b0a2e15a45e7857d17ad046e7fc8ec31ece3fec32b803b0ece2952001c003221904660018a228203000cbef4075800601d2007c00f0201045e00182c2822b000ca784109800607fa081c00f000607e207ec0030699030600180c081f7000c23140f9801e0fda07bc003115903d600791ec81df000c55d40e380062e0206fc003148d0376001961c81af003c97b40098006002206ac0032919034e00789e081a3000cbd340cf801e26ca066c0032ef5031e001947e818b003c4d440bb8006500a053c0030889027e0019164811f000ca32408b80064e4a042c00f12dd020600180de80df000c515406d80062822033c0031431018600785e080bb000c4ff405b800628d202cc003149d015e0018a2880a3000c510404f8006283a017c003145900b60018a588053000c52b402780061302011c003145d00860018a14803f000c51940158006290a009c003049d003e0108003804e000cbe68015004e003c2c685890026000c927878b005a5d0c2158056802b009c007858d009e08d400f8007002a000c09480d700460962013c003002a04a4007823501ae016a009c027001f007c00a801300b200bc033805d001e01446c9807312f6005400f8059005e1b4c1b880611b2a34aca3886310051018600f801500b2019c01780130dd2453c02b400f80a2007c1b8800f02ae3d2202ece7700ad016600f83a300b20054b548561003e001c02e801305c2000c00a931707360144007835700c2538446a811680c3007c1cd83570ac201741688b3880bb004c00f805d05be4ec402b405d8ac2004c16b8003002a4c5c00f839b00b20ffc02e96eb00da0d5ca00405d87fe018400f839b000600542b080132b06254416b931700b201bc1ab861729c239c42fe805c80df0054b54406d803e00543bd4061803e0e6c00180150ac2004c16b93170562527c1ab95c280bb005400190930051016e00f8007001e0054001809e80b3014400f83712be1015e00a80032bca00a2028c00300a25f32014c0291aa5014600a8003025200b40288029003e005400195e527e200bc5b94051802a000c00980511aa600b49ed4051802602dc2c3803381b634b46cd89431b1d00b600f800305be610454c40298066007c1b8800f1a261e9c0148d5700a21a94884802d00e6013c06d840f1aaa569c422812b11b202acab38d4c80a300cc00a84ff0066344c014804f00e608ac00f8371002a000c6a4868f2d92015c60c83ed0ab200bc369983d00a1015e0019841005a036c4de8073047200540018d550ab2569c959812b025a161c47c402d802a000c4f640299a261e9c0198239003e0dc400180571aae016c0398d4f1a9208ac207874d0d1e212442088432d9222948df88cf00b2306401680d7005101661f68729130e15c438e93231aa900a66a789bd0472007c00380150006049c02c80f508f20bec9a780290ae2059c392405ba1e6442402b8d13003e0dc400a800300e635242078849108246fc4f6802d907e1fdc6a7874d00e608ac4df801f06e2003c00a81090d82036c67e91b1128606ac64a81d3090a02dc01a8137041e00b40bd87ca80af017401940518eee1b92019c00f127e000c00a812901f600540019491001e59cc6a887a5016e003c039815701a6036a013c003002a5d3200fc0dd1f3e17dc0288015000604a4ac7829b0236097c02b80fb13e212e400f96b31af1007e02d83d1003e0264013803280af007c02b405b9f3e014400a800300c208d402d80730d06008ca92405b80c208d42fb81991f3e007c00a80031e3e016c38680fb23a6395ca94964a80c33ecc0288b1e8067003c019967280a301840288099004d018600f800f2ce601849ea807280c346cc007405b801e07144914051803e003c6a98013016e035c5688b4b2ce61e9c6a8815701a5007e009806100b608ec11c80150006493c3c5806d2566035c06780e3025a4aec4cb8345003e0f6c1ff813d00a101b60018239002a1a0c011800304724a34498406180b608e400a80030fe229f411c8081001d017600a84fe80b73e7c02d800330825b0202dc0150521010e00a9466803b006c030805d273613e402d80450082010c00a916500de001c84a801d1f66100c036922280df00540478277170227347f698132bf2071cb3f8ab32c6a583a030c05d002a008408184c080bb016c0228043002a023c13b8b8100ba1594a6983992bf202ea02ec015011e45945c087ab00b6003402e80612e760214022804300de12546648795040e5ea4095406f80b6011400a808f094659fc03740858922156c121978f212a0cc4180883a80df354c00a806f094236840728d13146a31743d38691083e4e5c12983710525018602d8045008616a4092405d802a130202dc0150f564594045806100b603142d491cd018e1cbc02e90950abe43841cb405d802a023c063828f018a16a4010805d0206255202ec015018e023c1478007011603142d491cd00ba016c053974f00c202140f181e105d203447d94085acfe0212063c0150116017c00d897e818b006c00a808f0116017c5c08293073257e400d87ab24965d3c00a808b00c2023c13b8b8102d602eeb3f82ec816b)))) (q (q (ReplayFast.packedGroup 6 0x60c4266802b23224e1c05f868b0d1a18b4267402b935a3034064802b0de901de01180030016006c69180df01da289c689401b8fba23243ed87d50fb2332c00180231a5a01dc095808d001634c433f822902fa023c3a6809108d6025469180df01da1a3c3df86af232218740d68625181a34bc67d801b302502560be885f0fd6000c0118da12276344c21a84a3083201e423393551a5e18941b89812812334c43a68579004608a433f8d2d0fae233c3ea888910d61f643f5877d250e153c6918cfb264a344c60697d729d214143b7408f800602340058d2d1996008c69485891a2610649cc8d2e811b01dc041c067025501de04180db00e6000c0558d290fae46e403b8d308107000c6968ccb00464e6c0058d2f0832344a03bc255191501ae1bc86fe806b056c0c98159006a1efa033c0db1916058427c869480c718c43cf80631196237cbb2966280c71f7c3f78a27041a4d5202fc05f070e070c1a482250806019c474806b0da601dc031406b8386100c1c387ab00ce01ac39f95010e1a4b9a03bd73b04225e9427c851b0a4615ac08182df003a579c6fd83ea80c730b461a80630275019e0ac81c3069215c42c38c2d0356091418891b900ce210c4888c3080d7070c20180070655018e2be8c3480bf070c06c840311d1005e00b90f680b7005c06e40578452066a01ac03501290156163841480931c2c48e403781ea280200dc0071175004600180490f7600dc008800707520124003803707924e7c384969d01fe006c14885f9018a197c38391cf0e1a1eaca8097f9158656cc03184a10232009c7f14049806e001c3a0958b0092001c01b8011201e04240b4404980ae00dea1d85ff0cfa1974bf983d700061eac9d29009006e001c561883b000617fc80493a501862b0c3d5808d0cfa1974bf983d727364fb4a2080370022001c13796eb0cf20124108821303e602b47c94049800e022c49b80ad1f3d00de00380032fe650ec1eb8fec8023000c02480110646001c36495f9273e001ca7f401180aa0064024801100b6510413940118282001c008977504060f747cf9645173a00da02dc0e3065d015600380e31f3e0124003829106f10126003800300923fb402a963700af001c14d8abc80ab015402f8003000e01247f680b52c6e243a02ac055000e000c0248057052e2af202bc0030092053a02ac003000e01247f696368093001c3dd870d084d010e118817080771a7cae24033802e025a018c141065900960398077004100160188005000600cc01281f707a202dcb809399246a354c02d853b0946344c94e82db18b900ce0028017004a07dc16f96db029500969228025000a077c0fb801703d61c949d88529006200cc001800503d6077c0fb89c10e4900ce14a814d292d009600281f7002e01240ef81eb0e4a453c9d885290b860094b518031857a029a012ce5b00d614dc29c802501ad00161e880b7011e033406e80310086001492292bd229e4ec414a85c7291e286c01d96a32c3225e40e3880f264e32c402b8033010601546494033896a00ca041c7a30d9a4a74546405780ae01563188ff680774ec4a4b4005808600c413b80dd01020b0400383710122020c04e803b00aa1b4c51880051f96400c7118fd520564ee450b815b164d001601d80830062033400283990135001604880430062020c01d8055000a0a5413b80dd017609d42e185cf0c0e1bcc3768c9909f21c6cbda8421205100ee01880830086024414a80dd011e02ec01d800500a50156018808300a9027601880830086024414a80cd2c3225e4407835701370ffca5d978c81070244021970080ab037423b400585d602dc06680810582037401882772a1a5ae4b028f5d1c2a3af47e4824d0cae2014432829f000a027404d87fb010606540c980af0221014e02a83e2807709dc04082c1011e001c1b88fcb277202a485490fb052900c601c80dd01020b04047803b014200c405296a3000e014cb02824d101a21541b8854501461b4c87d8b0b14622e3c0b091352f69029601d8081014203740188039019a032c78e80a4819700e4b8040a58582028e00380530a8a3f1436980a31bae3abc0ba8ec681474ee427c8a8f1c3a26ac7984031800e0284029803b0062037404082c1019a0124be580a31e3a4af42888ec3040a20147fd8f311ff23d9c7fb85e91fd5028e050803900620124be5803b01ba020416096a316162e3c7618b253102168c0ac8a1681434914048c0810582037476182df1ff654247e2403b806200e406e8081019a023c05d803b0122040405280a31bae46f405081ec814b4374abe80a18142032a051c0a30582223c4028827014a0284b5480cb8bfa012493f80f124e61fa43c8821d2d5d0296b7580cb06960d5c0d140918176020416080dd007200ec70e828501220ae201dc2df2d3100c601c80dd01020b04066808f0176001c1b880a50236034408080a300621b4c16f8e770a2e5bac02980cb074e43ec1a58a3107e200ec1998251100a209c40f81348063001c7a180db0062387c7118dd7164a00ec08e4031800e3d0c142803104f602440908ec9023a3b12090cf43024604747b48df91e663f7409090008247401c7b696cd1fbe3cdc090c42911390476128880510b204743b3857d1ede4fdc7f0411d84a2202445c9409039e3d8208dc5090236320416f814a8237) (q (ReplayFast.packedGroup 6 0x2e027800b00132f5c5e9806d001212d45dd4009801e01cc115806d0cf2036c4ab8bd324ca212442087a700ba00248b980b9017a007c038810b006a088c0d387af100a506200fc00f00e608ac028806d17a6499442487dd009e1e9c089820b003e088a004c00f00e608ac036867901b62f4c93288490fba21143f5804f1d4215f40958bcf01562f345dd8009021e072c014405d801e01cc115805100da19e406d8bd324ca212441f88450fd6013c3d581312e7203840998bcf0f061894750840b02561b4c5dd80ab15562f341bc87e080a301b45e9807317aa003c4638bba809f009c039800f070e003c5e9806d12762f42024c1d1010d00a611480790e05008642487dd108a1fac117804f020e065c0a9815d0226043c0248050800300a400e800100423f8a014d29f00520b7c04c80b28053501c013959300ca017401487310e72001c2fe80690732018c8a7977280c717f403140698bfa01f4b04876280cb009ca038a1a80c7582418f4029a80e00a202ec5fd253e5cbcc0194070bfa017401388b3143501760039407004e0c4c50d4033800e238c019977280b301a4126405181ce0322027c229056a5f5a01ec09321dd00e611b808a805f1b6436a86de805b321c01e40299312009e6458cb3005e2e446578029004e313a014c02900a1009e64c8051195e00b47f18073004e596c3ba8106805f32bc017802d00a21e9c13b8075272e083403983c7193100be1c78072805b2bdc028402980e608a4075869119161e9c64c8079096a48749cb841f22d60dc4129862505262e4200fd3ff273631ea00ec2c10d06337c014801d003e0c6c7fc82c105b900a600e8029005a001447e402d80520b0400e94cd05be03ca014c01d0582010406a96b2803f001400ecef72709005691c80128017002c00e8015005a37046a38d710f4e01e425a80291b8200b46b884b500f20dc41c7837b17aa33dc00f8dab2cb631b4348916b083e18941298292803f370401684b500f208a40d0915b1b6e1f54a27951b237e234c6364015803a002c00a8d45003e34843b68419096a316c66a806306e20acca27965b0632068469e40298456103442287eb0309005600a8d9b003a231c6ab401d959e002c0868b0315ba0174567800b05fe2c12005c00b00ca44240058add1a424e6c6b38d531946057c00e8d690e163b0c11883691de900760af83870935002e9cd801d00162be403c80588017007401c800b06e20e640398079009e007c014802f02be2632005cf9f003a002c03c801f070e01ba00ec01d1c39013e645806f198e31fc0be83c6803b4e6c11b931501c65f9c095928d003a5ac201cc0391aae01dc01c8a7b2582013a03bce1d00f603f2035c05b00d5015e00396bb2dd60934402881127720a545258e151e5a015c13e406ba48605cc003938480cf019c17495851869019e7fc87691ff5017e008800300be3fe4a7483e500ce05549cd808108063a1406080da80cf617c008805f1ff24424a748d9b002a231c039405f80223fe4606800300ce05549cd8b1900be01ca033d85f186901960088ff880af0e84986404981d2044a015c40300ca0ff2011c6970cd900866188c19096a008200dcbb10255003e0398023001e1e845d7400f803634bc6988797001e349c0018d2d0016344c07d910f0c62348cb2d80f68037344c0118073022e006c665802b18ae03ac51387d90fd60a8c963402b8006008c0078d2700e606846918079005601243d5869f0f1e098c91c84d105123872024c023001e349c03981a11a4600ac0e382610d3e04140018d2d00f234c43d587950e0e012460689950c8a59fc08a8e1c80930b0433a86831ff100ae011800f1a4e01cc0d08a848037008c0078d2700e60684691812f0e1a0e64011800300e619fc08b8d2d0f5603ac3488a270fba232435986ae801f003c00191590992006c06d8073005604ac0558c8b1a5234c412a88ef2c8500ae033801b801e063c001823700361eac9cd93991596603cb18961b2fde0e641f9401b80365f741c5401b9a5e000c039802326e234b4251801b2d82018c689401b8006003c0c7957f0b1a08dc07d825f289e47e40a480cf01f200140fe400f9a26332c001801b001605f4011800f18ae03ac015939b159604ac251805702be322a015c00f01f5006e04180db1a5206ac8448023001e315c075808c801f332c00180231a5a003c3d58d2f0542344a007c04900d634b466580231a26006c03b8d13022e34a47f18027001e13ea00dc0031a26045c0248d290056006c6968ccb0046466411b800b1a6204ac114841900f2289c3a685791a5e096c072820b0aa61c2c9cc8acb1a46223434f809501622252024c003009258c406d4049800602ac09581c300cd00ae01580491a52020e00180ab01050126024802b01b6008c69180ed0a8e06ac84480db011b332c64588510ffa01ca024c02b08d601ac6968ccb0046344c0248077854234ba024c0031b421a7c06d82211a6219fc0078d29015615340958cfb069e322a007c003004634c434f870b0f2a036c1108d2d0a8e15f47198c0d264a4cdc91c8cfb23de0a7415380492656541c00791d6805711ac001806b003634b466580230386466411b800b1a6204ac03b847f0d3e44ec04a8d1309462234461841900f2289c0878d2f041603a407393992c6215c46948a7923ea) (ReplayFast.packedGroup 5 0x5c7fc80671d0a3d447d44029801e0a5416f802a801b13e4013814d06ae3ad4702802d02824c2c00680528047006c27c800b000e000c01482df0046050400b80671f65008e16f8023004d00a6005800f052a4bd4556401b8016006c0358141000e000c014832d00cd00a600e82770f7a000c82f401b804e002c001801b05be564a00dc00f003a09dc013800b00060a5497a8aad2772006c1a08ebc8047321c98d401b803a0faa005c003004e0054013800b0006003c14d804121721b1492088e51cc2034c0d982fd25bd002e00180270016005601490b88017000c007829b00220a4430b8277004e002c36285fb285201841ad8e570082239401b804701b2007427c81bd06721ef47d4400b800642e401340038016000c42e8203002a07d4292801a802744842e7934104ea4bc40f24003801e000c0098357003f5aa400440138bee000e007800b002a07c46e381f5038609dc00e80270022000c0359087049a202c45e80131ff21f345a285ab0f7a14040178f5d00aa3a1a009c06b028200cc36780428007002c00a81e7001e0d6c00882911cae0d8400f800b03ea07c40e1801d0022004c3e680031af22d144544003a732000a00fc11f2b6a0d8a00ac00b012e100a005c01f00460b7c00a80391e1624040054039802a007400f802305be0dc401386c500221b4c007803f0e6a5c0401a95f927c64574848801927b214cc2d296eb00ae28c41fc81a4806b0d5c0054015803e004401182df0d8a003c14a86bf1c6a0ecc47682df001e0a5487d801906ae053400e83710d8a1b4c39a909500fe56cc01d939d06fe2ab451881af00720052011c01f004600a60078009113e29f42654023803e1b14007829b1cc213e413b801d004e1ef40144013802225dc362800f0536490473080d305fa1cb4399919905c6198c1fe8013076e008a007c00f004e00d4027806b1f3e0ce47d9404f801e012601380459f660d047614041875e3e7a01ac00f004e00d40088fb30672019c02d8f9e806b003c015d593004d00867529004801f0424007974f004e286c0108005001e0114b718027085a4f1402f85c72ee6038c192402182ca003e00781090b7e009a007c10901c6097400480212bf200d41b883990dde0014008801d310600ac23a800e806b038c01095f9013e09740048035008203bc0428359051a191492c403581c60084269881b074a04240088d433106100c7fc81c3006a3d641668e82806b009c19d8eb3059a39ea014cf9f06763af2010c109003f45e4013400f809230c2005d6eb001301cc5e9801d001e08ac027805100da00240e1939b0016346c9328bd3177604ac4ab84b50041))) (q (ReplayFast.packedGroup 4 0x43ba009cead218600f41c8948921a9002e01380010b7d000e7c48001800605940058003000200d41cd400b8016000c000800f05360a5401380130062564c87d80c721f600641ab93e3000e0b8445a83c12b8a09d484a8da88027002c0018001001e0a6c00380130c06490c702851d1321004e0018001001e0a6c003800b05d2009cac9804b00be4c2a005c0030002003c14d829500260054002800a802b1afc1ab80010d8a180c04490fb0de61cd484a8019273a56ca009c0030002003c14d829506ae012c0a085932616004c7aa88ec8017000c000800f0536009c14a8357000e09dc00e90f500b22014432801707fa002c1d28014802f000c000800f05360a540a68357000e0134171977305ee0c7c0a283ff03c614a419040159ff23ef4759949b1cf5002e1d9843a8007002c00a806b004e000c0224015804e000c011400b804e000c00a8003004e002c007829104be42e442e8040801b003c47e400b8006003c00580170036003400f401b804e002c001801b05be008e7d983431ff5006e01380170016000c014814100d64044011801a8053007400b80270016000c007803f2b2600a402b8dfd003243ea014c00f2bce0d046014023801e287c004401b801e37d400440178016001c001800f04ee006c27c8023001a0a5416f80290282) (q (ReplayFast.packedGroup 3 0x160018001001e004c00e8007004e001403580251d35001e0098001001e009c002806b198a3a6c00382850016452430b805b000600540f28270802b0b8c17b81db0709004e0018008800f00040078246800b45e416f8001001e004c1f8828506c9000e01380051f3e0ca40014005800a01ac0038026800b009c00280138002286c16f9028801700040104007800258f2002c005004e0004003806b1989001e0248005800a002c03580130c4a001c01382770002003c7fc8eb12bd25c047a84013800a002c035800f004e000c19a8e25001605442f5801d06e2009c0018335105e01ac0038277002a3d6c0094015800e) (ReplayFast.packedGroup 0 0x11000600240038027000a000c000800f0b824eb41d44007801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35689 : (runProg 6 (evenMask 217) (s35689,get4 s35689 0) p35689).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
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
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h44 h76 h82 h88 h90 h96 h100 h102 h108 h120 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u18 := (R (R (R (R (R Z7210 u24 24) u44 44) u82 82) u88 88) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35689 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3465,(R (R Z7563 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z722,(R Z4757 u96 96),Z722,Z722⟩,⟨(R (R Z1550 u96 96) u126 126),(R (R Z5337 u90 90) u120 120),(R (R Z1550 u96 96) u126 126),(R (R Z1550 u96 96) u126 126)⟩,⟨(R u113 Z2573 113),Z6782,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z164,Z3719,(R (R Z7724 u44 44) u108 108),Z164⟩,⟨(R u18 Z984 18),(R (R Z4942 u76 76) u100 100),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z1978,(R (R Z5522 u90 90) u100 100),Z1978,Z1978⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6946 u24 24) u88 88),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z4002,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5054 u76 76) u120 120),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2144,(R (R (R Z5663 u38 38) u100 100) u102 102),Z2144,Z2144⟩,⟨(R u63 Z3030 63),(R (R Z7147 u44 44) u108 108),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4380 u90 90) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1403,(R Z5212 u100 100),Z1403,Z1403⟩,⟨Z2361,(R (R (R Z5799 u38 38) u102 102) u120 120),Z2361,Z2361⟩,⟨(R u63 Z3237 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3525,(R (R Z7600 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1733 u38 38),(R (R Z5379 u100 100) u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2636 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3765,Z7757,(R u1 Z213 1)⟩,⟨(R Z1048 u17 17),(R (R (R Z4968 u76 76) u90 90) u96 96),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2029 u111 111),(R (R (R Z5548 u90 90) u100 100) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z2855 u120 120),(R (R Z7017 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z394,(R (R Z4078 u76 76) u96 96),Z394,Z394⟩,⟨(R Z1283 u90 90),(R (R Z5093 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2181,(R (R (R Z5716 u96 96) u100 100) u126 126),Z2181,Z2181⟩,⟨(R Z3092 u44 44),Z7172,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4468 u126 126),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5239,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R (R Z2477 u44 44) u47 47),(R Z5820 u120 120),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨(R u63 Z3270 63),(R (R Z7508 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,Z7650,(R u65 Z62 65)⟩,⟨(R u18 Z875 18),(R (R (R Z4873 u38 38) u102 102) u120 120),(R u18 Z875 18),(R u18 Z875 18)⟩,⟨Z1789,Z5413,Z1789,Z1789⟩,⟨Z2673,(R (R Z6834 u44 44) u108 108),Z2673,Z2673⟩⟩,⟨⟨Z261,Z3827,(R (R Z7789 u44 44) u108 108),Z261⟩,⟨Z1076,(R (R (R Z4993 u38 38) u76 76) u102 102),Z1076,Z1076⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R Z5578 u90 90) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2943 113),(R (R Z7088 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4138,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u18 Z1305 18),(R (R Z5138 u96 96) u100 100),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R (R Z2238 u108 108) u111 111),(R Z5748 u96 96),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨(R Z3121 u108 108),(R (R Z7338 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z669,(R (R (R Z4556 u38 38) u100 100) u102 102),Z669,Z669⟩,⟨Z1491,(R Z5273 u100 100),Z1491,Z1491⟩,⟨(R u49 (R Z2524 u17 17) 49),(R (R Z5872 u120 120) u126 126),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3345,(R (R Z7524 u24 24) u88 88),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3656,Z7694,(R u65 Z118 65)⟩,⟨Z949,(R (R Z4911 u76 76) u100 100),Z949,Z949⟩,⟨Z1831,(R (R Z5473 u38 38) u102 102),Z1831,Z1831⟩,⟨(R u113 Z2733 113),Z6860,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3866,(R (R Z7836 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5022 u38 38) u76 76) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2115,(R (R Z5616 u100 100) u126 126),Z2115,Z2115⟩,⟨Z2987,Z7111,Z2987,Z2987⟩⟩,⟨⟨Z478,Z4262,Z478,Z478⟩,⟨Z1381,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1381,Z1381⟩,⟨Z2338,(R Z5770 u100 100),Z2338,Z2338⟩,⟨Z3185,(R (R Z7403 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z706,(R Z4672 u126 126),Z706,Z706⟩,⟨Z1509,Z5308,Z1509,Z1509⟩,⟨(R u113 Z2540 113),Z6739,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3412,(R (R Z7545 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,Z7567,(R u1 Z12 1)⟩,⟨(R u15 Z731 15),(R (R Z4775 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1629 u31 31),(R (R Z5354 u38 38) u102 102),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2597 49),Z6790,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3733,Z7729,(R Z188 u76 76)⟩,⟨Z1004,(R Z4946 u76 76),Z1004,Z1004⟩,⟨(R Z2002 u47 47),(R (R (R Z5532 u90 90) u96 96) u100 100),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2806,(R (R Z6952 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z353,Z4022,Z353,Z353⟩,⟨Z1236,(R Z5062 u96 96),Z1236,Z1236⟩,⟨Z2154,(R (R Z5673 u38 38) u102 102),Z2154,Z2154⟩,⟨(R u127 Z3049 127),Z7154,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4400 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1407,Z5218,Z1407,Z1407⟩,⟨Z2378,(R (R (R Z5804 u38 38) u102 102) u120 120),Z2378,Z2378⟩,⟨(R u127 Z3248 127),(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R (R Z7624 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R (R Z4823 u90 90) u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1758,(R (R Z5383 u38 38) u102 102),Z1758,Z1758⟩,⟨Z2654,Z6810,Z2654,Z2654⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R (R Z7761 u44 44) u108 108),(R u65 Z227 65)⟩,⟨Z1057,(R (R Z4975 u76 76) u90 90),Z1057,Z1057⟩,⟨Z2037,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2037,Z2037⟩,⟨(R Z2881 u24 24),(R (R Z7028 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4087 u38 38) u76 76) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u18 Z1290 18),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R Z2185 u108 108),(R (R (R Z5720 u38 38) u96 96) u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3096 u44 44),(R (R Z7308 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4502 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1464,(R Z5247 u96 96),Z1464,Z1464⟩,⟨Z2495,(R (R Z5836 u120 120) u126 126),Z2495,Z2495⟩,⟨(R u63 Z3274 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7668 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u18 (R Z885 u17 17) 18),Z4884,(R u18 (R Z885 u17 17) 18),(R u18 (R Z885 u17 17) 18)⟩,⟨(R Z1812 u100 100),(R Z5419 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2695 u120 120),Z6838,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R Z272 u38 38),Z3831,(R (R Z7809 u44 44) u108 108),(R Z272 u38 38)⟩,⟨Z1084,(R (R Z5008 u76 76) u96 96),Z1084,Z1084⟩,⟨Z2083,(R (R Z5598 u96 96) u100 100),Z2083,Z2083⟩,⟨(R u113 Z2953 113),(R (R Z7093 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4176,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1311,(R (R Z5147 u96 96) u126 126),Z1311,Z1311⟩,⟨Z2300,(R (R (R Z5753 u38 38) u100 100) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3125 63),(R (R Z7357 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z688,(R (R Z4596 u38 38) u102 102),Z688,Z688⟩,⟨(R Z1495 u95 95),(R (R Z5277 u38 38) u102 102),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2528 113),Z6722,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3359,(R (R Z7528 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3670,Z7701,(R u65 Z129 65)⟩,⟨Z960,(R (R Z4923 u76 76) u90 90),Z960,Z960⟩,⟨(R Z1844 u44 44),Z5481,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2744 113),Z6866,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3875,(R (R Z7845 u44 44) u108 108),(R u15 Z305 15)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2122,(R (R (R Z5624 u38 38) u102 102) u126 126),Z2122,Z2122⟩,⟨Z3005,Z7124,Z3005,Z3005⟩⟩,⟨⟨Z503,(R (R Z4278 u38 38) u102 102),Z503,Z503⟩,⟨(R Z1389 u95 95),(R Z5175 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2343 u111 111),(R (R Z5778 u100 100) u126 126),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3195,(R (R Z7407 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z710,Z4704,Z710,Z710⟩,⟨Z1513,(R Z5317 u100 100),Z1513,Z1513⟩,⟨(R u49 Z2544 49),Z6745,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R (R Z7551 u24 24) u88 88),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,Z7578,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),(R Z4785 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5369 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3756,(R (R Z7736 u44 44) u108 108),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z4956 u76 76) u100 100),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2007,(R (R Z5538 u90 90) u96 96),Z2007,Z2007⟩,⟨(R u63 Z2815 63),(R (R Z6957 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4038 u120 120),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R Z1259 u17 17),(R Z5072 u126 126),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2167,(R Z5699 u120 120),Z2167,Z2167⟩,⟨(R u127 Z3057 127),Z7159,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4418 u90 90) u126 126),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1412,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1412,Z1412⟩,⟨(R Z2396 u102 102),(R (R (R Z5810 u38 38) u102 102) u126 126),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3254 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3575,Z7631,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z767 15),(R Z4855 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1762 u100 100),(R (R (R Z5387 u38 38) u102 102) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2664,Z6820,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z238 65),Z3795,Z7767,(R u65 Z238 65)⟩,⟨Z1064,(R (R Z4980 u76 76) u96 96),Z1064,Z1064⟩,⟨Z2047,(R (R (R Z5557 u38 38) u90 90) u102 102),Z2047,Z2047⟩,⟨(R Z2885 u24 24),Z7066,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z406,(R Z4106 u76 76),Z406,Z406⟩,⟨Z1294,(R (R Z5114 u90 90) u126 126),Z1294,Z1294⟩,⟨Z2189,(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),Z2189,Z2189⟩,⟨Z3106,(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z646 79),(R Z4534 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1471 u31 31),(R Z5260 u96 96),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2503 u108 108) u111 111),(R Z5847 u120 120),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3318,(R (R Z7516 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,(R (R Z7678 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u18 (R Z889 u17 17) 18),Z4894,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z1817,(R Z5426 u90 90),Z1817,Z1817⟩,⟨(R (R Z2699 u100 100) u120 120),Z6845,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z281,Z3848,(R (R Z7824 u44 44) u108 108),Z281⟩,⟨(R u18 Z1094 18),(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z2102,(R (R Z5605 u96 96) u120 120),Z2102,Z2102⟩,⟨Z2961,Z7097,Z2961,Z2961⟩⟩,⟨⟨Z459,Z4190,Z459,Z459⟩,⟨Z1356,(R (R Z5154 u100 100) u120 120),Z1356,Z1356⟩,⟨(R Z2318 u47 47),(R (R (R Z5757 u38 38) u100 100) u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3140 63),(R (R Z7391 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z692,(R (R Z4614 u38 38) u102 102),Z692,Z692⟩,⟨Z1500,(R (R Z5281 u38 38) u102 102),Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6729,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z146,Z3686,(R (R Z7707 u44 44) u108 108),Z146⟩,⟨Z966,(R (R (R Z4928 u38 38) u76 76) u102 102),Z966,Z966⟩,⟨Z1911,(R (R Z5511 u90 90) u100 100),Z1911,Z1911⟩,⟨Z2762,(R (R Z6876 u44 44) u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u15 Z318 15),Z3880,Z7852,(R u15 Z318 15)⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z5035 u76 76) u126 126),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2131,(R Z5635 u120 120),Z2131,Z2131⟩,⟨(R Z3015 u90 90),(R (R Z7132 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4296,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1394,Z5196,Z1394,Z1394⟩,⟨Z2348,(R (R Z5788 u100 100) u126 126),Z2348,Z2348⟩,⟨Z3199,(R (R Z7429 u44 44) u108 108),Z3199,Z3199⟩⟩,⟨⟨Z714,(R (R Z4726 u120 120) u126 126),Z714,Z714⟩,⟨Z1517,(R Z5328 u90 90),Z1517,Z1517⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z6765 u24 24) u88 88),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3451,(R (R Z7555 u24 24) u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3517,Z7584,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R Z4798 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5373 u38 38) u100 100) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R (R Z7749 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R Z1021 u88 88),(R Z4960 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2024 u111 111),(R (R (R (R Z5542 u38 38) u90 90) u100 100) u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u127 Z2847 127),Z6993,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z383,(R Z4060 u76 76),Z383,Z383⟩,⟨Z1274,(R (R Z5079 u38 38) u102 102),Z1274,Z1274⟩,⟨Z2171,(R (R Z5711 u96 96) u100 100),Z2171,Z2171⟩,⟨Z3068,(R (R Z7165 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨Z586,Z4450,Z586,Z586⟩,⟨Z1429,(R (R Z5234 u90 90) u126 126),Z1429,Z1429⟩,⟨(R (R Z2400 u102 102) u126 126),(R (R (R Z5814 u38 38) u102 102) u120 120),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u63 Z3266 63),(R (R Z7504 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,Z7643,(R u1 Z42 1)⟩,⟨(R u79 Z793 79),(R (R Z4867 u100 100) u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1773,(R Z5400 u120 120),Z1773,Z1773⟩,⟨Z2669,Z6829,Z2669,Z2669⟩⟩,⟨⟨Z249,Z3813,Z7779,Z249⟩,⟨Z1071,(R Z4987 u76 76),Z1071,Z1071⟩,⟨(R Z2053 u38 38),(R Z5568 u90 90),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u49 Z2927 49),(R (R Z7083 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4122,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u18 Z1299 18),(R Z5128 u100 100),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2230,(R Z5736 u96 96),Z2230,Z2230⟩,⟨Z3115,(R (R Z7319 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z657 79),(R Z4548 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1481,(R (R Z5267 u96 96) u126 126),Z1481,Z1481⟩,⟨(R u49 Z2510 49),(R Z5863 u120 120),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R (R Z7520 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z113,Z3642,Z7688,Z113⟩,⟨Z936,(R Z4903 u126 126),Z936,Z936⟩,⟨Z1824,(R Z5462 u96 96),Z1824,Z1824⟩,⟨(R u49 Z2719 49),(R (R Z6851 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z294,Z3860,Z7829,Z294⟩,⟨Z1111,(R (R (R Z5018 u76 76) u100 100) u120 120),Z1111,Z1111⟩,⟨Z2109,(R Z5609 u100 100),Z2109,Z2109⟩,⟨Z2978,Z7104,Z2978,Z2978⟩⟩,⟨⟨Z471,Z4234,Z471,Z471⟩,⟨Z1370,(R (R Z5158 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2328,(R Z5761 u100 100),Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z702,(R Z4638 u120 120),Z702,Z702⟩,⟨Z1504,Z5288,Z1504,Z1504⟩,⟨(R u113 Z2536 113),Z6735,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3394,(R (R Z7539 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z159,Z3703,Z7717,Z159⟩,⟨(R u18 Z972 18),(R Z4935 u76 76),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1919 u102 102),(R Z5517 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2776 u38 38),Z6882,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3885,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1168,(R (R Z5041 u76 76) u126 126),Z1168,Z1168⟩,⟨Z2136,(R (R Z5653 u96 96) u100 100),Z2136,Z2136⟩,⟨(R u63 Z3019 63),(R (R Z7140 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4308,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1399,(R Z5207 u126 126),Z1399,Z1399⟩,⟨Z2354,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2354,Z2354⟩,⟨Z3203,(R (R Z7481 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨Z718,(R (R Z4740 u76 76) u96 96),Z718,Z718⟩,⟨Z1534,(R Z5332 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2568 113),Z6778,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3467,(R (R Z7564 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z723,(R (R Z4759 u38 38) u102 102),Z723,Z723⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R Z5339 u90 90) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2575 113),Z6785,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z165,Z3721,(R (R Z7725 u44 44) u108 108),Z165⟩,⟨(R u18 Z985 18),(R (R (R Z4943 u38 38) u76 76) u102 102),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1980,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1980,Z1980⟩,⟨(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R Z6947 u24 24) u88 88),(R (R (R Z2803 u102 102) u120 120) u126 126),(R (R (R Z2803 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4006 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z5055 u76 76) u120 120) u126 126),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2145,(R Z5668 u100 100),Z2145,Z2145⟩,⟨(R u63 Z3035 63),Z7150,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1404,(R (R Z5213 u38 38) u102 102),Z1404,Z1404⟩,⟨Z2364,(R (R Z5800 u38 38) u102 102),Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,Z7604,(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z4818 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1735 u38 38),(R Z5380 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,(R (R Z6804 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z221 65),Z3767,Z7758,(R u65 Z221 65)⟩,⟨Z1051,(R (R (R Z4969 u76 76) u90 90) u100 100),Z1051,Z1051⟩,⟨Z2030,(R (R (R Z5550 u90 90) u100 100) u126 126),Z2030,Z2030⟩,⟨Z2860,Z7018,Z2860,Z2860⟩⟩,⟨⟨Z397,(R (R Z4080 u76 76) u96 96),Z397,Z397⟩,⟨(R Z1285 u90 90),(R Z5103 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2182,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2182,Z2182⟩,⟨Z3093,Z7296,Z3093,Z3093⟩⟩,⟨⟨(R Z591 u44 44),(R Z4470 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z5243,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R Z2478 u47 47),(R Z5827 u126 126),(R Z2478 u47 47),(R Z2478 u47 47)⟩,⟨(R u63 Z3271 63),(R (R Z7509 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,Z7651,(R u65 Z63 65)⟩,⟨(R u18 Z878 18),(R (R (R Z4875 u38 38) u102 102) u126 126),(R u18 Z878 18),(R u18 Z878 18)⟩,⟨Z1808,(R Z5414 u126 126),Z1808,Z1808⟩,⟨Z2682,Z6835,Z2682,Z2682⟩⟩,⟨⟨(R Z269 u38 38),Z3828,(R (R Z7790 u44 44) u108 108),(R Z269 u38 38)⟩,⟨(R u18 Z1081 18),(R (R (R Z5002 u76 76) u96 96) u100 100),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5581 u90 90) u120 120),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2946 113),(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4146 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u18 Z1306 18),(R (R (R Z5139 u38 38) u96 96) u102 102),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z5750 u96 96) u120 120),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨(R Z3122 u108 108),Z7340,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z671,(R Z4566 u100 100),Z671,Z671⟩,⟨Z1492,(R (R Z5274 u100 100) u120 120),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6713,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R (R Z7525 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z7696,(R u65 Z126 65)⟩,⟨Z950,(R (R (R Z4912 u38 38) u76 76) u102 102),Z950,Z950⟩,⟨Z1834,(R (R Z5474 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z6861,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3868,Z7839,(R Z299 u102 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z5023 u38 38) u76 76) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2116,(R (R Z5618 u38 38) u102 102),Z2116,Z2116⟩,⟨Z2989,(R (R Z7113 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z483,Z4264,Z483,Z483⟩,⟨Z1382,(R (R Z5163 u38 38) u102 102),Z1382,Z1382⟩,⟨Z2339,(R (R Z5771 u100 100) u120 120),Z2339,Z2339⟩,⟨Z3186,(R (R Z7404 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z707,(R Z4682 u120 120),Z707,Z707⟩,⟨Z1510,(R Z5310 u120 120),Z1510,Z1510⟩,⟨Z2541,Z6740,Z2541,Z2541⟩,⟨Z3417,(R (R (R (R Z7547 u24 24) u44 44) u88 88) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3493,Z7571,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z732 15),Z4780,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z5363 u96 96) u100 100),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2598 49),Z6791,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3735,Z7730,(R (R Z189 u76 76) u100 100)⟩,⟨Z1005,(R Z4948 u76 76),Z1005,Z1005⟩,⟨(R Z2003 u47 47),(R (R (R (R Z5533 u38 38) u90 90) u96 96) u102 102),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u63 Z2808 63),(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z354,Z4026,Z354,Z354⟩,⟨Z1238,(R Z5063 u100 100),Z1238,Z1238⟩,⟨Z2155,(R (R Z5675 u38 38) u102 102),Z2155,Z2155⟩,⟨(R u127 Z3050 127),Z7156,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4402 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1408,(R Z5219 u120 120),Z1408,Z1408⟩,⟨Z2381,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2381,Z2381⟩,⟨(R u127 Z3249 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z35,Z3559,(R (R Z7625 u44 44) u108 108),Z35⟩,⟨(R u15 Z764 15),(R (R Z4825 u90 90) u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5384 u38 38) u102 102),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2656,(R (R Z6813 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R (R Z7762 u44 44) u108 108),(R u65 Z232 65)⟩,⟨Z1058,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1058,Z1058⟩,⟨Z2038,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2038,Z2038⟩,⟨(R Z2882 u24 24),(R (R Z7029 u44 44) u108 108),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z403 u88 88),(R (R (R Z4088 u38 38) u76 76) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1291,(R Z5108 u90 90),Z1291,Z1291⟩,⟨(R Z2186 u108 108),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3097 u44 44),(R (R Z7309 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1465,(R Z5257 u126 126),Z1465,Z1465⟩,⟨Z2500,(R Z5837 u126 126),Z2500,Z2500⟩,⟨(R u127 Z3296 127),(R (R Z7513 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,Z7671,(R u65 Z70 65)⟩,⟨(R u18 (R Z886 u17 17) 18),Z4885,(R u18 (R Z886 u17 17) 18),(R u18 (R Z886 u17 17) 18)⟩,⟨(R Z1813 u100 100),(R (R Z5420 u90 90) u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6839,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R Z273 u38 38),Z3832,(R (R Z7811 u44 44) u108 108),(R Z273 u38 38)⟩,⟨Z1085,(R (R (R Z5009 u76 76) u96 96) u120 120),Z1085,Z1085⟩,⟨Z2084,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2084,Z2084⟩,⟨(R u113 Z2955 113),(R (R Z7094 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1341,(R (R (R Z5148 u38 38) u100 100) u102 102),Z1341,Z1341⟩,⟨Z2303,(R (R (R Z5754 u38 38) u100 100) u102 102),Z2303,Z2303⟩,⟨(R u63 Z3126 63),Z7360,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z689,(R (R Z4598 u38 38) u102 102),Z689,Z689⟩,⟨(R Z1496 u95 95),(R (R Z5278 u38 38) u102 102),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2529 113),Z6723,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3372,(R (R Z7529 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3680,Z7702,(R u65 Z130 65)⟩,⟨Z961,(R Z4924 u76 76),Z961,Z961⟩,⟨Z1871,(R Z5491 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R (R Z6869 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3876,(R (R Z7846 u44 44) u108 108),(R u15 Z308 15)⟩,⟨Z1129,(R (R (R Z5027 u38 38) u76 76) u102 102),Z1129,Z1129⟩,⟨Z2125,Z5628,Z2125,Z2125⟩,⟨(R Z3012 u126 126),Z7126,(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4279 u38 38) u102 102),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1390 u95 95),(R Z5177 u126 126),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2344 u111 111),(R Z5779 u100 100),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3196,(R (R Z7408 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z711,(R Z4710 u120 120),Z711,Z711⟩,⟨Z1514,(R (R Z5318 u38 38) u102 102),Z1514,Z1514⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6746,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3434,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7579,(R u65 Z22 65)⟩,⟨(R u79 Z743 79),(R Z4788 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5370 u96 96) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z194,Z3758,Z7738,Z194⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z4957 u38 38) u76 76) u102 102),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2009,(R (R (R Z5539 u90 90) u96 96) u120 120),Z2009,Z2009⟩,⟨(R u63 Z2824 63),(R (R Z6958 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4046 u126 126),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1260 u17 17),(R Z5074 u90 90),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2168,(R (R (R (R Z5708 u38 38) u96 96) u100 100) u102 102),Z2168,Z2168⟩,⟨(R u127 Z3061 127),Z7162,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z567,(R (R Z4420 u90 90) u126 126),Z567,Z567⟩,⟨Z1413,(R Z5228 u90 90),Z1413,Z1413⟩,⟨(R Z2397 u126 126),(R (R (R Z5811 u38 38) u102 102) u120 120),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u127 Z3257 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7636,(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R (R Z4858 u96 96) u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1763 u102 102),(R (R Z5388 u38 38) u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2665,Z6826,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z239 65),Z3799,Z7768,(R u65 Z239 65)⟩,⟨Z1065,(R (R Z4981 u76 76) u100 100),Z1065,Z1065⟩,⟨Z2048,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z2048,Z2048⟩,⟨Z2912,(R (R Z7068 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4110 u76 76) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u18 Z1296 18),(R Z5117 u100 100),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5728 u96 96),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3108,(R (R Z7316 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z647 79),(R Z4538 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R Z5264 u96 96),Z1478,Z1478⟩,⟨(R Z2504 u111 111),Z5848,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3320,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,(R (R Z7679 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z917,(R Z4897 u126 126),Z917,Z917⟩,⟨Z1819,(R Z5427 u90 90),Z1819,Z1819⟩,⟨Z2700,Z6846,Z2700,Z2700⟩⟩,⟨⟨Z284,Z3849,(R (R Z7825 u44 44) u108 108),Z284⟩,⟨(R u18 Z1095 18),(R (R Z5013 u76 76) u100 100),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨Z2104,(R Z5606 u96 96),Z2104,Z2104⟩,⟨Z2965,Z7098,Z2965,Z2965⟩⟩,⟨⟨Z463,(R Z4210 u96 96),Z463,Z463⟩,⟨(R Z1364 u31 31),(R Z5155 u100 100),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2319 u47 47),(R (R (R (R Z5758 u38 38) u100 100) u102 102) u120 120),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3162 127),Z7393,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R (R (R Z4618 u38 38) u102 102) u126 126),Z694,Z694⟩,⟨Z1501,(R (R (R Z5282 u38 38) u102 102) u120 120),Z1501,Z1501⟩,⟨(R u113 Z2533 113),Z6732,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,(R (R Z7536 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z148,Z3688,(R (R Z7713 u44 44) u108 108),Z148⟩,⟨Z967,(R Z4929 u76 76),Z967,Z967⟩,⟨Z1912,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1912,Z1912⟩,⟨Z2764,(R (R Z6877 u44 44) u108 108),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3881,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5038 u76 76),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2133,Z5636,Z2133,Z2133⟩,⟨(R (R Z3016 u90 90) u126 126),Z7133,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R Z510 u90 90),Z4298,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1395,(R Z5197 u96 96),Z1395,Z1395⟩,⟨Z2349,(R (R Z5789 u38 38) u102 102),Z2349,Z2349⟩,⟨Z3200,(R (R Z7448 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z715,(R Z4732 u126 126),Z715,Z715⟩,⟨Z1518,(R (R Z5329 u90 90) u96 96),Z1518,Z1518⟩,⟨(R u49 Z2549 49),Z6767,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R (R Z7556 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,Z7587,(R u65 Z26 65)⟩,⟨(R u79 Z751 79),(R Z4813 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5374 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6800 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,Z7751,(R u1 Z206 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4962 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z2025 u111 111),(R (R Z5543 u90 90) u100 100),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u127 Z2849 127),(R (R Z6996 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z386,(R (R Z4068 u76 76) u90 90),Z386,Z386⟩,⟨Z1277,Z5081,Z1277,Z1277⟩,⟨Z2172,(R (R Z5713 u96 96) u100 100),Z2172,Z2172⟩,⟨Z3071,(R (R Z7166 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z587 u44 44),Z4454,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5236 u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2454,(R (R (R (R Z5815 u38 38) u102 102) u120 120) u126 126),Z2454,Z2454⟩,⟨(R u63 Z3267 63),(R (R Z7505 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3593,Z7644,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4868 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1774,(R Z5402 u126 126),Z1774,Z1774⟩,⟨Z2670,Z6830,Z2670,Z2670⟩⟩,⟨⟨Z255,Z3817,(R (R Z7782 u44 44) u108 108),Z255⟩,⟨Z1072,(R (R Z4988 u76 76) u120 120),Z1072,Z1072⟩,⟨(R Z2056 u38 38),(R (R Z5569 u90 90) u120 120),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u49 Z2930 49),(R (R Z7084 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4126,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z1302 18),(R (R Z5129 u38 38) u102 102),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2235,(R (R Z5737 u96 96) u126 126),Z2235,Z2235⟩,⟨(R Z3118 u108 108),Z7321,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4550 u96 96) u126 126),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1482,(R (R (R Z5268 u38 38) u100 100) u102 102),Z1482,Z1482⟩,⟨(R u49 Z2511 49),(R Z5869 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3326,(R (R Z7521 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z7690,(R u65 Z115 65)⟩,⟨(R Z940 u17 17),(R Z4904 u76 76),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1825,(R (R Z5463 u96 96) u126 126),Z1825,Z1825⟩,⟨(R u113 Z2727 113),Z6853,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3861,(R (R Z7833 u44 44) u108 108),(R Z295 u102 102)⟩,⟨Z1112,(R (R Z5019 u76 76) u100 100),Z1112,Z1112⟩,⟨Z2110,(R Z5613 u100 100),Z2110,Z2110⟩,⟨Z2981,Z7105,Z2981,Z2981⟩⟩,⟨⟨Z472,(R Z4250 u126 126),Z472,Z472⟩,⟨Z1371,(R (R Z5159 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2329,(R Z5762 u100 100),Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z703,(R Z4646 u126 126),Z703,Z703⟩,⟨Z1506,(R Z5289 u120 120),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z6736,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3395,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z160,Z3706,(R (R Z7718 u44 44) u108 108),Z160⟩,⟨(R u18 Z973 18),(R (R Z4936 u76 76) u126 126),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨(R Z1920 u102 102),(R (R Z5518 u90 90) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2778 u38 38),(R (R Z6887 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3886,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1171,(R (R Z5051 u76 76) u120 120),Z1171,Z1171⟩,⟨Z2141,(R (R (R Z5654 u38 38) u96 96) u102 102),Z2141,Z2141⟩,⟨(R u63 Z3023 63),Z7141,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4310 u126 126),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1400,(R Z5208 u90 90),Z1400,Z1400⟩,⟨Z2355,(R (R Z5796 u38 38) u102 102),Z2355,Z2355⟩,⟨(R u63 Z3232 63),(R (R Z7482 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z719,(R (R (R Z4742 u38 38) u76 76) u102 102),Z719,Z719⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5333 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2569 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,(R (R Z7565 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u15 Z727 15),(R Z4770 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z5343 u38 38) u102 102),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R Z2593 u82 82),(R (R Z6788 u44 44) u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z173,Z3722,(R (R Z7726 u44 44) u108 108),Z173⟩,⟨(R u18 Z986 18),(R Z4944 u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z1981,(R (R Z5529 u90 90) u120 120),Z1981,Z1981⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R Z6948 u24 24) u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4014 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1181 u95 95),(R (R Z5056 u76 76) u126 126),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2146,(R Z5670 u100 100),Z2146,Z2146⟩,⟨(R u63 Z3037 63),Z7151,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4394 u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1405,Z5214,Z1405,Z1405⟩,⟨Z2367,(R (R (R Z5801 u38 38) u102 102) u126 126),Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R (R Z7494 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,(R (R Z7607 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R Z4819 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1736,(R (R Z5381 u100 100) u126 126),Z1736,Z1736⟩,⟨Z2647,(R (R Z6805 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3769,(R (R Z7759 u44 44) u108 108),(R u65 Z225 65)⟩,⟨Z1052,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1052,Z1052⟩,⟨Z2035,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2035,Z2035⟩,⟨Z2871,(R (R Z7022 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4082 u76 76) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1286 u90 90),(R (R Z5104 u90 90) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2183 u108 108),(R (R (R Z5718 u38 38) u96 96) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3094 u44 44),Z7305,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z618,Z4482,Z618,Z618⟩,⟨Z1447,(R Z5244 u120 120),Z1447,Z1447⟩,⟨(R (R Z2479 u44 44) u47 47),Z5828,(R (R Z2479 u44 44) u47 47),(R (R Z2479 u44 44) u47 47)⟩,⟨(R u63 Z3272 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R (R Z7655 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u18 Z881 18),Z4876,(R u18 Z881 18),(R u18 Z881 18)⟩,⟨Z1809,(R Z5415 u120 120),Z1809,Z1809⟩,⟨Z2688,Z6836,Z2688,Z2688⟩⟩,⟨⟨(R Z270 u38 38),Z3829,Z7793,(R Z270 u38 38)⟩,⟨(R u18 Z1082 18),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R Z5583 u90 90) u126 126),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2947 113),(R (R Z7091 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4154 u38 38) u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R Z5141 u96 96),Z1307,Z1307⟩,⟨(R Z2241 u111 111),(R (R (R Z5751 u96 96) u120 120) u126 126),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3123 u108 108),Z7350,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z676,(R Z4582 u100 100),Z676,Z676⟩,⟨Z1493,(R Z5275 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,Z7698,(R u65 Z127 65)⟩,⟨Z951,(R Z4917 u76 76),Z951,Z951⟩,⟨Z1837,(R (R Z5477 u38 38) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2739 113),(R (R Z6864 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3873,(R (R Z7843 u44 44) u108 108),Z300⟩,⟨(R Z1126 u88 88),(R (R (R Z5024 u38 38) u76 76) u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2119,(R (R Z5621 u38 38) u102 102),Z2119,Z2119⟩,⟨Z2990,Z7121,Z2990,Z2990⟩⟩,⟨⟨Z484,Z4266,Z484,Z484⟩,⟨Z1383,(R (R (R Z5164 u38 38) u102 102) u126 126),Z1383,Z1383⟩,⟨Z2340,(R Z5772 u100 100),Z2340,Z2340⟩,⟨Z3188,(R (R Z7405 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z708,(R Z4692 u126 126),Z708,Z708⟩,⟨Z1511,(R Z5313 u90 90),Z1511,Z1511⟩,⟨(R u49 Z2542 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R (R Z7549 u24 24) u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R (R Z7573 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z735 15),(R Z4781 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R (R Z5364 u38 38) u96 96) u102 102),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u49 Z2607 49),Z6792,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3737,Z7732,(R (R Z191 u76 76) u100 100)⟩,⟨Z1006,(R (R Z4952 u76 76) u90 90),Z1006,Z1006⟩,⟨Z2004,(R (R Z5535 u90 90) u96 96),Z2004,Z2004⟩,⟨(R u63 Z2811 63),(R (R Z6955 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z366,Z4030,Z366,Z366⟩,⟨Z1239,(R (R Z5064 u38 38) u102 102),Z1239,Z1239⟩,⟨Z2156,(R (R (R Z5679 u38 38) u102 102) u126 126),Z2156,Z2156⟩,⟨(R u127 Z3051 127),Z7157,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4404 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1410,(R (R Z5224 u90 90) u96 96),Z1410,Z1410⟩,⟨Z2387,(R (R Z5807 u38 38) u102 102),Z2387,Z2387⟩,⟨(R u127 Z3250 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3566,(R (R Z7626 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z4837 u126 126),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5385 u38 38) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2659,Z6817,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7765,(R u65 Z233 65)⟩,⟨Z1059,(R (R Z4977 u76 76) u90 90),Z1059,Z1059⟩,⟨Z2039,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2039,Z2039⟩,⟨(R Z2883 u24 24),(R (R Z7030 u44 44) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z404 u88 88),(R Z4098 u76 76),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1292,(R Z5111 u90 90),Z1292,Z1292⟩,⟨Z2187,(R (R (R (R Z5722 u38 38) u96 96) u102 102) u120 120),Z2187,Z2187⟩,⟨Z3099,(R (R Z7310 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1469 u31 31),(R (R Z5258 u96 96) u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2501 u108 108) u111 111),Z5839,(R (R Z2501 u108 108) u111 111),(R (R Z2501 u108 108) u111 111)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z7514 u24 24) u88 88),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3620,Z7672,(R Z87 u82 82)⟩,⟨(R u18 (R Z887 u17 17) 18),(R Z4886 u120 120),(R u18 (R Z887 u17 17) 18),(R u18 (R Z887 u17 17) 18)⟩,⟨(R Z1814 u100 100),(R (R Z5421 u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),Z6841,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z275,Z3842,(R (R Z7818 u44 44) u108 108),Z275⟩,⟨Z1086,(R (R Z5010 u76 76) u96 96),Z1086,Z1086⟩,⟨Z2090,(R Z5601 u96 96),Z2090,Z2090⟩,⟨(R u113 Z2956 113),Z7095,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4186 u126 126),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1343,(R Z5150 u100 100),Z1343,Z1343⟩,⟨Z2304,(R (R (R Z5755 u38 38) u100 100) u102 102),Z2304,Z2304⟩,⟨(R u63 Z3127 63),(R (R Z7365 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z690,(R (R Z4606 u38 38) u102 102),Z690,Z690⟩,⟨(R Z1497 u95 95),(R (R Z5279 u38 38) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2530 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R (R Z7530 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3683,Z7703,Z139⟩,⟨Z964,(R (R Z4926 u76 76) u96 96),Z964,Z964⟩,⟨(R Z1894 u38 38),(R Z5508 u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,(R (R Z6874 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R (R Z7847 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1141,(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),Z1141,Z1141⟩,⟨Z2128,(R Z5629 u120 120),Z2128,Z2128⟩,⟨(R (R Z3013 u90 90) u126 126),Z7127,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R Z507 u76 76),Z4292,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R Z1392 u95 95),Z5188,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2345 u111 111),(R Z5784 u100 100),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3197,(R (R Z7409 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z712,Z4716,Z712,Z712⟩,⟨Z1515,Z5323,Z1515,Z1515⟩,⟨(R u49 Z2546 49),Z6747,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R (R Z7553 u24 24) u88 88),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3505,Z7581,(R u65 Z23 65)⟩,⟨(R u79 Z744 79),(R (R Z4790 u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5371 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3759,Z7739,(R u1 Z199 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4958 u76 76),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2010,(R (R Z5540 u90 90) u96 96),Z2010,Z2010⟩,⟨(R u63 Z2826 63),Z6972,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4054 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1261 u17 17),(R Z5077 u96 96),(R Z1261 u17 17),(R Z1261 u17 17)⟩,⟨Z2169,(R (R Z5709 u96 96) u100 100),Z2169,Z2169⟩,⟨(R u127 Z3062 127),(R (R Z7163 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z576,(R Z4426 u96 96),Z576,Z576⟩,⟨Z1414,(R Z5231 u90 90),Z1414,Z1414⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z5812 u38 38) u102 102),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7502 u24 24) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3582,(R (R Z7638 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1765,(R (R (R Z5389 u38 38) u102 102) u126 126),Z1765,Z1765⟩,⟨Z2666,Z6827,Z2666,Z2666⟩⟩,⟨⟨Z244,Z3800,(R (R Z7777 u44 44) u108 108),Z244⟩,⟨Z1069,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1069,Z1069⟩,⟨Z2049,(R Z5562 u90 90),Z2049,Z2049⟩,⟨(R u49 Z2920 49),Z7080,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4116 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u18 Z1297 18),(R (R Z5118 u38 38) u102 102),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z5729 u96 96) u120 120),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3110,(R (R Z7317 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4542 u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,(R (R Z5265 u96 96) u120 120),Z1479,Z1479⟩,⟨(R (R Z2505 u108 108) u111 111),(R (R Z5851 u120 120) u126 126),(R (R Z2505 u108 108) u111 111),(R (R Z2505 u108 108) u111 111)⟩,⟨Z3321,(R (R Z7518 u24 24) u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R (R Z7680 u44 44) u108 108),(R u1 Z101 1)⟩,⟨Z922,(R Z4900 u126 126),Z922,Z922⟩,⟨Z1821,(R (R Z5434 u38 38) u102 102),Z1821,Z1821⟩,⟨(R u49 Z2706 49),Z6848,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z285,Z3854,(R (R Z7826 u44 44) u108 108),Z285⟩,⟨Z1096,(R (R Z5014 u76 76) u100 100),Z1096,Z1096⟩,⟨Z2107,(R (R Z5607 u96 96) u126 126),Z2107,Z2107⟩,⟨Z2972,Z7100,Z2972,Z2972⟩⟩,⟨⟨Z465,(R (R Z4218 u38 38) u102 102),Z465,Z465⟩,⟨(R Z1366 u31 31),(R (R Z5156 u100 100) u126 126),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2326,(R (R (R Z5759 u38 38) u100 100) u102 102),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7396,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4630,Z695,Z695⟩,⟨Z1502,(R (R Z5283 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u113 Z2534 113),Z6733,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R (R Z7537 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z154,Z3694,Z7714,Z154⟩,⟨Z969,(R Z4933 u76 76),Z969,Z969⟩,⟨Z1913,(R Z5513 u90 90),Z1913,Z1913⟩,⟨Z2768,Z6880,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z328 79),Z3882,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R Z5039 u76 76) u120 120),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2134,(R Z5647 u120 120),Z2134,Z2134⟩,⟨(R (R Z3017 u90 90) u126 126),Z7136,(R (R Z3017 u90 90) u126 126),(R (R Z3017 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4302 u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1397,(R Z5198 u100 100),Z1397,Z1397⟩,⟨Z2351,(R (R Z5792 u38 38) u102 102),Z2351,Z2351⟩,⟨Z3201,Z7470,Z3201,Z3201⟩⟩,⟨⟨Z716,(R Z4733 u76 76),Z716,Z716⟩,⟨Z1519,(R (R Z5330 u90 90) u100 100),Z1519,Z1519⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6768,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3455,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3522,(R (R Z7592 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z4815 u90 90) u96 96),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5375 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3763,(R (R Z7754 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z1023,(R Z4964 u76 76),Z1023,Z1023⟩,⟨(R Z2027 u111 111),(R (R Z5544 u90 90) u100 100),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u127 Z2850 127),Z6998,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z390,(R Z4070 u76 76),Z390,Z390⟩,⟨Z1280,Z5084,Z1280,Z1280⟩,⟨Z2179,(R (R (R Z5714 u96 96) u100 100) u120 120),Z2179,Z2179⟩,⟨Z3073,Z7169,Z3073,Z3073⟩⟩,⟨⟨(R Z588 u44 44),(R Z4458 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5237 u100 100),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2468,(R (R (R Z5816 u38 38) u102 102) u126 126),Z2468,Z2468⟩,⟨(R u63 Z3268 63),(R (R Z7506 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R Z7647 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4869 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1785,(R Z5409 u120 120),Z1785,Z1785⟩,⟨Z2671,Z6831,Z2671,Z2671⟩⟩,⟨⟨Z258,Z3823,(R (R Z7787 u44 44) u108 108),Z258⟩,⟨Z1074,(R Z4989 u76 76),Z1074,Z1074⟩,⟨Z2065,(R (R Z5571 u90 90) u126 126),Z2065,Z2065⟩,⟨(R u49 Z2932 49),(R (R Z7085 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4134 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u18 Z1303 18),Z5131,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z5742 u96 96) u126 126),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3119,Z7330,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4554 u38 38) u100 100) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1483,(R Z5269 u100 100),Z1483,Z1483⟩,⟨(R u49 Z2514 49),(R (R Z5870 u120 120) u126 126),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3327,(R (R Z7522 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3649,Z7691,(R u65 Z116 65)⟩,⟨(R Z941 u17 17),(R Z4905 u76 76),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1828,(R (R (R Z5464 u38 38) u100 100) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2731 113),Z6854,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3863,(R (R Z7834 u44 44) u108 108),(R Z296 u102 102)⟩,⟨Z1122,(R (R (R Z5020 u76 76) u100 100) u126 126),Z1122,Z1122⟩,⟨Z2112,(R (R Z5614 u100 100) u120 120),Z2112,Z2112⟩,⟨Z2984,Z7106,Z2984,Z2984⟩⟩,⟨⟨Z474,(R Z4258 u90 90),Z474,Z474⟩,⟨Z1375,(R (R Z5160 u38 38) u102 102),Z1375,Z1375⟩,⟨Z2330,(R Z5766 u100 100),Z2330,Z2330⟩,⟨(R Z3175 u126 126),(R (R Z7401 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z704,Z4656,Z704,Z704⟩,⟨Z1507,(R Z5300 u120 120),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z6737,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,(R (R Z7542 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z161,Z3710,Z7722,Z161⟩,⟨(R u18 Z974 18),(R (R Z4938 u76 76) u90 90),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1922 u102 102),(R Z5519 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z6896 u44 44) u108 108),(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3994 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5052 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2142,(R Z5656 u96 96),Z2142,Z2142⟩,⟨(R u63 Z3024 63),Z7143,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4334 u38 38) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1401,Z5209,Z1401,Z1401⟩,⟨Z2358,(R (R Z5797 u38 38) u102 102),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z720,(R Z4747 u76 76),Z720,Z720⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R Z5334 u90 90),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2570 113),Z6780,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,(R (R Z7561 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R (R Z7566 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),(R Z4774 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1628 u24 24) u31 31),Z5346,(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨Z2594,Z6789,Z2594,Z2594⟩⟩,⟨⟨Z179,Z3724,Z7727,Z179⟩,⟨(R Z995 u24 24),(R Z4945 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2001 u47 47),(R (R Z5531 u90 90) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R Z6949 u24 24) u88 88),(R (R (R Z2805 u102 102) u120 120) u126 126),(R (R (R Z2805 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z349,Z4018,Z349,Z349⟩,⟨Z1235,(R Z5059 u90 90),Z1235,Z1235⟩,⟨Z2153,(R (R Z5671 u100 100) u126 126),Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z7153 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4396 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1406,Z5216,Z1406,Z1406⟩,⟨Z2375,(R (R Z5803 u38 38) u102 102),Z2375,Z2375⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7495 u24 24) u88 88),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,Z7617,(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R Z4822 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1737 u38 38),(R (R Z5382 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2653,Z6807,Z2653,Z2653⟩⟩,⟨⟨(R u65 Z226 65),Z3771,(R (R Z7760 u44 44) u108 108),(R u65 Z226 65)⟩,⟨Z1053,(R (R Z4972 u76 76) u90 90),Z1053,Z1053⟩,⟨Z2036,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2036,Z2036⟩,⟨Z2880,(R (R Z7027 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨Z401,(R (R (R Z4086 u38 38) u76 76) u102 102),Z401,Z401⟩,⟨Z1287,(R (R Z5105 u90 90) u100 100),Z1287,Z1287⟩,⟨(R Z2184 u108 108),(R (R (R Z5719 u38 38) u96 96) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3095 u44 44),(R (R Z7307 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z619 15),Z4498,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1452,Z5245,Z1452,Z1452⟩,⟨Z2494,(R Z5834 u126 126),Z2494,Z2494⟩,⟨(R u63 Z3273 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,Z7657,(R u65 Z66 65)⟩,⟨(R u18 Z882 18),(R Z4882 u126 126),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨Z1810,(R (R Z5416 u120 120) u126 126),Z1810,Z1810⟩,⟨(R (R Z2694 u100 100) u120 120),Z6837,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨(R Z271 u38 38),Z3830,(R (R Z7808 u44 44) u108 108),(R Z271 u38 38)⟩,⟨(R u18 Z1083 18),(R (R Z5005 u76 76) u96 96),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z5585 u90 90) u120 120) u126 126),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2952 113),(R (R Z7092 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4164,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u18 Z1308 18),(R Z5144 u96 96),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2295,(R (R Z5752 u96 96) u126 126),Z2295,Z2295⟩,⟨Z3124,Z7351,Z3124,Z3124⟩⟩,⟨⟨Z682,(R (R Z4594 u38 38) u102 102),Z682,Z682⟩,⟨(R Z1494 u95 95),(R (R Z5276 u100 100) u126 126),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2527 113),Z6721,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R (R Z7527 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3668,(R (R Z7700 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z952,(R (R Z4918 u76 76) u120 120),Z952,Z952⟩,⟨(R Z1843 u44 44),(R (R (R Z5480 u38 38) u102 102) u126 126),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2743 113),Z6865,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,(R (R Z7844 u44 44) u108 108),(R u15 Z302 15)⟩,⟨(R Z1127 u82 82),(R (R (R Z5025 u38 38) u76 76) u102 102),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2121,(R (R (R Z5622 u38 38) u102 102) u120 120),Z2121,Z2121⟩,⟨Z2994,(R (R Z7123 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z492,(R Z4270 u96 96),Z492,Z492⟩,⟨(R Z1388 u95 95),Z5174,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2342 u111 111),(R (R Z5773 u100 100) u126 126),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3194,(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z709,(R Z4698 u120 120),Z709,Z709⟩,⟨Z1512,(R Z5316 u96 96),Z1512,Z1512⟩,⟨(R u49 Z2543 49),Z6744,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R (R Z7550 u24 24) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z7577,(R u65 Z20 65)⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z4783 u126 126),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1659,(R Z5366 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2610 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3739,Z7734,(R (R Z192 u76 76) u100 100)⟩,⟨Z1016,(R (R Z4955 u76 76) u96 96),Z1016,Z1016⟩,⟨Z2006,(R (R Z5537 u90 90) u96 96),Z2006,Z2006⟩,⟨(R u63 Z2814 63),(R (R Z6956 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z376 u24 24),Z4034,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1256 u17 17),Z5066,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2157 u44 44),(R Z5692 u126 126),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3056 127),(R (R Z7158 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4408 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,(R (R Z5225 u90 90) u100 100),Z1411,Z1411⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R (R Z5808 u38 38) u102 102) u120 120),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3253 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3572,Z7629,(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R (R (R Z4850 u38 38) u96 96) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5386 u38 38) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2660,Z6819,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z237 65),Z3794,Z7766,(R u65 Z237 65)⟩,⟨Z1063,(R (R (R Z4978 u76 76) u90 90) u126 126),Z1063,Z1063⟩,⟨Z2040,(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),Z2040,Z2040⟩,⟨(R Z2884 u24 24),(R (R Z7054 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4100 u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u18 Z1293 18),(R (R Z5112 u90 90) u120 120),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R Z2188 u108 108),(R (R (R Z5723 u38 38) u96 96) u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3101,(R (R Z7313 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1470 u31 31),(R (R (R Z5259 u38 38) u96 96) u102 102),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2502 u108 108) u111 111),(R Z5840 u120 120),(R (R Z2502 u108 108) u111 111),(R (R Z2502 u108 108) u111 111)⟩,⟨Z3317,(R (R Z7515 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7673 u44 44) u108 108),Z88⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z4888 u126 126),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z1815 u100 100),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),(R (R Z6843 u44 44) u108 108),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z276,Z3847,(R (R Z7823 u44 44) u108 108),Z276⟩,⟨(R u18 Z1093 18),(R (R (R Z5011 u76 76) u96 96) u126 126),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z2093,(R Z5604 u96 96),Z2093,Z2093⟩,⟨(R u113 Z2958 113),Z7096,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,(R Z4188 u126 126),Z455,Z455⟩,⟨Z1355,(R Z5153 u100 100),Z1355,Z1355⟩,⟨(R Z2316 u47 47),(R (R (R Z5756 u38 38) u100 100) u102 102),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3128 63),Z7375,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z691,(R (R (R Z4610 u38 38) u102 102) u120 120),Z691,Z691⟩,⟨(R Z1499 u95 95),(R (R Z5280 u38 38) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2531 113),Z6727,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3376,(R (R Z7532 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z7704,Z141⟩,⟨Z965,(R (R Z4927 u76 76) u100 100),Z965,Z965⟩,⟨(R Z1896 u38 38),(R (R Z5510 u90 90) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,(R (R Z6875 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z317 15),Z3879,(R (R Z7848 u44 44) u108 108),(R u15 Z317 15)⟩,⟨Z1142,(R Z5029 u76 76),Z1142,Z1142⟩,⟨Z2130,Z5634,Z2130,Z2130⟩,⟨(R (R Z3014 u90 90) u126 126),Z7131,(R (R Z3014 u90 90) u126 126),(R (R Z3014 u90 90) u126 126)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4294,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1393 u95 95),(R Z5192 u126 126),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2347 u111 111),(R (R Z5785 u100 100) u126 126),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3198,(R (R Z7410 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z713,(R Z4720 u126 126),Z713,Z713⟩,⟨Z1516,(R Z5327 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z6764,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3439,(R (R Z7554 u24 24) u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3510,(R (R Z7583 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z747 79),Z4795,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5372 u96 96) u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R (R Z7743 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R Z1020 u82 82),(R Z4959 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2015,(R (R (R Z5541 u90 90) u96 96) u126 126),Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R (R Z6977 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z380,(R Z4058 u76 76),Z380,Z380⟩,⟨Z1273,(R Z5078 u100 100),Z1273,Z1273⟩,⟨Z2170,(R (R Z5710 u96 96) u100 100),Z2170,Z2170⟩,⟨(R u127 Z3063 127),(R (R Z7164 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z579,Z4438,Z579,Z579⟩,⟨Z1420,(R (R Z5232 u90 90) u120 120),Z1420,Z1420⟩,⟨(R (R Z2399 u102 102) u126 126),(R (R (R Z5813 u38 38) u102 102) u126 126),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3265 63),(R (R Z7503 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3589,Z7642,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u79 Z788 79),(R Z4861 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1770,Z5399,Z1770,Z1770⟩,⟨Z2667,Z6828,Z2667,Z2667⟩⟩,⟨⟨Z247,Z3810,Z7778,Z247⟩,⟨Z1070,(R Z4984 u76 76),Z1070,Z1070⟩,⟨Z2050,(R (R Z5563 u90 90) u120 120),Z2050,Z2050⟩,⟨(R u49 Z2921 49),(R (R Z7082 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4120 u76 76) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1298,(R Z5127 u96 96),Z1298,Z1298⟩,⟨Z2229,(R (R Z5731 u96 96) u126 126),Z2229,Z2229⟩,⟨Z3112,(R (R Z7318 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z656 79),(R Z4546 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1480,(R Z5266 u96 96),Z1480,Z1480⟩,⟨(R u49 Z2509 49),(R Z5862 u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R (R Z7519 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R (R Z7681 u44 44) u108 108),(R u1 Z104 1)⟩,⟨Z927,(R (R Z4902 u120 120) u126 126),Z927,Z927⟩,⟨Z1822,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1822,Z1822⟩,⟨(R u49 Z2707 49),Z6849,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z287,Z3858,Z7827,Z287⟩,⟨Z1110,(R (R Z5017 u76 76) u100 100),Z1110,Z1110⟩,⟨Z2108,(R (R (R Z5608 u38 38) u100 100) u102 102),Z2108,Z2108⟩,⟨Z2977,(R (R Z7102 u44 44) u108 108),Z2977,Z2977⟩⟩,⟨⟨Z469,(R (R Z4219 u38 38) u102 102),Z469,Z469⟩,⟨Z1369,(R (R Z5157 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2327,(R (R (R (R Z5760 u38 38) u100 100) u102 102) u126 126),Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z697,Z4634,Z697,Z697⟩,⟨Z1503,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3393,(R (R Z7538 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z158,Z3697,Z7715,Z158⟩,⟨Z970,(R (R Z4934 u76 76) u120 120),Z970,Z970⟩,⟨(R Z1918 u102 102),(R Z5514 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2774 u38 38),Z6881,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z331 79),Z3884,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1167,(R Z5040 u76 76),Z1167,Z1167⟩,⟨Z2135,(R Z5652 u126 126),Z2135,Z2135⟩,⟨Z3018,Z7137,Z3018,Z3018⟩⟩,⟨⟨Z512,Z4306,Z512,Z512⟩,⟨Z1398,(R (R Z5199 u38 38) u102 102),Z1398,Z1398⟩,⟨Z2352,(R (R (R Z5793 u38 38) u102 102) u120 120),Z2352,Z2352⟩,⟨Z3202,(R (R Z7480 u44 44) u108 108),Z3202,Z3202⟩⟩,⟨⟨Z717,(R (R Z4737 u76 76) u90 90),Z717,Z717⟩,⟨Z1520,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1520,Z1520⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6776,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3456,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,Z7596,(R u65 Z28 65)⟩,⟨Z758,(R (R Z4816 u90 90) u100 100),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5378 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3764,Z7755,(R u1 Z212 1)⟩,⟨(R Z1046 u17 17),(R (R Z4966 u76 76) u90 90),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2028 u111 111),(R (R Z5547 u90 90) u100 100),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u127 Z2852 127),(R (R Z7004 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z392,(R Z4072 u76 76),Z392,Z392⟩,⟨(R Z1282 u90 90),(R Z5087 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2180,(R (R Z5715 u96 96) u100 100),Z2180,Z2180⟩,⟨Z3086,Z7171,Z3086,Z3086⟩⟩,⟨⟨(R Z589 u44 44),(R Z4466 u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5238 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R (R Z2476 u44 44) u47 47),Z5819,(R (R Z2476 u44 44) u47 47),(R (R Z2476 u44 44) u47 47)⟩,⟨(R u63 Z3269 63),(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3613,Z7649,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4872 u38 38) u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1788,(R Z5412 u120 120),Z1788,Z1788⟩,⟨Z2672,Z6832,Z2672,Z2672⟩⟩,⟨⟨Z259,Z3826,(R (R Z7788 u44 44) u108 108),Z259⟩,⟨Z1075,(R (R Z4992 u76 76) u100 100),Z1075,Z1075⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5573 u90 90),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2940 113),(R (R Z7086 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4136 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1304,(R Z5137 u126 126),Z1304,Z1304⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z5747 u96 96) u120 120),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨(R Z3120 u108 108),Z7333,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4555 u38 38) u100 100) u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,(R Z5271 u100 100),Z1490,Z1490⟩,⟨(R u49 Z2518 49),(R Z5871 u126 126),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3342,(R (R Z7523 u24 24) u88 88),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3654,(R (R Z7692 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z948,(R (R Z4910 u76 76) u96 96),Z948,Z948⟩,⟨Z1830,(R Z5466 u100 100),Z1830,Z1830⟩,⟨(R u113 Z2732 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3864,(R (R Z7835 u44 44) u108 108),(R Z297 u102 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2113,(R Z5615 u100 100),Z2113,Z2113⟩,⟨Z2986,Z7107,Z2986,Z2986⟩⟩,⟨⟨Z475,(R Z4260 u90 90),Z475,Z475⟩,⟨Z1376,(R (R Z5161 u38 38) u102 102),Z1376,Z1376⟩,⟨Z2331,(R (R Z5767 u100 100) u126 126),Z2331,Z2331⟩,⟨Z3182,(R (R Z7402 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z705,Z4660,Z705,Z705⟩,⟨Z1508,(R Z5307 u120 120),Z1508,Z1508⟩,⟨(R u113 Z2539 113),Z6738,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3399,(R (R Z7544 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z162,Z3716,(R (R Z7723 u44 44) u108 108),Z162⟩,⟨Z980,(R (R Z4941 u76 76) u96 96),Z980,Z980⟩,⟨Z1977,(R (R Z5520 u90 90) u126 126),Z1977,Z1977⟩,⟨(R (R Z2801 u120 120) u126 126),(R (R Z6932 u24 24) u88 88),(R (R Z2801 u120 120) u126 126),(R (R Z2801 u120 120) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),Z3998,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5053 u76 76) u126 126),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2143,(R (R Z5662 u96 96) u126 126),Z2143,Z2143⟩,⟨(R u63 Z3025 63),Z7144,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4378 u90 90) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1402,(R Z5211 u96 96),Z1402,Z1402⟩,⟨Z2360,(R (R Z5798 u38 38) u102 102),Z2360,Z2360⟩,⟨(R u63 Z3234 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z721,(R (R Z4750 u76 76) u126 126),Z721,Z721⟩,⟨(R (R (R Z1549 u90 90) u96 96) u126 126),(R Z5336 u90 90),(R (R (R Z1549 u90 90) u96 96) u126 126),(R (R (R Z1549 u90 90) u96 96) u126 126)⟩,⟨(R u113 Z2572 113),Z6781,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3464,(R (R Z7562 u24 24) u88 88),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35689 ok35689)
