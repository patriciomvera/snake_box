import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32275 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3211625) (lf 90119) (lf 90119)) (node (lf 10847144912192706764806) (lf 105012756086796) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1495254456089526284) (lf 101164465455116) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 140753663541480) (lf 909830486070214716) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9597722763) (lf 9298167898639304491024) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350187) (lf 12818677808) (lf 33538393350187) (lf 33538393350187)) (node (lf 134704470204565) (lf 8560172037099036901396) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456441) (lf 8560280157574954451026) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10134659219) (lf 9150666016837537234984) (lf 10134659219) (lf 10134659219)) (node (lf 102266796662930) (lf 15570108511) (lf 102266796662930) (lf 102266796662930)) (node (lf 1008927827197329564) (lf 1044956066809085988) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 1958111)) (node (node (lf 85837127663781805736230924) (lf 131956025983066) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916332482716) (lf 6936804508817045258248) (lf 103916332482716) (lf 103916332482716)) (node (lf 9076870068535266164902) (lf 1098981670956531760) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 747678908379611156) (lf 22542605918217) (lf 22542605918217)) (node (lf 12470512453668972429395) (lf 909804097791148044) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 2007157) (lf 9002920942854914785348) (lf 2007157) (lf 2007157))) (node (node (lf 80999653353768227677749252) (lf 102265050841116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723173) (lf 12819300408) (lf 59927477723173) (lf 59927477723173)) (node (lf 15034138836) (lf 990873289130475540) (lf 15034138836) (lf 15034138836)) (lf 8389615675)) (node (node (lf 117108525670533) (lf 113261241024556) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 1099005865245966440) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450695200) (lf 11140956198) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1157563659344281824)) (node (node (lf 121508719730829) (lf 136353267253326) (lf 121508719730829) (lf 121508719730829)) (node (lf 15302557893) (lf 111059801817096) (lf 15302557893) (lf 15302557893)) (node (lf 1117024664621465828) (lf 16375513136) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3277117))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (node (lf 57728185999369) (lf 1098983322371915796) (lf 57728185999369) (lf 57728185999369)) (node (lf 1089988771796639890) (lf 945837291111481364) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040563618513108) (lf 111063962566726) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3154255887) (lf 94569274638376) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122137102) (lf 909834889686761540) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956933029675162) (lf 101158828245028) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329235005)) (node (node (lf 14429642887) (lf 119858445107246) (lf 14429642887) (lf 14429642887)) (node (lf 16644513960) (lf 7231790284410349322248) (lf 16644513960) (lf 16644513960)) (node (lf 1990887) (lf 103365502009386) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 1564833) (lf 138555109113976) (lf 1564833) (lf 1564833)) (node (lf 126458200121478) (lf 6789068428839538032652) (lf 126458200121478) (lf 126458200121478)) (node (lf 7584194667) (lf 11946262578) (lf 7584194667) (lf 7584194667)) (lf 3457359))) (node (node (node (lf 139273) (lf 95667175669776) (lf 139273) (lf 139273)) (node (lf 10994736881380184383498) (lf 12819185706) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14295916741) (lf 81371108605972) (lf 14295916741) (lf 14295916741)) (node (lf 16712130743) (lf 134153975529546) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035244958226898321416) (lf 8855256902879259574312) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 62125695672361) (lf 1044943978019749958) (lf 62125695672361) (lf 62125695672361)) (node (lf 6510321693) (lf 13153894436) (lf 6510321693) (lf 6510321693)) (lf 1139548161054572732)) (node (node (lf 14698127515) (lf 119859250413626) (lf 14698127515) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 91268592222216) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443547845) (lf 882803388063301680) (lf 16443547845) (lf 16443547845)) (lf 3522847)) (node (node (lf 10805813393) (lf 882810539452432392) (lf 10805813393) (lf 10805813393)) (node (lf 129207314800843) (lf 6789167508031340363788) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194287) (lf 111063023042616) (lf 16175194287) (lf 16175194287)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (node (lf 100616656707719) (lf 882810539720867852) (lf 100616656707719) (lf 100616656707719)) (node (lf 12322920488879339945998) (lf 846753703007846412) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 12617351228) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476787339) (lf 9297915703657241051164) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 891817741525762098) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856248672278) (lf 111060607123476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956283577) (lf 1044956067077619804) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013723795) (lf 100067101294636) (lf 12013723795) (lf 12013723795)) (node (lf 1089973376620322962) (lf 1826924) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1135030266232471708) (lf 11140464678) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658067577)) (node (node (lf 103914386186381) (lf 123157516910646) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150084252) (lf 8560117987306438590472) (lf 138551150084252) (lf 138551150084252)) (node (lf 8121098345) (lf 990899676335603760) (lf 8121098345) (lf 8121098345)) (lf 3162419))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 860288693830090772) (lf 57727649128487) (lf 57727649128487)) (node (lf 12470512453668972421138) (lf 9396125708) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 13724936103172250681444) (lf 13154222148) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321394720901) (lf 123155772080156) (lf 86321394720901) (lf 86321394720901)) (node (lf 103365704237196) (lf 990896933730746424) (lf 103365704237196) (lf 103365704237196)) (node (lf 16644833492) (lf 1098959680724369428) (lf 16644833492) (lf 16644833492)) (lf 16980599003)) (node (node (lf 116558232961156) (lf 123156845821996) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925142) (lf 7231754255613330292744) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304993) (lf 990883184735125542) (lf 15101304993) (lf 15101304993)) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 136353669906516) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125358554259588) (lf 127552476479496) (lf 125358554259588) (lf 125358554259588)) (node (lf 1117024664621465768) (lf 120953527566384) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3375433))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (node (lf 128104447402121) (lf 108864469516324) (lf 128104447402121) (lf 128104447402121)) (node (lf 51132995625029) (lf 91269397528596) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980628) (lf 127556637229126) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 9731956871) (lf 95668786282536) (lf 9731956871) (lf 9731956871)) (node (lf 131403384938639) (lf 945863686705791044) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555817045) (lf 120952453464100) (lf 53332555817045) (lf 53332555817045)) (lf 114852675792886373586534460)) (node (node (lf 3825377289) (lf 113261375242286) (lf 3825377289) (lf 3825377289)) (node (lf 67623924949035) (lf 8117233999950018412552) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 882798992701292586) (lf 7315726437) (lf 7315726437)) (lf 3375385)) (node (node (lf 1826971) (lf 9298276029010826690656) (lf 1826971) (lf 1826971)) (node (lf 7047012361) (lf 765688905285795852) (lf 7047012361) (lf 7047012361)) (node (lf 68727060930605) (lf 7305757431078695960632) (lf 68727060930605) (lf 68727060930605)) (lf 3195219))) (node (node (node (lf 92918464454789) (lf 113259361976336) (lf 92918464454789) (lf 92918464454789)) (node (lf 102815948431499) (lf 1044940128319766570) (lf 102815948431499) (lf 102815948431499)) (node (lf 134705007206611) (lf 7453313349478921994260) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 9003002010946742485066) (lf 16577781943) (lf 16577781943))) (node (node (lf 79724190736521) (lf 119858042454056) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124826914795126824) (lf 14966931530) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8389369885) (lf 107759387836452) (lf 8389369885) (lf 8389369885)) (lf 974959)) (node (node (lf 14698111115) (lf 1785946) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 93467615510536) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274535) (lf 891813885987192880) (lf 7047274535) (lf 7047274535)) (lf 3260709)) (node (node (lf 1315075283132653572) (lf 12818907144) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128656686538890) (lf 846753699786522636) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040911023) (lf 127555697705016) (lf 16040911023) (lf 16040911023)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3506545) (lf 1204359) (lf 1204359)) (node (lf 819750800968704134) (lf 9396019212) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 131405532717199) (lf 882782500026875916) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662547) (lf 108864805060676) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624500363) (lf 95667980976156) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 945860937054306354) (lf 59926403964941) (lf 59926403964941)) (node (lf 14430134423) (lf 120956211920916) (lf 14430134423) (lf 14430134423)) (lf 17249018089)) (node (node (lf 14161436819) (lf 116559775957036) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 990907379560972370) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 828753598149492774) (lf 778319) (lf 778319)) (lf 8658034785)) (node (node (lf 103914654638229) (lf 9298167919530025418806) (lf 103914654638229) (lf 103914654638229)) (node (lf 516143) (lf 7305793433487435923464) (lf 516143) (lf 516143)) (node (lf 108807751488355205487820840) (lf 990900775847247920) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 909832138022010900) (lf 26940786647049) (lf 26940786647049)) (node (lf 133605361361107) (lf 990868891083964428) (lf 133605361361107) (lf 133605361361107)) (node (lf 13724936103172250566740) (lf 945863681135755332) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 6346382602072256233604) (lf 8043735265026314502172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 103365704237196) (lf 882810542942093372) (lf 103365704237196) (lf 103365704237196)) (node (lf 104576584825608357357895706) (lf 1044926379994693668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846250203)) (node (node (lf 188423) (lf 8265123224305089069100) (lf 188423) (lf 188423)) (node (lf 3825655849) (lf 8117197971152999383048) (lf 3825655849) (lf 3825655849)) (node (lf 876647) (lf 882798990016774186) (lf 876647) (lf 876647)) (lf 3244301)) (node (node (lf 270351) (lf 123159932829786) (lf 270351) (lf 270351)) (node (lf 5302181895) (lf 9002956938666584981512) (lf 5302181895) (lf 5302181895)) (node (lf 7315742763) (lf 101167015591986) (lf 7315742763) (lf 7315742763)) (lf 3539273))) (node (node (node (lf 13355901063) (lf 9150341744470226436112) (lf 13355901063) (lf 13355901063)) (node (lf 127554691580040) (lf 1826852) (lf 127554691580040) (lf 127554691580040)) (node (lf 46734814781461) (lf 828743699055116308) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 8560280150977884684358) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892706443) (lf 1376296) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176664227982) (lf 122608700719172) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869909) (lf 882806686598234148) (lf 6241869909) (lf 6241869909)) (lf 141304224719069)) (node (node (lf 1269787) (lf 123156980039726) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 765686706262540296) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852630117) (lf 111062083518506) (lf 7852630117) (lf 7852630117)) (lf 3375389)) (node (node (lf 8191210140627507527822) (lf 860264503768612872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1477237857080344584) (lf 882782497342259212) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1957999) (lf 7748515317645549535288) (lf 1957999) (lf 1957999)) (lf 3342675))) (node (node (node (lf 92368171745412) (lf 100065222246416) (lf 92368171745412) (lf 92368171745412)) (node (lf 129205167022219) (lf 105015977410608) (lf 129205167022219) (lf 129205167022219)) (node (lf 16443482325) (lf 8560117993903508357140) (lf 16443482325) (lf 16443482325)) (node (lf 66528306077753) (lf 14093746258) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724123619464) (lf 138549740404776) (lf 79724123619464) (lf 79724123619464)) (node (lf 63225878470707) (lf 14094426194) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103053766869) (lf 990902974870536228) (lf 139103053766869) (lf 139103053766869)) (lf 2105583)) (node (node (lf 33537050976269) (lf 2064508) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860061) (lf 846751500763267080) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 990893079265738800) (lf 16577798375) (lf 16577798375)) (lf 3211559)) (node (node (lf 1315106069726666756) (lf 990896930509520904) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 5033730061) (lf 990868890009862156) (lf 5033730061) (lf 5033730061)) (node (lf 62129722695729) (lf 990893080339775544) (lf 62129722695729) (lf 62129722695729)) (lf 3473761)))) (node (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 105012756578316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1071978770998018190) (lf 8560181039900245147660) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 111063828348996) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 123155772080156) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350157) (lf 1098983324385181746) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101255893) (lf 8117513229723985657876) (lf 15101255893) (lf 15101255893)) (lf 9445854497302812360888)) (node (node (lf 1946329093) (lf 131952938975276) (lf 1946329093) (lf 1946329093)) (node (lf 101717107957911) (lf 120953527566399) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 108862791794726) (lf 1827023) (lf 1827023)) (lf 17249050849)) (node (node (lf 121508719763613) (lf 123157785346106) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 8117450172732132589576) (lf 1613893) (lf 1613893)) (node (lf 136905372803301) (lf 14093533232) (lf 136905372803301) (lf 136905372803301)) (lf 3391803))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 945860935041040404) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410953375891) (lf 765693303332306964) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028069) (lf 9003002007648207601732) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 774704907278172292) (lf 9298140883638609985564) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189316623) (lf 990896933999181884) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510733373595) (lf 846770192460890148) (lf 121510733373595) (lf 121510733373595)) (lf 2072701)) (node (node (lf 5838921751) (lf 102266258800686) (lf 5838921751) (lf 5838921751)) (node (lf 12416630952) (lf 6272559592575707807752) (lf 12416630952) (lf 12416630952)) (node (lf 1892581) (lf 97867943788586) (lf 1892581) (lf 1892581)) (lf 3440913)) (node (node (lf 86441664369572614215221262) (lf 136354475212896) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486173319) (lf 1044909887589253128) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250187) (lf 8117450195821876772914) (lf 16846250187) (lf 16846250187)) (lf 3457357))) (node (node (node (lf 1140924423) (lf 8264916043329066860560) (lf 1140924423) (lf 1140924423)) (node (lf 32438747504683) (lf 105014769352746) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045589) (lf 9932505108) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 115462277578826) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 119858042454056) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189333009) (lf 13288333382) (lf 26941189333009) (lf 26941189333009)) (node (lf 6510321749) (lf 101162317971492) (lf 6510321749) (lf 6510321749)) (lf 1153060609606975708)) (node (node (lf 6107389979) (lf 1490998) (lf 6107389979) (lf 6107389979)) (node (lf 102816351084699) (lf 9127100424) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564517) (lf 11409391658) (lf 7852564517) (lf 7852564517)) (lf 3490077)) (node (node (lf 6509830173) (lf 747672311309844488) (lf 6509830173) (lf 6509830173)) (node (lf 6107553867) (lf 76973061996556) (lf 6107553867) (lf 6107553867)) (node (lf 7449731119) (lf 9002893914660080746552) (lf 7449731119) (lf 7449731119)) (lf 3473751))) (node (node (node (lf 2885787659) (lf 136349106503696) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578930204810) (lf 778288) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 16443416725) (lf 9002857866071852417044) (lf 16443416725) (lf 16443416725)) (node (lf 136905775554793) (lf 134155183489116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 8855419032465845207080) (lf 1204243) (lf 1204243)) (node (lf 102816619585683) (lf 14764728412) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890928797) (lf 15570108452) (lf 123709890928797) (lf 123709890928797)) (lf 2056431)) (node (node (lf 85837127537679366701088780) (lf 123159530176596) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399599773) (lf 1044909887320358920) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040911015) (lf 882808885621522480) (lf 16040911015) (lf 16040911015)) (lf 3244331)) (node (node (lf 56628540203047) (lf 74774039224328) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315628101) (lf 97865930522636) (lf 7315628101) (lf 7315628101)) (node (lf 13577380161132323209264) (lf 882808888305942588) (lf 13577380161132323209264) (lf 13577380161132323209264)) (lf 3162467))))) (node (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 100617059377319) (lf 860285394758287372) (lf 100617059377319) (lf 100617059377319)) (node (lf 1495254456089477132) (lf 8117396131735627300876) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 17181843688) (lf 115461338054716) (lf 17181843688) (lf 17181843688))) (node (node (lf 10403029131) (lf 92369446043676) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131661) (lf 134153237332016) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 9002893894868871446548) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130745) (lf 990907373990936658) (lf 16712130745) (lf 16712130745))) (node (node (lf 10403094675) (lf 9298239969427482083368) (lf 10403094675) (lf 10403094675)) (node (lf 133053390700723) (lf 15571083368) (lf 133053390700723) (lf 133053390700723)) (node (lf 9298167940976811344028) (lf 120953527566372) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1958079)) (node (node (lf 86322065875085) (lf 138553095848026) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198956) (lf 7231952413996934955016) (lf 138551150198956) (lf 138551150198956)) (node (lf 1908841) (lf 909834881834975280) (lf 1908841) (lf 1908841)) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 860280997248581652) (lf 57727112241189) (lf 57727112241189)) (node (lf 12470404365078758055954) (lf 115458116829196) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 68727597867109) (lf 115461874925636) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 86321394720907) (lf 113260167282716) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 12348809272) (lf 59926403915789) (lf 59926403915789)) (node (lf 136354475983060) (lf 9003001981259928535060) (lf 136354475983060) (lf 136354475983060)) (lf 8255135803)) (node (node (lf 85771907383428) (lf 116559775957036) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968418983) (lf 134153237332076) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 134151559610406) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3162371)) (node (node (lf 6936696433977169445004) (lf 138552290541646) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14228693124) (lf 8117477194329896861704) (lf 14228693124) (lf 14228693124)) (node (lf 9150666052579048063144) (lf 990907372917112880) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 8264843985735028801552) (lf 9597689991) (lf 9597689991)) (node (lf 89464347826474012186542088) (lf 105014769303588) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1089990970819895442) (lf 990873288056274964) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 1135043461982863588) (lf 8117477228414757322822) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5301739535) (lf 8264916056523206393896) (lf 5301739535) (lf 5301739535)) (node (lf 96218744414351) (lf 13154902084) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029609626) (lf 103358119936036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68726792364093)) (node (node (lf 14429905047) (lf 138550143057966) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 7453151213295266594824) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 846770195682263082) (lf 1990891) (lf 1990891)) (lf 3277077)) (node (node (lf 1269911) (lf 8265123246295321624660) (lf 1269911) (lf 1269911)) (node (lf 1035945575865442438) (lf 81373255860236) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8389501035) (lf 134152364916786) (lf 8389501035) (lf 8389501035)) (lf 3490127))) (node (node (node (lf 2751602697) (lf 95667175669776) (lf 2751602697) (lf 2751602697)) (node (lf 102816082665643) (lf 11409285162) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443416787) (lf 1098959680723877908) (lf 16443416787) (lf 16443416787)) (node (lf 16577880279) (lf 8117513259410799607882) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035244966473436872716) (lf 113260972589096) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 62125695672337) (lf 108864469827654) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725987057693) (lf 945863679390810148) (lf 68725987057693) (lf 68725987057693)) (lf 1153060609204125884)) (node (node (lf 12550627475) (lf 1687630) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 8117315064743311228936) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134155989721284) (lf 11945787440) (lf 134155989721284) (lf 134155989721284)) (lf 3178789)) (node (node (lf 15100813469) (lf 882780300131205128) (lf 15100813469) (lf 15100813469)) (node (lf 129206509461643) (lf 6936741460621285212172) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 909828287046959160) (lf 16040943823) (lf 16040943823)) (lf 3440987)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 1004410478438940684) (lf 127005875314855) (lf 127005875314855)) (node (lf 12322920488879339913230) (lf 7453367388276404027404) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 134153036005436) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624270987) (lf 94568469331996) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 909832140035276850) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248573974) (lf 8117477200926966628372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114409) (lf 9003056064037875679324) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161207443) (lf 102266124582956) (lf 14161207443) (lf 14161207443)) (node (lf 1499191) (lf 16376127604) (lf 1499191) (lf 1499191)) (node (lf 794719) (lf 97867675353126) (lf 794719) (lf 794719)) (lf 8658067569)) (node (node (lf 121506572230797) (lf 131953610063926) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 828737105475076104) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 107759387836464) (lf 66528037642281) (lf 66528037642281)) (lf 3195187))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 860290892853379092) (lf 31338833174537) (lf 31338833174537)) (node (lf 120410953392339) (lf 134149814779916) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936103172250681428) (lf 134153572876356) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 95117487743109) (lf 131951865233436) (lf 95117487743109) (lf 95117487743109)) (node (lf 12617883818) (lf 1044940129259290680) (lf 12617883818) (lf 12617883818)) (node (lf 1794139) (lf 828753594659684388) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 954848892909928580) (lf 131952938975276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651826838) (lf 7305541231908302716936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1153045214564941984) (lf 1044926380263669798) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 138552693194836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 9127690248) (lf 1630279) (lf 1630279)) (node (lf 1117024664621449384) (lf 1098999263142838320) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424585))) (node (node (node (lf 11208351879) (lf 92368640737296) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 111063492804644) (lf 128105521160329) (lf 128105521160329)) (node (lf 64327672045651) (lf 765693303735009300) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135043461982748884) (lf 13288439878) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 11745239183) (lf 95668786282536) (lf 11745239183) (lf 11745239183)) (node (lf 855780147877691534) (lf 990899682979577924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510321755) (lf 127550328537124) (lf 6510321755) (lf 6510321755)) (lf 139105067245789)) (node (node (lf 1261025489326342152) (lf 116559910174766) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 94905178124558541550665754) (lf 666607518889443336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 108863060230186) (lf 7852597349) (lf 7852597349)) (lf 3424537)) (node (node (lf 1237135) (lf 105015709261880) (lf 1237135) (lf 1237135)) (node (lf 7046995977) (lf 76969035464716) (lf 7046995977) (lf 7046995977)) (node (lf 7584194605) (lf 103366441533496) (lf 7584194605) (lf 7584194605)) (lf 3227987))) (node (node (node (lf 756683911430455428) (lf 116557896908816) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167038635) (lf 105014769844266) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510330785941) (lf 101165002326036) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 1044946171472969802) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520417976457) (lf 123156577386536) (lf 88520417976457) (lf 88520417976457)) (node (lf 91882494582086001678942224) (lf 990902981514461258) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709890978005) (lf 13288128548) (lf 123709890978005) (lf 123709890978005)) (lf 115457138689183988937637950)) (node (node (lf 14698373275) (lf 1835104) (lf 14698373275) (lf 14698373275)) (node (lf 1548349) (lf 8117333079141820743688) (lf 1548349) (lf 1548349)) (node (lf 7449927719) (lf 909828284765110320) (lf 7449927719) (lf 7449927719)) (lf 3309861)) (node (node (lf 1315106069726691365) (lf 9127583752) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 128657491845258) (lf 882782497342357516) (lf 128657491845258) (lf 128657491845258)) (node (lf 16040714415) (lf 12348915768) (lf 16040714415) (lf 16040714415)) (lf 3375457)))) (node (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 1035927981531660455) (lf 945860934504169484) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1071978770998051014) (lf 9002893890470824935436) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 8117459212916736180292) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 95667980976156) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 990896933328093234) (lf 33538393350181) (lf 33538393350181)) (node (lf 16577650887) (lf 127553281785876) (lf 16577650887) (lf 16577650887)) (lf 141303956185273)) (node (node (lf 7748434236364146507923) (lf 117659287601196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1044950575089516626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843423) (lf 107763280150566) (lf 1843423) (lf 1843423)) (lf 8657969249)) (node (node (lf 121506840682645) (lf 113262180548666) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 7453367386077380771848) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 13556596784) (lf 136905372803303) (lf 136905372803303)) (lf 3506487))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 12819005460) (lf 57727649128485) (lf 57727649128485)) (node (lf 120410819158163) (lf 9003001976861882023948) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028083) (lf 9002956971651933814852) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 8265096193911231774748) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12617883788) (lf 12819333180) (lf 12617883788) (lf 12617883788)) (node (lf 121510733439179) (lf 91266713174052) (lf 121510733439179) (lf 121510733439179)) (lf 16846250171)) (node (node (lf 450583) (lf 8855446056262632734764) (lf 450583) (lf 450583)) (node (lf 8120639543) (lf 8559919828922833928200) (lf 8120639543) (lf 8120639543)) (node (lf 942183) (lf 11408900138) (lf 942183) (lf 942183)) (lf 3293453)) (node (node (lf 221207) (lf 136354072559706) (lf 221207) (lf 221207)) (node (lf 56630687883271) (lf 8560280116893024223240) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 846774593728774194) (lf 7181262891) (lf 7181262891)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 94567664025616) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468488) (lf 127556167467044) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158293) (lf 846758097833033748) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 990900776921169990) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222791) (lf 113260972589096) (lf 11745222791) (lf 11745222791)) (node (lf 26941189365801) (lf 1098986074036666436) (lf 26941189365801) (lf 26941189365801)) (node (lf 8389369947) (lf 891813885987192868) (lf 8389369947) (lf 8389369947)) (lf 141304224719037)) (node (node (lf 1946378259) (lf 131953073193006) (lf 1946378259) (lf 1946378259)) (node (lf 138001394393267) (lf 74770012209160) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693637) (lf 909820590465564714) (lf 7315693637) (lf 7315693637)) (lf 3391773)) (node (node (lf 1318945) (lf 666607518017028104) (lf 1318945) (lf 1318945)) (node (lf 180326886850568) (lf 9395535884) (lf 180326886850568) (lf 180326886850568)) (node (lf 7584211047) (lf 8117450199120411656248) (lf 7584211047) (lf 7584211047)) (lf 3391829))) (node (node (node (lf 92368641532038) (lf 116557896908816) (lf 92368641532038) (lf 92368641532038)) (node (lf 837765199746654346) (lf 107764957872176) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14832803989) (lf 9002839851673342902292) (lf 14832803989) (lf 14832803989)) (node (lf 13872528070710259515448) (lf 134154512400466) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 87970662170764) (lf 8265096200508301541416) (lf 87970662170764) (lf 87970662170764)) (node (lf 1378133375436873746) (lf 14093639762) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 121510733455517) (lf 111057922768932) (lf 121510733455517) (lf 121510733455517)) (lf 2105567)) (node (node (lf 51129237020685) (lf 119860592590926) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 882780298319101960) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 1044936275599491120) (lf 15638257863) (lf 15638257863)) (lf 3227943)) (node (node (lf 1368103) (lf 1044940126038065160) (lf 1368103) (lf 1368103)) (node (lf 7315628107) (lf 1044912086343614476) (lf 7315628107) (lf 7315628107)) (node (lf 70926084186161) (lf 7453367414664683094076) (lf 70926084186161) (lf 70926084186161)) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 122604942622732) (lf 1384489) (lf 1384489)) (node (lf 8781650092016033906830) (lf 111060070252556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 7748542345840383574084) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296333) (lf 131951865233436) (lf 1946296333) (lf 1946296333)) (node (lf 59927477755949) (lf 860290895269298232) (lf 59927477755949) (lf 59927477755949)) (node (lf 16711868629) (lf 8560235087493820203028) (lf 16711868629) (lf 16711868629)) (lf 2056315)) (node (node (lf 5704491029) (lf 138550008840236) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669491) (lf 120959097733212) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 111061815083046) (lf 1843297) (lf 1843297)) (lf 17249018097)) (node (node (lf 103914386137229) (lf 131953878499386) (lf 103914386137229) (lf 103914386137229)) (node (lf 696389) (lf 882780301003620360) (lf 696389) (lf 696389)) (node (lf 132506789388457) (lf 14764703792) (lf 132506789388457) (lf 132506789388457)) (lf 3440955))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 990896931314827284) (lf 31339370061833) (lf 31339370061833)) (node (lf 133605092909203) (lf 81367081975828) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 1044942872938086468) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 774704907479523460) (lf 9150593952646429409308) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 61026184060967) (lf 105015977803836) (lf 61026184060967) (lf 61026184060967)) (node (lf 138003407855819) (lf 11408850980) (lf 138003407855819) (lf 138003407855819)) (lf 70926889558125)) (node (node (lf 12282159251) (lf 1425454) (lf 12282159251) (lf 12282159251)) (node (lf 136351858475176) (lf 666607514862911496) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925349) (lf 7453313361573549899818) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 1319067) (lf 138553498501216) (lf 1319067) (lf 1319067)) (node (lf 126458200178887) (lf 1098953083654602760) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846250155) (lf 115460666966066) (lf 16846250155) (lf 16846250155)) (lf 3359055))) (node (node (node (lf 2751537159) (lf 8855211853688846254096) (lf 2751537159) (lf 2751537159)) (node (lf 32438747488267) (lf 882810541734133802) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135043605) (lf 945837291111579668) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 120959835799626) (lf 16712130803) (lf 16712130803))) (node (node (lf 1187857) (lf 123156577386536) (lf 1187857) (lf 1187857)) (node (lf 62125695688745) (lf 14966898758) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057749) (lf 12616957988) (lf 68725987057749) (lf 68725987057749)) (lf 1153060609606975676)) (node (node (lf 10537361555) (lf 116560447045686) (lf 10537361555) (lf 10537361555)) (node (lf 138001260109995) (lf 990866690986508296) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 990885383758381098) (lf 6778560549) (lf 6778560549)) (lf 3522845)) (node (node (lf 270353) (lf 860280996443275272) (lf 270353) (lf 270353)) (node (lf 7181393995) (lf 1098955282677268492) (lf 7181393995) (lf 7181393995)) (node (lf 16175194347) (lf 108863999754296) (lf 16175194347) (lf 16175194347)) (lf 3490135))) (node (node (node (lf 5033271307) (lf 138548129792016) (lf 5033271307) (lf 5033271307)) (node (lf 1053944579064422538) (lf 1826864) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 134705007206597) (lf 107762072190996) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130805) (lf 15570141288) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422724115) (lf 9298140890235679752232) (lf 3422724115) (lf 3422724115)) (node (lf 133603213631667) (lf 14967079004) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218653) (lf 884772) (lf 139103322218653) (lf 139103322218653)) (lf 2056383)) (node (node (lf 85837127663781805736280084) (lf 131955623329876) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 74774038839304) (lf 139100906021037) (lf 139100906021037)) (node (lf 16577781959) (lf 12616958000) (lf 16577781959) (lf 16577781959)) (lf 3309867)) (node (node (lf 10846928735012546469894) (lf 1098983321566609416) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 6241689613) (lf 801717706734059532) (lf 6241689613) (lf 6241689613)) (node (lf 140753663541480) (lf 108864268189756) (lf 140753663541480) (lf 140753663541480)) (lf 3228003))))) (node (node (node (node (node (lf 155659) (lf 3342701) (lf 155659) (lf 155659)) (node (lf 96218610196615) (lf 860288693293219852) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 828739304498331660) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 120958896275516) (lf 1990771) (lf 1990771))) (node (node (lf 11476770955) (lf 92369446043676) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416811) (lf 860290894866645042) (lf 59926672416811) (lf 59926672416811)) (node (lf 1761367) (lf 108861583835156) (lf 1761367) (lf 1761367)) (node (lf 141303956283625) (lf 9003002015344788996178) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12013707411) (lf 95669054717996) (lf 12013707411) (lf 12013707411)) (node (lf 133053122240658) (lf 1564780) (lf 133053122240658) (lf 133053122240658)) (node (lf 1135030266232520860) (lf 127550597431332) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445859000902036996286)) (node (node (lf 103914386186389) (lf 138553498501216) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198940) (lf 101164197019656) (lf 138551150198940) (lf 138551150198940)) (node (lf 7584161895) (lf 13153894448) (lf 7584161895) (lf 7584161895)) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 105013292957716) (lf 31339370061863) (lf 31339370061863)) (node (lf 12470512451469814947858) (lf 120955675049996) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 68727597867093) (lf 120959433146436) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 95117487743115) (lf 117658213859356) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723149) (lf 14966784056) (lf 59927477723149) (lf 59927477723149)) (node (lf 16644751572) (lf 1044916484659019796) (lf 16644751572) (lf 16644751572)) (lf 16980599027)) (node (node (lf 954848892909928580) (lf 117659287601196) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 5460866824533992112136) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922144) (lf 8117513239619590307878) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3219847)) (node (node (lf 8117288054694580748428) (lf 123159530176596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15302434948) (lf 115457848393736) (lf 15302434948) (lf 15302434948)) (node (lf 1080992019110461608) (lf 1098993765584617520) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3547567))) (node (node (node (lf 10134560903) (lf 9297861653864642740240) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 12818186276) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089990970954113170) (lf 1044916484390027284) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 1135043461982863572) (lf 115462009143366) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5301985295) (lf 8855211866882985787432) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971431) (lf 13154115652) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956382669815962) (lf 107756703318052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852675792889672658288700)) (node (node (lf 963870385950048390) (lf 100067235512366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064487979) (lf 81372987424776) (lf 33539064487979) (lf 33539064487979)) (node (lf 133056612319460) (lf 107763548586026) (lf 133056612319460) (lf 133056612319460)) (lf 3293461)) (node (node (lf 1269903) (lf 9298167936022699835476) (lf 1269903) (lf 1269903)) (node (lf 7047012421) (lf 8117234002149041668108) (lf 7047012421) (lf 7047012421)) (node (lf 68726792478765) (lf 990889781804892210) (lf 68726792478765) (lf 68726792478765)) (lf 3539279))) (node (node (node (lf 335881) (lf 100065222246416) (lf 335881) (lf 335881)) (node (lf 96218878664843) (lf 945860936517435434) (lf 96218878664843) (lf 96218878664843)) (node (lf 14295916693) (lf 97866467393556) (lf 14295916693) (lf 14295916693)) (node (lf 16577880247) (lf 945866979670638666) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035244966473436872712) (lf 116559507521576) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 62125695639569) (lf 1098987173548294214) (lf 62125695639569) (lf 62125695639569)) (node (lf 8389369941) (lf 990899676335603748) (lf 8389369941) (lf 8389369941)) (lf 1007735)) (node (node (lf 14698111123) (lf 1736788) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 747672312182259720) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 846777889042399280) (lf 1892455) (lf 1892455)) (lf 3195173)) (node (node (lf 15100813457) (lf 891817738707189768) (lf 15100813457) (lf 15100813457)) (node (lf 128657491869899) (lf 765688909715030028) (lf 128657491869899) (lf 128657491869899)) (node (lf 16040943791) (lf 115461069619256) (lf 16040943791) (lf 16040943791)) (lf 3490139)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 100617059360903) (lf 891817738975625228) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 107761535320076) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 990895279363031100) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 94568469331996) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 12819251250) (lf 33538124898317) (lf 33538124898317)) (node (lf 14430134471) (lf 909808495837659156) (lf 14430134471) (lf 14430134471)) (node (lf 136905641238713) (lf 1098999263142969436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12013756563) (lf 1409068) (lf 12013756563) (lf 12013756563)) (node (lf 31339772796967) (lf 16375513183) (lf 31339772796967) (lf 31339772796967)) (node (lf 778331) (lf 101166210285606) (lf 778331) (lf 778331)) (lf 8658067553)) (node (node (lf 121508719730843) (lf 136351656640566) (lf 121508719730843) (lf 121508719730843)) (node (lf 516155) (lf 9002839845076273135624) (lf 516155) (lf 516155)) (node (lf 7584161833) (lf 1098986069003108400) (lf 7584161833) (lf 7584161833)) (lf 3277107))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 882810540257738772) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092925651) (lf 945832894810177548) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724918087124272316500) (lf 8117513256112264724548) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611226252) (lf 105015709368376) (lf 11611226252) (lf 11611226252)) (node (lf 51133398278219) (lf 11140382756) (lf 51133398278219) (lf 51133398278219)) (lf 16846315739)) (node (node (lf 116558702747780) (lf 136350985551916) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076653868811560468630) (lf 7453115184498247565320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 828755793683021866) (lf 843877) (lf 843877)) (lf 3326211)) (node (node (lf 8117414157133615890572) (lf 136353804124246) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5839118407) (lf 134149546344456) (lf 5839118407) (lf 5839118407)) (node (lf 1925227) (lf 127550597431344) (lf 1925227) (lf 1925227)) (lf 3457353))) (node (node (node (lf 13355835527) (lf 7822176171160722800656) (lf 13355835527) (lf 13355835527)) (node (lf 101166412513416) (lf 1564708) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995624981) (lf 93468420816916) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023543) (lf 134153707094086) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 100066832859176) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260774) (lf 1044942878508122180) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057755) (lf 7248150564) (lf 68725987057755) (lf 68725987057755)) (lf 139105067245757)) (node (node (lf 1261038684136980488) (lf 117659421818926) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 94905178124558541550600218) (lf 9002677715489687502856) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 8117459198623085019178) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 1564823) (lf 107764958093380) (lf 1564823) (lf 1564823)) (node (lf 180326886850628) (lf 828739301008506892) (lf 180326886850628) (lf 180326886850628)) (node (lf 8389500973) (lf 7453367412465659838520) (lf 8389500973) (lf 8389500973)) (lf 3277139))) (node (node (node (lf 79174032212100) (lf 119856431841296) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649227) (lf 1098983323848310826) (lf 102816082649227) (lf 102816082649227)) (node (lf 117112149942421) (lf 7748461254658811691028) (lf 117112149942421) (lf 117112149942421)) (node (lf 9150697582724241866934) (lf 120960372670546) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 720655664502898824) (lf 131952670539816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11216124826914660876304) (lf 111063493083210) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 139103322218715) (lf 108858899480612) (lf 139103322218715) (lf 139103322218715)) (lf 2105595)) (node (node (lf 8043618171440365453450) (lf 1966192) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 33539064438813) (lf 765686710691774472) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 12348489776) (lf 6912794663) (lf 6912794663)) (lf 3326245)) (node (node (lf 10773348923201055662084) (lf 14966390792) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 6241738821) (lf 909804095509233676) (lf 6241738821) (lf 6241738821)) (node (lf 8855513644349823500462) (lf 134152767569976) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)))) (node (node (node (node (lf 80273610948740) (lf 3178869) (lf 80273610948740) (lf 80273610948740)) (node (lf 1035923583082487942) (lf 990896930777956364) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 999912930287337614) (lf 108861046964236) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 891820485607211076) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 1277980) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055082509) (lf 1044940128856637490) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036119) (lf 9932996628) (lf 14430036119) (lf 14430036119)) (lf 17249018041)) (node (node (lf 1220629) (lf 119858310889516) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1098993770618060882) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827035) (lf 8117450189224807006246) (lf 1827035) (lf 1827035)) (lf 17249050873)) (node (node (lf 103914654638221) (lf 116560715481146) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 107761266884616) (lf 1564855) (lf 1564855)) (node (lf 132506789404841) (lf 990902974870536240) (lf 132506789404841) (lf 132506789404841)) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 9932890132) (lf 31338833158153) (lf 31338833158153)) (node (lf 133604958691475) (lf 1044912086612508684) (lf 133604958691475) (lf 133604958691475)) (node (lf 136905641320661) (lf 8560280149878373056580) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 774698310208405636) (lf 9298113862040845713436) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1433647) (lf 12617244732) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 93461709930532) (lf 121510733439131) (lf 121510733439131)) (lf 16846119099)) (node (node (lf 712727) (lf 9298167914032467279916) (lf 712727) (lf 712727)) (node (lf 8120639529) (lf 630578721870413832) (lf 8120639529) (lf 8120639529)) (node (lf 942187) (lf 1044928579018031146) (lf 942187) (lf 942187)) (lf 3375377)) (node (node (lf 221199) (lf 138553095848026) (lf 221199) (lf 221199)) (node (lf 12027736550504854511622) (lf 990866692060708872) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16040943819) (lf 107764085456946) (lf 16040943819) (lf 16040943819)) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 6715389541134645952528) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127555698237576) (lf 12819152934) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327672045637) (lf 882786895388868628) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896951) (lf 9003002008747719229510) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706439) (lf 116559507521576) (lf 13892706439) (lf 13892706439)) (node (lf 26941189365777) (lf 909835989198389318) (lf 26941189365777) (lf 26941189365777)) (node (lf 6241869853) (lf 12348489764) (lf 6241869853) (lf 6241869853)) (lf 141304224522429)) (node (node (lf 3959660571) (lf 136351119769646) (lf 3959660571) (lf 3959660571)) (node (lf 103916399583387) (lf 828737101985251336) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693605) (lf 120957688315946) (lf 7315693605) (lf 7315693605)) (lf 3440925)) (node (node (lf 270365) (lf 105012487553032) (lf 270365) (lf 270365)) (node (lf 180326886834184) (lf 990868890009763852) (lf 180326886834184) (lf 180326886834184)) (node (lf 7584211023) (lf 8560172056890246201400) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 92368641532036) (lf 123154966773776) (lf 92368641532036) (lf 92368641532036)) (node (lf 1053944579064430763) (lf 111063492804656) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16443416773) (lf 103364025614356) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259417144) (lf 127558113624156) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 87970662170760) (lf 9298113868637915480104) (lf 87970662170760) (lf 87970662170760)) (node (lf 1378164161762451474) (lf 14966997074) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 139103053766813) (lf 14093533220) (lf 139103053766813) (lf 139103053766813)) (lf 2105535)) (node (node (lf 51131384569877) (lf 131955220676686) (lf 51131384569877) (lf 51131384569877)) (node (lf 1423205656064114732) (lf 9127198728) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15638257831) (lf 101162317971504) (lf 15638257831) (lf 15638257831)) (lf 3506473)) (node (node (lf 30239724216359) (lf 1044909887320743944) (lf 30239724216359) (lf 30239724216359)) (node (lf 6241738765) (lf 76973062094860) (lf 6241738765) (lf 6241738765)) (node (lf 13577380161132323242088) (lf 107764756545596) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 1098983321835044876) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728595) (lf 8117477196528920117260) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 8117477227315245695044) (lf 16309182643) (lf 16309182643))) (node (node (lf 3020038157) (lf 138548935098396) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416781) (lf 882810542673657912) (lf 59926672416781) (lf 59926672416781)) (node (lf 16711950551) (lf 9002956945263654748180) (lf 16711950551) (lf 16711950551)) (lf 8389615723)) (node (node (lf 10182981046450943836164) (lf 100067101294636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 1098999268176199772) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585337444088922204) (lf 120957419880486) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 17249018081)) (node (node (lf 121506572181645) (lf 136351925076026) (lf 121506572181645) (lf 121506572181645)) (node (lf 565253) (lf 9002893888271801679880) (lf 565253) (lf 565253)) (node (lf 136904835899561) (lf 15570108464) (lf 136904835899561) (lf 136904835899561)) (lf 3506491))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 57728186064937) (lf 1044940126843371540) (lf 57728186064937) (lf 57728186064937)) (node (lf 1089990970954121427) (lf 882786895388770324) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 136905641205973) (lf 9003056050843736145988) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1171471) (lf 9298167905236374257692) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 1098983325056270396) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003407855771) (lf 990885382684229668) (lf 138003407855771) (lf 138003407855771)) (lf 68727329366109)) (node (node (lf 14429642899) (lf 113261375242286) (lf 14429642899) (lf 14429642899)) (node (lf 16644513974) (lf 6567707497755597504520) (lf 16644513974) (lf 16644513974)) (node (lf 1990885) (lf 101166478721066) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 1319063) (lf 136355548954736) (lf 1319063) (lf 1319063)) (node (lf 117661570228358) (lf 666609713080860684) (lf 117661570228358) (lf 117661570228358)) (node (lf 15772246187) (lf 120958225186866) (lf 15772246187) (lf 15772246187)) (lf 3408207))) (node (node (node (lf 73735) (lf 9150359758868735950864) (lf 73735) (lf 73735)) (node (lf 10994736881380318609451) (lf 891817740988891178) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 12544308438262509764628) (lf 990873288056373268) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130791) (lf 127556905664586) (lf 16712130791) (lf 16712130791))) (node (node (lf 26939175837705) (lf 131952670539816) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695688721) (lf 945864786217418822) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555767837) (lf 103361341259812) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345000124)) (node (node (lf 10537361547) (lf 1523770) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109979) (lf 1044909887320260616) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 1044928579286925354) (lf 16443580645) (lf 16443580645)) (lf 3359007)) (node (node (lf 794657) (lf 860285394489851912) (lf 794657) (lf 794657)) (node (lf 6107521035) (lf 91268860657676) (lf 6107521035) (lf 6107521035)) (node (lf 16175194343) (lf 891813888537444408) (lf 16175194343) (lf 16175194343)) (lf 3539287))) (node (node (node (lf 5033287691) (lf 8265123208911926280208) (lf 5033287691) (lf 5033287691)) (node (lf 1417261) (lf 115461539381296) (lf 1417261) (lf 1417261)) (node (lf 121510330671253) (lf 7748515297854340235284) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775554745) (lf 134155988795496) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 8855446054063609479208) (lf 5570207763) (lf 5570207763)) (node (lf 133602945163411) (lf 15570108479) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053717661) (lf 16375513124) (lf 139103053717661) (lf 139103053717661)) (lf 2023663)) (node (node (lf 85837127663781805736280076) (lf 138552693194836) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 6789203534629336137736) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 990895278289027120) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 10847144912193109426215) (lf 860268902083624972) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 7315431437) (lf 7231952416195958210572) (lf 7315431437) (lf 7315431437)) (node (lf 16175186152) (lf 111063291478076) (lf 16175186152) (lf 16175186152)) (lf 3260771))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3285391) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 127005338443943) (lf 860290892316508172) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920488879339946054) (lf 103363488743436) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679251) (lf 127555966140476) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624254603) (lf 8264898035527627112476) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898341) (lf 882810542271004722) (lf 33538124898341) (lf 33538124898341)) (node (lf 12617996332616565440534) (lf 8117459186528457113620) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249018101) (lf 9003056058540317540434) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161191059) (lf 95669054717996) (lf 14161191059) (lf 14161191059)) (node (lf 133053390676114) (lf 884831) (lf 133053390676114) (lf 133053390676114)) (node (lf 1135028616763703452) (lf 134148204101668) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2105473)) (node (node (lf 121506572230805) (lf 138554572243056) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135011022429847708) (lf 7748461248061741924360) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 66527500754985) (lf 945863679390810160) (lf 66527500754985) (lf 66527500754985)) (lf 3260721))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 860285395295158292) (lf 26940786663433) (lf 26940786663433)) (node (lf 12470512453668838203410) (lf 127552744914956) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 112434676557187077582389332) (lf 127556503011396) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 95118293049483) (lf 119857237147676) (lf 95118293049483) (lf 95118293049483)) (node (lf 103915460059277) (lf 945860937456959544) (lf 103915460059277) (lf 103915460059277)) (node (lf 16644833494) (lf 9003056024455457079316) (lf 16644833494) (lf 16644833494)) (lf 16980599019)) (node (node (lf 116558702747794) (lf 119858310889516) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651925158) (lf 630578717038575624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821469) (lf 8560280133385698639910) (lf 17248821469) (lf 17248821469)) (lf 3260675)) (node (node (lf 8117414157133615939732) (lf 131955623329876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125358554259588) (lf 120955406614536) (lf 125358554259588) (lf 125358554259588)) (node (lf 1117020816129425576) (lf 1044956066809086000) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3211591))) (node (node (node (lf 11208302727) (lf 6346436645261274316816) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 107764957872164) (lf 128105521160359) (lf 128105521160359)) (node (lf 1744981) (lf 81371108507668) (lf 1744981) (lf 1744981)) (node (lf 1117027414004498644) (lf 120959567364166) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 9731956875) (lf 9297933724652820332584) (lf 9731956875) (lf 9731956875)) (node (lf 131403384971407) (lf 14966882372) (lf 131403384971407) (lf 131403384971407)) (node (lf 1810525) (lf 393252) (lf 1810525) (lf 1810525)) (lf 114852675792889672121417788)) (node (node (lf 1543675913) (lf 9297996778346138517550) (lf 1543675913) (lf 1543675913)) (node (lf 32439015923739) (lf 7748299118475156291592) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 8117450191423830261802) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 1564827) (lf 9298276025712291807322) (lf 1564827) (lf 1564827)) (node (lf 4765294601) (lf 666609717912698892) (lf 4765294601) (lf 4765294601)) (node (lf 8389533805) (lf 7231970454783723536440) (lf 8389533805) (lf 8389533805)) (lf 3162451))) (node (node (node (lf 92918464454791) (lf 1179664) (lf 92918464454791) (lf 92918464454791)) (node (lf 129204361732267) (lf 990896932791222314) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510330785989) (lf 7231952420594004721684) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781975) (lf 990902975944425546) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035244966473436856328) (lf 117659019165736) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 11215841098488869093392) (lf 13556768842) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6241820701) (lf 1044942872669356068) (lf 6241820701) (lf 6241820701)) (lf 1007727)) (node (node (lf 12550627467) (lf 1753174) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 765686706665242632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274567) (lf 882806686598234160) (lf 7047274567) (lf 7047274567)) (lf 3227941)) (node (node (lf 123156108116112) (lf 909832137216704520) (lf 123156108116112) (lf 123156108116112)) (node (lf 119860593516682) (lf 828739301008605196) (lf 119860593516682) (lf 119860593516682)) (node (lf 16040911055) (lf 120958627840056) (lf 16040911055) (lf 16040911055)) (lf 3539291)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 909832137485139980) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 8117450174931155845132) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 1044938474891575356) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624369291) (lf 8264916049926136627228) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723179) (lf 11946156082) (lf 59927477723179) (lf 59927477723179)) (node (lf 16577650899) (lf 115458653700116) (lf 16577650899) (lf 16577650899)) (lf 16712114361)) (node (node (lf 14161240211) (lf 113261241024556) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 16376389748) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 8560118003799113007142) (lf 778327) (lf 778327)) (lf 8658034801)) (node (node (lf 88521223348365) (lf 138550679928886) (lf 88521223348365) (lf 88521223348365)) (node (lf 516151) (lf 103363220307976) (lf 516151) (lf 516151)) (node (lf 8121032745) (lf 13288128560) (lf 8121032745) (lf 8121032745)) (lf 3326259))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 891817739512496148) (lf 31339370061861) (lf 31339370061861)) (node (lf 118211795902611) (lf 8560280119092047478796) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936101522781798484) (lf 8560235113882099269700) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (node (lf 103365704237196) (lf 1098983324787834936) (lf 103365704237196) (lf 103365704237196)) (node (lf 104576584825608357357961242) (lf 990883183660941348) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846315707)) (node (node (lf 188435) (lf 138550008840236) (lf 188435) (lf 188435)) (node (lf 1515577) (lf 76974940848136) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 846770192460939306) (lf 942181) (lf 942181)) (lf 3178765)) (node (node (lf 270363) (lf 138552827412566) (lf 270363) (lf 270363)) (node (lf 6912860231) (lf 8117513223126915891208) (lf 6912860231) (lf 6912860231)) (node (lf 7315742795) (lf 134148204101680) (lf 7315742795) (lf 7315742795)) (lf 3490121))) (node (node (node (lf 11208417415) (lf 8855193839290336739344) (lf 11208417415) (lf 11208417415)) (node (lf 127555698237606) (lf 778276) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327135158341) (lf 765693307761541140) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121147495) (lf 8117513257211776352326) (lf 8121147495) (lf 8121147495))) (node (node (lf 11745222795) (lf 102265856147496) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664260750) (lf 107764958199876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53332555816989) (lf 134148203610148) (lf 53332555816989) (lf 53332555816989)) (lf 139105067049149)) (node (node (lf 1261038684136964104) (lf 119858445107246) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 103916399648939) (lf 747672307484622856) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258149) (lf 891806191956049962) (lf 7047258149) (lf 7047258149)) (lf 3522841)) (node (node (lf 1564815) (lf 127556167467103) (lf 1564815) (lf 1564815)) (node (lf 180324605132808) (lf 846753699786424332) (lf 180324605132808) (lf 180324605132808)) (node (lf 110016824881924623630630956) (lf 107764488110136) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3293523))) (node (node (node (lf 756683911430455428) (lf 131951059927056) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 105015708942384) (lf 129205167055019) (lf 129205167055019)) (node (lf 14832804037) (lf 8117396136133673811988) (lf 14832804037) (lf 14832804037)) (node (lf 2039929) (lf 127557442535506) (lf 2039929) (lf 2039929))) (node (node (lf 720655664502898824) (lf 136350717116456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466419) (lf 1098989372571549770) (lf 1466419) (lf 1466419)) (node (lf 123709890977949) (lf 13556596772) (lf 123709890977949) (lf 123709890977949)) (lf 2105591)) (node (node (lf 1286173) (lf 2031736) (lf 1286173) (lf 1286173)) (node (lf 68723570860077) (lf 828737101985349640) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040927463) (lf 945857082320945200) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 1315106069458231300) (lf 945860934235734024) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 7315480645) (lf 9395634188) (lf 7315480645) (lf 7315480645)) (node (lf 1974385) (lf 9002956965054864048184) (lf 1974385) (lf 1974385)) (lf 3440993)))) (node (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 1035927981128999046) (lf 1044940126306500620) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1071978770998050958) (lf 8117459182130410602508) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 9002902928456405270596) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946263563) (lf 119857237147676) (lf 1946263563) (lf 1946263563)) (node (lf 59926672416805) (lf 105015306715186) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798001593970114710) (lf 134150351650836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712016057)) (node (node (lf 1946329107) (lf 123156845821996) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957927) (lf 1044956072647655516) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 882796793678037030) (lf 1827031) (lf 1827031)) (lf 17249050865)) (node (node (lf 121506840682637) (lf 119859250413626) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 7748515291257270468616) (lf 1564847) (lf 1564847)) (node (lf 136904835915945) (lf 111057922768944) (lf 136904835915945) (lf 136904835915945)) (lf 3359035))) (node (node (node (lf 882786900221427845) (lf 3359103) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 57728185999397) (lf 14966489108) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361377491) (lf 1098955282677858316) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 990899677409542212) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 774704907479523466) (lf 8265123215508996046876) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941189349415) (lf 945860937725395004) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139083) (lf 828755793682972708) (lf 138003542139083) (lf 138003542139083)) (lf 9298289549712696230074)) (node (node (lf 3691175955) (lf 100067235512366) (lf 3691175955) (lf 3691175955)) (node (lf 136901614297257) (lf 666607514057605128) (lf 136901614297257) (lf 136901614297257)) (node (lf 1594336947366314084) (lf 93465736511530) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408145)) (node (node (lf 188431) (lf 131956428636256) (lf 188431) (lf 188431)) (node (lf 118211393151111) (lf 9003001974662858768392) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943787) (lf 7748515314347014651954) (lf 16040943787) (lf 16040943787)) (lf 3391821))) (node (node (node (lf 1122313) (lf 94567664025616) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 11140849702) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 891794094777827348) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 1044943972449714246) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 117659019165736) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688749) (lf 13289119814) (lf 62125695688749) (lf 62125695688749)) (node (lf 68725718605853) (lf 1044936275599491108) (lf 68725718605853) (lf 68725718605853)) (lf 139104664395965)) (node (node (lf 6107144219) (lf 138550143057966) (lf 6107144219) (lf 6107144219)) (node (lf 138001394393259) (lf 882780298319003656) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564549) (lf 127554758180906) (lf 7852564549) (lf 7852564549)) (lf 3473693)) (node (node (lf 2214830097) (lf 74773166325768) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 1044912086343516172) (lf 1663051) (lf 1663051)) (node (lf 7584210991) (lf 882806689282687032) (lf 7584210991) (lf 7584210991)) (lf 3424599))) (node (node (node (lf 1138699) (lf 131951059927056) (lf 1138699) (lf 1138699)) (node (lf 1053937981860438154) (lf 1564720) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14295802005) (lf 8117414150532183326740) (lf 14295802005) (lf 14295802005)) (node (lf 13872528070710125199416) (lf 14764834908) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 87970662154376) (lf 8265123222106065813544) (lf 87970662154376) (lf 87970662154376)) (node (lf 1378164162030886930) (lf 14765514844) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 139103322218709) (lf 14764703780) (lf 139103322218709) (lf 139103322218709)) (lf 2056439)) (node (node (lf 51131384569869) (lf 119860995244116) (lf 51131384569869) (lf 51131384569869)) (node (lf 1423205656064000028) (lf 990866690986606600) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 16040911047) (lf 1098979471933243440) (lf 16040911047) (lf 16040911047)) (lf 3162411)) (node (node (lf 30239724199943) (lf 105012488142856) (lf 30239724199943) (lf 30239724199943)) (node (lf 7315480589) (lf 1098955282677366796) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323242032) (lf 8117450201319434911804) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3539297)))) (node (node (node (node (lf 1409392645) (lf 3375481) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 105013292859412) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033618231379) (lf 8560199054298754662412) (lf 50033618231379) (lf 50033618231379)) (node (lf 9224480056519836713138) (lf 909834884116725828) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3020136461) (lf 100066027552796) (lf 3020136461) (lf 3020136461)) (node (lf 33538124849165) (lf 891817741928415288) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711950549) (lf 8560280123490093989908) (lf 16711950549) (lf 16711950549)) (lf 8389615707)) (node (node (lf 117108525670547) (lf 8043600165833586163756) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669479) (lf 127556167499880) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457348640) (lf 127554489745446) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 17248952545)) (node (node (lf 121508719730837) (lf 123159127523406) (lf 121508719730837) (lf 121508719730837)) (node (lf 125908377182341) (lf 108860778528776) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803241) (lf 884784) (lf 136905372803241) (lf 136905372803241)) (lf 3522875))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 57727649128457) (lf 105013293449236) (lf 57727649128457) (lf 57727649128457)) (node (lf 981902380739747986) (lf 9932406804) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 139104664461525) (lf 1098986069003436100) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1140973575) (lf 94569274638376) (lf 1140973575) (lf 1140973575)) (node (lf 91277957943850287122169870) (lf 891820491177246788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8191345281055680184474) (lf 93465736462372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727329366077)) (node (node (lf 12282159239) (lf 116559910174766) (lf 12282159239) (lf 12282159239)) (node (lf 136351858475176) (lf 6936642379230459625480) (lf 136351858475176) (lf 136351858475176)) (node (lf 1925351) (lf 828755797172748330) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 1319055) (lf 138554572243056) (lf 1319055) (lf 1319055)) (node (lf 126457663250566) (lf 666609713886167052) (lf 126457663250566) (lf 126457663250566)) (node (lf 1126030764498567338) (lf 127555295051826) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3440975))) (node (node (node (lf 2751602697) (lf 9297933711458680799248) (lf 2751602697) (lf 2751602697)) (node (lf 10994736874783114616842) (lf 909832139498405930) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 14832804051) (lf 1044916484390125588) (lf 14832804051) (lf 14832804051)) (node (lf 16712130775) (lf 13556875338) (lf 16712130775) (lf 16712130775))) (node (node (lf 10035172900632860393480) (lf 100066832859176) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 26941055115281) (lf 990900782491205702) (lf 26941055115281) (lf 26941055115281)) (node (lf 8389402717) (lf 909834881834975268) (lf 8389402717) (lf 8389402717)) (lf 1153060609606779068)) (node (node (lf 12550643867) (lf 116560715481146) (lf 12550643867) (lf 12550643867)) (node (lf 138001260044443) (lf 74774038741000) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 846774590507466800) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 6509830161) (lf 860288693024784392) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519692063694858) (lf 765688905688498188) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194319) (lf 9002902921859335503928) (lf 16175194319) (lf 16175194319)) (lf 3359067))) (node (node (node (lf 5033517067) (lf 9298140877041540218896) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131685) (lf 120959097602096) (lf 26941055131685) (lf 26941055131685)) (node (lf 134705007206549) (lf 8117450179329202356244) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130793) (lf 16375513196) (lf 16712130793) (lf 16712130793))) (node (node (lf 5570453523) (lf 9298167911833444024360) (lf 5570453523) (lf 5570453523)) (node (lf 133603213598867) (lf 15570821224) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135030266232520916) (lf 990907372917112868) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2023615)) (node (node (lf 85837127663780156267462668) (lf 123159932829786) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 139100905906333) (lf 97865662087176) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503777959) (lf 103361341259824) (lf 15503777959) (lf 15503777959)) (lf 3408175)) (node (node (lf 10847144907794660253702) (lf 860280996711710732) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 7315628045) (lf 7453313345080875483148) (lf 7315628045) (lf 7315628045)) (node (lf 17181843694) (lf 8117477222917199183932) (lf 17181843694) (lf 17181843694)) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p32275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x130225fc515097d130e28a84c28a57144c2954ee7872a3b9a7dec0331d753ae601a8eb89f7703d402582149f731fbc3a5c8230e953ede083812a9f6b150432147db8fea1f6a7d9c04b03a13ec62f085fa9f5f11cc0934fad8e8a20627d5c705059207427d4c0530afe0f0a7d3c0d3019e00527d2cc5d1afa05c45f84e9782ce3a5a7d1c2df05c221da7d0c39701963b327cfc4531c5938be22d84531c5d3e7606381d082f71c4426e8f9303b21fdc0bd875b8f4a1d6a20fc1590d46107c2574ce38d560d8a620cc4119c630f42268ce48a4b142c2924f9b805e0e9a7ccc5750b4d3e5e2ee85db0a893e563f78821904620827c9c50b03b213742904f91866a0ccc46f4e85994638e42288e849f1f1bbc37b86d89f1718747c54f8d8e2e1b6a6d2cd8d18c611446d24f8b822211027c4c5bd0a890d961c983649f0f23bc198898c9f0b041c2214f838a2e144c2514f8186120054136816706cd3dfe37886de9efb011c10b4f7b8afa15e43824cff85ba2552621c6ab06c9310667f8c410892310a67fc45708a233fa789c7171e253de601680709eef0cac09f80709eeb15cc1df4f738aea084a160c0c105810d9e1c983669ee30e4c35583668353057c0d44f6f8b7a024413c4f6d83c202b407942d1872e0b42397c0790b6202843978c1c9ed70a3c5fa4f69859a30862f485e50a89307603c82609817302c60e8c0f07de30c260ecc0b183a0fb46084c1d87e6302e6108c1d07f2302a397c7770e5d3d9e4ac833312dd3d961c9860f0c260da2753c3f507e238da3a2c7e90e891fee34783408efb1b5c3bcc4710c891d1e3d187468e770fe41fd8b348d371a6c22c844d17611a6e5d78453176d19562bf8ea6826f077c389850b0bae0e4406083430fd61fc441c880f0eba1df441b873b101a0afc16080e301ca17dc2fc82570ad200f403c80190b621524130877b0ef21fa440e872b0ff61dcc0038537040204dc32a81b90dd6054434d8366857f175c1c882dd01820afa7b1c0cb01e5148e28587130a451b8e05680a70dc6012c00a4f618eee1d8a7afcf450e2a1c12349c1e51e851a0634086930e091e2603f825e81ef20a43c440f181ee06fc0784f5d85b6218a7adcf5b1c52155c73f4f5b8aa2154c7154f5982221112189c38f06253d5e02680d707853d5618b8ea69ea7005475582fd06513d4604383e69e9f05840ae83e69e9b145c756801502b607427a5c8390ef903be0e081cf01dd3d26285852302f23d1e3f6875390621d4a7a2c6a70d4a15127a1c0cb01e93d066638d0904422dd205dc5b50bd902de05b800b01753cfe04383e89e7b367c1f78d929e573ce47148f2b1c313ce679c8f3b87e20fbc6144f399cbe0ff460d4f378b720f9435685449e6b2e54799cbab07de2e82798c1b501c53cbe35484f50dbd3cb60ab84b09e570fdc1f78c0c9e53175c16d85f8882f146406b84169e4f021c1f54f258d5a10c42604f2389ea0dfc3704f219e4238a41fd8c289e430fe41ff8c0c9e3f34841fe8bdc9e3b309473b83fd1c493c6e06580f08fe71fd43f94f1980623afc00a4f178d4605641a54f1587261acc789c5db0e093c4628a83930d6a1c12787c03507493c3630e8111060906b630685450cba191a0d5c1ab037606b2785c45b01f60472784c54f03dd3c1e046853f04f6058c00a4f058bc217fa781c2a103e13c060b785069dff068405c4efd8e2e1b6277dc27d01711d263ea88390e913be611c81ec9def08cc13f81ec9deb14e41df4ef38d7a11643174ef180420a8c0f84eef86aa0742401c81d10053bb60ca80eb01613bae0ca818903a13ba635f862e9dcf19ac0a183289dcb002c1d24ee38c361ad41834ee188a603f408e4edf8ab207c276ec11d1db71da43a1c8070e853b6633c86850e093b5e09a8651029a3b5633a874d0fea209a769c479024d3b462ef85fe9d9f06fc0de82d10dfa0caa766c5e105a13b2e1c781330ca60c5433a87911072207a096c6a90981049e096800d024d01d604280b080e701d400480729d931684763c67f0d221c12762c575048e0c74761c04f042d180e75f81228bfb17f437886029d8316f404883e89d7f040c08081d0882f17ac20b42cf872e0b3a749c5190bd6106a65ec28f19791b8e0c1818f014e07440808e928dc31b8437686e29d2702cc00a8183031e3a4a400c3f31b051f3628c84168f6720a43d947b98eae203c3dc477790521dda394c7290f991c9639288008f1b1ca43c647a78e4a1e9a3c5c47707451dc63b8882b0f153af641587709d73158475c4ebb8abe0e9275cc481074d0b2e1cb82ca9d6f11dc1d34eb597a2157c5eb476f90521dba759c10708ca04aa758c7f11d5f203c39d4ead827a050400a4eab827e04ec00a4ea98d5205842604ea780a6085a416c797107220b2752c1050609192e033806900291916325853d0c89341e5f28bdf054634da5f2c297052a09fc5f24bdb9a0e333c14e8bda97ef0a8c14b8bf69d470fe45d34ea1820a3a7e30983049d3b06f40e181a89bc705740b083ea9b9b3a746f183fd1b993a761fb83f11bad3a6e0df81c503513a6618b833c9d2f1bd4376826906cd1bce37a86f31d2b012c749c04f03a10ea601983a8977b00c40954b27964e3a4c00c801d17793a4e5938b3700422c92593c01b003e00945934e91854a0a6c1478bde9d1f0a3c14d82a11969) (ReplayFast.packedGroup 6 0x22ee26f84e911753b8e1838ee30c3a1302858c61b098142be37b8ee3065142b6016806ca15704ec19250a9859609b475550a79ea601b2852c2f91f4d428e20490a18f821fc284fc4db03ba426a84ec1050601426e7e18f690d89111622284829eef1c347bb50999f4e0b4284bc0d705a11dfe12c82bf0efe0d3284ac4171ede3f1a849c011024540c681887bea1231d743e2508f9d4e1512846c16503a1422e26181c50f991e6637786f121091dfe3cc877e906b0554350883502f9422601880b0a10f0994167508384060b3416586fd2105421610182d12107072c195508184c63f1e06b8fc68ef71cac3bd507f80ae07cc2c18252a0e341c4126503783c640da83ec1c501e941ee01783a2a0f316f43e6414f83b2046c0a78f92a0ef041409450759e7a3612839c53b0a86191a838c0f504aa03242ca82190a8a1994753505f84d2417a837c7d70fdd41b65d48b5904462d82835c7e10fd941a606180e2a0cf172c6cf4fef8e323fba832c71f1e09418e38b8f04a0c3083482fc2f900291e360ad815d0c951c9e1318f70826302a47a6412f826204bc17a878d0e4d40e60aa9038a0bb056c0ae8014a0730dc481c505b8266053282cc7e10f793e1e2c680631f0d415e0af8f70829f3ee40a750558dde1bdc36f505384f60ac2828c4790251413e083846502512fb65f88beb07da2fb2826c6630e09412e1ec90498bb2102230bc6170e09411e3928764a08b18243b05043809201b26cacd9507f60fd46c14d959b120fc46ca50418b7609ea81fc7ef207b1eac1e9465786e2195a160c7f1101a3abc3f58f4b05ca03042eb8f29058208b4072413785ba04da81dc15520731a841a650378e3e14aa81ac561074d40ce3d687f0a0631f5c245502f80c20392816c1df00c240ae2928fb9029940a601983a2a04f0b2c16885e504f11ce63a58738a04b0554811c17d0ea61fb428f502180c2039c80fceb10a49407635183d90961406e13385bea03301a405580f0a02f3aac1955015818a102a809c6b509894046055900f814a0052806c4c5098610ac284500b8cb204e4245465782aa138c0ec87ed0ea6026c0be45d381ee1d8417a86570ba61fe27efc5d51fbd402601880b2a00b1abc8025007819203d2802c16305fe0da2801c0cb2003098c1674fe78b8e1c2c27481570d3e0f643638fe7096120d6363875b8eb620d27ffc0cd01e91d5e3ab80e29ffb05642584ffb84f60ab27fcc04704293fde38684df0b9a3dde7bb8fc29feb0e6c6c24ff38aea08527f8c13502993fbe0f184fb0a553fb60b084c29fd7114c7114fe98afe0f027f3c7af10653f960b586b509851f9e3a787e69fc7032c1674fe181963f227efc0c308113f762ae85a69fb705540be4fd980563f5e04380b89e8f05f47a38fc29fab17541d6840a9fa71fcc2924fd187b20eb47204fcf875a0f4a7e6cf5300dd1fce3f988109027204c0724fcb8196098c7e4c5e1059d3f1e2f582ce9f8b15d47be4fab8ae6169a7c8c55f07413e1e07288130bf11d5e75787569eef1b1c7b4c8170fd93d763fc87ea9ea7010c02281d09e9306e43ff4f2d81c617dc409c73f10253c762ef841880d7003c0354f1381860392785c70d1def138c7e14ef3889e3152776c5e105991e7e3cf87f69dbf044430e83069d9f0024008812a826f0e4c09b46e380621b8a765c3971f553a9e1ca8f52907f0e547bb483d872e3da241dc1d91e911cbe148872e8a431c4429048398aa23bca41bc5591dd120c61998eca905f3c8478e441f8a1a107a415c3f71d4d20a63538f1285830e4416048239f223e1a40ec2e51eb91e262d98788901f143479647f583823b3a3f4c0251dbd1f960158eec8f4b009c785438f8a9e3bda18ac38f062912c628684b088131444204475d8f4a1d723cfc7a50f3d1e563d287948e9f1e943a7473f8f4a1cfa0dcc7f503711d663fa87588f871fd43e147af8fea1f9239ec7f50e791e8e3fa87ae8e9b1fd43a640078f46001a3b6c7a30ed91e3e3d1878e8e571fa439547338fd21cca3e7c7e90f9d2036407880c8f83203c3e047ad901e1eb23ebc8230fad1eae41187aa902f20c441747e190621f823e9c8310fa51ede41887b68f3320c43cc47f990721fe2396c8390e591f7e41c87de8fab20e43ea47bb90721eea3cbc8390f2d1e4641c8790900f201c40b47a1900e1e823dac81d0f691e1640e87848e632074398478390561e0a3b0c8290ec11c8e41487228f8f20a43e346eb907a1baa3ffc83f0dd51ff641d86ea8ff320dc37545378ffa14da3b0c7f90a6d1d7e3ff853683731d7c0dc475d8ec206e2396c75d0371001e39680068e571cac00347278e4e001a391c723000d3c0e2a88f0286970e341a5434d871a0d32257c50d095d12262878488890f143c243448b8a1e122a203c511080d102e288840a9f87142c290451d8a16147228fc50b0a3d338e1c98ce2825b14540964f7f8df23dfa621c39318853d562bf8f549f83077c2914f598c3a3d62778c5551de13c5e1c68f169e4b14547924ecd872e3b327dfc03307493ade2af8eb69d5313d4754478b806a1e2a166c3970599106e28c841a882b146420a44138a32104a20cc51908310c9e1ca832686570e54195432d872a0cb21b4c39306d10d8e1c9836286c30e4c1b044978a2e125a192c39506490ca61ca8328898b145426244c18a2a)) (q (ReplayFast.packedGroup 6 0x27460e781c101da2744030847310e527468bb89d0a2ff111c094517d872a0e5c7b98247154145ee04b8722a2ef0ff44fb5171866624728abc3951ecd447e59184551635294e1c98395072e09d48b8827284231cac1088a530a9e15345234a53959a156c52942118e56084452a511d85ba252a58fc48509492bfe88f88cc95bb0e5419c4abf8ce225ba53ec5430c8529a6004801102510846108917514d22afc5668a47159e29f41e489e094fb45d455f8567223a091410d8a73153a0a5c2f8867103d6411c2c84a6994d20f1457f4a5d8b861d82108c21114fa297256ac303060215040088218952b0e4c1ca8a9494fb0e4c1ca8a7d152b2b4c8a28a86951309ec1554a7da2ea0e4c1ca83c5151245145724a5d87260e545909145152908461088afe9493021413d49e583420aaa108c395072e2c7c524917704222b4c4f08acf223a0914023821b14e62a7410c82970be214e42a081eb0ec61d9407b87250b2219bc32384631592182c07f833305e908468ba8211078a2b8a108d17507de27944f982110b620f1452e421187de27948bd86050c1608424f2d175078a2b52108c395072e279410d821104264474007853f13de0fac25983f913e127968ba89e5005245dc8ba8395072e011c10c85390a7e455c0f687670eca200c3928add0be229f41fc83fd14fe459c5004add8b22173c1e2866f0d722b9456e84630c8145ee01491770ebe1db48bd821b1e1145ee8ba911d13cb0f144f25177a2ea0e541cb85650ace086402389e4a2af0e4c1cb827d052e0a2c13a8a58949345d452383c514912c7e1e48a69a2ea2b5a4f9c393072e27762de809104f5276e3e7842493ab0074784472b94aa45d439585470abe15841cb83950a72084c10d8219008e0e4c29d800f04f614f4008830913aa00241d189db07922b8c237917715be0fac1f98ad493b7294c5908b1f14d22a54230847705162c4c8ab8a3c93ab27ec4fb89e513e627544ed89dd0b62159c14586090ec2444e3b181ea95c31c8c3b181ee8e5729541d0872b07492a2e07e8a4b8c0e10924f3c5ad1e7d1cae223917507260e541cb80090016003400b8035005e00cc1088219043614fc2a0857504f60c244f3872b15c229745178a491512153c14480fb03da1dac3a2811d02e611bc56f472b94660e4c1ca8309072e09ec223872b13aa276c4ee828901f607a43b58745023a05cc23789f08e570e4c1ca8309072e09ec8bb83eb0e560fd41e4846f162d285e3b1876b0e461d1404b811c93cf285c50683c913a11f3e3e7876a8e5728c456a8a5f13ce292c545828900f200fc07d91130e561daa8bcc46f0a5545de37d81c708c211bc2605175872a0e5c8b9c57f00a608628b8c53f001e08628b7c06d22db003c059516b806a11f41d15169891a0f028b3c4b31e4d4596246916380920f028b0c5610741457e2f885cea2b315848ac46298ed2201c314515d88f60e828adc6110c81456623d83a8a2af182401281f10ec603dc07d82f50ed2201c229862f0c5a45563848830a2a70e4c1ca81110c3a0c228a8c55f2245453e2af83a89d6f00d475b514d9006173a8a5c9bd0666262a8a4c393072e44ca8a3c5f110dd45163098302a2871afc4b8447f88fe06740935141802604a2398c7310ecd44fe1ca913d8d2e0cf289dc55d0c8d44e61ca91378d1e0cf289ac19d177944ce0428272a26319bc19e512f891a44b62b983c0a257182c07f8424a253158423a8f9aa24f07c43169125900e1da2891c02f07494486304862ca23f0cc4468511d872a0e5c0238210a167175c859511b871a1a843fc51198a820efc88bc43b092d445638d859f0bf5185e30d86168d8f1a843635087802a3e9c8435113804a07a2888c5611f7d443e38f910d83ca14aa885c6370c7e3082884c2cf05a2099c1038544a093031482451078dde1bf42fd51058ca204d424550a383be030c8518524a20705ac35a84c0a1371c3484d5101818e032400a434b82aa1a841a550ff86f63dc287ec66906591bce37886f305a143ee0ef8524862b196409c8314a1f30dcc12c903aa1ef04d43288488a1eb36b45dc82311a0943ce11a8cca9ae73da4364483586e220d25c4cb8921e6335c1188d72a1e708fc11c8cc097132dbc5c4823316a91e562928bf30f2a1fda78cc0851e3143c604280b89e8f07640ab84cf1e8d438e19990e297e70ccc099865306292f5e5eb82a3053a332a5ebcbf3052e2f5a5e6d0f117ce0a5c5e650f185460a7466050ef980a0a5466c50ed9a0a36b414a8c34a1d7163c41850e98b921b22873c143092d3dde34f8f76a1cb07740a650e38266434a870cc0b105638741fe8e66a1bf043c08581d0a1bb16341e950db8856129a45cc4df09c2132c45c50d9805e01c286bc29d1a0522d626f84e109b222d286ac00b001e01c2869c7112057077481550d18012003c05c50cf8b3617f2866c39302be0742865c4ef0a5543260af8366a18f1bb42ff505b80c2416a83cc2770bc641e2862c5eb01ae1062861c27701120214079505786fa415a860c6a31ff942fe0af8c428eff184c32345ab8d461dfa2d4c5a90a7216aa85eceb101c51c9e0af8726a03f034c10682d081cb077c80f80e4a16342c40b28300a17700f410050b98df2130284bc5eb212d42c678690b1060542de2dd82789e17076478550b58d3e1b1a859c2dd0bed) (ReplayFast.packedGroup 6 0x10fc25584b3146201fc1ef515f8422088c2b4915f230e28ec3af918d14811d7e2ad80290c12113c0f78a390ec61d842d685b322ce28c2001c2110ad2088c2ad8029061a07bc3b1876f01ee080400182f50c121d7a8c3c2110ad2088c2ad802908aa290489c8a29061a07bc3b1876f22ae07f28afc2110446156c014839508ae116c0f787630ede1d7c0d08b1d226e08442b48aa9061a461c0fe475f8422088c2ad802903de1d9c40187630ede1ddc3b68393070208442b4827d22be2c8c54185b1056e1d7c12e82f103f9457e1c9918d070a2c6c53f86b90b62457a81dd1911446115c22d8a67231a29b23cdc60905ea0bdc317862d061a0c4481d86bb0cea20843cd5191854e4522570c60901f61d8c3b5876901ee1d1440382f505ee1e94317862d061a0c441a381d509d21c240be867510421d520fbc25b0ab600a40fa81f715c12ace07f8ab2a31f0fe4549518d8726068436b8384a30f0adc53f4ab38c16109a4a1c943156529c610881ef043a29c24a1ca4d128645d48c3518b868a29548c4c3ef143145fe1088393072e45fa8c3c2b3121946161088393072e0bc449d917f83f207dc3af87230b5a01dc13d5175854228624a1ca4d22a628b44a18acd84fa0a1c8a48a5a928701f4543821107260e5c4a18a5b068a45d449c494381f6009437d86f522fe2b3c2d6853b0a8629cc2aa917d0ec61d9c3b680f71006250c35c86db0b9e46142f8868b1599250e10883970c922b4c30486bf0ebe0bd40fc8942a30b00942aa82a122fa1da43b387a11006461452d917f0b5a14fc53985cf0be217bc2d08acca30b0d141ba5181800a0bda8bec21103de07c410e827d050e452452c5157856e28928a9c39b12c944fe34786449e9327cc51883ef147d0aee17b878f0ebd0ae6108838b05720aec7a4513d872a2562589c4ad084d2a7e2b99164948707f429982f480fb01f41c9839506020c0c00983930a860e5c13d8a4304222a7c15b8a44953f0e5c49d4a958ede07fa03ec2ef00fa156c2ac8a949397003c05a47e3805645ba3d7c00d002602ca34fc22103dd01f634f8029230e454c108807d043e1ebc51c87e31482113c30381ef0ed2201c4e549cf87260e0c05683848f5f084403e821f0d3e00a40f78769100e273c3d786131615273e22d87af0c0a272e316866f22ad1ebe1c9839506050f6e0e781c101e501f634f918707b61ebc0149153072a44fc4e789cb153e116c03e913d162501f60f787630f8e03f403e86070a1e109254fc7e3072a44f459049cb805208440f98aab13962a9c4ef807d155e0f1c2ae8a9f0d1615cc8be49cfa27e00a48a98393072a273c4e58aa700fa451455749cf8052454c3f18ee9139e2c4c590807d80fa07ba89fca3d227e28a2774c24b072a29be34b833e8fc70e4c1ca91448f5f084410e821b072a0ce4537469fa30e28243f18a2c89630874539407d8c0e114c07e821107161d8c3b587690f8e1d144038425084e3b84316862f0ca204d434f84d702ae075438486751dae209c01e87af03721c8c03e84b08fc70e4c1ca87e32302296a560c4530c0e3ba23f1c21114e6087401291531592461413e81ed0ed2201c3b587450ec61f1c3bb80fd0e06073c15b87891582462422986071dc218b43178425084e055c328813509561a7c26b84b10fc61f5c7a8848b075610628c4c2ef1529461610883972292296c13f9184a30f0e4c1ca909ca30b0adc483518383de087410f8a6ea2ff0e4c1cb8a48a2fb09342d34a61889e2a9a1edc393072a42741ed47e7889e18b21edca3322fa00a410885690446454c78487630ed61da43a2880714c2116c1e58af10f8e03f43038ee10ec21094213862d0c5e075409a83db0d3e135440786710fce0532530c393072a29848a28a1c94c345fc5308393072a46061cb808504f6150c181517f805208441118f09042215a41c983950606181430987630ec216c4591517d842215a41118393072a0e5c180909d0606004c51686050a86009413d8f0914b61d8c3b085b1159d45de52d9175856e29ca828c2a303d92b9614b828b14b12b7e16a895294ab27fc4f98a0e948f184422049e18aba274623a83a68e5703f4770862f09ae109a108ca550e5608444e889e115be291a571c19b01712b7e1ca83970aea086400880091ee6092456f905113f52b7e8ba8adf078e2b9256fc395072e15d410c801100124142523c9e113a20e541cb857504320044004905115a527de2a1827a93c327444f0917c93d31a2c2d049e1872a0e5c7b9824913d2278452049e9829227a24f0c68b1ecd27468be8395072e3dcc124917513a227844f48149078e28ba4f8c66f0c5927864f08149145927468be8395072e15d410c801100123dcc10d824913a2291c4f88473025127c62ac89e1003a07bc3b487a1100e29cc008800913e22b2c2ac89f715c6066c558829315bd2b8e0928447072a04942328ac90c0e18b4199889e93ef2b2c0b78125088e1194564860709d218ba4f8cacb0ab2278400e81ef0ed2201c3b5873314e600440048a09052a03744f889f7014205bc27481250c5e11943038ac893ef01e403d8a5b13e62b024f8c011001245fa4e8c395072e3dcc124917513a227dc4f84adf8d820dda4fbc3c715be0fe457149f193e20fe44fb49d1872a0e5c2ba8219002200247b9824922fe27440ce84730255))) (q (q (ReplayFast.packedGroup 6 0x1ecc11f823917951ece30380fd07921ecc2128485078230523d9c7d10eda3c245e945338a6630aa0fbc1f703d914ce73f8bad0a8e33f407e8017054608e429981ec8ee70c5c182453380ba285a02dcc931cfa14ec2a38539002e002c004805b1a0a2ee461a85330fa21d1c3b68ee1013e1fa2299c60701fa005c0058009084a109c24284ab07820fac72b8e6b007e01ec299405b8c0e03f429d85470a721dcc75a8b3300b614cc3cd842709560fac1ee8c1e8f371f443e3876d102a1fa42e6862e80b703f401f8c190782121421287d10eda016c0f745338c0e03f43918007102a1f44299477399f2174e30380fd05461fa43b187690f8e201c299c4250c5a1214258c66f094911a633590e68717008400e8b28867709a40b38360861f03fc17b852d03e10bce0ff82eb0f0a1dca15cc0130171096e10e81ec83ef3af43b24003949a01f40fb844704b600a42ad800305720bcc50189fd140e45d407d81f10ec61dac07b8745023a05d48c58a1505ee11a43058a1285e70bcc2ad8029088e0c3c5158a7101f61d8c3b587c70e8a0474223846308e22adc1a38ab8861f0bcc2ad8029088e08441ca917d0ec61dac3e38745227a0c3418780fb023a44dc299430f84220e4c1cb833a85e7156c0148a27150a45f43b587450f3605d43d942b98ab600a4223830f05e62a1454c917d0ed61da43a28807150a289c22384b107162a44770860705710e2e5428a27071607040e3889508be069a258c39312b90e2e0ba838a85e7156c014844707260bcc5208abd01f645f43b1876d12ba44f41a2918514d90bce1088393072e0bcc515833b9e92288c1a2915712710bce304855b005208441ca80fb05e629c43b1876901ee201c17a862d061a19bc19e8a9a85e703ec304855b00520bcc8be430f8ab600a450189fd140e45d450e80fb03e21824179c7630ed61da407b8745100e0bc617b87a505730dc4317400384b607dc2238a4d00fa0ae41788003140627f42e98a1c80070bc41b5855b0052111c10891910d761dac3a282f3098e0684546830f14d628fc5568b2300062b82187c211227a0c3451484b1155d0bce37d83930dea0c3c36c838502de0cec08e42f18ab600a417882f3231a0c3a179c6bb23220bcc54b83f90f6711c4549479b888e047407e846315211aee2ad802923060842179c0fb0052111c10887630ed61dbc07b87c70e8a0474299830d043e0bcc17a4533888e118c2388aa715520d1e26a8ab285e7182c29980fb042207f41798201007200f40b781cd0df6071c1ca846308e2044c2608b1114ca27bc26a825900561f8c807891e85e3084450189fd140a03ec186821f03de1d8c07b82f50c16118c50942b9949a096c2ad802903ee111c03e8347140627f407d85d3143a0ae476d82f08ba70dac2ad80290422286425881f105160fbc52a4347949a096c0fb807d14660d1c2238a8d16162c148c8836b0ab600a410884b115ca07c2258c60901f61d8c3b5876901ee1d1440387a50c5e170c3b0856915c21e6a1c5c45f15250d1e8c6855b00520bc43b58745061e0ae419dc0fb231e2a5a187ca3b07f228fa178c393072a07c40f7827d04360e0c31d833a8573111c1c98395023a05bc1a3425b83ee111c526807d04220e4c1ca8a87141228b401280fb04b60c341878311153a0bc48c88a5b09622b3c14581f10ed61d1408e816f05722b4c1a3c3850c760cf215cc02500fa2a1c07d8a092322296c14581f10ed61d1408e81d50ece1e143b488070ec603dc2d8836b139a08441c5860905ee18bc41c834706921aec0be8a7305721d4410e85d305d10bc65438211145a096c1868a9d004a2ac4178917d0963155456742f195622a1c51680fb004a111c1ca876b0ed21d14403811d02ea2b2c2388ad3067a156430489f084b7084425880fb004a14c4569825b15620bc456681e885e303ec22387630ed603dc3a282f5023a182c0ba8ac908d22b2a12dc02501f6084412d81fc83ef250c0fb82f08ee3004c05a45318ab218240f782f50a5b03dc3b141fd8a621d8c0f7852f0a5a0bd43b881fc8a631dbc07b8a4285e30e5c49d82111412096e8c8917683ef250c526807d042200a42ad8531140627f407d81f713fe096c502830d043e07bc3b1876f01ee0bd429986050c1608045098039008228341c98397091a0f04220853f002609ea12dc25b08ae116c50a8a1d0dae44fa12dc07d140607dc4ff80fb0ab600a41088393072a0e5c4ad895f127e0bc40fa81ef0ec61db48bf41f781f6096c1088393072a0e5c4ad895f03ee24fa12dc0fb0ab600a4228845708b6284c50a8a1d0c22096c502875f8d1e1df212dc211061a087c0f787630ede03dc3d982f505e614d429981fd0402096c01c8041141a12341de843d080a12ac25983df141d14c64b28531144e115c22d8a93231a2a62298c9652076457c298845708aa112451e8a4113f628e2298c9652076457c298845108b61d7c58e8b17162227ee2ae86110d16191a3afc45b08a203ec81d855b0052084438181cf0ebe07bc3b1918d16422c545128ee913f600f4391807f15de12cc8b38f510a8610f42468418944b08441ca8397155e0c3449b82b715051d7e108821d231a2a0a298c211147646345208531043a2892298c44f1472156c014821103de1d7c3b185310aca15b43d98a2f091a0eec1e084050022) (ReplayFast.packedGroup 6 0x46560248f74a3270b7c476519190ae0b9446048c78b8e231a8c7c5c7125d463619a88c0a3171c3c32985f50cea2084405518781960b2a8c2c7f1101a17d28bfc6970b51457e67d915f22fd460e06581e101e945fe2f8892aa2fb021405a5177801e01b28bac1090609457e14d8cdaa2af00ac05a41a383c2068a8a3c8c5227b1734481512580920efa17bc60901f60bda14cd12505360a645ec5125979e0a7466e511991e20dcc442510983c203b2569c0fb15a5216e06e85f110b5350604682768503350414d82811ab1350670482851a810c3e305830ea1db308488450c78df2431a810c1db204113262da83ea883f132420f4a99889a2a62290c7090a413dde2668f7697af2f5c87650e98e1643a284fc70d213d416e0ed905a967b076459e4b2583be2c9256dc4cf15b52a462a78a90a0a300848285117804a07ba567c44d159d1bce06986f2a0970314825501d82b24072835c29120d53eb61248fac9bff04fc6ff4b3f8cd62cfa520c01d14810e2e014838aa1e7198c88b434b86e20d2a393c37b0e4d432e0f190ca9e3b033478e4ea98a2a3aa2873cd57056e347a85ec1bb038a03ca68cc5670ad23462848c383211b0e240af83689faf00cc7eb4a2b88a628aa844cb89045e08f45ae506b80f2411e2d8825ea07712cc1f5405980f60164391500fa04e09ca095cebf02553fa601681289f5b15743458f989f3715bc2b887048627194c1894f4986f224e613189389e03021404082ce9df33f0c850840a9ae71c4c2e38d731e153bc60b084c09dd300bc0364edd80ca0cc48724edb8dfa1be430f8f969d7b01441de4e6b838606f40d24e17802204f488c4e158aee0efa709c04d03a137fe104832a848308ec12090f29833078406481d0973f115422d8c9e97232e445cf8c190792389a5cfcb9f17292e466ff8b9f172137fe60c8e109be70f146754d9581f62b2260fc56903fd261e67d8cfd198e33e467b86bd0be2261a60ece151c2e1af47094c1987960f1c7244b9f97520f145cf4bed8422088c10f8aaa9797185c1834b438a3203340e84b3f88c6439a59ec4cf1f852ce659c83f907de37fa59ccdf707e637ca59bc89502362592599c5bd012213d41f54b2d8c0209442ee82189657178c2a24b2585ba030485e8fc09643172438585f6962f023c25c83ea962b021413c4b138de21be436c4aef8a2a4232572c1e501e52b862658fc095b7055c56d441f883e41ac28f4adb83b205f2515c02514552b4e30482f4959f03f45894acd8f8e1092565c6130c852b260128edd03dd207e3ea881e957b1c447a34ab78fd23d843c44ab18ac20ea2556c19b21112a76229862c890312040944a9982ea1b045154a91847207ba546d12503dd2a1e31d8388950b09147be4a83810a09da539c3170605274601989d094e311cc2804a6d833e049a532c30506d1271e26589c694b704140914a558042153c14a823303d9290e2398a249483153c77c4a3f8a9e07b24f6c3cb078a2b6c50a89ec947b11bc2804a3ba122102251cc0c301c928c60238070945f184c516c105060d28ae30389fb1dc128a6289851708de1282513c4470941289628985170941288e0ee87111f8628767ca867494330cd476b4a1783421b6a50ac5170a32250a509c00d087d283623783a0941311847cd4a0786d20e12502c613060d280e410867493ff0d3c1c049fd865a0cf24fdcfad0c5d27c63f98fc293df3e5428e49db86fe1b7a3f9c7f30bf127561de83bb001214e41d249cd856e07fa4adc66f094d250e02483bc92731ad40b58366923f36545f6481989be19cc7ca8fc28f67014c7f445218a16136c31285211f2a19ca3a3c04103fd1d0e2ba891e8ba7440c26081610709001600283a08b8b09dc1cfc53f0429005e2de83ea800f411c0f64005806600bc01a8017001600241cc8561073e157c003800508a62eb4004800b002e00142e285d28e530dfc15945d388a630aa2e2c0090016005c00284530b8a39fa02cc05901411716004800b002e00142298e7d08a6171407885fd228e36822e2c0dd1b4114ce1bc82b280bb1a54382400599262d145e1805d192a325c29d85470a7230fc0028c8889ff13fc0b08508800b0fac1f48239054607b43b183c909561f1c3038005085212141e08c84800b0f2422580050a6632122c3c4a90cbe1282299c239054607b43b587330a2a0f04207840d1466324425c84b7092a124c0e887050a5214cc06e8c588a6702840b785090e2a12a202ec3f71929016e1858304800f005c006800b0012016c003805d178614cc64a45378472181c07f89db13a914ce29d85470a7230fc64b853307ee3222299c60704720a8c0f687630f8e0fac2558421090a0f041e48c8480bb14f429d8b4b166e2d3459286071de21d8c3b487770f8e201c41b8b3f00ba2cf455984ab07d60fdc5a1405d860e0d0c1a7805d1671001e29d85470a72005c00580090a66001c5ac860701fa174c59a8587084a109c24284ab07820fac5958b2d0ace16bc25685371662201c3a1862f1dc21ae478045878fa21ca43e3876d102a3c243f4862f0c5a161c2e285368ba7174c5d540078a72001c3d940978c5a19bc49c405d8b620a4460e400781fa017440c881b0e8a001a02ec5470c0e03f4316866f12721f443a380079dc2017404b80069273181c07e8b1f0849247e18b82168f67)) (q (ReplayFast.packedGroup 6 0x6060c089871d863cee14a829718513b0e49588c1130e08c4119822f109e06048d385eb019624842e880f303a607840f2888d12521384389902b1f8606dc3f787eb0f561eec1ea8f3b081135ce86f844291f30eb42c48e56901b1a5c8e04181921a06041e1c2e112d90606427890d130e0a4c14b827f101a38247ab85eb0a763cfc0c08693005602e40428d58830317ac47181e5019614e438186f90e02028c054915f030206240d088f103a2130c7618ead11d20f0c47384d3215120364868f57130e23e47c0896d0bd60a5c14980930a761be42e882e111d6221438981d91e7e13847e187ed0fe21d4c3db880d15b605f420185f511d205441cc85830986158c31086d71ae623c27c0c2970526382247cc84f121a3d5c06585eb130e09fc14b82930a7614e438186f90e02078405180a922be3cfc7c09191030206240d081d109863b0c7d188f9045e08746884fa385c223ac4788fa311d13e0605481e1019614f429d86f90e02350c58a90cd02be0d940848f81008a460a0c0c0cb0a721c0c38081e1014602a40c4837d03a2457c0c041af8de214aa0c0cec3204d05fe0bf81af0301468601281eca323032c0f080a301520ce48afc7030e023aac86681d1204e056c1068014909f213c8c8892aa14b0efc06982caa1072d7402985eb1c29334e24284a6930f24344c38cec997f14ec29c8f6323412f8625484a708be125a3fac53d0dfa1fd419590a519a60c9a4c3ccbf17c2261c486915f0056478c07591db0b3a092466a91e92366420c7b351db997e24344c3853b23b6093a8f1d15f214e2f8265bc285196d46e60b1864aa32706841c450838a76478c8414cbf921a33b45f0890d22be00ac4278f5701d203ac8c991b8996308f41128cb097c3261c4868cbf23d521964b7833310c90a0e5f08c05050634fa5f0c29d050a2f828f5c0f1109e2b7c12682c5169d32fe4c3890d197e464c1264adf95be0b8c16b8862a3d325b48f2c2d7127547366f585f11bd132fe4868cbf0b52157c7ab85eb109e14e48c18fcf1eea0eec00480110936049459b8c3e997f457c486898719aa3d5c65f8823109e3d5c06580f523261fd265fc5eb0a761bc437e86990ac218e41c481a11e7e47725e4c8ef05c226f25a7cbc9197d261e5a791cd130d478e8528b14a34346840794987921a261c67651e188de0e8a4c3d15f169e479407480eb23c601a4122890d0a76478438187012366461c0e880851d5a1bc44c38eff0a55261e25384a10d1e158c2378b13130d02c604180b0a3cb2d3c8f1915f23ca24328f3c0870169479612291e4a14f45dc01580b1214d47968da8adf19da46cc853d1770e061c0401587e5214d44f6022849692072cfc25348f9920644f447e88f91f4707747bb484f909e3e8c171884aa3c7478c8af8b4f121a3d5c0658ced01d600ac51891b8a3c701cc5a74ced99f60a745e94b4f921a33b45a7853b01e2478654191c8969f457c6768b4f22fe091c2ce853b0dfa46740784f579eae0b5c17088ca969f24345a7853b23b609428efc16b06d146ee01991baa3bb337c6798ce907da340a5a7d1b5169e24325aec05304292d3e8c988ed00ca2d3c1148b5ca32714ec8ed4ced921a33b48af40758bd601d48c94ed58ca63b5482d4cbf997e0a0c5ec51ab819e46aa5a8c28516a12f2614e82851791476e67d91c9053a0b145418bd2a393477467d4ceda3b62b7c4278ced0abe4722676c5eb04a208141628e1519da47761428cbaa3b746d42af82e105ae0b8c42588632393091c2f58cfb053a3f3c5e991c900eb3dd400480749ebb1be43788f5ca36707148d982caa38f014424a83c0a38b0d4418350a9875a394a852d0a5039642a2852c7030e021bf40e890a506592b7e56f8876a32747141e14f5791da0b4c4a9484fa3263e8c42743c38bd61c0c38083c31eae003c8e351d98be238a28e2c5eb0e061c0424a8e15001e034c8e24b9f99022e7c65351d7992a17c464951d58886125a8e9c49f0745474602380450659473e38881dd0a49334e09d830699a333446698b548163062405851cd849645fa8e5c1332055472638187010bd63dd400780d3238f01448e2d0271dde0b2a8e1c009237546e603887030e02003c7a991b9230d47063478562a37f11bc81451bd80a60efa8ddc083031202e28dcc355204d29960198a64a36b46d467d51b789320eea676cd0519da2d7a8dac5f119f145de0059176a07b40f43df4fcf96b233841e38cea8f530eb47e7848b0faa1ea2669c3c719a540ce8198524a347079429d85390d26468a5abc01b16ad46ce1aa808d204d46c603288c099db0f2467651af821207428d6c1d9143946ae04282ca80eb06fc0ca8075059546a61d6848aa34f230416d8906a34b066c09351a381ea468606685eca33b032c8c380f5162a0d3c0de89fc9ebb13dc36c4a658df21bc410182c51d961b640d083810172004c0418a649d970b1437c87010de21bf41c1838902be06548ce8eca8d471a8c7ae519f985203745d549ffa30e032c076833d037a07844ff832ca33b45d41b4519b920e0b7442b518f87b2399a8afd15f231e33ea50eca1d0a49463e8c7855d19f1466623884a8a32f1a3c2544a03940614928c7c6f90de21b6c8c78cda99e3194c33a4cdf99e233941f98cde99e30fbc1fc8cf094071fbc3298a02a31f0a6c495829b231d) (q (ReplayFast.packedGroup 6 0x157c0a681e51f7624848d8918d222612bc24c8924895f248c3128d22836746f48fa414d80ea177c38488c11252248419a81dd236205342c789250a4a438c8698a1d0fde1fac48e81b30dca1eac41087df07a619dc1d5892308d210742158927099a12ba691ce2b19fa348c014821d21b5206638484df03ba426c3728818a3ef10ac23451f599f2087468f4fbb9ff23eea3c1c7830ec946f6119822919592db613f8b6c97cb2e448de82508d93027c1b9811b0d912d3e5f28b4ea3e7011c03651f18bfa01d284fc63f1eb914860ee85210c4a1b9484f51db85aa24ea431c075219e218a7f6c4f51fd9474e030814c8eb70d3c13a46c98b9a13a40bf875b0d9147163888524a38313c4261486380ea178442bd1c1238a215c1698862a38b212c8e0d1c105be0b6448351c191820b5446551af82860cb28d3c4c32347131422f8508a04f46ac813519d9136046c4bd519b9116046c488518b8b12462a413c74d104e33c226dc70d09b63f0a818d0310815457e0b191af06c9444e1d68f69029a1f640d887c1081537ce6f98cf88e9307845a1414d826a3da43a4814ca1d30cf412747dd82660eb432c848b0fb21f743e0874f1faa06c40a64d4b9a960f146a24df39be633827b4c1351ed14396872823f04662d627edc1d906da3f6a872ccf904622ea27b4c3ad0ca2122a3cac1dd0f293b2e38985249a9f13b42614adf84a2080c19e825494cb2b7c8cd892a935b3d5c8d3892a931b2d6467083cb19f1261e2c491f28feb0eb472542d7a36607420c0d15f175501d64b687f5131a26b40c08075130e243416b8d4f14ca01a48e9896a94cb167413f8297052614f41288ecb058a18e45f28d4314ca158a6a7d1a312a201a48e949ff950635624d6c98d0fea243416b8987052a0a5c149818100ea27fc6a789ad067a461c065825100d214ec79d80eb23562c547558f68935b24344c3829504fe0a5c29d91f51359353e48682d700ea06041228fa3234527fe12591a3048e1bf46a789ff1811353e29d86fd1a9d3da638187010dfa0cb46aec35903a1353e8ce8e08931b1fd4197890d130e0604389898d0b3a0cdc8f290e904a2015c815813312b126363fa8987121a01d40c08f69131926b66148a831ab926360ee8713065e0a5c29c86fd1a9e14948fa87ef0bd61d2c8748251230e015c89290e5026604d44d691130b1226324d6c589135943a613f8297048a47127b4c987121a0a5c2c18d4f83ba17448f947f5921a0b5c4c3829300ea060429e853b0a721bc437e87f50b3a1a6412a824f0c4218f431c8ecb0bda03346a7895103ca47c40794d4f85ae255c38581dd1a9e3da42924ecb84fe0a5c14982c504062f947658d429a9f252c4ab84db21d11fd648682d7130e09fc14b8075030247dc3fa824f2382093c12a82d712a247d40f291f117ad1fd62af8d4f04921fd47b38dea997f194c19986748feb01a437e832b03861fd429d85390bda32fc4a84d4f849a07cc8d185eb040a0b148ed8e151a920f1c6a751a3a34625428fbc27f052e17440ee91f30b06093c8e091f585ae16244aa51f38e2646142924cbf83ca01a429c87030e021bf40668cbf1b9a192c75591ed065947c6074806900ce14ec29c87030e021bf42f682191b9a192c755832923db04340e84dcd819a37328e9d1d31019444e122846902860cb40888edf04da192a6e6c083010e2d0c8e3841497ff37346028bfd07de2ffa86dc1ed0ece1e141764f61a1b612a26f0c3ef1bc10ed62b683b48f130adc3c44a9588de1e2c2308c9f01fa3a020ffc2b71a4101d64c380751e7607fa3e1c14306550ba617481ec83ff261c0c0807503fe24aa2c2c46107450ba63b3878505d1101e2398a6c87631c3c41841ff9e7607fa1d7c02903dd07fe8cd85eb12420ad4203821b0a8e14e48928585152a157c12481ff20a21d8c3b783af0f863c7c68943af87fa38420ffd19b0bd6248415a8c1507620ebc5ee8b6903fd2a562c285f10a72101c8cd85eb224a248415a821b0a8e2a547b090510ec61dbc68f87c31c913d862f88c26952b17c48cd82b504360b147b04585880e015c10d85470ba216142c1859d049224b438785f510161eac1e98a9516d31dbc8894a95a33617ac49082b50f8634822c2c539080e466c2f5912512420ad402b821b16d20e642b091ed048a30a473d8d211c9629542c283b1152a1d8a8f7c01100d947b637885d10dfa1a64496870f0b1217d41ea87a310212da629c8407233617ac89285c08f870ec41d781fe8b8338a473d83c51c95101e79d919b0bd60ad410d853b0a8e47b42af838b03da1d8c3bb84070b823cac76083e900ee033c12f8b69059519de3128676880f47b42ce892d0e1e157c2c1919b0bd624842e885f510221f0c6148bab1c520fc41e38406a3db466c15a821b0a8e094416291ed0be23d866138d5720a23d8483551ed8bd609441028e1523d72eac73d83c91c95478e3889190a3b72db41628b6496d317ac16282051c2a2da28e2c25123830b146ac514d86fa1b7a853d14d0ecd01d64868adf130e09fc14b8293030201d48538e0880eb14e45d58e091ab20b14128855f00ea457e71483c71c9507de6e7915f005207da8c8c1df0a4a3ac675880dea2bf34346ed87478ada1d1a854c1a116253e8e101833c9f03373c5c283c71bb52da66a28d4b078e2da2761c10d2389) (ReplayFast.packedGroup 6 0x26d428880c507b204d43a5429d82de24342e683891c11054e4b8890d11f205bc1c48645166e049c9058c78813f07540b785db0bbe243403a86f90952054c4dd870909d23e5c04f85cd106a266414e843102d61314760838906cd0a764cf850513620f948c7415392e21c442858075121a17d43ac88f903aa05bc2ed85df0df2174414e84e31f861fac7cb8605126e0e244b1895d103203146a0862302a6256249bc6f91f2e176c1c48f671a82257247cc37312e1229627b910e8f3b06f48f847598bea24ea14ec4e321f222943ce829d0eb23f6a452c37321f220b641686c685ab17d449d890d05aa219a451c4371cad1a8e28586a31679224e1998936904330e41428c4690173eec19647b98bea479448646c98b6e09d22fac5e112da17d4364904900ea178448685e50bd217ac37e90d307421ee45e489a90736172c25290311ece0cf46eb47b980ea17842fa92090d92434c7f7890d00ea0e8445180cb211216242e58b3719491b262fa890d130e17ac03a899f184212a488591c9231a2c4c454836b098e13c40ea89b102ae0f642e5809f02fa1ee420045f5921a261c03a86f10d9248240f08893236201d42f085f5138226ac86983a1209517d603a890d0b920e842fa91f5135117d603a890d0bc217241d090d311461784869870b0bca17a42f585d10dfa16242fa84a5101640c441089591ece33c2451c2e120962392449c5e50bd61be44cf89bb18421724254907f13620f641f28e5e8d9324344c385e10bd601d4364896b21a6224c4d089c1115a30842e4870b03aa0dcc04f84e91fce20d44d992031339224e48685e90bd6228c4d185890b9612644d783bb1125228e48685e90bd6172424c83bb1952229447c88a299530dcc2e483890b12383a364d209019601d42f0890d130e1b246548bc9115a48344d44ca980ea24344c382e124121b2406585e1195223c445789ab241b046c869908923ad32a603a8b37024e1914654920b8c4a2592364c9b9115226ec36489a4a4132434903c2e310cd1b2638786250d9148160228144a40713ac2189102a097162482548d5823623524c3c98712dd27fe4ff8496930f077403a85e121a625b448685d1130e0a5c8da50ef979a43ba627c29704fe313a83fc4f320fd05ee08d817aa4030ccc3ca4bf38b3e17f2243c1db00c2121a51dc6fd1bfe3b9c0a18e151dba125a3dfcb61046232b23a5c1571475121e1d68135202a1efc3a587ab0fae052c1e78451090d24861d689210a49249e2b785a49243428480a47f98a82150c2f647918c6e3d72189c92107b2249a0fcc1bd0a55054e329813307221c240ea87910e5a1fe45f9831302a607e2792c4f11e4947fe1948327027e08526a0c2fb06c635041b251fd82ce09da8fdc1cb01e947c60e580f29f2b1be437e82fb23e20cb23cac1dd238a3e543888794a3f3086412651f782360e6c63d51f5873638a2844c1e5211200c403480f0a3e3070c1b451d38b8e261a8e4c6f90de213f48c5c6370db1436e2e3918a995317bc65485f121b546f60188122a36313e429551ad8b6e2a0a8c6c6f90de21b6a8b8d10103a1444e1df8468a1b7329c869c56f0b412cae2f38b2aa137076c8e94fb989ba046c28f8fb9029542263818701025541fe2188ef0a0b313dc295504b8736389a824d10b1eb940c6101901d028644941968edd08d1407610182509fa345c44964edd8c3a151272bc3010c3d1e563ca90e320fe33c26edc39b079d3516015807093ff10b425449558ca219d24a7d08904762e224a4c9492391224e1d68e568d3b03640e8414d8e2246b203ac075219e0532201c37d0db505fe0448276829b01d40a685e10a76224c48682d302fe427c2fe869d11c905fe03a85df1126243416988e30bc2053486981dd05a61be4378817f11ca18fc36c84c709e2147c4a788e882ff077416984d90736147c3f587ed0f761d4c3db904b209223a41eb8fed110a046c04f8403053605fa4a7d0a12095224e03a814d0bc214ec4ff8893213e17f44a5869d8abe1a72449c0750bc205344ff85df0a761be437890d323e215742af85990db61b644aa836b095213c427e83e51e56024c4a78abd112527fe2f08906829b053403a85e1219e24bc4ab82d311e1253680e90592095252614b89fe912304cc76e469d87361a72431c11b11211fd606281398272376a34ecce104fe0a544a68d44829b01d4431869d221e05342ef85e10a7614e48f8855d0b32166c4aa894905a6238c7e888e509320eec47385cd0fe925264aa8fd11292252a7e8c625206125365418c0c9293126427583bb07ca25244a68fd1129d27fe6ac827f19f51a7603a869d13fd2cb60788b2d2136002400781e1017127fe0a680750bc227fc86790d392a20b4c47549ff829a01d486789fe9fef07cc12749ff83ba1c3403a85df0bc214ec4aa8ff705a6238c2e684df1f861fac3dd904907ae17f42af8f2b19f609fc4ff4ff783ba1c342f085cd09be3f0c3f7882111960cd42fe85830cea33ec37282931fed426e07a80c9165940c673f829719f9376e1d686592061287622f84c492ab23bc1698954924b129c8fb84a8829b053403a892d0d3b16642fe42bb8e1a40aa0fcc69d03f20aea33bcde91bb60f146e7414d80ea433c0a644cd81fa2b22257c461092d053643180db00ea177c2f085ef0a8e14e42e885fd0aba))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc03480670dfa054c7cb8e1720213f9e7b3817b13b6443c17784a509d601a48f085df0bb60f947cec5fd049624da4edc2ef02f6276c03385df1c2a176c2ee8f9c9fb70d5478b4f9da19e129c218c6fd086228ea4edc2ef02f6027c4ed806705aa43a403385df1c2a166c3ce89b093b7019c2ef8e1500d202942fe859b094e272675689aa85e7010417949938e061c0408491ec84d31be437884fb13b505ee4e482ef013e264c0bd81e11fb609a24e4c09f02f61a8e0668f6c84d301a415682b304d23e720bdc09f0d4605ec4c98f650ff2229c4e4837b03ca3f6c1568f9d8e061c0459e8f171f393f6e4c9879c9eef059c8dc49c98df21bc436d86df09ee191a351c2ef132605ec7b28069013e0acc1c282698dfa0ab42db8269069e1a8c4e44f6583ca1b9606680f28d47091419e834d9d560cb20bdc96d12de1c3c4c9809f12d622540ee85250fd61e5c7b282b306d60dec4ae815502f62594156889512ba055437c85d104ae277478b834d0dca47043514f6583ba17448e989709e8f0ca4122832c9e2f023459e4eefa3321b7a4fec143094d27264cb85ed0af2093a4e3d03307a522ee4e388ba93270bbc04f80a500ce264c4e481c31d4e27f437e832905aa093a4fec2ef013e02944e48ea703861bf412289fc9d4f043432549c9813e0bbc05280eb01d227241538993015a01a438186f90e021bc40e88eef1d4e14ac19e8143063212941b484f707093a9e1778069013e02944c9870301d21c0407581d11d4e3bbe1278eab17913a9e38182ef01d21c0407581d11bc3129c0a1833c93932724325499385de03a4075809f014a01a438186f90e021bc437e8f9b21a6092c1249151132e264c29d852b0c9637841958aef1caf3c9c707cf67126d378675691c7094a10542758f2693270bbc07480eb013e029405680930e06192c4e4836b1bc22bbc4c94de1827a129a4e4c7030df21c04155915f16792666454899906e226ea45dc8bb1391271e45d89c68d4725744b48895071a1a8a6a0cb3723ad348e70485f11c0d33c62e38f76886710cc2624ca9975217c45d54c79819a1052623c711136d10ce26184330a1130e6064805497cb1be4153836516792f2602782d496db091c4fe4b3d8b6e09ea4d9ce9904a126762ae90d29327264c4b7499b80163fea4cac577077522ae064813f00a9229e29c89948c4f003c00482091d560152177c627013e1c0c37882ef03ca40644d7828101ea14ac5a180c9132e38548f08b90914326fc455837113350bbe04f86fd094e12a407880a5133a178c06682ef135e105424b842b07d50bbe4ce80cd0bc6179c04f80f1014a02ac05684a9094e189c37c840d238e0edc246828101ea13140e98b3d21a63ef42ae801505de1be437882ab0db609ec28288a106c90bbe869855d1f7a1be426280930952129c1b582ee9143041424142ef8dfa228412682d505de3b9a450c247067a0cb4177c2ef020a0be424184c712d6147c3f5879712da1c4c4508f47132626ca450c8a11e2e229a59ec6f90dfa094412a82d5002a0c5c0898ed308ee187c2b18b2a933b03c43138997133a14fc29d8fbf17c92cb60298e1493ff09a41c249c19bfe3a9a4dacf671bfe423a313c09f01e2176c05280ab0bfa166c31389af13620794838809f01e217f42cd8627135e26c40f280f50192091c2ed85dd0dfa0cf419682fd8a8a0bf480849b19356129a4d7c1bd23f526ae37e89ff1f2d189e04f80f10bfa166c7de85df0bb63cfc05280ab015a024c2ee85ef01b6086c70a91c70776014c0268011091a03d42a281bb03ca12a412684470df21314302809f04fa1bf419e8123065a184c17d848304f6141415586b906d63d6c313478798f60fbc64a462785da348c3c388071326189a4d4c2ad05660de413d49a383aa22a24d0c963202a24ea4cec5ed132e26724cfc56f133b15e412849978e061be438086f11f36434c4cac53b0bd9264e4b58969157a22524c3c63f162524de6f58de11b9d10d637c86fd0c3e10d400a42d58e061be438086f105a922962da83e89033020c04081d085af1c0c38082c5058e0b5a3dcc7030e021b240bf8eee809b01341df47598b1e23b23a5cb6d16bd188e2db82768beb02340e842d59ef60862169c18301710a060dd907c84b316d479f409f813e1ee44b6409f92de24343ac82d311a20b5404f8259114a129c03a85db121a17d4140862315062522311c5db0bba177c16a890d00ea03c412590ef14763d9a140c5dd0bbe1bc43118251165a08241408f968c47176c2ee85df0dfa019c8928431049e28ec10c4431867a091423481431dba0cb2140c42d2225054e0f28ae5217a031c0a9425989520b542fa85db03ca430c4a4890c82a7177c38187010dfa3e5c7568e1722e1027e04f889504b20b540f085f50bb6430c0a985dd121a01d437c82810706057c1b48edd08622d3c0cd8fbf090510c67b2864284b30b5404f88950bea096214ec47108be3b6a12cc5db03c209644864153813e176c48682d50bea054c45781e10952443c12cd0c308620a020a9c09f0bb6177c486875905aa17d403a86f90de212a40f2910f2186225486584312192054c12c829c886306845a7429d8b9a35620a9c3e5132a264c4cb85cd07b20e841cd8e1e813f1d6416a809f221e054c275849903aa177c48683910ba223e414e89a3135e) (ReplayFast.packedGroup 6 0x31b2861c5591b5d15362a9854d1a0938ee2a785550ab638ea84dc579042937be67d83ef19dd37466d7845b18c12ec65d8845b08a237ba5d8cdd908a637425a6cbb116822d1c2278b4c9763426c22d84511761426e5ce8453172d41fe304862ea0db00c42358fb696a72de411b8b52a0733694229845b1b0d0ae600682b8a067181c3174b6796f62d4c1458b669a8736146a18b74a04b367c1458d32a04713844a8c1d920450b6e4db82db12a13f6e23484a69f3b2dd46ce8f698796361278bc9af050203d45a1804c84573cec1158f1716b108ae115823519593cee6868cd504422e12797c5e31e4e31e2785cf0b20d93c5e10f8b609e173c2c116823919593c2e67c82211a3d3bce5c78e07079637d2747c2c50c45387e20680ba96db18745b64d73804a2d026b4c55503dd350e1e38d8e9a6f359c6b483c716dd33b679d8cec9a6b331c1518bee935728ec4d54d2f999634d41458dac99bb2d3c4864c999a620a2c6624c0b9b0a363c1e28d9c94773a3c69b8287199926ae6978d7f0516330a4d1c1d9204912be25484af094d26860ee89a2933730246a1828919b917e62c485f88e031c0c3808d72924332642278c7e90e303ec298482b9de6316a3aac7d70ea9209e67191fd18851e7e254842f094d10de4c9830888673c2c3cf90388863059421942f38ada0bca177c37f1e5d080638187010b6e09ec78b808903a107e627886d882a740cc2ef8153013e10c40fc81e30bba176c100899b05de0e942a2843707ca3caa299cc0b21c220ac1ff83fb1c3d10de37c84ef20fe3bc421b84a48863027c0a981f90e5210c2285cf6717fd10c64b58fdb12de1c4428581db040240cc2ef85d1238a1fac218832f12e23d9c4ae911b1f3a194476f8ee712cd10c67ed896f03b647143f587bb2066177c2e889a10756209c2fe4201813e14cc0a9c153013e07e410090330bb63da44cd88710862049c1d3896523ee22520a9c15303ce3f6c81985df0bba176c2e8896f1ed20bbc4d5832f1ece28ec49049ab9fb625bc44a89ab12d50bbe0fc809f056640cc0fc8153013e166c1568b3d011245dc1774f69813e07e410087d986f60aca100c89510e225bc81985df0bba176c2e890cb070a08041978f670a8a258c17d8ee712ce3da41d687d90f822682100d03312de3f6c10088710bbe426c86184990741432e04f81f90565432660080dd1709430e84d8499024e47dc4b24871a19e40ca32bcedf08d1080632b896a808301041004657912a40cc2ef86f902a6219c2e8896f12e21c440ee887112c6195c85183d707b225a40b591a69357026c81648278bbe17442c1859b104e24840a189aa8a6707e42994ef788e612a2438c7091ded1ea603085890ca204d43d4482d905a40e23cac79510e1426e4b1909b12cd427e52482aaa11300ac059507d89d226ea838c255063a0942218c4f7213e10c47cb499f84a2267c5e44fe7810a0aaa7d9d11d134d21060ea88408caf225432b895c9f3b1eec4d0897112ba0eac88d84690ca2259a0fcc1f920653d764c9801497931c0c3808bc91f660862758c255049e00ac8f941f983f217f24e4ceb11f85262e08291bc8f231ebc8de4269832a079a0fcd0330bb6027c3c882690b36262c4e48f97094a3bac0fc861305f63d745248f95870a0aaa5c6cf3f126d07e637e86f106520a740fc4b6d8222110a501c4ed0db126c65c683c71bb1262e3c8826920662724253492192d624ec4b389630e22077c49049459c5639341e38bac904f25ac4ac871103be280a3cac945131509a62b7879104d21e542ef85db02a6027c38086fd16da02bc05381e3206e13e40d0818b094a0aac5248be51d5a3c3424b804d21991e56134879102a626c2134cf670f2215bc2c18153013e17443ca882704d22db2413c879104e3e523cacf670f29255e4df82dd12ad2db64ed87e323f1209e5b68fe705ba209a7cac87710e2436c43d4b6d866625148a543b580820ed2596c02b00d927262b7859b0bb6177c51d479582a633fc43c8093205a1e524d8c4a70ade166c2ef89b1049a45dc0159125139126c62ef8b2d179226c23cac79102a621e467f879510e1251616e89448f231e448198b6d094e1294775c4f9206d2db619e87912066177c2ed859b0ade027c38187010dfa2db47ce8143009a3bac1554791a066054c83e90892066166c123809f094a41c41558f970f223e52847c1bb0a5542268198153094e41f62ef85db0b3615bc37e8b6d13b60efa838c59b1f392db619e814308d23b745b6505b8a0e14aa825c70f10ed41261db8054a0673f6c818c96d05ba24ea413c9bf104e262a816c71100c240b40db91909fcf3f9c4a94827a0b61c244134fe78e1e3b544a24fdb82a6219a67fc8751fb626da43cc87919fe26f27edc2dd12a13e7619e86f10e061c0437c8f9b0dfa16dc0428b3d0a8a0bec5f281c316d93e561c28f950679276e004916c936b1ebc18344318df21bc48c542ef8e061c04156825504a20cf418e8fdb03a105ee1c282b282a705ec4ed90cf05de176c2ee80690dfa054c218832f1f3a2b9406389b49f3b1bf40a9809f05de05ec4ed8431065e176c2ee90cf00d202944da44318bbe176c88785dd00ce385486784311f3907de6e78d0d19aa156c0fb82b71a7a3b0449b4f9d894a13ac1f2806923c23e720a9cfe7013e05ec4ed90cf0bbe)) (q (ReplayFast.packedGroup 6 0x43720a7d12522c601cc24e896b009201c40178127112a31c44cd88d112ca2cdc32f8a150756123424a8373029e25c426d83390d1e0e542b18f5e89b71a6431c8f5f17da287a0a7c8d103aa015c38684db029e1fbc19783310f56256486e87c312da3ec47fc4373912a25944b584dd11a23f7434b8c67066225641ca8a190f863b9c8578ff917961aac801835312e2140c486837318ed31c62ef896d11a216342f5893b02de0754794896b093a12644b785a906822cdc19a8c709e5316343898f28a5131c5c7d847598b121d62423c06100ca211a8d7c66b235d4a1e2598b6ca50b099c41e439f87d64a041cf52838b7212dc1f55281802e3f1c1f3527f8a8214f42d0527d842e3dcc02582cea4f7157c50652798966110a93bc15506e205f293ac5df076e106232bc6571dcd3fee005802b1ff549ce15b906aa4e33ae4561504d8a2e4132937c5410a7a169a90ac1430cd63b9c196820306813f0e23d90348fa70d4418441b183c2069a073c02d2429038607081b101cd11767e1845d0fa61fb22fac273011217d2875c2dd0fe7175c38987f321f5319e5d88c6683eb07d48755267a4ce30aa936cb6d08d149ae1a0832aa42703fc909452d81fe14b490952698a9e07aa933ce2b07fa39fa932ce2707fa39ea65cc6fd19720caa931c5970b3a15126eac55b0a9e3752398c3fd19f5028601081f10e620282930c53f0a76168a92fc5390781497629f853b0b41496e1cb871f0bc21c1292cc6610651495e37c83649f57157c7d552558026002c09152538e3617fa7eec68b1fb941b675f8fe88feb17643fa4be9a0da2efc0ba8be8a4a301e4391524f89061282546c559151a40ca571c03115c5493607e84530c0e109a925cb5d01ae481a924c16103c613bc0d341a980b2057c0d481a70c7b00c483b46358c7a18d42a25247872e17a438252459f2e18020b4c573077505960b48164a48700ac90f52418d1612a291fc55d0b4148f638e87190c8948ee20992310f99423e8478418a4730e142849102a46f05ac35a8364a46b15cc8b152338aba19020b2c165002948c60e2840f09893b561998ed4a11f072c24b501382d6404a6a7c71909da423c6a7522f8d5a1ac42a2522d8bbe1f32915c55908961b048195229819a1062913c08f07d5410e246845f096640ec2a1843c8b6700bc82143df8066021c059407f8a22143403f85b307bd3e16207804c9317066c4c5446b88d63e12912c50d0a1e181c210522381d62d0a910c19d1f5d487e0438014a43b021400a521b846e445a90cc4470745485e286850f01fa108a90ac1070029484e30582f4a0df0044104830084b7156c12d448b9d9641bc24552118d7e15442e7520f8c6618e45954a19872a1984382405f83b6017c50c40178122005a903c053240d48362cc85930a89482e32f86988ee300343b84e959d2a0862904c0611091481e2bf83bea4070d5c85b51fd8a7e14ec2d351fb8c2e0c0a893c559224d47e600780cf042e3b32312c62512dd47de76091f307d147d615380b68c2b186430a8704a3e7033c16751f19eea15cc02680531d99183e2ba82168c1b183c3068704a3db091c7cc51e58d560da28e9c11f02423e9a8e4c71b1e093f4e32e865b0a8917de2ea85f69e533f4c79450fb8e2643ea8e2c7150db1470638b85fea3730694049800293f7155c3d2860913f546c62af83a6a32346444764fb39f6621ca8d3c57b0e0945c67cd85a09bbf45c42d449b19362377a8ccd03110cd464646582dd1095463e3d982d10bd626528c5c0151f4e011c1684b9f994e38bc5cf4d0f843a08bc68745f98e1e17e282cd059192546166c28d9b08ae31628b8c24d0aea168271ec5730b41329e6538e3ca2db481c4b6515f8a820132631cc631b1236ac22d8c5ca27b115c6c3406f80de010c0248418a23b36246d1845118b9446e01a83a2a22718ec885c4fd0dc143e637c86ed21c217ea879c093055d43a62cc85931e8943862ca859b1e89436e2b985a4a197091c8bf49f18e2607644f84db781fa03ec6db50bf8ade27a2841c4ff03461422836c17302ee314a82ccc7b078a321216dc2db11d528ae2ac8a2a95831544560454d8ab61532828c19d20d940e638c90589083076c4204c478e1e311a6a7c6a91a9d40562ec90149c2f198c70b4a91803a2a427f6c55520a13a463548fec8f8719ac3e14b5d8afe2d72743c13d21e501661be90be8033006402c412f826604ba6d2c0492279349e0158d269a7715e48414d2b907e0cac015879c9a4f3fbc05c4be397c61b7a683c5770a8930066f58c0107fa373a4cdc00d002201c2152c2a513352dee01791e096c72dec5b18c29051233ea5f1d15905650a9674882a4979f16d41f242a5854a2f3c1458be2854b0a8c15242238366088a682c0491c2933362bb840d224932e6023909a9387135427089c2994f3a1c2288ca6905740e44158da498c732e4631845518a932e622c84571b19088e6638d9d04463422659ce6f1c8a0f245d24b6396f63562116cb63045a08e41108d26995f15e41094c738e2646147e14c6d88c20e9a5dcc5af0b6234ea5bdcb7b17a60a4465d4b7b8516341a152c291054a32e25b2cb7b047233325afcb5f1a5634141108bb896bf31b45af822316c931b611c8c6c96c72d8c5ad8223176508b6680822d195d31b6659822d1a09319e6338c73089e) (ReplayFast.packedGroup 6 0x3ec214cc29907a6090c46081f505c2195402e91d9072e285481e83d3218e1c1438b84db09760a4c14a829707a20e0c60443d1865e3b9c1a78c08853307d432a82e105323d5490a429987a612ec12190ef1181090e0fa805d23b20e5c50a87590caa12ec81e90c70e0a1c6c121822f053230040fa875900ba47641cb8a150caa40f486387050e360d0214ccfab0bf9090e02e91d90eb2481c27f81f50caa40f41e990950b060b8426d8143097607cc02b83ab121a0a641a78329065e090c3ba87a306be0f4227fc5fd00b9136e776924b059d12ee0248d4487a701748ec85ff03ea01743ac924b23b2400402480731a8a0acc9258f6d0e2e0e121afc73117a50b863d99097128501760fa805d0b5215cc8ca90db1962458c84b80d70bd614f47e2814305c240044cd830721960ca2170c84f00ba16a42b9916303ea465484b8fc51962035c7e385eb21b6435429d82790286160c1cb8a150092015c1d5849d1a8a0d7c0e984bb07a60b8426e892887a701742d4857322c612741e990af126512ee25d88ec86bf2d0c6ae835f0d020ca225dc05703a633b426e88c280bb0174468439f831a14ca0a7d0971c2a0b42038c70509760aa202ec50300ba1fec71d405d8eb2481c03980491a8a3d94281805d09521ecc2468071005e00b486a8655207a34ec92581f5072e285424187cd073e4a0c278814e86e70dc4416414f8e421c1202ec7b3240e01cc0248d451eca01c4017802d133615fc02b83ab09360dcc02e81e1029d01763d9848d240e3d9432a8143207a07d47e38d3b0afe492c1cb8a1503a2017426d8b9f0d1e281477344db893613fc7af880d09b50dce4d281dd06e5140e50a81f50eb2492c903857f1a76195481e87b3028601cc0248d4500e200b4017848d120e126c7b28397136e0744281868f1ff613fc62045038eb2481c03980491a8a492c4db87b30caa050c0fa8397142a07442bf8d3b207a01c4016802f091a241c24d85031eca266c77384db09fe281462049b7942a07d43ac924b240e15fc69d8655207a1ecc0a1807300923514038802d005e1234483849b0a06266c0f08f111dce28144db823d045e467462244db8e2a136c9054f1183ea1d649038d3b249601cc50a857f0caa40f43d9814300923514038802d005e1234483849b0a0607847b283970d1e3c447fdc80d1ebd3c461c290831881140e7e3839704de140c02ec1d11aba0d7c02e92588a073d940f08ffb24b21a3c34a87051e221aac2818c41934e2e7e6208233173d3fee17d835b0a8a1c143438562936f319c4d34907937a1d649038073009235147b289b7240e01cc0248d451eca311c02b83ab03ba241a3acc1f50092425c70a82d1019601ca0fac1f500e50aa630a844283eb40541548ffb03ea015c1d585fd11de1c440ee8759138d40f62bd866b22c540560248d4503ea0aa402b83ab202a3fec83c83bf0a72150447590a111de238c81e88eca1431c7c92250799eca17f416d503d8b1234aa80ac8cb1ff707d41548b5d068232aa7dcc7130b12271a695d03d2029241e2c789c69163132c27084d9116107d61548b5d009216a47d5919523fa47642ff87070dde3514066807121aa3ee483c8b4f03ea0d0469541f5918224b448381f512393ee63ce82b3055a3fec1a78341065a208c6004f7987fa0fc45764d0f8e2a1a6431d84a0996315ec32f91629957343c6588caa9d9743541f44ddb8092436247ac4df09b223d2245c7ab1bb50aa6154871b23b217fa154c05707563b2c4d682a90d46160c2b99163093a0b6c4d084dd12d90aa676580cd00923de450a80711a8a435401780f30382122c34786950d060aa424d83c10a7e15dc3e6870507d64a0c25d84828553122c76580491a8a3d9425086830d2a033407981c1135a01c44cd8b5d142a0ce48d782a90bc600bc4d68fb905f63fea7dcc80d1a0d0aa638286170551122e76589ad0d4601246a28f6513420b6c5ae81b30916126c7dc448b96ba01241d583c111ce15ec09a8d2b11be196424588ec9f732d7402481b31d9635144d686a31eca268416d84a10f86015c46f888502663ee44724ecb96ba0eac8ca8943093a0b6c11181dd11da232c4718ecb21424052154c339235e0c1c1ad8353055147662ef8d049df3077406285d91df11a7640c869ca30325b443382e511a10b7e16f88ee9abb0c846ae50fb8dda187a86ed05d03c2074407980a31d5542be4db82e111d5400e84b88a5200529f629d8a7ca07f0f9c79550039d820b3271dd1b5045e47322a6c61108850f8e06883e28a9338ec2a68ce90a92339a7f3c6330c7215127ead1d91c4d307e66a82971bd50a1684b8ec080030a14000425f809200ac90e4001856e16c460f800104bd254e9328c26886310c428248778a864a1240ec81d12a60b6443b4cd7819a031c1f44cab9a1e32ac1148cd68c031c5c3004d0f8466343a7c9cf01017131de2f0815298e33f9c1594bed868a460413043e387c61f3250fcf0d1ac5224606582d0800b00141d147b1819a48b23a7c0c31faa428487d43d3942a46542c183ab00ae077426e896d0bbe160c0ee84dd12da0f4c3d887ad0e9e1fc429291cf0e0e1c344b789710b3e43a44688a191122256226ed03f1d950dce1b98eca89b7483c31c8f5e829f25948b188950756015c468849d12d6053c383871b1f2625b41b9c7ef0f56))) (q (q (ReplayFast.packedGroup 6 0x16aa86ec617060912f625e81c8a19b48bc2614d2d872634b428b50a18a2e1b641c98384a11b177c493506d958e47247cc4aa5954a43427e6c5fd1f7a45440784f9b9e2e350a09dc13b02250d8e8468362976738d483d8bb280df48a40374f7b809e012c0e84de3838a3d3c6f185e308313d7e22d80250ab207bc54687630e121f1c40f8f189ea7044430e87729e33181c9424f15803e05cc7704ca386b2074264ec12b1907060c0e84c7d805a180a490c9211906327422a8c7c990711242258c82924324846514ed9811a0742172c0c30baa0b92764c3e907ce16e42604ec78dfa15ec79683be88f711ec7c84e138aaa07aa289c5131c253afe2898fcc97b7144c5ed49338a2624ca74ac51321411a1e28986869abb144c8fd469d8a261a72038c51300e10aa628982a89833144c6ae4bcb8a2643725a9c5131d8d17d628985f4961f144c9234b038a2641b257dc51317952bd628991709033144c40c46158a261852306c5130c192ba62898e949433144c50c412b8a2604aa552c513183129ee2898f9a8c2f144c30b4a518a264332521c5131e3128de28990de9453144c7a948298a2620a2512c5131ef51b8e28986e28d03144c34049ed8a263d7a4a7c5131db11d662898f148e0b144c76446038a26180a28cc5131d7d145e289870483a3144c0e84241865e09044a78b528a2b144c70983be8a27290c28a8513146d145628a8a510a2e2a941178a7a8a27146457d8a2508be2bd407e84471452009c28a8a5115d22c3c54686b90a25145651489ed1605144e514855b0a322bec28985150eb22b22563c04704923fca514cac70a3228a457d40a182e20a7c05052938a8214f42d252918ada1d82521c51914862bea2d1c53d0b45492e2a08646a437259c1d68962a12711bc0024743848e1d0a83fc00921252ba628c8afb08e22ba2091c02d02453e0e2ba85a49dcb008489345178a26145c34b84a69613156483f4ae98d163e0a50dc6970681282e3f88eaf2435146650d85150a32282c1f24ad1a49626124e5c0091395286e58483f315d1282e29d85150a323d441f38ee514362b441ff8a0a94370fe41fd8a1a9deb0e8c1d080091de9204e0ed8812a51f433c7cb85fea51b13b4886528b801601aa7e6c02b1f992fb630485510d7e16c431788150eee03dc5f6528581fa1144212527588c23e42932c55d0d1a2b2a92dc4df09a625fa925c89909ae25fa922c7631ad148b61ff8d8aa1671c2c2e390b2a43b46bc19e521b83be038a8dcc1c7038246e2324c55d0c91384e0288e12a41705ac35a91031f160d928f9d05d0349478e04885bd04ed46a61f585b90dbd469e06a8014a32302bc0538eac884f03f421351618aea15cc02a8014a2331aa436d50db9276258c4ac87f512cd0b4e04182d2a0273cfc80950b58e16171c85a50d98cae481c3e150bf8dfa1bc434c49338a8a20a42d04813818604d4030840b126517e60ed8061102617e2236c37f035504a601a810708da04a25edc577234d0a5614a8bdaa15f3b049408bcf23e5428676c85bb0c69420e1568cdc852b0a5414b8c36a0f31824893503d825a0e120e4c1c703913ca60ee8f2883f31aa40fc425b8052096a3dcc55d217d0b5e16b87b8979302145e44f1182c63c42461c0291185409606a92748fa704343e950158a9e486a7b5c47522c13cbe289925a9883021462043e38bc60f8a5f2cf2f24511ee62db87b897932f948d649c18cca27024e1c4e7138515e62bc8bc88b574094663415982b216aa796c0cd0f992f7e7b58bde813b02742e58f2c9ffb46bc2534ffb87e62e627e2cd63068a34ca7d5ce7719ee0a2c6aa4fa5a3ca0e027c3c3f307fe306a7a3c6a109a60f647fe4ea78d521b723eac0cd072a050c3358f4716863a9c04180f28dd3078c27c81a488170eb43dd87d508161ba48d44f7d850a461a788c2f906d13b562f588a49d2715d41248f7c9c7712343d9436186ca0d844aac5bb1505207e4aa881f22091a1e33d86870e0938360ce8e01810e40226e1cd931b360fb46c24d2d8d5e1acc9064cbd9ce6182c6e14be997d23e921b8c37112e127266038e0502e631d20ecc1d909c2026c4e4481d903a4642622c1430cd62f82620c2a7240530263038029089e449a5f3c66106552e7e355837b1f19285659c8e011bf20fb470649078e1e241a4dbc7c722550a2627e848285070a0c14449a59a5a33041458d74866b0cd44b742899a5a33041448be685cb0b947c349338e6a037a483c5891da9206e38f85fe8fcf404c28241c983921c121d7c55b075d1e3e2ab860924261e3c40d87e6864f198419342c18a1e14342144137858204da461c55b03d901062b6804090a31a64416c6f70db51e8e265894c8eeb171c73b475982de1412398c3ef1cb5017e387858b00bd140e2288e8289ff0dc436344db838606f40d3441f883e32f4681441f850e0a846ad43d383be107a1e8c0d71d250a6629c85410b264912121c619087907d6814911b0349017650a81f5072e01748ec83d104861c6c86387048487090c1e988c103ea01748ec807305c2136c7d08655240e12ec37281e1048617fc38b83d3212a0a641a08ee7069e446466d43d18af640f489282df8caa425a14cc24303ea01741e9804900ae0a6484b814f1f42465405e83d111820a5416f84ff11d50b7e16f885089ff478c42543d18e3e) (ReplayFast.packedGroup 6 0x2d4a3a5d25d15051ace826826d04fa49742f4ca830b5509fe3a5827f029217a2073c0e7000628da1c3c59d0cfe165c4f68b53070e1abc3599262a09b09b42cf829321de4c8c0d0910f094e3ef40cd91b9014602a40f0904d00ce03a47a6504d84da167c14990ef264606848878fbd033646e40c480a3015207842cd85951ffe145425484a704da09f44d78aa524a61e7c00a47598726145c3ac904ca64709f4136859f013e4c8c149532583020a5c7e75323a62a17fa877c0f104fa09b42cf809f103609b42cf8249049643bc990c4a70f863d9a979d2f30be94c7e01591770169477e8bb86228263028c09843578b760d5a66ccf771d5a074265bc6b523bd09fe65b8d3f04fe336265bc297196d02c601580b11d7d4c7640c80b8a637058c0e8810906d1476e8ed8866a5ef003c97b435786ae09d298cc61508813be64b18ef912754c5e75684a684db17f413653158e2e0e22989c2f922014c4629c8fbea61f144c1e051e98c1a191c29c866c834b07840d2426d84da47a2986c6f706a60cb2985ca2515d12d4676485328e971d2c14b8b50983f1b3c60f4a5394a606fc0bf853f15d14c26025821684db17f413651478b96451a1e1c4a7069e4852136c26d07850cfe19f9307904643ba982c71514314bf615c91bc87870f0c46852fb8bc20e5c38d8fd30a2d4bc60f284a6a3674bf4746510988ae2482830c92108b63a12826c6af0a89199e82686670a8926e62a1827884db17f4136498993120ccc4dc4f638c2a120a77dcfe7217d33c68028369190f1acc2a24a1d943a120a63fc0170a65313e51b8440983f1b5428b4a8597b60efa410cc8718fe0f1c5a446698cd219942a245e9989e20822a4c5430611140e38a867d161e3f9a170c5b90a2d09b68b68ced04da442403480cb072e0a4c13e80eb05c23bec0428c410c9628dc281824f21e20684891907b1de214ec24f8b1520c233c44b6450384fa0914448807522450b86884827d013e22441038203150a09be7b38c1e84db152413681e11ec509b688482e11df6140c12782c5040e0a4c13e826f04da0e02137c39724061a1c2b1838904de0e02281d10905c23bec03380cb072e0a4c13e8245066e46cc44886fd0df201d42f485e51842140c0f081d125e2004c136814507060c047f384910c3d4bc613e8245112201d461086f90dfa032c0338069072e192c7ae8a3725e1140e13e8245112201d461085e50bd21be484b8efb05260e241c08fe704da2c4c97d85290a05152688482e11df6019c0658397052609f407580851882290c2a4864b031206840988a3703a20424982824f058a1a1c24184a10e3a14aa982c24511221bf403a92f118413bee149827d230e3f8c1038203150a1be403a8c21217e184c31990908a9302140348efa8a070e5c065864b146e019c034829304fa091444883890dfa01d42f485e518423d747f3861e85c3442413e809f1122081c1018a8505c23d9c87742e184fa027c44882032212081c5428fe30a92019c065821b072e0a4c07580851486192c07c8a37260a05bc0d0813105c219dc8a58fd5236a475c14b8ac908ae140a982c27d013e3f8c0429109260701a405c53018f3e044a97fcfe7162611bc1d4510984a244241628948a5e31a3c30f510984aa094410180cb072e0a4c13e92f122120e241c0833d0d564bba344c67d0d12145a678c29306d625a44b5897103ba33c2137c26f256d4bf622d84591c6d4bee033806904da0d3c32584351c2e128297cc8910df21bf4033806901960e5c8d580eb0c963d7451b861ea5ef004c0a252f5946e120a979c35503a14bc6128820304aa0e5c1498fe318820cf4977c6830d2a145a976d0d504ed372677384a69b8f438436f4b819702371c1e38dc8a5d707040e780f4a5d303d40e78f16a5cf022406c52e58f86129a971c6f50e0617ea970cdf51c0e0f146fd52df9d5a3af296ecf7706cd352e6a58d56a5b7400c79552d9971e381c1e48dfaa5a73b047954c07a5a6301a96bc08506c209ca96ad0bf22294b4e06e8b8ea5a31c5c2fd8075013e3e5c31990be943b1414284922f14394b3e0f9821103a23aac57452cd8e2a1b6a965c21720ba3aac0e852c9a3fa09e2963c1c5258b06fc0d352c38dee1bb434c529b832e062c0e8506181960e5c054815f00b229448308f7b1d5a4a6a7d4c48d1f514b0637c802b01d6019c7bb8f5d06c94afe0a281d0a57b011c6a252b9872e0b142ba92b8a577034c59652b98b424ade7e989eca56b00cc05a4ff9848a3fe2959c31722e54ac654185bb235a45245a991fc85270a4c66d82971c114abe015917ca55b2a0c042853f255a09ca14dca2504310a4e14d829319f54ab600a821902c60be41b052ab820a0052954c6bd0d8636020ffc1ff1b3d4a9e73b85f11b354a9638a8ccf9e8a1b62449c89312dd09c617c827100292fde6678bf71b5d4a8e566832a9a6b33b469a8d9ea1af2f5486b8cc8a5433ab424b529f998e2fbc14f8d7aa53b071c0e081a4a5333aac1959299159b1bbc37e85fe8e832b343a0529b8212051294cd299008a01b294ccbe7065615c42d0529785b224ea94ac68d06812f368778bcca4a7126c24b86ef0dee1bf437f85ff15e9491e2ac9116979b2f346ba51fba20627722d2c27723fa09dc311853f24a616928b8ccd51ada087468650df844a08bc65645ab9292)) (q (ReplayFast.packedGroup 6 0x4bb614e88a38942140470b88a2a1df024c87792e286e30dc44ae4d658a36131c6b288b8a57f059400a850525e94af612585fca0c343a43468f8c9f3f023413d4e859d0a41847cf8920a347468c28240559d5a123402a52b184623402957c4df09c222ba956cba71c4a0f2c73a529f84063e82777c7171ddd489e2cf871725c6441c14c92d510523f9a90ed2070ae61f0c1dd50079eea465480351db958e1f0c91a42f3856e0bca8e1c2d5008e0952333c6670a2d1e0e12385fc83d31e0c0f44eef9dde3e321e1c5fd0786286c2fe499393260c028dcc91d125a438c49451718bc232ba86fc3530605023e04783e6843f45c486f821ea3673dec10a516d84d224325c0c6bf175926c605180a900291b965c086bf136112ee3728f1d09763ffa861c60d227542563558f8c9f4b3e941c4507d894e19ac2574feba14e07c27b1c3e10f613d5e0f98213144b08445124eed8a7e3c9a1cfcf4f073d1486494892d125e14844914d7187922d624adc48512b535ae0b284be86db0db444a4d659ec212fa443c4df110d346e1ca8eab002a0744086832c97134bdc0e846b782ca489a25bc4b70d6d263e4788331131d233e4678da691b328a495f424184822e22443c4e9110d233e5bb83c91b211e8e46788d311b623243d188d899db359c6b583ed1ae1087e6638d09043e35b2622c39303a109a613485fc96ab3f9c36d412b806204aa22bc4572365169662284a684d309a438d8b550b49337668983ef1a3533665148d4484d309a42d54a3b80ea28ea134c26923fa09f42d28a831f424af48c192b100ea331c6bd8cb58542367a651c5bb04e932661f48f2a987716ec28b45a584d209f40788b63187616648e490d50b4930ee13e8b8b16c609a461d8f0501961c5c07981e1071130ee07891fd25d92f7e6b28cc1054235d25b3cf7523861452556c5610749296688c8508948b0e540a18ca31dcd28ee5568d8a8cdb01d45b3428b80ea2964540828b14890a7e2b8866c84db3b9c7b3426997e617f42cd829f1f7e09f413682471f4209a403a89ab23c641d2136c26d04aa16542cd824d053e09a410d807504fa26ac51d820904064ab48f180330f62481c6a14a3b80ea26ac86385831f7e0a040f9821100ea09f47cd8d4303c20eac90391730f6242542de8f8906ca3b7417f86131ece25bc8de8d771982359c6288f5f1add09b65f9826d0bf90a9603a8a3a84db09247d0829f04d201d413e826d13550a7e1348b8a851b01d41528bdf053e0a3465a4bdf80ea2f7a5c5c075253d09a65f9826896ab3f3403a8ed1169f17fc2ed8f3f20e92ab603a8c9884d309a42d549a580ea26924a4c027187522a62ac8ac890af2b34194426984d23e8413e83551e0a460c98a4355849217f2134c2690bf90a5e83e88a884d309a413e8247052e46b4899881b069e4874253433f8aaa430a14bc2690527092c078426984d217f213fc0eb264d09a613e91e300ea09a4078915120e909a613e826d22660d3c1aa9149049a09a43778717071226bc0f08329129109b60349149235a021489980eb01d2206c66c84a684d346b42ff40b19c563fac63d406b805601ac058409f83963b14168407599da09b404f8697067e0e5c04f827d04da09a403a8293109e17840398f01155a46e413f409f84d20d04149807504da09a4039827d013e215c7808aad04fe213c8fe8b15069e0a5c773881b094d0a5e134807510460a5c3f2c06100ca212a058c7e5016109a6134807522d9249e334832c84d30cfc1368269049233b413e8eed00ea4aba134c33f20ca09a21e1c59f06790a5e5aa8297171509a61348cec84df18347b1426984da0cfc2ca8269048e3b3484b804d1f7a4c92134c26d0b363efc149826f04da167c19f824d04fa01d404f8f01155a09fc1498189094e01d413483970586074424a9324870f2524126433f80ea476a137c27d016e01d61e1826f19ba09b4493827d067e01d41cb8387169e0a4c86a920316a5249e19f826f1ead0f0e136833f04de16a219fc927239209b449390651fc20e1c137829304fa47f466e833f21aa0f0c13c4cdd870e03c2493c27d04de0e1c493871b01e217fc86a862319b9249e13e809f070e09bc13680f10f3a17fc56386ef124e0cac98350058a8a40148804387870e09bc1a083870d2e09b2493c26f06810e1e1c380cb072e09bc13e826d0526249c0f080a3031202a499182d11f4201d2991c5751ef64b2a493c38701960e5c137827d04da0a4c95885a900ea0b449918fe280eb01d449352b1a62a3c121c3c27d05260e1c0cd92fc870f0a4c958818903c209f4136826f01260a4c7de800326522a0c1c391fca65309fc5149328a56309f4868826f25624ca66a2827ea56309bc13e92b104d94c9e07485190c95321e1b486af190d4be62ae860d0c851c1629d8704a1df3ef400149498aea2ba2169c03105a509be136826f21de252412491511efa3caa877c26f04da09f45a791e3129241368a88f2a929309bc07846b39e6e02ec5a9426fa09a09b413e826f04921acc448807518421ee497c46b384da09f414986b30b560e1e8a490ee84df25241c3826ea64731040428e8f16a546e66208b52870f09b434b824d072e0a4c13e9183070e0b142d5426f929209b413e809f1122080c123826e929309b4359829304fa1a5c12681f304222524877cc41235a) (q (ReplayFast.packedGroup 6 0xa4e37285990b2605343308395101620a48b68299052647446a290d5256e3f9c15685e1173e2cf2405c80b0bf9235e05580a50d2e1e8a405c14d05260e5440581c3037a26bc66c879c90171b940a6866105320a4c2c991c90e3617fc863859922da0cb4405906d037607840788bc9140e0aaa45cc3f91b35202e14c8293029a2b3440547a39d560ca2372c299052605341a08dc886ab0ab4443827a853345b40a683550e3617fc2fe85991f2e184c17d82990bb63b748e490c71da20a4c37280ad1f7a3cfc52482ab070a471445c8281098a140424d81690d2e235c6b6850b0f45235e3d18fcf045e350a45cc3550e3617fc2fe85991f2e45b414991c90bb6053417d86e50d2e1952372c0f1262a0ab2329c359055510b622691091c650d56149814d22da10b478e85fd159a0d543728b5d1f960a4c0a68acd06aa235c45c8655066a194a45dcbef1b0a0ff46cf48b9a2da10b435185df238205ea372c57306561f0c09f83c08ca735b4285cb8504623352216c5fd05260534285842d0caa48743298f990aba45b47de80ad218e22ec7c688d7066a16944928de7117237ac37289ba91af0a4c46848bb829a10b42858655050217f4149921d0ca645b493780ad054e3f847f98011060e43fc46883350b4a249414b8de68cab45b405280ab1d560e5432a92a2885b05348b6850b085a221e156834f05651ec68b6932d0559195607580e9008e19540e84783846637a2285c29306810d5618b831924d50a4e0a6916d06aa0a4c05580a50a163aac3c187b10bfa2b34123832c8f6345b486787b1253e17f42ca82ab1f120bec4ee4783829a0d5419b8783110e091c7fe4887829a0d5419b8783052645b405580a51d56441c1968209240e1e7e21790108f0705341aa916d052602ac0568a5b066e3a6495e850b072a129c25487831f7a16542cd82ab1d821e7c2348887218e3bbc9328a1c910f06ec78b479f891a044445590108f0705341aa83371d324af4128450b86aa053419b84a70a161e0c8d7450b829a0a4c1aa8337094e19ac95e929f072a3a641288fbd0b36142c38b882921c23b443338f3f0b7f054c83a450b852645b41aa92bd029a0cdc74c82510b36165425382a7014a02ac056929f070a0d4417d82f906a63e5c2a2928f202244042df87070c4e409402a83ab1d92131c77c896a85270a4c2fe442f894e1e7c234429385260d52216d0d9094d0d560a6916d085a02ac052842f06aa142a217c5fd0b3e10ba32ac10d2021194e8b680ab014a142e75592a2885f16540a6916d085a02ac05289c10b36151441880ad072a129c2548ee70f8619ac52d820912664044321842f05f2120c86c8f630a0910b60a6929f01e2142c2cf871b222a0a6496a85db0c6a10b4250450b81e2053494f84a7085b1f0c56385fc829b194c8b6814d0e2e3b441e186550a16221c05580a5094e12a4756824d240e433c2fe928f085a494a418cfbd04a9142e329916d029a1c5c76886550a1602947e688d72381053632a8f670ca60f0c5db824d03e619542fe84a722da221c05280ab1d5a12a47de80ad0b3616542c18acd218e0534903849717c23d84231842d1bce3d449478f970a8a22ec45c87070b7e37ac41882a70dca26420a6cbb70ca60f0c12686550bfa45b444380ad0b063c748b98fe11f960a9c6e5814d12dd2ede32985fd110e03a407580670caa12a4253916d015a3ef405580a50b363ab4325879f24a647648ca85ff0f621bd40e893270d6e29f495f4aff9bd6373c1fc8de6914738e472a83c7176d221e078850b8ca617f432a83c322da0ab444391511d82142a443c4a7095245b415682b304923e842cd85950f623c747c489dd01221254249848d218e42f41a7864b0c3e11e498046558ca61c6c2cf8fb10786194c2cf91150caa470c12946558ca60f0c2cf871b0532019c10c824e85e7344469f8ddd05e635d2329c6551046194c44385930b3235943298655110e3dcc1e1821f15fd221e38b83c30bf6176c2ee8efa8cab0f0c32985fd20c619547b98f3b11a1195645185fd22da221c32980ab014a1c5c7689195159a431c98b8654914717f432985930b32228c6b2c3970bc24cbc95b48a38bfa3dcc1e1916d0ca6221c2cc8d651e761a2c5cf867f015a1c5c76890e90db23ebc87785171f2e0a044518f250f4535968b686530bfa1a2c5cf867f110e166405687171da203ac07491c1218e2c4c4c992ed1f2d2b461bd827a910f4c940784655894e12a45f0849708c63bf2329d333104619520a6c999112a053432989588cab45b499588870bc24cbc7d086551e3a47dc2fe8e93266602b41e190c70502129c8d1900d1bce35945684887910e4ccc4114a238ae215cc25484a71d5a125c2179160910f45b499593350bfa4ccc056858311e223ac44388ef11be194c5115339821a0742999c71b1e0a4cca99ac5fd1ee64cd299bd075044a337469053358786087a999c5fd1ee64cc61e18d3d843e2342686cd3d20ea0adc686532ba65603c2991c82326454cbe8b682671fc14cae992932b10453b2e7658f2aa65b1e7410085fe94032a041fe8a00a6571c6c76885fd22a245b4994d2d305594c962fe915126470f0c600429791720a5a98ad0d504f5235e45288d398ee41d209cc8d30272235a4e2c4e709d2271270bc3011c2e0c0a983cf771f3d4bd637091190a01) (ReplayFast.packedGroup 6 0x15d493e462ba3fe3dca297c6310a5e18aa198c33112b11926342867913da18343244ac78ac24572529c0cb02fd28c60848306943b01d45ef49c388e214224c8c4732219059e0b38d1a9167270c459408f82ca023a1a8c31906a207420b3c01302ce074245ec199031a0742050c0250d7a2a32037c06f014200ac51888bd0d2e34f245ec0a1005628c43eec22311a101be03981390b5202846a2804901d600ac5188057143a294c8148341195622f48df84990a561bbc378899100de208c3ee48bd814200ac5188073027216a46a280450092015c83e8823239a22f2529c3410142351403981390b52012419a8676943b01cc0508d45008a0124075802b143a46fc1a08ac70a561bbc4c88a52958f41f4529c8231ad9287603980a1027216a46a28049181528163668a7a935b198468d416382c633c24cdc195031207424c7c395021242aa490c5391f69235e03e810982124ce245ec22311ad10b6742892108b210b23ecc6ff0dea1a622c6c58d14a5059e196816714090f9617083e4889331542248c5a8e5f40ec2a1927886bf3a7c3098261821a0424622830283a70b841f541b383662fac9168d88836706cc1fc83fb17e906ce6d483fd17e1048e5b1834f171502860d980a106be024484140a183a634d4017915103662fbc6638d9d1b3e00842a7807301b60d7c03b8013018e02440798d33055a07842d8812318b202846bd838106860984397877702e61d8c6cd87e91f8636821afc1d300e642f40178ddb036641ec4cd912323c21184880853b158e3b2216dc35f19c1074e45d805d03661f6445e832f18ce160c7908a1d05321e744d682ad0566335c96989fb15ca03cc91482db13ba32e40e985d106f625b44c785c718e5319e45e88bb047a234260cc7150d3122f645d805d036630041a083390d061a54347880d072a0b84039882f0532335c15692d3012227ec20c903b25060d5445e49ad8b6a16f415689ac958f2b1c1f542e18b6a0b824f8c8a513e126b67f189ac97ef00bc7e14bb9896610fa0d9d04d036508f611e822f19f106ce4de8f2b005e28c40d988d0976f250c8b185e71e590cd619a88d08f071e0c66a4b218b7616dc3444ac7a17a42e420c49bd97de364c1fb8d9e8b1f1fd4473458d8b1e16344de4a538b1a23b2512ce05184a05c46484a1d903a213c15689fba18a4b4a4fbd00311b127c679b851685bf0b7c86249c5a506145a480c35913ee0c22402c2671009235e46b8900938302441574991a1aa28c480b494ba18a3b0247ec15f1f3d238662c84591b41236600b923713b9235e47090e311f9233637c88bd8c3e2caa43bcd8118a6116c6bc45a38a82168a3eec8e711da238c3ee88de907f2cac20c481b98420b42405d01f210d16362c6858911dd201610785448fb304e4039469f803a1a7a2ecc71b1a590a5614a8bf6890f176424347d380ea34ba3d8c24b14351b961618a528cab134c85a46538a7621da30dc45b13f513ee03a89aa897701d459042e780ea0b9a176c07505d90bae03a82ea896b186c86f44378e324a3212dc07504b50fc625984670a760fac009853d08850b8e0f98a24813b0b8c04e41a986fa06a2174c07505d10f0e1ca8c1885e713844f8429d88c6456a14cc07512190a4e4e284e5117909a645a89c51165087e6c28d9307e22fba100c0d903a105b66628d8b05462faa0b5cdcf18d6116c6f6414d80564a2c0594139829a05ac2fe91c1221e1c7c76884ed179e49ec8328201029a07940b680f502d6470483285fd0ade3eec38f8ed1017a26bc2e88acd05260f0c134849d043e04e2134c14d22da05ac2fe8acd02da26bc83281e5238215bc7dd8fdd05260f0c88780f5018e2e7c59e871f1da203247ba84ed179e49ec35c826901b617bc2d388230a8e087c1798bb90b9e20143b681eb19a10a4e195869724d505b60a6816b2382443c38f8ed109da2f3c2fe927b20ca05b4100cbf30b7d05b68b6814d02d6470438185fd0402079488784fb014a15bc2768fdd173e35144cd816d145108060a6916d02d641940f2871f0fb21ec20b5c5fd029a0a4c2cf81e5097616642c9849f20ca443c8b6881b218e176c0b580f101ea0a0405680ab1e7e141c2628edd179240147ca416b829a206c38181e50526167c25d869720ca164c7dd868b0cfe127c24e8583221e45b402b9151133643544528299015a02ac0748d45177a141c41f88d9008a05ac25a8201053a319c686894a853b4cdc47388e311960eb46954299829a0a4c2cf81e50976206c8a885db1d950a4e0a682930502431c14c881b01e241945e4836922da02b47ca4299829a079414980f51036176c66b8fcd20ca16fc0a6916d10360a4c07881e501ea03248088111135e1c7c7689007159a125c05e856f0ba241947dd82990786208c79d81398272233214cc9af24d50a4e0a6881b0bb6079438f8ed1200e41948a88ac705260a6479f85bf029a079438f8ed1200e45448328ac722da0a4c14c80e9014a02ac566933123a2346a14cc14d159a206c887871f15ca1e74063832d2646433c947864b053a3a1c2524293a2da053440d870303ca0a4c05580a501d23d740338a2924de0a6421b87d30ca50a660a6881b03ca45b414980a501d202ac7ae806706821952149c14d1036176c832916d15ca031c1aa414d8bfa1b948b6814d0cc20a6414988d701e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d641154cd183361e424bcc97910cd2fae6db8ac88b031b6c2c0851497272e6c7fd8b92971301d44964b0f8406425a47cc8f9112926de79b90dc929b243c4828915129a242a491c0751245222676484be908b12144db478399a20e12285c8891b9508f65f5822f845e142a11bc237047a1e0a11bcd9d198e08dc6b648439086137c42249839fce3f4c58748b585c60862444d25b0996260a43fd02d111121f613d8f9f01122e22149c87f10fa134c440426984d222d4149504d89be41262748898a05b138447f497d823e1b8a4bcd29711a121fe26f84cb10fd136626c897909ca261226cc4d909be25f277dc2c325cd272617c89c8954b391c5d383c91ce905b603a816c84532a944e54001845200026bac9db1df52fb63458d7492030234480469f8ab21a7a147c28f17d91b960e286e49aff16dc6bf50258a824bfa09bc713026d2d9e2b98b669f374bac7cd40558012015280fc6ef23d1403607492ba97970e545e5439f83120e7a802c0e9258132760188c9c8c070e543014b55810e46a2512c71516a9224e090811f002905de0bb8a2490cb224c8a582dd10c9223e26a888e821b0c14181810d1ee10db64ae836d12193a9e38c84ed1d4d0a1614291e29aff0b1c0bf48b79afe22dc4bc46658a8219948ff4ffd889e40ca106d01f041a1bf480b4fc59f8a35ea371c1f304221b8a333c6ef0ccd374e6e98268975316245d44fe19e1e29f27edc1cf0e061f3244bc4cb09c2225a74bc7cd082a179c1e04a2b945636623f3c7e70709317e19b8251058a0b52470c8e11b35315e131837096772cec62f83c918ad272674b801490e3006c438401f9392007c0128bd2939330fc0108bc28a6f39e47368dbd1cea2e9c29b8cf682ef05dc4e44d559cb633dc6aa8e79156e32427e6c205210d3f2e84382188677417c1b286f706753f0e2328fda9f6b06440c28a289f6300348f74fa19b4a12927cac31b06a6145a7b1c0d108313cee30384289e6f0e4c1804f2182ca131278ec26505953c5e30486298c5207aa77dc7af24853be677b80029ddf0174682909702a53b6612883409d9f1c648864ecb8476129a4abc34d22e521ee4ab887a869b3f1c1a640d3a31e034c06b83bc869b0d3490385392149111624c84449a23063c6884c07980e35ea10ec227043a2d620bbc17502ee2f0a6f1c4191bc64b124c9c28513b90b2656a8d5d0592264a5adcae904a10b2e7d382ca847f08fc1198b5a94170d345ae451d9416147275ecd9b184a03745d346738e2219ca4e2c52713890f467e3801707a13a5688e844d22793a1610382c5256d3956128833722e538ce6f38ece9167029c057801491630c5c56a44d191621344459483d863e0cf2100cf7b063a08021a6cfc7240e20f48af82ca86770cec1a64a7d89fa11b2493ca7d124e0cf2717c1f3042137f6128833715d12dde8728cc71b3a08e45ba435d9992369c11c8b7683930c6418d835d039207426fac39306e30dc444a45ed8bda145a068c0d1234d379e0c9818703a1377600591408bdb0b8c2f64ddb99c2344c1108b9486bb07441ae8a309baf123421e42438d52090a6e9c4e709ca222245bc4cb12ed22ce45888b289a3134427388b69b97496c4c24d9782c212fa6c8c6ab1ab935fe26c84d112fd038604d80e08047008c5e946678dee1bf437f866684c309841824ca783e608440cb818b1ef61a7264dc5b91e7d2ca645e85088d3b065c0c5869c8e771cec5cd83ff165132066538e2f1936113c64044c5a45e13126bcc8850136212a6bac479227528165028fdc9a7f36245bb83c71b212e3654184fa8a2b3d1436d45138a26074428a80d100292bee38b8dc6932b022476c485d82fe4bca115c10515f508962fe8b8d10ba08ac2cf849d0e3e17fc7688995044934f65d6844f17492e365c68c00845708ac69e8d3f180134f669e8f669acb054c6b64d3f8456093469f8b8d90ba1c7c2ff85db1da22e3269fc8231a7b1f0c2524c4ba1c23bf2038c48f00e108ae115885d0e3e17fc7688f050932054c4ca8d42845721747758c4b04561c7c76893288457217411591fd0e3e04e47688f3f1096018479a4c4b827202dc61dc2991175217642e85fc950b1284542849696c31b34343485d90ba167c2c98b61072a2f9c3e181c3037a4c3c7c08225844a23425c2c71b0bb22bea5b0c85d0b3e0cc409c8f3b24122e1242ccd811afe1af46be423b82822162112cd43047608945b04c05891a2652601cdf51bfa0fbc704429180ea0a42137c49b04de111242ed32110b90a466308c4b05222efa4fbc09113ed2f7e0ce900890bb217409c8f3b049a2f7c425485d8272024c79d824d109623bc81688ea90b30354824485590ba21649008854915b452461d8b14913f227c19988ac8117022c1f54bfd97fa300c1fd83fd1be1300e60283f9180534be35583809a5b11cc28445818dee1602688c11f0306144c00a46378c6e18fc2a24d0d815e029c80b4cf1903202ca5fecdd71ba60ffc5fe4cd9864e0cc221ec6150879202e2f0880a845f08bc11d8b5899a332dc2824cb980120f02655c6b90b9d0cc619888d0918f429c0f648c5918e2312639c3ed1b2d319e0ce80b68af7481c2bd4c5b82120c12622c573261d2fd674a864897d7331c5ba82351ad92f7e8648d6c8cf329ec2a246698cd20caa2bdc7c307763af42bd832a8c63) (ReplayFast.packedGroup 6 0xe041be8edf05110e0625391af09520dac1c0834f06c6123424184f11e4e41321b1c093124a16ac55e435187060e2417c89b082ff07942f68b671f7a04e434b925d067a3cfc455817f094a46bc234811116da26c46a7838882ff079424c90390706464c1c48fe5090602a405189b11eb23aac51b930d019605fc1b1423b84d604e434b925d0d2a091c1539187014a02ac19e8eab06a212a4253866b235e08ec1bd8edf090613c460f8f270b7d08ee09c833d235e02b41c287210d064c347ca823b1e6d0d4609c8697067a091c1539187015a07942f68351070a1c6476790390d9e129457a866b114e307a1a8c5ed03ca02940558eab054e091c9868f11202244044558351235e240234acfbd04d51a0e15380ad067a0e149868f11202117b60f28ffe85af388c73883ef1cb10a9638a918d1b224b32135c0f104d60b5c05480ad03c2086c14089af230603d45a1910101f217b40d884c709ea0a94164905709f62532152c28104a20cf474c887125ae0a9448645ed82de068414c8da111c231644548cc6896b497c1d242d784d60784128918305ae1efc8b9853909690b5e16b826b03c203d48c18281015a02a46db890c85af09ac0f0918304a202b416b83371caa421c25acfbf17210b5e13582d704a2078414089af16863dec19e820b077e2e4216bc26b034202a412881e101ea44041409183135e02b409c833d07063a6418f813b096a1c8416b8cb70a163eac48644b58a5631b4376853b10ba4242164c955259909ae13585ed066e12d4164868304a21c5434a917317211a5612882071bdd1a0e15c828104a200cc05c80851ee20c04671868322e64b62341c033231a3e4a2f6c4b5059209ac12882811d320cf4621836d10e112d625a85ed04d60b241c086ab25de0a6434182511ea61c5419b82b920da1dcc2f585e50a7a404c1f2902520e917b625a826b05920e04355828123ca02141288e8f25dd12d6128828105920cf418b82031f4a02148f180b905320da6019907485930b24128826b06d21c5425a85ed05564b346f786a7040e1aac52445ed8dc211bc52c44b58e2a0cdc140825103ca1a4c864930b0a7e1aac84f436984a226bc1409019067a3a6410482030416310c808813b26023b3c38c87831bdd0b26128826b054e0dec1648e9920de29cc45885430a7a3f8c2f590251c2a2e42164c26b054e094480c82c9066e0da44ab8b9086d33efc8df89570746261c24d8fe32452436a164c251135e0a0413580a520320cf4104831f202204ec9808251040626bc140813903ca3b3c21b87191686307c0e988a702a631b483a426b84d612d41b490d105720b2419b8695060a0c044db86af0502317c1b342c993660da2135c369096a094474c86950d6a4acc18b8ad505921a0c7a98139055609ac1ad85ed17ca440c5b885088d6b0aac1288205062e317c1318d5c85930a040f2849f0d2614ac16485070d6a4c2a25ac38906d2094418b84b51ea60a0409c8e990d2a4bbc17190c90fce4acc16a80110ee61fe45f2875b16e248e23f3c385014a0a9c15a8fc70bca3b5480987e7052e32125b8c46f17211e0e853853b213d0da61b48783190e23e4438c30b04360a646af8b7118a636044388cc2990f0aac128901d05022f2446c82091e5a404409d8fa917221184814478386d21e0c64388f91de5321e3c18369006602e4042887d89f624323c1c369203202941558251050226bc3c1833d0d2a21f464384a1172212340898d2e990f126c44bc7b3172121f60f2849f0d264324295849d0a0e14fc91b887c8f07094480c833d0d2a46fc88688970746126c3d98aa486d31e0c1c4838505020a9c1288cb706d2082410586ed2022321c09d85631c761184283910d21a91e0e1c48281054e094419e83850d2a32dc1b4907d22e61e0c0f2905b893e416a3c1c78321ab0a5c55250c983ca1a4c3df42d786ae0b5c28b4e1f8aee387a85ccbad1cfa0f2472649bf8b9626fa60ac3c9182942d66ce8b7521570f246c750a788ce0e9a852c31704c1275677a849913a9023618c808d03a1421e29c856323762ba283ec6f918823f8a3cfc33d04121e7a836c38121a20e24355829aa0cb17c4175488f89c2223a826c29920e936be36092a91b5d40f66d486bf1b55352615b8d48a05b46342c04ffb9d8214ca52cca590a012d6e3458b108f7f0a045ad421d843a1efa7cfc53b107d348e6918d7a8db71aac38c86da9bdf158c28a4b11a4fe44ea3c7cdef19c11346280882e838f084437d81c7098213445548a9316222c74186878e9e6f229c57a4e0798d6373c2288de49b9749b47734387870e09526dbc4fb22024b5c17c9132957b25bc48b8915157a222a6aaca8325ae150c1304ce399c623e2697c0530029338e671836c990b3eac6aa4a6194c22aba62dc6d91a5e1b824dcc68b0b51261629c924a811b02341ac89b91461199e33384968afb04242be43d181a60f424bfc3c7190924c614382a11a91225e8268896921f32ec65682b7198d1d2e12890970e9524063d9816904a123e647c890c8afb316c3fc89b6864b0c94194857d1f750a3e73e8d571cf636fc1478e06913b0a5c6cd47f5921e244c48487f512091d6e881903c8a930d3c2a4875a912f22742708984911f223c4984759912e1d6244cc1d1021224023acc89909aa25fa0b3c39502cd09ae13582aa8457)) (q (ReplayFast.packedGroup 6 0xf6c07981e105a6004c34583e31656106421a849b05fe3a5c37886fd03a63c940bd835088332cac06680f303c242f42508e870876333426284d087c701bc0fb83db05a6004c79683e30a862d4c35683ea882b0c3429843e387b63cb493185b916a50b4e037824b03ee165c2ce82490f3a2f9c06680f30c960f8c93182d303c2105406680f303c20d4220ac2ad13fe31c21a8c389063f2e2c48642d380de192c1f18fd3019a0f6c95b8fe7231a30ec35282ad06f60244180841522ca187a0fbc2d304fa454403782490496086c18f8351232a07dc6b64351863e0b4c8a8813924ba05fc037824900ce01a41259097019a0d4491a8d6d02a63cb435b8c0115fe024c808813d1df2488a1a8cd6508310c7e169817f00de0924034824b0b060c7c84b80cd0d460d4463c84190dfa17440a984dd202e0cac043879c89bb04e44c4914b05e6227a1a8c2d3063e1a8c0378249212e05fc125858300ae0eac8ed81391342262426e914a863f0b4c8a8806f0492092c037806706a20ab407480eb063e0ab21a8d2d300de019c07480eb063f40444c78f6685a74544037824900ce086c16982b50196053c14c8d8f1b3e331c6848d850e8e00a43b7924485a704e492e82d30bd234d2169c05702fe46e4037824b02fe0924972417f80de05fc7b28ae522a2031c16985970b3a1c7433f83db13e23caa169c17f15ca454409c831e82ff05fc8a880a5010e41320bfc06f0c9605fc037806905a60d4427c8eff09f513e603780e903ca0d44169824b0492263c0bf918709f2127491a85bf034206749248be50fe916fe981806e89f301bc03383511f7a0b4c03480b901d2024c0f284f9033a12940018f4c86a30b4c69381e501d205fc29586ed0dea0424848887c85a70794074817f015a0aac16983510a561bb437a931b070916de7148e1907e6389221bc3f90e610d46169817f0556273c07481e502120b4c0bf806f05564544056824b0492263c1c28cb72636141c941849f1c1d0b4e03780e900ce0794049915101ce05fc155824b0492263c09c82d3086e3b3c53686cf0dae000c084835124ba395a1a8c06f049205fc8c3859d093a19fc5a988cd21b505fe0f2806f049609242df868301d2263c0bf85390a7e15042cb8573107e454479f8e0e82ff0794037824b049216fc34180e9131e04e40bf8397212e22440848a3722a21bf437c85b70f723cfc30f92631c1d05fe341806f0b7e004c1a880ad054e454434a817f200a2cf234ac0930dea000c4c8812682ff01bc34180e900ce07942df801301260d448a880e7054e02b41258249131e01a408489f71c1e07942ce871d17ea05fc790905a86a304e45418623229225541a846839eca454496945bf80d24404325808515c914de1f78e408a43253c86144c38a2e0c6c6ae44319f4201b2217d22b1c35036602180d8873b0124856417983ae026c0bc43838b9a26fa1c0d14711890b5e6e88d8a820334549398d4680ab040434b80f100aa0e040c181e1070626bc5a182d6870703c4080838103c20cdc8c193110f7d0e0608080550702049c24d889704a10e0602a8477024d0d9637790fa86c7032c4489257204d0d6e0ee896a86a314fc382433b880e06ca196c299043d0c7e92e8cd71e55040608080f085a7079481c429b8b7609da135c4f70dc108a628b831f053504064d7828100aa0404018826b25fa08a4051918325564b5c43e426b80aa02b48de810104d600c452d8247055627dc83f8127135e0cf419686ef1d8e2644217426b80aa09ac97e80a303c20b4c4d782291686224c81482d784a2481c5c8426b80aa040401880ad14b60944155826b04a20a0419e901d1792236479692070f3d09ae093803114b60a040f285ed132240e490386ed06ca0dc496c410182020152081c3c71c8d04060cd92fd237a040483f898b067a040c1238683065a101c7c74103833646f4083898b02064bf4153812704d6111c7d784a70eb612143ac853684d707944c890390dda281a02ac26b0d2e0152144c573095d015602a80f082ff1c6428a4055851209ac09c817f048e0cec02a833d050226bc11482d70e9621f216bcf750b49015619d828904d604e492e817f048e02b405582ab067a0a0402a909714920d44765905e80ab09ac7de813924fe4974144833b050202940bf80ab067a3aac15580ad048e086c79f82d7132e29241a8831b20be0d6c28b80c911561c840b486b900a90d4662192370a090b5e44882630dfa1be48c6832d08620c1a02ac4a900aa111c79a82d706a20e7400d8c7a86a30d441b183ef19f62a3473f436399de2a3473043519c562a34670433b84d60cec09c925d0bda3cfc7de904c86770794135813924ba05fc12380ab05560cf414080f51e86032419d8a48851305fc135813924ba0d443708fbd048e0cbc14081b105720a2419e88f906c61d2c79f8a1486c71b8414081b111f213ec2908483094e12341b14289935e0a0409c925d24fe3ef40f285ed221a401c79f86ef0dda130c144844523a90d46135817f02723ef415580ab015a497412389af06a20cf41c084a9094e120c8d7848d1872417a1c0c6e106e2264c50a4351850202ac0f28693221a03d452486ed01920d944e4833c85131114252423b80ea24a20bfc0f104d608ec123817f1f7a04e434b84a9094e49fc92e833d028646bc761822906a2) (ReplayFast.packedGroup 6 0x33c071820b17f906b628b868720e606b2071c0e3019e106c57f893709fa13d43658f271ea241cc2f18aa10d0d082e5ff8b330561068e23c8fe881c703641bf86e918321c72067c0d906fe038c7b38715019e21420aec95d218225a2067c37f01c63d9c0ae86a70e2a1b7c19880cf244e106c0d181dd855e2ccc79541a39ece02b48cc90750b6a29dc343415d81c60cc47b380cf06fe444c38a82ef244e106c0ae86ab0d96068c357415d81c63d9c38a8331019e0bbc913841b02ba068e0568f27233241d20aec0e31ece1c541bf86390c66151417180d90662094c88981dd02ba37740d1917683bb038c7b3871506fe0abc31c86330a8a0b8c06c833104a6033c13d805902be3a8474f81a31f61033e31986390e2a0dfc87680cf1d360abc36582671305033e319863921da033c610871505de036494081dd0a8a081c806825283bb1a9c80d40e386fe3fbc1ca820f09fa442c31f90550c760cd44b5832b041618dc7a288290dbe1c1c2368093015a077429287f11d5e080c433893b018240c4071446d86fe442c23c8a7c8657343474e832a841f3fbc25480d906fe1c5433086990c7218cc39886ab0d4e1b2c7a28773041e11b46ee8a2d0f4602bc35747738cc2343474e8be688db0dfc84f846c8e63036438a86610d3218cc31c82ef072a3fbc28b8b2b0e62343a34ec0ad0d391cc66e58c0509f1106e39887290ac211d420d473186fe0acc1bf910b205119e68c6860081b30dfc33c80d90e621d2e38a85970b3a1452398c37f01b21c76885815b9fde12a206cc68b01b249fc0ad871d17da11b20adc0d902b61c7627e8b1082b73fbc06c80a7015e15742d0927f0cf20dfc38e824b0e622fb426d815b034d1cc60df8a228e3b03647de855d0b4215d42b88d0d0e0b3d9c57f46ed9bc63cfa33cc0d9137219e2374c6ef105919e61bf82ab0e523c8c056867901b2005c35ad18120e919e67c88fbd0abe3f82290c6d10d96183433c441b815e0e9a1e1c39522723d5c11240d98e2e0bbc1bf841b01b2167c6e3859b238213f41d08bcf11a503661e18f9101b10f0e27e86b481b30f0c06c8520878704e420d906306fe15d47b98ff3027e003c1e186e1212a3e3465386a720a50f0e2ae85a71e8a0f0c982452186fe0894830926f22760dfc8638f8c88370dfc15986e90dda13f47c885df0e2e0dfc0498003083614847c6441b8dd21bb427e8f910126000c0cb818b014e177c1bf86ab0d4e4a0c38281d108364644622470581ae2a22376c5df0e2e0bbc1bf86e10dbe11b42ae8f4516aa15cc963841a8dd31ad40ce87288d9f15744c285a68d6b0dfc38b86df21d2371c370855d1f32036435a929504491ad6787911108d9056e0e2815b22c103668a8837f01b241841258340878703641bf918d0bb617747f3834081b30dfc8e087030bc23dfc2ee80d9056604e40cb818b23663afc11240d986fe46342ed85dd1fce3dfc27e85df0bc204e415582b318e209ec0cb818b00b2184c89d8255049e03641e185788d6701cc11246af83560ac46ee827a8d2b211c5b74287850e2852348c555118d1a0e355914c8ccf157c7cc465f87420e8c29c8cb88c53157c7c1441f8a7e14ec8398cce850f4774498841f050e0a841f68d528c4f0cf431383408afb1b642be86a70d4a498a0acc91110d624fc4bb897b02b2257a2f4ca650365175e33384a48b7f093c037457da5861b6227cc57b08d113769018d7f0a2d1346347877e898b0a345f4888c887716244bd426189d2138449a41c98392098221acf0d220642c220cc5eb082e005c167440b9f7a1ba210ec21d1e810f8e124909687b70f647ef43a58182175c16e85f886c7030c789840b0e690d46033806e85e701bc07842e180de03d2169c29b0a2d07de09c81f6857b336419a41f7917e241448c8f29122d039e037806903ee16741d280e685733de48c48a0e838f1564314417b8ab2156c6ec40e780de09240fb817b01ce16742cb8f2b02720f6c7be86b281cf07dc34581c702f6465403781f702fe0924125858301d203ac15c82bd00de03ac074809300ce01a405c9011054e26b4073918705fe436a15ec0930272020c8d580a5010a49541c48fa500061c5414c857d1b1e1f0c90d42b982720ae404380a5010a495414c8d331b4226ac6638d0918b2364c55b89191116245c15e82f2857303ac074809300de19bc03380690436192c07382ff057209f4169810905c10bfe32f92a085c3289c17f82e1243633aa17fd21b1c990b862ac81eb0ed2201c31691210c0e36ea169c6ff039a2b5c24b921a838f03ac074817b00de0924033806901463db416982e10c961e345e581c7053229da0e3cf6d026204241b18d55038d0b860748f6d01462b8c0d0818901d23db405180eb012601bc033864b01ce10b42418ec91246370a169c68b03ed071e2d587f482f707dc345817b00de019c0e382d324863f6a169c06f00d207dc0bd81c70b2e03ac6e680670029071e0bd80eb0126033446b806f019a019c0bd80eb0026024c07381f700d216741699229246a3ab424d8cb11e5a09240e38f6d026229444c9828b1219071e0fb869100de019c06680eb0026024c073866f02fe092c17086fb1586000c30f926307c229c40e342e180de019c075806903a20b8435b42d38dfa3d74466417b819a01bc0fb859d0b2e05fc0338069217a))) (q (q (ReplayFast.packedGroup 6 0x93c128832f00ae1b6415d887a839b1c0c15c86f50bfe000c10881f3039a1bfc2af8393049a1a5c14485a08727454400142b9930a29dc1cb881d11b60a6400187030dea17ec1598eb701de000c37d83930dea11bc23a82b8930b073c0e082e081df29dc0018397130e261440e806f205203ba4c2c985000608440f9907b04a1261e97189859f22000a15cd29d0db20e12001c0030571260e89885908573260c15c80038126000a4c1ca0115850ae65618393072e0a6415689dd0571000e03b80028d6704e43594835a5f626a2419c6cb0da20b8a315c5750c551b1e7cb85e10cca45c22b6c48d148d134623884d0837312340dc403f807e15b411389cc86e717b405941b988be2ee4009904280770554363883506e620cc928803b037118b6316842492ff1214305928485e3116c2ab80fb0c120bc24bdc97f168925de45f8c3f00362d6215ec73b057a2e641fe8b308a432bec2cd85210a292166309855d0d1624cc321472f941214e48b243f1984e0ffc1d988590e5e39d473783f1074121661ff80050e5f11bc73a43dd87e2119c1d3800b001a1cba0f8c5550fa21f1c3b6881507ba07c21d9c8591cba0fbc1d98e2692af02140d082a7017112d60598c71016d0f762e69032876746fc01cc9570aaa39741fb83ef07e616bc71a8c2f006625dc814878b088e118423a8a95193e3a0474580250fd21544303876307ba1d843e38723084a00e424283b3096a39424bbc0751b4d255e72e83f31a0239741f7895719cd257e27e84f516d9255e72e83f707de46fc75a8a0c8f371b5c4e145878f36142428084a90b0e1c5460f91188f3711c44e186d10d96161c28b45518aa2181c229879b2499216642c8c2691af1bf446b427f80ee09fa4aac0771939251e26e8fba8113073c0444481806a120249fc0771485203e38c880e926f1c7c7684935866e01ba498c04b1df524a62c38a84924f039c94c49259596249a0efcdfd04a904de0ef813684030e5410046498aba1922491c0311a2124461cb8e8480e301c498c49019caa095246ec6d3140904c60f0813091b701dc87748d78dfe407a46ac5591e2d234e31d91c4901f1aa450147df89de0de490547518bfa433c2ca85448dcf030c0ab83d902f21d443dd87df08121b9c40748cd932a09da04fc27504f2027c4ca48c999f235c467548c788962d1a462c33d203a0d0240dc0cb103522fe00e80251689104e1598ad105590ee61dc853922463caa1dcc5e708260ee47968b2c91631c7c25348af843601ba455c02b23cd223e5978c15184d21661fb8e5c8fb32cb43f18043008a4a6a36ec1f30422276c025804f253513160d584c48d83223c44646bb912612a2218c59f09510f0e23c9197024e3fbc89f432983960ca4984434586e2098c8cc4287816e066c01880b5010e45f42398477050d0af671b8bb5078e394a15bcd4d16d60f1c6a34287850e2432145c8591b5e40f211dc3f918e506b60ce86e082ff1bbc37b86fd035901f623987af226901de526807d072a0cf403b86f50382127c093819d0a5501f611d807701261e2c03e8ac3078608440f9839500621aec3b48807209e0a2c7b382bd0fb2127c126817f14d201b2145caaf14c22a6c5538965245611cc554423ba34a11cc11d4077a4421e2c561807714fe0fe4540407780ee08ee0cd83c30df61c0c37a86ff214101de1e1823b0f1601dc55c809300fa2a4c58e86f50df61b741cb828b233202b415b428ba292299c58d86bf05150ade55c86f50df61b746fa423b8dea0f0c37d86dd00ee0e5c15b8345047626ec0569048868b0e5c03b86f507861bec36e82b700ea137c27088af015a246a15bccff09be21ea145c21107260e5c15b8345128d01de38186f50bf601dc10881f3072a0cac75b8a6f044901de3609149043604e4018828b1f7a2b0c52688c30ec602d46338777010e10c403b46c1843609f409c8fbd1586293446187630eee1b0403b84c7086101de09c821100ee0fbc58d8a8117be02143c48a6a80ef08445768aeb14ea2f7c03b808514be0adc82346c19c0227cc0cd82aa8863024c5268ac311861da440383c300fa04e41fc8b23152e447c58486c107da2aec576819b1c010f0e218839511560cc42188add07862aac4ef83cb24e122ae218806e878710c437d86f5072e0cac75b868b078616a2218c21103e622ac89c88b111561a2c23c91390aba08440f986ff00620934092843109523fbc8ad48b181ce0932455d1391155049601881251f62039c09548ab9fee0842454c07521ae2fc41518da8825703ac074812b1c5e16fa453c47720f5227e4b8889786fe2252445cb2d008e16fa441cfb1165a12a45de80450086078c6414871933a15743088f9689bb032c170436f92e224341b7895c8113022426e44cb8996134c47f4681811235fc14d868090d7034c862485d80aa0d02424c05504a9072630b81c8908f2354441483f8dae3062416c84911b6237459288c8903f181c54e47f9868627723f3c62d1e311efe09c917e8f3f15744f44783806627823b9c5f10e631d9c3c282ec8c5b181c40390330c5a1c240a4881e846b156400e823503dd1c1e00d86c384722a32357c24900dd1a663308c1888db1ecc77389568657039c03942b18966005a129c24500dd083e3618e3884173b7c2348e1681c7157434584710a4248ca067c41b06fe) (ReplayFast.packedGroup 6 0x11f45628af3058214ec58383ef15ce0fe48b38af88583068c5798129158a0b044f583c5160201fc231847d0d16039c8ad8b0707de294c57380d911550b0609483c71589068e23e81a300662ab403f41a3958a068c22884470a1a0b043e887c90eda1e9c1da450d878e27ac51a847d005641dc54741a380fe14342878553242e108c21080f90c0a0f141e381a313a62fb44fa41a3946a068c03f45538fa21f243b687a70aa60ed61e283b508fa01fc30d8b010d163eb40738a2108f2220a30dc3b5078e276430d83c513e9186e03f855d0d163e644fc89d7043600a46b445538f921e9c1da83c70fa21db403f83c50c3627d44ec855d0d163e644fc821b0aa6445c4eb461b878a1f243d383b500fe295c7d68b008a23114490b447d8a222842233c4930a2d0da603f8f6b15890b0630580ff058104a67b5807f8a222c345088a4d00fe0da45798129158a116c5234369889e46fc562407f949a14445088b07161a0da4562803308ce2bcc91287d10f961f1c3b687b5102a40a423e8a3515822ad44ab81a114c601fc5738fd704fa1fa45274467949a14445088369158a00cc23383a286d329345868b070a2228445278a5915e6297c30d83ef15ce459c2a187af06d1297e1f78ae714b712cc7a881b917c9296601481f12449186e0b7819d034228d455a86bf0c362a3c22f928707de2b9a529c3ef15ce021c6ba80e901d601bc456864a949b2c1c57c812907f22b12094cb07161a14445088033025228d41d1850d149e1544526412988ee00140948af28a232c1c28883ff15f11446583851115e60fdc57383dd07fa2b12288c3fd158a0ffc8498af8876b144428783b494a30a8c5204a4d88c22bca523d05114691ce603a823103d91a760cb818b10f61a720a5c0610e9a1ce40a54a43876639ea509ca13074527964f282ac946f31dc2ff4a3380923d8a518d305095122460658203112246ac37e806700d2346a514c5170d520f92496c13901ce01542d448c78e2e273a1facc6f17820fd4634469b8d36325c4638b48923b24b44958907123928564ca9202941f2b7c8c04a079666087a04fcb7502923162001c003013d161e001858690b3000c42c417f800605fa3a4c0030e91220e00188829093000c424485d800621723ecc0030fb128160018fb48d3b000c34e499580062652071c00301c501ae001806a80ab000c02a42a580060a92261c00309850236001808c8393000c0e44229800608a21c3c003070d280e00191b28457000c115489980062262500c00319e1248e001892293ff000c71949c5800627124f9c0031bad27c60018b2893db000c6f34071800601c20efc00303bd27a60018b8493bf000c5b0443d800610f2137c00304dd273e00190c291bb000c46e49cd80064a6a494c0031251144e00185128c93000c32449c380064c624dfc0031461074e00181d28213000c08448bd800622f2098c003026126ee0018b209373000c627499b8006266a4dbc00313e10f9600183e49367000c60f49b180064be24d6c00326391a2600186889357000c7bd499d80064b2a4cbc00318f926460018bda9267000c499468780061a1a154c003055117d600185f4931f000c58149898006488a4c3c00315e9206600188188c2b000c30a460d800618324c2c00315d125e60018dcc929f000c5a148db80062bba466c00314f5185e0018616915b000c51b487b800628a2414c0031051211e00189ec900b000c7a646b38006253a28cc0030a31145e001851683a3000c0e843ad80061c5c3548a7a85b3000c77e88290c6d018e2fe859f00de17f48e480630b3e21344654063900a17f42cc871b0bfe3e5c2ed8ed12392167c2c18acd218e018c471806116ea34ac14c868b0d2e0eb4473849b11ca0b645ca83a71d6e453c0058b45106a211a16cc59f073234f4359861d0c55018e16c806316e9201609c85fd2392167c402484d8d2e08f2402c84b00de01944bc8b748f2b07943904793a4de48ca3a6c1db205d0c5618a87930fb61d3480583c91fe116466108fe2800f001c2c8470380ea332c1508dac8dff14ec5c68b8a8df7000c5a946e380161b8a37ac26305551b9600192ee8dc7004c78e46db9f9a4262340c49b1b9517163198639100a0ce2290c00d05f21e8a21bc0030b2a1c5c4148520872f1aac456439586163c321c9c003031e27744c982c30a321b8a1b4c45f24f10b4e21b8e5f07da39da000c7770ede000215dc22510390ae684a92c88537000c4664289a47a14aa04bc60708a6025a139c37b0db509c683a8d751175084663890890565073e6ce8d6d157e36820e0c00304fa03a406580c7027216ac6bf8a530536073c0e08211049a1a0492e42118272032c13e85ab1afe294c063829b039e07040e586e5048e084492c925c8423032c13e85ab14a6031c37291e304e601d4064836904e1070600181c0839f01d4663827d0b56294c29d853f0196031c139807501d203340e581bf038a3e6c1d4804d006647ac880847708c20a84089834f25b1073610d85c51e1507065a9926081df000c6bf82d2814301844264077888e14ba001c1cf038203bc10881cd01e601dc15c821b01de000c230847508de111c5268b0515ee2c2c51980a115e1084600186f5038245e20e6ca77072e1c0c15c86f50bfe0e543ca813301de000c10881f30df633fc2378475039a)) (q (ReplayFast.packedGroup 6 0x3fbc370831306fa0c0c0548edf1b9102a67c78065015200e416b8b130dc20b2453286b902de0692181c2d700ca2c4c3708f8f05920df4001831306722b54181927f049d0ce6054803905ae019458986e11f1e0b24532821b02de09ba054c0a900720b5c19c8a6506af367c6cd83ff17dd0cfe95587a286730d5c03242d785ae2c4c16b8065067e0ce41abd0f91df90cfe16b800300ca3e3c84243398006033c03280391fde0ce47b38d6d00ea247442a433980060b5c03283138e2a15f216bc339082e0c7416b84f50532364c6bd8cc7196a0c4a19cc4f516663f1c857431d8006033a16bc1a106fe0b5a152c1bf1f460b42001c2a506fe000c16bcd3512190b264d98c4b0c010ae621b8678854b000c0d6c2b3063d02261b48c6280070224040800306fe00e495a81ac84df331c6b18c5911c20cfc6ca41ad835a000c0d082179b3636141fc8d9e835b000c1bf82988113000c0448fef1bc2266a001c0890dc2085c0428003139a0cf418c8eab063a0164057900e800702f43708217098e442c0d680930112000c01c8fef04de036405782a523323e9c7d88a0e854b25bc62388670a3a25aa137d17d00660a64486896512da172c16b4217855621f20d6c71700ca06b462590e1142d06b638b8679215217ea044c69701124a240d6841b0532085a044c1ad0836019438a8089066e00e415c86e5054a328c29c826f06720944774804500860b2219cc219009e012c164c99b00d50ae6032918d162606640c68b7b133d0a960d6841b0e2a02243728ca3121a3efc5b1426f883621f20d6c065066e1c5400181ad06fe158c96682a50d4a1a9c1bf8515231a442c3708f230112019415982ab015e062c52490ed0db6081c0e5811313e616020d6c299035a4a2410bc90d20ce25b20eec5fd12d906b638a8089000600e40d684fd1fea25920d6c7151626471463186a9194625941378867121a3ec4030866c81131aac201400381521ca401c8065000606b47f780891dee1b820e6ca65117506b612582450e2a229c2b18089073a40b2044ca052159000e05480030e2a022488592cd2232377435383eb05321e2c10f40898152067c3c5882e80071c74032819f0112312c75b80650112091c0cf8b1303220df40548039035a497400141ad859a17a2044c19106fa02a40328251067a2b7c18e85f500d72d8c4864065835a0194054806b039a06440cf8b1305722d8c19c8341260a1c5450a831d0111073603280a903b901ae03280a9035a0c7c15c8065033e3e3c1be80a9035a01d45b18bcd1ede0cd460c8eb7123d019603580650e2e1c542d4406b8572019438b871500d616343e9406b839a01ac0c48195035a0df415c80650e2a1b5403a8f6f22662c54379853f066a02140ca87dd0586085c14a899b00660c74676429585862672035c06505721c5414a8bd7157e0d045e6406580ca34d415c406580720ae40e681a1035a234436c8c4100d6019433640898dee0d5c04482d0839b07340ee42b9835a24320e6c1cd0dc213d48c6910b035a00e4780890d016a00cc3b886e9231a13ec15c8715072e4b3215cc4fb05920ae433c42c980ea25bc468896d12ca162c41588770e06168c22141cd8dc2131c37481ad00723fbc0ee80931396243427d917d010a2a0c164802b105249840e6882c83bb06b418f41b1844623020d6c0cf06fe0d0496680d90d4e1b847918679083600e40d68f270d6906b620d837f03b906966638c5914563682079ce950892447201cc1a503c200e407980c7019a06b427a903e835b00e441781a583c200e407980c705e603c403490bd10f606b40d28893223506b627e83a28153066c0d64039807202a405683b503623aec82680a30272335c1f38c9b114a497427a86b3238906c601c80c9076a02b40d883bf0a7214fc7df8cd7209907de0748250836300e407480cb015a3fbc5c89111038221240fb4039878a028c1da81e105c203d409c80ad0c9622b475483e70212016403380a9100a0ef43c6827f01ce2c5429d91230362068460585c112da17c401c41b19fde06c21e2c1e105c203d403380a3015220143c6827f1fde0f140d8c1b109fa12821e2c1e105c203d405180ad076a192c4568ea907ce019c0548805179606841e280751b3e366c1f98d92878b1fd47f18b130532444483a43b583c2033417080f5078a06240d08067019a028c05481e10c9620144568e97025a0ed21e2c067019a028c05481e104fe1e3440281b11d2e13d41dacf2717ca14fc8b1436992be20aa136c1271fde09b425142c18bc21994657822484b7309c2f88c28844327344ed41299cd2398c5458c8a824b1574306854480ff1af4030885e80db01fc23e806d024a1e0c5624125825201b4092807f0aba15cc34585a11fba29e457c8a370e2e1de2094c3f9160d043e231856c80db0da403683cb160101b6110806d13d601fc087812515e61a3c231848d094904960948ad8821f04a456c847d00fe01245278d450786091451a8a7914ae14443e7825a80db2a8c4f5847d00562c04110812900fe2b645278049024a28d480a87630f8e14445798463091a15b44a1810b021e2624036412588fa01bc03f8479215a0494051827e844301fc11091291589088623e807f2222278a0c7c55d1c79060e007900900a200440188183031e144a0d1c01d044207b2094c1290346) (q (ReplayFast.packedGroup 6 0x40d20b9c37b069e00e436b800305322d8c0b98a870902466c6308bbf07fe31720b9c6130ac2056623a8646811305cc62c4039800600e41bd80b680b30cdc12640398c26000c4da402d9bd632540a48baa800701640168003007202241be818b0ff605640378241031a0cd46b6418d8c7218cc4ef8c210d9216ac460418b8006016446e808882b3213c46e92d0811300b414c800300b21fec037802d0072022419a8a1d0d29022602c806f00061fec345806584822342023c24f04aa011c45a405980ca01640ac80031b3e11d4044406d894e19ac035403b80da00ea0c3c06d0ff9056e036872c824701b43ae40af80da1baa042c06d0ffd01ae36986cd0a2d0196016829880b301ac00180590e2e44544e7860080b30164016890c80b3056c0ac806b000600e402c8123010a06ac36986cd00ca145c8bb80ae8247002c03a800316c63eac0439035047628ea02cc06b005a000c01c805916c613ec36986cd00ca145c8ab80ae80b30164035802d000609e4353868720e501660ac806b005a000c02c905706fa1a0c0d48123010a1c548398277054a1e647b38a1c82b7056c1e1800282b7000c035803914d242b412a824d0aea192491f415980d6000c3658687005a01ac00186d109fa056430686470ac230ea0acc06b00061b44365851709fa00b401c89cb00ca2cb4057c25504a21a2441e406b82b202bc016829903660564035802d000615bc7c882990c6e16d44de4159815e01ac2b780030aba1be437886fd02b218ec16c898682b3000c057806b02b215741d44159805a0a6410b40af815e000c035802d05321bc437e84f507ca05648ac907482b30a6423d821e815f000c035855d241e177c869406b8072000c057920f005a01ac0ad8e9904aa05648bb8e8e82b700e4057806b0bd600b412891df02b3000c309803920ae3ec4183406b82b202bc2f5802d00b21b240354159815e000c0c3853d0ac2056c0c5819b02b1062e0ad81950312000c2f385e30c6e483c2f5818b13361c0445689b91d22050c0a09243067a0e1a0c5c0030072179c2f18637005a104474887710a9905667548039000600b42f591ad20ae179c2f186370bbe0a640ad836b034203cc0ac41878072000c01685eb235a415c2f385e30c6e177c14c8b2b0c223aa40ad836b0342066c0ac8ab101e5056e01685eb235a21f2057c03902b602bc758415b815e00b414c8039049e0954023815b1dd206ca0adc00317ee061a057c15b005a02bc14c835682b702bc37886fd005a000c27a83e502b5061e27a86fd0de20f94016832c82b72b1c19640af805a0a6437886fd000602bc27a9159019f0f9483a40af8df2000c01c8f7f0312065405785e50a06033c56f40af9efe06540c4803902b60944057857882b700e47bf80d183120654067c87b165902be128907110320802054c0a912923312054c029004a3152032c6b3139d00b60678065005a036401c80a925124602054c065007200b406c85fd103901961bf82ab0006019436586d1098e0cbc01680d90c4200e47f780d1015202bc0a986010a2e33fc43c864d0ce6311c4f740af93762892054c0d106fe31c415980af00ca062c0cb80d90152094443d80150556000c36584fd0a7214fc2a0827b00b20be48ba877f0d3a483c34440d181b202a412880651fde000c1bf82ab04ce1b2c281872718e20acc057818b032e21ec00a819d0da213f427a80d103960b1c28b84c30226123c21e40d190f6201425140a980ca0dfc1598197031602bc1558c7100061b2c36884fd005a036401c88330dba02a413382c3058a140c14a88050a2e080c46b40a9842a3fe411481df02a5019601680d906fe00e47bf860101a2061c20d80d100060dfc155815b0c7226ec03280a8830f094c1a08adf23310346068837f1efe106c7f78727059a0b4474d92c723a60e4c74882d3116e38920adc0a7138214ca068c02d01b20dfc7bf860100724662054c71513761a0c13d402d81b20dfc00180cf005a0acc15580af1666005c7bf86a905de1a247608341067a2c3c4ee88d913920be474c8a3304a1022645c8d8480cb24442e2402d883641d2001c31d05ae019401c80a90112067c00181a514c9000e054808922d602a427e8965015202240ce819f09ea0b5c01c8fef005a056c0c685430006034413a828c8007150c04481050152061c0c982d70006019482b82fb053648141c3418d833a28b4503905682b700e47f780591716034648b891510a6242c1e98912805b02a40448187032606740cf84fd05ae000c032802d01a201647738387131e072c2fa828d121903467f78a2d1d4a1aac82b8a451afe28c2016c02d0152022427e84f505ae150c35286630c3e034482b8ddd04ed03460ce909d028627b4045821e805b02a40448187032606740cf84fd09ea131c16b800300ca11ac083895f087e150c02c8ee704ea0a341c3894d005a03444c74089815202240cc818d034200e416b815b14ca000c03281cf09fa3e4445d41cf839e20fc34c865d130a093a044c03905ae056c53280030dd20ae47f7803900ca000c16b80a909fa056c53282c90b060c0c27d8b8b03160ea496b808912c90c0e48b890510a61fcc48c42c98592160c37f8917120a214c8758918859309545bd8562857330640e741a5a31a1ba415c415b8006019491380a909fa056a054c00300ca) (ReplayFast.packedGroup 6 0x7162ca819f038207140e7419b83360ab20e2d1c7038a41d420781c8838b04e422f90c7238e07142ef850503bf13cc91d923103ce12e40e841cf8b2a067c8e381391eea01340e489db117507264e688ba838b24dc8db41c18862167c38f8a37033e24dc0cb88ba836738147058e0319b606ae01281aa80e301c44e182a9219a123c25e41b197b22f1c61b8b27035630b20d6ccf3191a06ae923876b0e8a1d8c3e38a8d249a135c77041a581fa181c6698424833f49ec7de8eb703322c9c10d819f1d6e3ef493a927b1ed63aec00581a5218e2b3409c8c4b0b36167c2ca81ab03521c7c51b89b7137906ae75b8fbd1f2249d493d8f6b1d76002c0d290c7159a312c0cc859b0b3e06ac38f8f2f1dd628dc2ff85db1db60d543118389098906ae69a81ab1d923b047a782ad04c222320d5c9bd1f0e467a0d2d0c70272312c0cc821b126e06940d481ab1de2142a0d5c297255e440c4cc85d3180d06a61498ef1108613842748880834b2c9c0cfc8a91d7a17bc6cd8cf703d20bb20cdd1e31f1216f41aa861e83332b34124824b0b36167c09c9177033200ac5968927008a01240cd84af17c21c120cdc1390b3645dc566859f0b2a1c7c49b8a3722a241d438f89b68333167c0cc8139055a2b342cd819f0952129c0cd81a503523cac0cc82ad01a209242cd85951f120d9444389928353117c2158c7e834b28246d28ee88337167c0cd419f8b3e1c7c0cdca3722a222ea0cccacd049604e40cc8dff165a3ba461d419982724c7c02b859f033234d41258d6d0b3e3f420ccc075146e1c7c8dc40438086266a0cbca37169d064e253819188d20cf20c7c59b0b3e165410d85ef049247b40bb9207146e1c7c25484a712ee063c92984f9005a070c0de8555130a0ad4174418f8952117c7b08f51031b0b4c2db4185855a24320bbceb70b3e092409c8177030a0a1c2548937240e350c0c5c71f146d06162cf818509521c7c51b859f030a12a449b92071d6e09246a141859d6e11cc417417f83e244aa0bbceb70b3e166c8f6859502ee05fc77b84a9094e2ff409c803112fa079c0c2813913b6062a0bfc1771d6e167c2cd91ed04921c7c49b9207146e34da0bbceb70b3e05dc49b9329031a066c4be80a702fe0aaa0c6c1390f21062e10c85e10f5e3f2a0bbc59f0b3647b42ca81391dee12a42538479189605dc4be81e71ece0616018820902863b9c40c92aa82ef129c15982ad02ee3d9c7738887070905fe01881390952129449b8ead126240240f1895482ef06140c881771356265413289fd043105de0c2819113561aea0acc33d0952248c7e140d181a20564238912902724c7c41740d181a20564238847908c604e4345855d05660aac638908909b63ec412f903724a6129a068c13902ee45dc068908882ef05642389129105d05ce03a81b282b31a2c367815902e6490449b91950aba05fc2ca868b0aba24cc4148611051206f42eb4173a4821c7c09c868b0aba17fc51b8f050bb63e5c0ac861300061b5c108882706da35ea0b3c52d1c2505662cf8644821b231c32240ef8d161ee492e927f01c5032e8cc82630531023604685390aba18e431f833d1d320d04077831b0632019c03480cb02ce07948cb40cb80d20334880912505f2082c252408d8072032c30986ab14e6206c1838013208213ec0068a2f1e8a1b2c04681e5037e000c155868f111a04340738a22821b03bc0758176819700e404680cb01d606b2065c0cb0e2a1bbc04681e5037a03bc309864708c62164253857324a503be74c8ed8819700e426886de811b184c01c808d06be26fc18c86ab03a20d6406592dd00dd032e01c80cb09a23dfa065c08d06be184c4df86ab214a04e40e493050e320d043238251031e240a046c613019600e409c80c9011a03bc80882ab0d1e0cf474c8341017649740fb40ef811a00e4159408d838a023401c80ef1ee2043476f80cd018e07142688b50821b184c0e2803901de3dc4183800d0006072c4d640ef818e072c30980cb053617d429f89bb067a3a641a0831b01de24cc0fb40ef867a0be41a0864b01e1023630980cb007203bc13e84fb171600cc0e0808d06bd032e40d80cb214903be01c8613021a05648ba9145067a22644ca86ab0e2a19f45f180ee82b327440ac408d863217d4989808c82b3043418c8995063600e4159808d01de1c540ac410d80720aac309810d062e056434683370361056630981588177004c17c827a80db0c6c191824c808f3c9c79640398d9a1b4c36b803902e644340238a1900d9011e36986d702e6443409c80390d9a184c3dc8047165630840c588d30d1e12842bd86570f861a0417180bb1fc9062e25384a9167e2644892857b240e3b62023c6390c7e12a201cc17300721b5c0238475105d011e0c59145226e184c182837b00720d3c02382830da61b5c009837d086a3a8420f919b07d60fd20c5d145226e184c182837b00720d3c023828300260df436b84351d421b344698687233613241fa40478da61b5c8868613060a004478691750d9a3d9c46986390d0e2cac49440398c2645141bd834f06fa1b5c21a8ea10da61b341b580930072443489b818b1ece0cc431c868b0b22011a0c5d137134a062c469919b053231420c5c9a5157905ce36b8173007220ba0b9c61302e60c1c0068aac82e7184c0b9800d06f615840018159150e))))) (q (q (q (ReplayFast.packedGroup 6 0x334a054c59f0de2177c0cb403f807e33ea038c3f919ed00b60168cfb005a00fe0678cf707f201fa016c07f007e0fe40cc8071005900fe0388199019e00fc6508bb5029237c201fc071019e324403f821b00da167c01f8c77007616542ad88c30ece200c0548199019e067c112859b053a39b43b187c7031e24dc2538485250a181432140a98bde1ae438b81250b5a173a038c03b033e06640bb83c3044900ee01d806d80ea00fe067819f042d00ee03f803b007e0fe467d403f8076033c67b403b80fe086c05488c300760ff403683f907de1d8c3e3876f019e067c0cc859b0b3e165406e84830952129438f8937090a04a476080f31042228c69f8071056e3c640c78d25175e00fc72740f389263dd400789b681bb00ec03f83f9019e067c0cc859f042e28dc5d3871f078e129c2468e46815301b40cf80cf0b3e111c631818b095101b601d807f07f201fc01d83ef07fa06640cf80cf00fe04e4036807102b200c4668893703822e8c1e38e4280e3305c1e382bc80db033c0368c248077033c01d8e7680db165409c8159030624dc7ba403b8076086c03f88c30ed2201c3b187c7019e067c0cc8595027239fc1fd8c9500da04140c0882f05a6060c018921e80db01fc1f68455019e067c0cc859b0b3e165409c80a900e201b42ef8c05030101c609c8c2d02b224dc03840a9a45602a455984d3161102a65fd8cd11b6501c66168e65006233440e0406d88ca041c05484a88077086c03f88c30ed2201c3b58745019e067c0cc845700da00ec73f8dc10f4a13a4584403b91861da4403876b0e8a1d8c07b8029176a2c647468dc505e21e9483c8b0915a60bdc07d81d50e1204cc01d406d843601fc4618769100e1d8c3e3819f1eb6033c2cd859f0b2a01b4254871f00e2037474680971d0501c60888edd0bb601c206ec07f0436067c067845707f6167c03684a9126e1c7c08a8199032e06c2036c115019e067c24180dd0b361654067819f09063b742ed861d022206642cf871f09321114917851700da0a7a06ec19f0332167c253848d030101fe0c9807f033e38a2054c71f00e101fe10d859501ba05b4080807f004a167c0548c7701e604340d082470b36167c4d8871f124a27f489b41a18bde1ae431b85ad0d2100e6067926500722bea086c59f021905b60cf8ce1033e033c625859f00fe05b40d08e390c4a25c20d0c4591c5505b603f821b033e3d6c06e91a10ece200c3b488070ec61f1c3b7802501e6091c05480cf033204e42f7816d0342170c0e481a31a2a38e46fb81a5007e1d1c02092911a8e0ad41858609054e36e43b88548834b033c0cf8e391eb6167c2c18c1d038a38b451b848d1161068e0cf86bd1c55068603f821b033e3d6c06e91a10ed2201c01285ef0d2214d43178e2a82db00945ce81a1173104060cf8ce081e701fc067819f15fe067c0cc8149172902a606e807f022a033c0cf81990b36167c10d85ef1b1233146c58b73015215540f687630f8e068c0b680f3020105b60cf807f022a02a46c58cc501ba033c10d81390bde1ae40018afb0d2247d42d88d3081e7362408a829d02da49940798d87068e35820d1ccc50aaa045405481ed0ed2201c6c681a18d7a20e429a869082db331408a829d24ca03cc5f540dd80fe033c0cf81990b36167c13e80751476362c5b980dd23da04060a48d6681bb3624142880080ff067c09c80dd00fe09f403a816d14763154018917c81bb033c0cf813919ca30f46748cdf07fe2f440ac803119a224dc0e0407f819e067c0cc859b0b3e165410d81390bde068438f8937034a05dc11283c318963d6c03f8d8b1c6e2e6c71f8d1718ee068c3b48767100e1e1406e8cd11bf248ac7188465020e01c206ecc110a6603747608d4905d501fe7ad821b039e0e2c0f687630eee3fec09c82ad02020ffc39d807f182504066c48101181d073e10d81390bde00c466881cf1b122dcc145801d07e61a444f38d82839f3d6c10d81390bde31dc0e08b39172600740f687690ece201c40181c90b5a16bc2a28e1d1c42185421741c98d22484410741c19d820aac8f341a5833e068438f859f146e31520d0c19f032631ec0acc19f0332167c09c8177044a12a41438cd118e205648044193833e20bc067c19f034233840d081c108e6067c0cc80cf003a35ca067c1a1033e07042388e2b0b3e06640cf81c1088e11cc22f8471019e01d451b871f0342086c7ad81ed0ec61f1c0d28193075631ec03a821b03da1d8c3e387690b06388c0e2c60701fa18b20d2cb41172e06945ce41a18b2a064c8e383ab0b3e033c51b871f0e2e31dc03a819f218e07042388f5b08be11cc2238199043604e42c181cf11861d8c3b487c703be0fbc1fe81c903d2068479a8b2f168a0714255924c83d3111c9338e61192e071407e84ab09e6108c4ed81e88343201c1d585830c0e20dc3f38bc3191231d40e281a10956276c21081e9890a44b20e4c45f1cb2072461141df9ce22eac64a87e71cfd073e2ca8193238e167c0678a370e3e1c5c63b819f218e070409c8cfb07de33bc22f82db0393071427989db03be3dd20e2c0870a0a0f9c20789cc8327067c0cc8fcf019e167c51b871f18ee2b340e0845f094e16945f0908f038606f40e581c503260e1a0e2c19f1f923b340c792d2819f067c0cc8d43033e2b340e08471038a1c5c0fc8ed1019d) (ReplayFast.packedGroup 6 0x2ddc468406d899601b447d40cd9de2365c37c86ec80f733dc64884cd1cd9012647a88ff09ca23ca005c0d500923efc29c91c70a7640a48df8f6b0016063c2d9912509360332005c07b001633ec09890f504662d92098c00b009233ec8df817681ab27540248fbf0a7240a424c83c101aa003c0c791c70a7646fc019878b06e6266c0f192490a563c9c0c54049801604c4024846f000a39c2024c13100160124738407b83023e42024c00b19f600140058049031e06043d98b5f001605da024c005030211dc223807b0262002c7b5804919f6050461a8b35047206c20a0cf6b001601ec002844708ee1214024818119f6050473d823902ed05065a58bbb01fa181c3a08f148093001424c8485030211dc223807b00163dac017804900de16cc0c98e7f19f6086c0d58607194a2f1c01081410ec61f1c212842101f212ac2568015035a024414882ad0d81050652a8c6080f704c40058f6b1862340c7468e83000a181c22384770302328474480fd00f6121421287d10eda2a4492388af176901ee07e8d0300421ecc0c78d29045a2ed401e92470ec61f1c9288723249a356c03d84ab002e399a098c48d08c2197a005c00b114e2dec83d85b30092448c7b5818f0a7614e41df84950932126c0668141090a01bc10d8447003e04c467b8e790c0e07c40cb413187fe2f4c61581ab17850336066806f009200bc4c481310d6e059420b8f2d1626054c44e4141801641ec3978b7b03060662005c14120520e841d180051f2214e400483c1091a002c6119029171600141598ba51cde03c42fe885b1b31002e0a09029000a3bd41d08539074600241e0848d0926471c0058c2307ee39647c2840d033227144d989f082833dac0ba8cfd08de05d467b846108de05040ba8cf51f7e14e48e3853b0a8e060423b8f6b0d7a06847c28f271e7e067c4cd83df198e0a042f6884921ca04b443f41a182ea0fcc677419f92ee30fc54c8cda82eb05047df8539238e0604237847708c2111c7b5819f191e39cc5d28e6d1cde1af454882390ed2201c3d08b091b7606840d982a102ea0dda0d0ce6d1f7e14f476181a307e639620cfc8bf1f7e14ec2a380930756067c0d08c971cfa2eb407e823903de2b243b181750f8e382c0d28cbd159e109c73084ab1e4d06967df853d1d86068c1f98e6083473efc29d8539034506861d580931f7e151c0cf88bf0d7a06845a286c31925068e7c28f2713361d6a0d0cb770355067e45f8e75174e39e4648823903de1c1c30380fd15921d8c3b486bf03aa1f1c403924d084a207c0ab91050eaa05f2042c7db0109050623784610282066673683ff184505067b5818108ee2c9c23784470332050424c87b3045a309467b8fed0ec61dac3a28d1d174e39e46488ee1007a03f48bd419987e20ffc5e18c2b17a606ac11c8b2e82833dac0c083f108ee11bc22381411cf233dc5d38607088e0a8c772866f08de11dc52887630f8e334c0cbc42501fa32420a0cb2716622f146198bd501fa1c1c30385cd03e20504893419383c247ca0c7d1230a72458a0c5c6f10f99060e7df8539238e14ec019846f08c23dac024806f22c6449424c849b0b6603a44c480eb0faa04c40b286b708323cb48b98b131dde0a5c6d141818abe15cc75d81730012126c89641779ed639fc73b8177088e118423b8e71035632520bbc3a10746001429c800922d239c20b9c5a7005a16820b6c033096905663d9824c828b0d4c25b40078466153c003414192b61092099c573023d04a63719002823f1e7c0168fdc813f01d4460809f00de213408f412180ea24aa08fc06f21c9043603a892e813f0d040378075045e230201dc5fd005a0cd4016806f065e027c1128575007619fc094803b0b320cbc016806f013e08940a0811f0d8d00ee099814100760cbc016806f013e08942ba85e10bbe176c50188fd073e0aaa01dc599021a00b4037832f013e08942ba81bd03c604840999259028217842ed909b1a763e5c76e8009001e184c17d803b167a27920a0c71b218e2862099c02d06610486016806f065e027c11285750cfe0484094c21322e218c48fc86fb0bb242da090c32f037a027c92c811f805a01bc1978225023e1ecc48680751a85047e38d802d023e185c17d85df1a76082a08fc5990e3615d40168f97241a286491785bb14161a02086c10d005a0cd2086c10d065e1c6c2cc802d00de027c1128575066229a46ee8661042a0cfc2f0800d0062145c4f4922f06520b3c2dd83eb1e550436197802d00de027c1128139066211cc086828702e62432086c661005a047c09085990e3615d44be880b042a18ac007822b0df2176c41a409f9d6e043404f855f005a0cbc7de8a0d1cd62f9c198409f9d6e027c0868fbd0b261c6c01691c90bfe08542ed800f1351027e016806f0532027a086c02d065e208c2af802d1d6e47f47cc86690f86070c253840b0949040609a81db00c20d8a079c02d0bf903760378b78819f027c6b640a980aa093203fc9b3062501b626f88f6808b1364467404393b60114021403f916605140f38a0080770bfc9274039877e01340a08220805b064c016803b019e067c0cc8595027202a40868463159a431c2ff82d90e3e39dc0d48061175500b6036821b00fe00fc46187630f8e00ec0168039019e067c2cf83f90152043422384631cda36f42ff912b0e3e)) (q (ReplayFast.packedGroup 6 0x45202dc07d1b0900fe0138b7501a2366401f8d8500b63e446ce405b807e361466385610a9e13341d48082807f0e64017c0271f3a04cc6a1402780ae03bc02d87b11b3a00bc01f80270d1e085c23885fd087625ba013cd9d18b2009c6d0403f805e361402d80ef18b2111c22d8da10d1e129402d80ef18b21ec40178d8508a236642468c0a805f00bc90c802f0b0a016c45780ef18b2331c8948da1248e1da440387630f8e1ec46ce854f1b3200fc04b846f1b35016e02d9151025505ae01f8d9a8257016c8948da1198e15640778c591ada00bc6ce90150ce21da4403881f0b0a366202dc0ef18b2361402d807c81df229c077407d873205ac0b8807d033a085a03ec17102da0e640b5821708e604ac03e4171873222ea0b6c3991f3905ae11b816b18b105966c28f3d0372085a08ac26d0c8903ee238821681df22ec9108216804f2dd41298d8508b6009c2c18557044603bc08a8cc71e121da44039121103e03ea08ac0ef226103ee50f8d9881df160c1118b7502d624d44b7858903b9020e5f78115010605c46cd875f1af5033e6cc805b019e367c6a18da1065e361402d8583075603ec10d80ee81f7368466386071b0a11440138f5f151a173489340ef998e1144013821d1eaa1ecc6b1848502fd03460a48d6c80b7016c068806f1b0a36842ab8d9908a2039c10d8cc7099a05bc13840d181a203bc10b405b915e331c6c287b11ada2a7c6c783af00b61d8c2ba876f1a12059402083951ac5016e6c28cc71ada047c6d083af0ec61f1c0b68d8f02ea36643b780e70d5e01bc7d88d0901f6010430e805a82eb0ebc22d8769100e1d8c3b780e70ab6133440f816f06661f8c35780411e3d05b691a8a9f090a3c646cc416b819e05ac0b640cf822a033a0b6ccc71b0a0ebc3b4880702da36843b187c70ab6302c8b291c722c63664242849301fa11442118ac9095605bc26a8d9b08e2140428388bb1e7a14a438c881903a505b66ce8d6d1b0a331c2ad8671103e302c6cc91651f3905ae605857f0b7d03ee6b1821b01f63424124816b0afe302a0b5ccc71b0a0ebc3b187c7181645943d9897f1b3103ee19781f3049a358c18681f3065e03ec10d824f198e00942988da1225205961868d85075e1d8c3b780f70082484c6c78a9f1b3104c6098890c828325e405c4131826201d409c80030706367a098c06f00d234d487885aa819b02e497b89ac816b192c07481088147003475d8cd50aea0044749860f043602d40668c6b02f637b403a80110c1e086c8d08769100e1d8c3e38e93014615d410c82b501f207cc2c18141026203e456481d517062df40888b870c0e2a34942881f0e123b5a0a0d0790a624554584413180ea46843b3878501ab018417340cd98d600440068583198235dc5b792470ab21d8c3b487c7100e03346b38d37078e1f9c8978d6e819b157c0b983a70cde118440f8d6e816b029c05a8447229e05aa05ac0a7088e0044307802d0aea086463581f30b0603342ce855f176225bc05a82c3115a12a40f18b36816b2f3415680b4819b029c223800d074e05aa05ac91907622422053c575023d028e013802516ad02260008762810702245f7407b8a7e14ec0b9406d8df623340b940498e2a07e2022c697005a0d0201fcd991b42331c0d58c58806700fc5bd8fbf20f61184019800b0a760114024806d00de019c6b58c7902723ef4521807b0b1225bc24f8759254d01ee4ba889b13020f6426a8e5a80db011401f803322dd01266ba8f2700de02040338164808b05bc01f8b7b114e00cc556804500de03ac07480a30436192c084826f007e229c0228fbf00de002c5bd907b08c21e34040821b015a000c0b78547088e01d403d891b09a62452022c03f1f7e14ec2a3907b08c2111c5bd88a70066002c8bb931f00923ba47d88043055601140f1887b11fa06bc8c5404980e600fe01f8fbd1062019201fc03f009205040198aad10b901268df806d007e00cc55680490d52471442e4049809201b40198aad007e01547de800b07320a040408461010609a41ae823f25622eca041cdd31549020626084bf0df2021c9148ec8809301b40198aad007e01547de80ad0146058404f89af0e9222245bb8d9b08c20122036c033155a00fc02a806d02820d02036cfbd001601b40018a3d0eb22a92036c03f00662ab402a8139010201b4056809f0702367a036c00b007e00cc55680551f7e3ef429c806d0a0a2a92040cfbd16ed01b60368297044607844a3403fa05211dc2308447006600fc05a80b300063ef406a8251237e04c40058fbf0a72151c29d853d008a06240ca82a706f226ac5398015027626147e388890a162a92022c003043605bc066850b00f500fe0ba8fbd237e04c4005800f0026020401f80b700060a640418044807f00cc01f4083a37e021c0418461097e11dc2238fbd01aa04c410d8033155a02dc0b780030a1631746d58da71992368c2a584cc81033ef406a8175010602040b681bd010e09448df8131066e407418b81e70946000c053899b08c20d8425f836f0532142c6be4175801640a4230849b032104c6019814123c204c20b6c81920e24bda0a0c49f205104c606a8033155a3ef4005813119a240a422384611f7e14ec29e821b0ea223148cc8cb3119242e459d81ab119d04c60b681e30066002c3c592c7034e189c82e40d59f7a) (q (ReplayFast.packedGroup 6 0x4042017c0eb01690096006802b000e021c05c8d7500de09f401782452006010407380db043600946ac8d57189a15542f88731234100960038d7501ce01bc0158087017209f401782452006010404480db0436015c0668e6f1a3e2bf473d8c9321ce03f430585550b6200948d081fd0ec61d9c18887770f8e4a443b0878504ba39242b582eb069200d42f9848b030d03360038d7501ce01bc0158087017209f4017824520060104044821b0a9e07ac0038d750056021c05c806f04fa00bc1228763019a32540008c48819b1d8c3e3876f000e35d4037802b010e02e413e802f048a400c06d821b0ee634840ff8e710e8e392c4318034811331946df8d0b1b8234e40128089071d010615388d8806b44ac559848509563bb48b1402f81d6019c07480e7010e086c015824f002a02d413f81f301f222b40198de91c0e37946d88c6b1baa46843b187c722561dac3a280f7004a047490981d50629001e3f1800701ce290a003c06f0b0600cc3f180eb01de03b400381310b06302c03a806f048a03ac074813901b6153c10d802b014a170466e85f1005e1d8c3b380010f0a200c6a59065054e0ad475692e103a24c1c7bb85ad19562282003c5830a9e00cc3f1806f01d603bc0768035181601d4074821b005603340038763005f46844cb9058800f02942c18c0b00ea03ac077824500ce03a42e08d1919ba17c40008d4b005e41640129131000d00d6605807500de091407580e9043600ac18586030b82416466e91a10ec61dbc01a80410a6d03b6037858300661f8c07580ef048a019c074802b176e3b1c07681431032346a076c06f0fc6160c01980eb01de2edc01580fb1e5a03b424a89ac81db4494033824501d2053c075854f043600ac13e80a525be074478392690ec61d9439280ed001a15942c1821b1faa260a076c777001a03b466e83ef0002354207dc06f0fc6160c01980eb005634142bb814101d603bc01580eb00ce03a40528f5d1d8e2edc24691371a0a178c37c85630c3e341a077c0670cee093c5db92071e5a105c3ea82d481db34846ac87891cbd00d668980411c2100c6067803500620cec15940d19052104a067c031053200d41598407105d029e2de8f2a8143194c84b8c98811b099c488408b8cc21674423407d848e0154346801b067a248404690fc80e7039c011c02d00e50086011802900423032011c02319c100e658b81d301164bdc0e8402f8a3224fc32580ec804f027c006401b8aba05ca00cc0530e85003601c8027001a0064017801a807f0954016868b0aba377a017d2750031006e1288e3b00f9003600c803f24ea36140178019088e00fc006801b1b42116c62c80a1006205c2050c02f1b0a0064223803f001a006c6d0845b209e316200dc68b023e1e4c2a683ad0b51003600c80a7092200bc223803f0142003407c8011020e04447438c59003601ec8d88d85230a116c6d0887101c5029e00c802f088e3e2c05380f90022042c08384a50037009c5ba8c590036358c01f868b0d2e49646d08d6d0c1e331c11e84151a11029e017844700323e2c01f80270882186493792930df61a5c93a82c0814315cc246912f07760044220853d0c3249bc84686fa807f00bc01f8c5900fa02846d0845b00163612050c019021e0034556816480fb009c85a402f805e316401f802f18b23adc01cc019004e05946a1402f8032009c5ba81491ada00bc34b80390ae612341dd84a7126e16a201cc02716ea05246b6802f0d2e00646a18461229e199c078821d014100be0138b751b3a42ac01c8d63003212346ce802716ea05246b68cc7005e153c4038f9d08c21294337868f2242368201cc019091a009c7c584611f3900be3b48019004e2dd466380391b42118c308802f0ac22a446ce868b13c216a4320800d023e0eb42a64039998e1da40138019248e2ddc10e823d0d2e199c71d8d428033006401c8da108ea03ea01cc019004e2dd401c8cc7046a35b403e847718b2491c10d8b770107087434b866680fb188400c8027010631640678f9c8073188400c8cc7007201f40678c59010711cc10b407d8ab2009c5ba801d0ed2201c3b587450ec61f1c6cc86070032111c23b846f18b21cac6cd40398032111c0138b751b3a2ddc1e58d8508ee11bc0b540199b32009c5ba80191b42181c663801d0ab200e462c80fd08a601f43b1876b0ed21f1c3a28807084e047481984ab02de135c35c85071b3501f601c8c59198e00646d0802716ea08d49238d6d04362ddc10e86970cce033a01cc039007f36740138b750f163da201cc02716ea331c00e80191b42366475b8d85089e01f46b180ff0072342410e869f0a621d8c18687c71ada44ac34b8b1e8073009c6cc80191b423adc03e8d63010600fc76286970aea432c49684a9094a085c56689370072125a041cd85089e331c5ba8d6d046a350c3b188450f6501f631e803f9d6e22ea00cc0191ada36640138cc7047a00fc62c807d1d6e1a2c2ae8d850efe358c1d7876301ee484c18680a71a1101f603e8eb91b0900fe0138b7501a2006601f8d99004e2dd41e18c590036114407e844d1b0a366c2b08f910ebe0ea42688d9d17de020c5c58d63198e29042a787630ed60c3c39983431f8a00646c98ec113ba002c862403f804e00fc02dc21d014e2dda01fc03f18b23ae41e1805b0d160f0c6b68bed0c26) (ReplayFast.packedGroup 6 0x15547f5404f809e01ac34581390b52039c039c9af00f901ae02781390d16047c2b7807b0a82038c0998b5b12423dac76784a7167e1c12027c06b00e6047c2b7868b00f6150407185751ed615740c6882f016e013c84b82ab021e27dc231877e80e7047c34580031241013e79f818c808f2f947a840439d462eaa01bc04f1729009e05382ac803715d400d80270abe18a40b982491f7a03c4156808d0215009e00d8027048e0924021804704060d3413392b90b3a014c06c80371e363d9c15390110dc23ebc0514037804e091c1248043008e481c20b834d04ce024401b82a70dc2459c706928109e225941cd8e07169a013e0a48c7a806f009c02382030036010c1a68267257216749038417012217ac1238249009e00dc0398108809f03647d7882e808f010c02992070f66009c12382490aea006c8b98ee7009e011c045859d0bc6042c17e80f0808f0dec7738edf0cd6006c93f807b1d8628b40068153136610b40968483008e3eca027c2470f6645cc7738053022a0acc155807b0176027a021c027048e006c021804f041201fc08a86e905660aac03d8a490026027e808810a80ff013c01382491f9e091c7ad80d90d720dec32b807f037e072c09e866f0626496476f8945043609f40f58769100e3ebc095852e80ff0dec0278027048e195c02182491a86251400d8fcf1eb601fc8cc92f101e901fe10d827d0d7219bc0f591990ed203d440381e5144e14ba027c043004e09244a28fcf048e086c7ad857504fa1ae410c8011009e01fc1bd830103d61da44038f811ece19bc46a852f073636d203fc1150dd21b8415982ab00f629241398be08087010c01382030492091c7b38f8080e73d9c0514043804e09244a28fcf048e086c13e86b90cde1d2c2ce867f00fe308430281c6804f006c021801b22fe08f4468401b80e600b42ba801b004e418c04f926f1ee63fcc09f8011173e0c1c50d8856813f00b403985750036009c8318ff3001e3dcc09c8599254a198436e80d08037050c00d85db013d04f625390390949009e016802680e701cc016813900063ef4022813c813f43a4359407380e61a5c01687171da217fc2ee81730abe22ec994809e80e71c5c2ff85db0bba050c589807324f608920a1cfe7003504f60a6822482572514058845b12f504a61039096824b03ec61141158e2a1d2c42840c7824a1a1400d40a1805a010a047d23502b1010e195824900864544073917701424ca404740a18492425c073804322a2466445d408fa5b60732021c08f22a2039c01586af263e45dc05981e30fb22cb443d804302be0aac4c9818c811f1abc073808f001a0a648a880a1031a04a48cc40a181ce1f62047d1510656092400680a10b3a165c795882f21064b4c0488993050a16f47c480170562425c941888713520acc209808f0c6a48e2050c32b001a092c12480e722a23cac60080a12006129c3e188648143039c8bb408f8cb6187a024c0490532302a034c5d50e26428a024cc0b00d201242fe82ad13f64662043c2b3117a20ba034c049172201a402185fd23320aac862813c80d301245968b90806b03a40759011115a00d2024cb9100de019c60581310092028406380e901d602b480888ad010e37ca024c0492452178c2f386f90dfa31e48628b91026201a4047832f0d1e20346f98007105e40ec0cd408f9722302c09880492452179c2f186a3027242fc76986351a8225b2034c0a501220ab2024cb91026201240529328809304e404788a50272302c5c8806f026217040348067002a25b40478fd50be23b041f483e70736254c29f853b0b722594056802f02c61a1c0248385051d043671183fd1845031e0868c0b15ca3d94063807502560612086c677105e16947b340a1972237cc08690c50142050414c40a19722094c08690c5053245dc7d880a1005604f4165410d8bfa46645c8806f02a648a46f98075028224ac7ea85c1021a0ff408a83b300063f6412d4141865e4ca4003c0ad000d043603a892b021a2e242c485c71cf504f63ec8ec1031904ae0538c988243033c83b411d8a860bec13d41158be20482023c04701e1044600682ad013d0226442808909d223c2044c11111d6131c767888509ce2394263888509ce1354044849f0932239c425806111da2104477858d0e1e0cd476b408991d223944258d790932239c409808911c50446270888480d71a2c08f89210ae215bc035410fa3f6005a085d1990019042600a82052131010602091e281f7112c0d540ef80120832017c02f00dd012631d804880870d4402140ed803a1ce2009c0130a41033609c87948173137419240b589aa1b9a044c6a90bbe422c77e83e10c6e0eb42fe40878fc600d6037803501d6019c0748109202204c201ac035014a04c201ac007065e01bc073824f00ce04e4012802b010e022410c83b900690226003832f01ce04e4773896d176e00cc044408f92da022683a8a430be21702043c06f000e0cbc073802b01d604e40128891082e00d6197824f240e25b47b382ff001a290c2f8921b1c95009601580871aea02e407380e900ce03ac017824f002a09fc01280171d82010446d813d10d5009623680251daa0b3a012c0250a7e150c9678f9f011d009600a83e90d6e48a409d8578800f01bc0158007010e35d4074806701d600bc01a8997004900d604380b9115a)))) (q (q (ReplayFast.packedGroup 6 0x7c13e802503da1d8c0158e6d1cea39e47238a8d0c0e159c52e402b9f0e01fc156402597a633ec1ff8cf680332dec004401581e2001e01880018732006401b802b01d601bc0748351015a029401a8001048a0054456802480030e644578037006a0294017800d00de039c06d90030082093c197800719f232b44878cbb19f600048324035815a0d4401a878e806f0e6403790bd0f3a0acc01b8245055a20bc795899301220ac41a7864b080e044a01bc0e70732012407385bf0f66121490386a31eca22bc0378f39199a0e6413e82db055a20bc04880170562192c25580f9006e111c2c3403791861d8c3e383990846043473840298a12051424d80528033006402d8043003204e40068029171e1d7c01d803f11d900a600680431e6603c400c813906d60aac1588ba5009e11fc6548b4508a211c44d3402185da0b9c2e382b50ff20dd200cc0f1175a02ac056803d014a2d64014827d175600640068f33006e2e940258b4513162dfc0f88c09156644ac33784ab090a011c1f587b300f6088c010404b8c0e00a42a880fd095607c460483e7084a19bc2f68cd2807b113c22d8ba51d662d1200ccbab175a156c0148b8f00323c0c3b488071ffa2e9401e844708b63edc5a2403d8ab600a47818769100e3ff45d283ef17420fe441b852f174e14d4337903b00d601ec5d4403b809e32a201bcf3314b6010a018c033001100b61c2837118e9009e3c58008804317f41288ca911d90076118800c80332eac5c08b8e8023086c00488af16ee020c11e400f80f21dec83540098042027c004834d04ca034c013800f02661234711801105be425c1db830b19c238ac0068009004e01745ca800f013e01d400e82310ab207b43b180f7005a00646e7803700624aaa016ce2b0c0e36d407f82f48023002401080d3091a388c04f834d04c60994006802700ba2e54007857300ea481c8f883bf1a264a4c8bf801101de089c71483091b9e33846da830d02cd009e01082b50012003c2b9809f001a086c0168027172a00ec6e7804f048e33847158f5b1a26425c076803d0ec61dbc3e381fb0616012c24283bf069a0134008805104c61a5c246927f1c460c246da912b088e114c2258c7b13fe3892025c021001e00ec6e782470012425c0b4403b8012003c197808f0042027c0258fc704ca099c20b85eb0012003c0138b95001a0cbc01d8ce1015203b43b187c70ae612140638e2b00aa34bc07c8077020a041c6da8e230c1210a4255928080ef0084004800f004e00da02ac009001e008401380a70019012e004800f00420cbc051803b8012003c010824d004f0f8c8ca4021801a00840078009004e0cbc01d802d233100ee02e8b5d0575009e670800f0b0600241d58021001a373c0278f5b004e086c016824b048e2e5468980ed0ec61dbc34b887900c20f3482587ad104a32fc33a864f2175009e6e78ce1001a003c0278f5b001201745ca80ed0ece1e145ae8ddb22fe17bc03082ec801f17f40068fd512d9000600087808013003403b80091c4e17f47ea88ed04663382004c00d0042015403b881d00121a5c03b8340801301dc037822500ee01547f9800f00122b343158dcf0042027c013853b00760d52013c22500ee01547f9804b001e0024566862b1ee60c842ba8dcf0042027c0408545004e00ee01d80b2810301dc02a8021013e04741558111133602ca03bc00d009200b402a80212331019e37d807a80ab019c10d805519c20ad47088021001a01d403b8081111602a41248d1316d21d1a040cce1001a2e5405d87670f0a086c15a80d480ef086c708800d1c52155403b8b9501da1d8c3b787470792344c1238e2680ef1ec4024406780de2e5401087e480ab4314994809e80a71c8428b402180ce014c0758021001a01d467080770436039c7138a3f0ece1e1406d8fd505d9014e03381e10376027c03b90190436338409c80db001a2e5407880a500a60154714804f0aaa389c1288fd501da0f243b38e110f0a34bc83282b522e64acc1e18c7b0276118c8ce4053813e03c40528077172a019c0f281e1203233840068255049a02ec3b187c70102023c697804f01f212140298e2b225e388c30384250852114c22584ab18f629c47124081811201dc04f825501e2373c126806703ca07840dd901917ca00dc0278eb3003634b4040408980ee027c12a80f11b9e0934052806703ca07840dd9019006e013c759801b1a5a3b240c64067813e01dc80c806701e20a0407a8f43014a02e46e783870112095205cc067135e0a044a78b9500ee01540278e2704a20f249038e1080cf01dc670809f00ce039c670809f217a1e744a78049240e05042df4089a2020c2c07c8077172a338407a80c9003a027c80c821b009e38ac01b8531255636d2033c0ad00ce00d203bcce1013e003403782f3172a26bc05280ab0462033c6e780770d2607942f682e1006e032495580b91046238c24e88cb0b1e237a03bc00d19c201bc5ca8231027223b47ea8ce10152033c6e7800d013e0bcc0568ce100de2e5411880891c4a04e447689af01da1da440385a91c5219bc2e3833117ce3e0c2ae801b1c5601dc28440cf82720034670806f172a08c447687bf1fa902ee07680a98aaa38a2053c0cf006d028e1028f74813f0a64006408d81ce013c054408b9daa387a03fc94b021d01f6907884680d7) (ReplayFast.packedGroup 6 0xac44a8037036a030c06089631276177c04d84e12046147c3f88eaf01c201d48e08fc718ae2432002c895006e25b4007801d036a001400d401d89c2148a007c96d0e2607640154005836e1fc4757896d0e2640ac01580c312c617ac05e851b12da007414c8fc72002001401f800e803b0384015400f870a003a002c02b0186258c01d8b0f000a3d9a00dc96d0e2600ac49d8035018203940a38525008a1fda007c9a112d600ac4b88119022e003c4ae84e31f821fb43a9801b121a04dc00e893b12d2098c8798ada801f138c7e087ed102e1d4c3f587970fee1c341c684ff0696055493b86a1086602543628609025e0114007815a803b00ac4868939026e24ea00dc96b00ea00ac4b880990e1a4082007c0bf001d00461cd809b0021002e4b38b37026a014a004c00d000b011c5f98035000a0024030801b12d6002c24e80d300920e6404d849f0021006e00e896b101e12741e8400b803a203c02385970b3a4a9427b8f91014242bc79a4005800601d444688970009002628d80030012225438a801d04fa000c62d84c7134200141b5896b00ea147c3f8802b1d5e02647988950801324344b5800506f60dac00e86b9113e00248e284c70056257404d89a280131aa44b484cf02ae00ac04d8950800b000c002801b00820c7a002c01f0016007437086e90e96000c96686a7066e1c5488c800525ea00bc237849b007200240218a42800b007c005801d0dc21ba43a580031f5e4b34353871522320cdc135849d000a14a412180390049002e00f801d0229001624e801d1d4e0e842af800b000a284c659401f808e003200ec04f003a1a3c12a8064803b007c33d9129003a1c540108a290319008600f86870d5218e433d88470e2a0ee401981d2803f1be4894804f00921c544c891251962015200ec01d0006225200ec0030c76049c319863900b23e5c6108b2b0ba2131c02b8621023607540268021004600a4062801d003e147c38987eb08ba1eec1cc87870811007601184ed179e00741ec8c88809b075402b811b0c6618e402c8f9718422cac263804d09da016c060805d05ba018c4b9815701361d5c0bc40638c7218cc02c8b2b1842015c08d84ed00b63e5c02e86cb0dae131c16e80b5002a1cd439b8f4b0ea60afc0bc825702a205541b3896080bb25d405a8980809b18cc31c80591f2e25b431c863300b23e5c02b8c210236131c01a896b0e26013202dc941016a24f202cc6cb0d0d015e31d8964809b026c026401583ae005202ac63900f9014e0ed814a807f00fc47c405184060162008c01120520022026c83b036a1472025d1d70019011e031803a808b0e440608122804b00946408b4d079602c2012cf3500c20092021c3cb1e69004e00980ca8083004c108403f80260d1201ec0131f6100ee0099180806f004c420403580264662019c01322ed00c600980b6805f004c0f3402b8026219a014c01310c1009600988728047004c4344021802621ba00fc01310e90076009886c80030004445401b80021f8a00cc019003617f4022823c803703cc46840198272008c2fe401180322f4c6158011181a156400e8c2300423adc5e1924700361d8c3b487c7100e025a00ecc2b003e0072010cc2b003b0074613401fa4ea303200ec011004e2f0c92387630f8e006c2ac8769100e025c611801d0042123400f4021a48e1da440385591f162fe42589120803f160c0138bc3181a006c00f401d8b0600440138bc3248e1d8c3e38c0d003615643b48807012e308c22c8c2507ba306c61485af003a007e83d888e803b38ec2468bdd1f1615a48228bf880370044606846f08c2049461240199ed63032009c0130019005604d906880030004098401380020a62003c7c31f160c9a000c00100ae03c400680130002015c09c801516ee46d4476800713190056009800100ae005467d82a7014a02b409c8fbd00121e3c03892831f9e15cc045804f0df64ba42d4807b24fe24b40f280210036023c23684930051005600a8fbd0012004c05280ad0002015c09c8fcf0ae64ba41558cfb0f1e0794038801701164a0c2c386fb09e2129c0668466802b004c000805700662632009c001003a029405680ab0002015c00a82a711a2001c00483c70032007c0108d2f22e61ecc1e580131cf60fe401240138cd601cc009804f00360e12012c84912021df49564021811a094200fc00100ae005415388d1000e002413e83c7003202940568e4b07f214dc0819283003e48a41f4853b0042149c036804880431e6c0338848803f011c2598e45001a09640a985ed0cde1e6c6048e4c80330d347f18fc71c96096429b401591a2005405280ab0002015c09c80db04fa001c006800911860f1c3b187671bf61f1c3c2801900e602342b9808f0556300c69784850b7a0fac04580f9018e12ac21c8e0b1e76380a00ccd2305d90056000805711a2001c00491530002015c468800700120f2c00a8e7b10920fe42388e74802b09f4000800d11a2015c00382ab0012111c1e388c30ec61f1c05280ab00e6013c046801b002a392c73f808f1c7634bc2428e7101f2292a00ac00907de00548a18e60802b002446187670f0a1da43d080db0041001e8888fbd109100060008009000e005483d84610012448c2b0854720f6111c8a88011004e00640058025003e39fc64a8e7101f639da00fc011004e)) (q (ReplayFast.packedGroup 5 0x127c4b585c709be39da002c96f0026002c003896500120064002896c8027001c4b28009080a0064279800c801700ac00c896d001225ac8e787ef0fae01a41eb800712ca10140068161002a12fa003c0010012101400c800d000e259c24e84ef02c23fbc0038967088e00644b680090baa00ac061896f0c8a0e9448380610bf224ec4ac82991e9248540908edf1dc600f434d40078056076c004801912da175406180171fde25c4385800b11a2001c04e890c801700644b68fef12e21c2c01581db05ca0022003c0171fde25c40058969090a111c3ef895d0d420e3400c896d0e1604d400485d50026107400380850911001e22380090056194432c896f12b20cdc0038203090e24ea009c01912da3fbc4b8870b09de058400485d5005612fc77883d70d5a1ac47ef87c1015e194432c896f12b2498c00980350201005e004801912da00ac3a7896a80270cdc10185bf00a1002e0048405003212ac006400992c6005c01580090032000424f8013003624ec01a80c1093a002a009c96512e200644b681e30026171c1cd84e509de05840fa8e36803725c400c896d166e049c0169081121a0e2447c85c91c11000600c8000802f258c00c896d12de162401583a5120e018449d8959161e00ec2d480dc802b107421590f712cd004e4b6801512e200ac009893b018242cc408873d0e99005601a8013801a3f1c00b8416801b00ac4b6896912c617541ed87bd0f761f8440b8809001a00544b8870b0976171c7a38655121a17dc4ae836b00260aba00ac02b12d225b44b183db0f761fac570896b0f8a1cfc3de87e10ea60f647f7889503ae026c26a8157002a05f40ae801b05310036015896912da258c1ed87bb0fd62b844b587c50e7e1ef43f087b70ea60f64049800d12e23fbc44a803103ae13540ab801502fa057400dc03506d61bd2006c5c709a61002000c0010019003e015800f001225ba007c02b0932259c4b6805f11a200144b183a5120e24ec5878958800b12644b387a9005500060158061006a0a6401d896d12d6003c1ad8525000a1fbc4b187ab161e04a406b90811f8e256412b801b112a472c19790c507560f3c4e383990b0632a400091c7010d006e4ae896d06b625ac015843312e200244b78fb907564312002c96b001e0d6c29287f11d5e1fbc3d5802b018628e406f8093003225b401a801b00d20f5c795839907aa009c2c180050095006e4b5800f06b614943f587bb00561fc475780c301be024c001897112d600ac26f801912da01a41ed85c707ae25a473b8bab1e5613cc83d400f80561c44386896f001225c2002c00f000a2254831897100561c340ec400f800a) (q (ReplayFast.packedGroup 1 0x25940018895002200aa000c009080a0064002800109d60032002c003112a00644b68001001e25c42748774800700644b6800712ca000c4b88013000a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32275 : (runProg 6 (evenMask 217) (s32275,get4 s32275 0) p32275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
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
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h40 h76 h82 h88 h90 h96 h100 h102 h104 h108 h118
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4377 u26 26) u32 32) u90 90) u96 96)
  have u81 := (R (R (R (R Z4378 u26 26) u32 32) u90 90) u96 96)
  have u33 := (R (R (R (R Z4379 u26 26) u32 32) u90 90) u96 96)
  have u97 := (R (R (R (R Z4380 u26 26) u32 32) u90 90) u96 96)
  have u12 := (R (R (R (R (R Z4968 u26 26) u32 32) u76 76) u90 90) u96 96)
  have u36 := (R (R (R (R (R Z5532 u26 26) u32 32) u90 90) u96 96) u100 100)
  have good : Claims4 f s32275 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3794,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u17 17),(R Z6046 u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z6975 u40 40) u104 104),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z7710 u118 118),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z221 65),Z4900,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1078,(R (R Z6394 u88 88) u118 118),Z1078,Z1078⟩,⟨Z2182,Z7134,Z2182,Z2182⟩,⟨Z3106,Z7837,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z434 65),Z5310,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6643 u40 40) u104 104),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2396 u102 102),(R Z7287 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3260 127)⟩,⟨⟨Z697,(R (R Z5578 u26 26) u90 90),Z697,Z697⟩,⟨(R (R Z1547 u90 90) u96 96),Z6818,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2645,(R Z7521 u88 88),Z2645,Z2645⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,Z6107,Z973,Z973⟩,⟨(R Z2104 u33 33),(R Z7014 u118 118),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2965,Z7747,Z2965,Z2965⟩⟩,⟨⟨Z268,(R (R Z5127 u32 32) u96 96),Z268,Z268⟩,⟨Z1094,(R (R Z6466 u40 40) u104 104),Z1094,Z1094⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z7168 u118 118),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z503,(R (R Z5365 u32 32) u96 96),Z503,Z503⟩,⟨Z1381,Z6706,Z1381,Z1381⟩,⟨(R Z2477 u44 44),(R (R (R Z7381 u40 40) u104 104) u118 118),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R Z3316 u96 96)⟩,⟨⟨Z717,(R (R Z5730 u32 32) u96 96),Z717,Z717⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R Z6856 u40 40) u104 104),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R Z2694 u100 100),(R (R (R Z7551 u40 40) u88 88) u104 104),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4757 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z990,Z6166,Z990,Z990⟩,⟨(R Z2133 u97 97),(R Z7047 u82 82),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3012,(R (R Z7769 u40 40) u104 104),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5197 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1154,Z6538,Z1154,Z1154⟩,⟨Z2344,(R (R Z7203 u82 82) u88 88),Z2344,Z2344⟩,Z3196⟩,⟨⟨(R u79 Z556 79),(R (R Z5426 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z6738,(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R (R Z7437 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3412⟩,⟨⟨(R u79 Z745 79),(R (R Z5752 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6889,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u38 Z2756 38),(R (R (R Z7616 u40 40) u104 104) u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3684⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z4799 u26 26) u90 90),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R Z1048 u17 17),(R (R Z6322 u40 40) u104 104),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u108 Z2164 108),(R (R Z7093 u88 88) u118 118),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3051 127),(R (R Z7802 u40 40) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z376 u40 40),Z5244,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1195,Z6590,Z1195,Z1195⟩,⟨(R u38 Z2363 38),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z648 79),(R (R Z5527 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1494,(R (R Z6772 u40 40) u104 104),Z1494,Z1494⟩,⟨(R u113 Z2575 113),(R Z7491 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3467⟩,⟨⟨(R u79 Z786 79),Z5990,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1911,Z6934,Z1911,Z1911⟩,⟨(R u127 Z2841 127),(R (R Z7660 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z951,Z6062,Z951,Z951⟩,⟨(R Z2001 u40 40),(R Z6990 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R (R (R Z7716 u40 40) u104 104) u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z232 65),Z5072,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1082,Z6414,Z1082,Z1082⟩,⟨(R Z2212 u44 44),(R (R Z7145 u40 40) u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3110,(R Z7849 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5327 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1287 u81 81),(R (R (R Z6648 u40 40) u104 104) u118 118),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2400 u102 102),(R (R (R Z7313 u40 40) u88 88) u104 104),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u63 Z3265 63)⟩,⟨⟨Z705,(R (R Z5604 u32 32) u96 96),Z705,Z705⟩,⟨(R (R Z1552 u90 90) u96 96),Z6826,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u36 Z2664 36),(R Z7527 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,Z6122,Z977,Z977⟩,⟨(R Z2109 u33 33),(R (R (R Z7020 u40 40) u104 104) u118 118),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z2987 u26 26),(R (R (R Z7752 u40 40) u104 104) u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z284,(R (R Z5144 u32 32) u96 96),Z284,Z284⟩,⟨(R (R Z1123 u82 82) u88 88),Z6478,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7172 u118 118),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5369 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1390,Z6721,Z1390,Z1390⟩,⟨(R u108 Z2493 108),(R Z7393 u118 118),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3324⟩,⟨⟨Z721,(R (R Z5736 u32 32) u96 96),Z721,Z721⟩,⟨(R (R Z1763 u97 97) u102 102),(R (R Z6866 u40 40) u104 104),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R Z2698 u100 100),(R (R Z7562 u88 88) u118 118),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4770 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1006,(R Z6198 u82 82),Z1006,Z1006⟩,⟨Z2141,(R (R Z7061 u40 40) u104 104),Z2141,Z2141⟩,⟨(R Z3016 u90 90),(R (R Z7779 u40 40) u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5208 u26 26) u90 90),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1174,Z6546,Z1174,Z1174⟩,⟨Z2349,(R (R Z7211 u82 82) u88 88),Z2349,Z2349⟩,Z3203⟩,⟨⟨(R u12 Z579 12),(R (R Z5456 u32 32) u96 96),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1465,Z6744,Z1465,Z1465⟩,⟨(R u49 Z2542 49),(R Z7451 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3432⟩,⟨⟨(R u79 Z750 79),Z5871,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1828 36),(R Z6902 u82 82),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2768,Z7634,Z2768,Z2768⟩,Z3699⟩⟩,⟨⟨⟨Z179,(R (R Z4818 u26 26) u90 90),Z179,Z179⟩,⟨Z1057,Z6338,Z1057,Z1057⟩,⟨Z2168,Z7110,Z2168,Z2168⟩,⟨(R u127 Z3062 127),Z7814,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z380,(R (R Z5263 u32 32) u96 96),Z380,Z380⟩,⟨(R Z1204 u32 32),(R (R Z6604 u40 40) u104 104),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u38 Z2368 38),(R (R Z7255 u82 82) u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z5537 u26 26) u32 32) u90 90) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1499,(R (R Z6786 u40 40) u104 104),Z1499,Z1499⟩,⟨(R u49 Z2598 49),(R Z7503 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3493⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z6002 u40 40) u104 104),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6948 u88 88),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u127 Z2850 127),(R (R Z7670 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3831,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z964 u81 81),(R (R Z6075 u40 40) u104 104),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2019,(R Z6999 u118 118),Z2019,Z2019⟩,⟨(R u113 Z2946 113),(R (R Z7734 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5088 u26 26) u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1086,Z6426,Z1086,Z1086⟩,⟨(R u108 Z2219 108),(R (R Z7154 u40 40) u104 104),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u65 Z452 65),(R (R Z5333 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,Z6658,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7341 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3270 63)⟩,⟨⟨Z709,Z5649,Z709,Z709⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6839,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2669,(R Z7535 u88 88),Z2669,Z2669⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,Z6138,Z982,Z982⟩,⟨Z2115,(R Z7032 u118 118),Z2115,Z2115⟩,⟨(R Z2991 u26 26),(R Z7757 u118 118),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z294,Z5173,Z294,Z294⟩,⟨(R (R Z1127 u82 82) u118 118),Z6494,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2319,(R Z7185 u82 82),Z2319,Z2319⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5408,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u12 Z1402 12),Z6727,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2514 49),(R Z7401 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3375⟩,⟨⟨(R u15 Z728 15),(R (R Z5743 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1772 36),Z6873,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2707 49),(R (R Z7571 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4782,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z6208 u40 40) u82 82) u104 104),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2145,(R Z7083 u88 88),Z2145,Z2145⟩,⟨(R u63 Z3024 63),Z7791,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z5224 u26 26) u32 32) u90 90) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1180 u88 88),(R Z6564 u118 118),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2353 38),(R Z7228 u82 82),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3215⟩,⟨⟨Z618,(R (R Z5460 u32 32) u96 96),Z618,Z618⟩,⟨Z1479,(R Z6749 u82 82),Z1479,Z1479⟩,⟨(R u49 Z2546 49),(R (R Z7461 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3451⟩,⟨⟨(R u79 Z757 79),Z5954,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R u36 Z1842 36) u44 44),(R Z6907 u82 82),(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2806,Z7646,Z2806,Z2806⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z4827 u32 32) u96 96),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1069,(R Z6358 u88 88),Z1069,Z1069⟩,⟨(R u108 Z2174 108),Z7115,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3086,(R (R (R Z7821 u40 40) u104 104) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5267 u32 32) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1248,(R (R Z6630 u40 40) u104 104),Z1248,Z1248⟩,⟨Z2380,(R Z7268 u82 82),Z2380,Z2380⟩,(R u127 Z3250 127)⟩,⟨⟨Z688,(R (R (R (R Z5541 u26 26) u32 32) u90 90) u96 96),Z688,Z688⟩,⟨Z1510,(R Z6795 u88 88),Z1510,Z1510⟩,⟨(R u113 Z2622 113),(R Z7508 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3500⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z6014,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u38 Z1931 38),(R Z6955 u88 88),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2872,(R Z7683 u118 118),Z2872,Z2872⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u81 81),(R Z6094 u118 118),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2028 u104 104),Z7006,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7741 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,(R (R Z5111 u26 26) u90 90),Z261,Z261⟩,⟨Z1090,Z6446,Z1090,Z1090⟩,⟨(R u108 Z2269 108),Z7159,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3119⟩,⟨⟨(R u12 Z470 12),(R (R Z5337 u26 26) u90 90),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1370,(R Z6693 u118 118),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7363 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3293 127)⟩,⟨⟨Z713,(R (R Z5659 u32 32) u96 96),Z713,Z713⟩,⟨Z1712,Z6844,Z1712,Z1712⟩,⟨Z2684,(R (R (R Z7546 u40 40) u88 88) u104 104),Z2684,Z2684⟩,Z3591⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z986,Z6146,Z986,Z986⟩,⟨Z2122,(R Z7038 u82 82),Z2122,Z2122⟩,⟨Z3002,Z7765,Z3002,Z3002⟩⟩,⟨⟨(R Z298 u102 102),Z5186,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1135,Z6518,Z1135,Z1135⟩,⟨Z2330,(R Z7191 u82 82),Z2330,Z2330⟩,Z3177⟩,⟨⟨(R u15 Z531 15),(R (R Z5419 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6733,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2525 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3394⟩,⟨⟨(R u15 Z741 15),(R (R Z5748 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1810,(R Z6881 u118 118),Z1810,Z1810⟩,⟨(R u113 Z2743 113),Z7593,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4795,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1025,(R Z6294 u88 88),Z1025,Z1025⟩,⟨Z2155,(R (R (R Z7088 u40 40) u88 88) u104 104),Z2155,Z2155⟩,⟨(R u63 Z3037 63),(R (R Z7797 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,(R (R Z5230 u26 26) u90 90),Z349,Z349⟩,⟨Z1188,(R (R Z6575 u40 40) u104 104),Z1188,Z1188⟩,⟨(R u38 Z2359 38),(R (R Z7236 u82 82) u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z5510 u26 26) u32 32) u90 90) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1490,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1490,Z1490⟩,⟨(R u49 Z2550 49),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3456⟩,⟨⟨(R u15 Z762 15),Z5967,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),(R (R Z6915 u82 82) u118 118),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2826 63),Z7651,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4857 u32 32) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1074 u81 81),(R (R (R Z6375 u40 40) u88 88) u104 104),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u108 Z2178 108),Z7127,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3099,(R (R Z7829 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨Z406,Z5304,Z406,Z406⟩,⟨Z1273,(R (R Z6639 u40 40) u104 104),Z1273,Z1273⟩,⟨Z2387,(R (R (R Z7275 u40 40) u82 82) u104 104),Z2387,Z2387⟩,(R u127 Z3254 127)⟩,⟨⟨Z693,(R (R Z5568 u26 26) u90 90),Z693,Z693⟩,⟨Z1534,(R Z6803 u88 88),Z1534,Z1534⟩,⟨(R u113 Z2633 113),(R Z7512 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3521⟩,⟨⟨Z935,(R Z6023 u118 118),Z935,Z935⟩,⟨(R u38 Z1941 38),(R (R Z6964 u40 40) u104 104),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R Z2884 u40 40),(R Z7695 u118 118),(R Z2884 u40 40),(R Z2884 u40 40)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z948,Z6050,Z948,Z948⟩,⟨(R (R u38 Z1950 38) u40 40),Z6978,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R Z7712 u40 40) u104 104),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z5059 u26 26) u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1079,(R Z6398 u88 88),Z1079,Z1079⟩,⟨Z2187,Z7136,Z2187,Z2187⟩,⟨(R u108 Z3107 108),(R Z7838 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z437 65),Z5311,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6644 u40 40) u104 104),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2397,(R (R Z7288 u82 82) u118 118),Z2397,Z2397⟩,(R u127 Z3261 127)⟩,⟨⟨Z702,(R (R Z5580 u26 26) u90 90),Z702,Z702⟩,⟨(R (R Z1548 u90 90) u96 96),Z6819,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2647,(R Z7523 u88 88),Z2647,Z2647⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,Z6110,Z974,Z974⟩,⟨(R Z2105 u33 33),(R (R Z7016 u40 40) u104 104),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2976,(R (R Z7748 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨Z275,(R (R Z5140 u32 32) u96 96),Z275,Z275⟩,⟨Z1095,(R (R Z6467 u40 40) u104 104),Z1095,Z1095⟩,⟨(R u108 (R Z2291 u76 76) 108),Z7169,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z5366 u32 32) u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1382,(R Z6710 u118 118),Z1382,Z1382⟩,⟨(R Z2478 u40 40),(R (R Z7382 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3317⟩,⟨⟨Z718,(R (R Z5731 u32 32) u96 96),Z718,Z718⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),Z6859,(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨Z2695,(R Z7553 u88 88),Z2695,Z2695⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,(R Z6174 u82 82),Z994,Z994⟩,⟨(R Z2134 u97 97),(R Z7049 u82 82),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R Z3013 u90 90),Z7772,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z309 15),Z5204,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1167,(R (R Z6542 u40 40) u104 104),Z1167,Z1167⟩,⟨Z2345,(R (R Z7204 u82 82) u88 88),Z2345,Z2345⟩,Z3197⟩,⟨⟨(R u79 Z557 79),(R (R Z5430 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z6740,Z1447,Z1447⟩,⟨(R u113 Z2534 113),(R Z7442 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3417⟩,⟨⟨(R u79 Z747 79),Z5843,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1817 u97 97),(R (R Z6894 u40 40) u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u38 Z2761 38),(R (R Z7617 u40 40) u104 104),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3686⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4802 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1051,(R (R Z6323 u40 40) u104 104),Z1051,Z1051⟩,⟨(R u108 Z2165 108),(R Z7094 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3056 127),Z7804,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z377 u40 40),(R (R Z5260 u32 32) u96 96),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1198,(R Z6594 u118 118),Z1198,Z1198⟩,⟨Z2364,(R Z7251 u82 82),Z2364,Z2364⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z5534 u26 26) u32 32) u90 90) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1495,Z6775,Z1495,Z1495⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z7494 u40 40) u88 88) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3488⟩,⟨⟨(R u79 Z788 79),Z5991,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1913,Z6935,Z1913,Z1913⟩,⟨(R u127 Z2846 127),(R Z7665 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z952,Z6064,Z952,Z952⟩,⟨(R Z2002 u40 40),Z6993,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z7717 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5074 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1083,Z6418,Z1083,Z1083⟩,⟨(R Z2214 u44 44),Z7148,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3111 108),Z7850,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5328 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,(R (R Z6650 u40 40) u104 104),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7325 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨Z706,(R (R Z5605 u32 32) u96 96),Z706,Z706⟩,⟨Z1553,(R Z6827 u118 118),Z1553,Z1553⟩,⟨Z2665,(R (R Z7529 u88 88) u118 118),Z2665,Z2665⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z978,Z6126,Z978,Z978⟩,⟨Z2110,(R (R Z7021 u40 40) u104 104),Z2110,Z2110⟩,⟨(R Z2988 u26 26),(R (R Z7753 u40 40) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z285,(R (R Z5145 u32 32) u96 96),Z285,Z285⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z6482,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2295,(R Z7176 u82 82),Z2295,Z2295⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z510 u90 90),(R (R Z5370 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1392,Z6722,Z1392,Z1392⟩,⟨(R Z2504 u104 104),(R Z7395 u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3325⟩,⟨⟨Z722,(R (R Z5737 u32 32) u96 96),Z722,Z722⟩,⟨Z1765,(R (R (R Z6867 u40 40) u104 104) u118 118),Z1765,Z1765⟩,⟨(R Z2699 u100 100),(R Z7563 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4773 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R Z6202 u82 82),Z1016,Z1016⟩,⟨Z2142,(R Z7068 u88 88),Z2142,Z2142⟩,⟨(R Z3017 u90 90),(R (R (R Z7780 u40 40) u104 104) u118 118),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5211 u32 32) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1176 u88 88),Z6554,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2350 38),(R (R Z7212 u82 82) u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3209⟩,⟨⟨(R (R u12 Z587 12) u44 44),(R (R Z5457 u32 32) u96 96),(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1470,(R Z6746 u118 118),Z1470,Z1470⟩,⟨(R u49 Z2543 49),(R (R Z7454 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3434⟩,⟨⟨(R u79 Z751 79),Z5907,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1834 36),(R (R Z6903 u82 82) u88 88),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u38 Z2769 38),(R (R Z7636 u40 40) u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3701⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4819 u26 26) u90 90),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1058,(R Z6342 u118 118),Z1058,Z1058⟩,⟨Z2169,(R (R Z7111 u40 40) u104 104),Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R Z7815 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z390,(R (R Z5264 u32 32) u96 96),Z390,Z390⟩,⟨Z1205,Z6614,Z1205,Z1205⟩,⟨Z2375,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2375,Z2375⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z5538 u26 26) u32 32) u90 90) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1500,Z6789,Z1500,Z1500⟩,⟨(R u49 Z2607 49),(R Z7504 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3495⟩,⟨⟨(R (R Z886 u17 17) u26 26),(R (R Z6003 u40 40) u104 104),(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6949 u88 88),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u127 Z2852 127),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z965 u81 81),Z6078,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2024 u104 104),Z7000,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),Z7737,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,(R (R Z5091 u32 32) u96 96),Z247,Z247⟩,⟨Z1087,Z6434,Z1087,Z1087⟩,⟨(R u108 Z2223 108),(R (R Z7155 u40 40) u104 104),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3115⟩,⟨⟨Z455,(R (R Z5334 u26 26) u90 90),Z455,Z455⟩,⟨Z1364,Z6662,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7355 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3272 63)⟩,⟨⟨Z710,(R (R Z5655 u32 32) u96 96),Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6840,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,(R (R (R Z7539 u40 40) u88 88) u104 104),Z2678,Z2678⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R (R Z6142 u40 40) u104 104),Z983,Z983⟩,⟨Z2116,Z7033,Z2116,Z2116⟩,⟨Z2992,Z7758,Z2992,Z2992⟩⟩,⟨⟨(R Z295 u102 102),Z5174,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R Z6506 u40 40) u104 104),(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2326,(R (R Z7186 u82 82) u118 118),Z2326,Z2326⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5412,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1404 12),Z6728,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2515 49),(R (R (R Z7404 u40 40) u88 88) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3378⟩,⟨⟨(R u15 Z731 15),(R (R Z5745 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1785,Z6878,Z1785,Z1785⟩,⟨(R u49 Z2719 49),(R Z7586 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4785 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1021 u88 88),(R Z6222 u82 82),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2146,(R Z7084 u88 88),Z2146,Z2146⟩,⟨(R u63 Z3025 63),(R Z7792 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5227 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1183,Z6566,Z1183,Z1183⟩,⟨(R u38 Z2356 38),(R Z7229 u82 82),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3216⟩,⟨⟨(R u15 Z619 15),(R (R Z5461 u32 32) u96 96),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1480,(R (R Z6750 u82 82) u88 88),Z1480,Z1480⟩,⟨(R u49 Z2547 49),(R Z7466 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3452⟩,⟨⟨Z758,Z5959,Z758,Z758⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R Z6910 u40 40) u82 82) u104 104),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R u63 Z2811 63),Z7648,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3708⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4852 u32 32) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R Z1070 u81 81),(R Z6362 u88 88),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u108 Z2175 108),Z7117,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3094 u44 44),(R (R Z7822 u40 40) u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5294,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z6631 u40 40) u104 104),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2381,(R (R Z7270 u82 82) u118 118),Z2381,Z2381⟩,(R u127 Z3251 127)⟩,⟨⟨Z689,(R (R Z5561 u26 26) u90 90),Z689,Z689⟩,⟨Z1520,(R Z6796 u88 88),Z1520,Z1520⟩,⟨(R u113 Z2623 113),(R Z7509 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3501⟩,⟨⟨Z917,Z6018,Z917,Z917⟩,⟨(R u38 Z1932 38),(R Z6956 u88 88),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2874,Z7689,Z2874,Z2874⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,(R Z6096 u118 118),Z970,Z970⟩,⟨Z2029,(R (R Z7009 u40 40) u104 104),Z2029,Z2029⟩,⟨(R u113 Z2956 113),Z7742,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z5112 u26 26) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1091,Z6450,Z1091,Z1091⟩,⟨(R u108 Z2271 108),Z7160,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3124⟩,⟨⟨(R u12 Z472 12),(R (R Z5339 u26 26) u90 90),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1371,(R Z6694 u118 118),Z1371,Z1371⟩,⟨Z2454,(R (R Z7370 u40 40) u104 104),Z2454,Z2454⟩,(R u127 Z3295 127)⟩,⟨⟨Z714,(R (R Z5660 u32 32) u96 96),Z714,Z714⟩,⟨(R u38 (R u36 Z1723 36) 38),(R Z6846 u118 118),(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨Z2686,(R (R (R Z7548 u40 40) u88 88) u104 104),Z2686,Z2686⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z987,Z6154,Z987,Z987⟩,⟨Z2125,(R (R Z7039 u82 82) u88 88),Z2125,Z2125⟩,⟨Z3003,(R Z7766 u118 118),Z3003,Z3003⟩⟩,⟨⟨(R Z299 u102 102),Z5188,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1136,(R Z6526 u118 118),Z1136,Z1136⟩,⟨Z2338,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2338,Z2338⟩,Z3188⟩,⟨⟨(R u79 Z550 79),(R (R (R (R Z5420 u26 26) u32 32) u90 90) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z6734 u88 88),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2526 113),Z7426,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨(R u79 Z742 79),(R (R Z5749 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6883 u118 118),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2744 113),(R (R Z7612 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4796,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1037,Z6310,Z1037,Z1037⟩,⟨Z2156,(R Z7089 u88 88),Z2156,Z2156⟩,⟨(R u127 Z3045 127),(R (R Z7799 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z353,(R (R Z5231 u26 26) u90 90),Z353,Z353⟩,⟨Z1189,(R (R Z6576 u40 40) u104 104),Z1189,Z1189⟩,⟨Z2360,(R (R (R Z7241 u40 40) u82 82) u104 104),Z2360,Z2360⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z645 79),(R (R Z5514 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1491,(R Z6760 u82 82),Z1491,Z1491⟩,⟨(R u49 Z2551 49),(R Z7484 u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3458⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5970,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1879 38),(R Z6916 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2834 127),(R (R Z7653 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4858 u32 32) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),(R (R (R Z6376 u40 40) u88 88) u104 104),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2179,(R (R Z7130 u40 40) u104 104),Z2179,Z2179⟩,⟨(R u108 Z3100 108),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u1 Z414 1),Z5306,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1274,(R (R Z6640 u40 40) u104 104),Z1274,Z1274⟩,⟨Z2390,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z2390,Z2390⟩,(R u127 Z3256 127)⟩,⟨⟨Z694,(R (R Z5569 u26 26) u90 90),Z694,Z694⟩,⟨Z1535,(R (R Z6804 u88 88) u118 118),Z1535,Z1535⟩,⟨(R u113 Z2634 113),(R (R (R Z7515 u40 40) u88 88) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3524⟩,⟨⟨(R Z938 u17 17),Z6026,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u38 Z1942 38),(R Z6969 u118 118),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7698 u40 40) u104 104),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3817,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z949,Z6054,Z949,Z949⟩,⟨Z1977,(R Z6980 u118 118),Z1977,Z1977⟩,⟨Z2912,(R (R Z7714 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z5062 u32 32) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1080,Z6406,Z1080,Z1080⟩,⟨Z2189,(R (R Z7138 u40 40) u104 104),Z2189,Z2189⟩,⟨Z3108,Z7839,Z3108,Z3108⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5313 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z6646 u40 40) u104 104) u118 118),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R Z2398 u102 102),(R (R Z7290 u82 82) u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3263 127)⟩,⟨⟨Z703,(R (R Z5583 u26 26) u90 90),Z703,Z703⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z6822 u40 40) u104 104),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u36 Z2653 36),(R (R (R Z7524 u40 40) u88 88) u104 104),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z975,(R Z6114 u88 88),Z975,Z975⟩,⟨(R Z2107 u33 33),(R (R Z7018 u40 40) u104 104),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2977,(R (R Z7750 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨Z276,(R (R Z5142 u32 32) u96 96),Z276,Z276⟩,⟨Z1096,(R (R Z6468 u40 40) u104 104),Z1096,Z1096⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7170 u118 118),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R Z507 u76 76),(R (R Z5367 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1388,Z6713,Z1388,Z1388⟩,⟨(R (R Z2479 u40 40) u44 44),Z7384,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3320⟩,⟨⟨Z719,(R (R Z5734 u32 32) u96 96),Z719,Z719⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z6863 u40 40) u104 104),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R Z2696 u100 100),(R Z7556 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1004,(R (R Z6178 u82 82) u88 88),Z1004,Z1004⟩,⟨(R Z2135 u97 97),(R Z7050 u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R Z3014 u90 90),(R (R Z7776 u40 40) u104 104),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z320 15),Z5205,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1168,(R (R Z6543 u40 40) u104 104),Z1168,Z1168⟩,⟨Z2347,(R (R Z7205 u82 82) u88 88),Z2347,Z2347⟩,Z3200⟩,⟨⟨(R Z562 u76 76),(R (R Z5432 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1452,(R (R Z6741 u40 40) u104 104),Z1452,Z1452⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R (R Z7446 u40 40) u104 104),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3418⟩,⟨⟨(R u79 Z748 79),Z5849,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1821 36),Z6897,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2762,(R Z7628 u118 118),Z2762,Z2762⟩,Z3688⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z4813 u26 26) u90 90),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1052,Z6326,Z1052,Z1052⟩,⟨(R u108 Z2166 108),(R (R Z7100 u40 40) u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3057 127),(R Z7806 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z378 u40 40),(R (R Z5261 u32 32) u96 96),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨Z1201,Z6598,Z1201,Z1201⟩,⟨(R u38 Z2365 38),(R Z7253 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5535 u26 26) u32 32) u90 90) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1496,(R Z6777 u118 118),Z1496,Z1496⟩,⟨Z2594,(R Z7501 u88 88),Z2594,Z2594⟩,Z3489⟩,⟨⟨(R u79 Z793 79),Z5994,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6944 u118 118),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u127 Z2847 127),(R (R Z7667 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z960,Z6066,Z960,Z960⟩,⟨Z2015,(R (R Z6994 u40 40) u104 104),Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z7728 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5077 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1084,(R (R Z6422 u40 40) u104 104),Z1084,Z1084⟩,⟨(R u108 Z2217 108),(R Z7150 u118 118),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3112,(R Z7851 u118 118),Z3112,Z3112⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5329 u26 26) u32 32) u90 90) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,(R (R Z6651 u40 40) u104 104),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7336 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩,⟨⟨Z707,(R (R Z5606 u32 32) u96 96),Z707,Z707⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6828,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u36 Z2666 36),(R Z7530 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,Z6130,Z980,Z980⟩,⟨Z2112,(R Z7025 u118 118),Z2112,Z2112⟩,⟨(R Z2989 u26 26),Z7755,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z287,(R (R Z5146 u32 32) u96 96),Z287,Z287⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R Z6486 u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2300,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2300,Z2300⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z5371 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1393,Z6723,Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R Z7399 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3327⟩,⟨⟨Z723,(R (R Z5741 u32 32) u96 96),Z723,Z723⟩,⟨(R u36 Z1770 36),(R (R Z6868 u40 40) u104 104),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2700,(R (R Z7564 u88 88) u118 118),Z2700,Z2700⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4777,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z6206 u40 40) u82 82) u104 104),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2143,(R (R Z7075 u40 40) u104 104),Z2143,Z2143⟩,⟨Z3018,(R (R Z7781 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z5222 u26 26) u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1177 u88 88),Z6558,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2351,(R (R (R Z7213 u82 82) u88 88) u118 118),Z2351,Z2351⟩,Z3210⟩,⟨⟨(R (R u12 Z590 12) u44 44),(R (R Z5458 u32 32) u96 96),(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1471,Z6747,Z1471,Z1471⟩,⟨(R u49 Z2544 49),Z7457,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3437⟩,⟨⟨(R u79 Z752 79),Z5915,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R u36 Z1839 36) u40 40) u44 44),(R Z6905 u82 82),(R (R (R u36 Z1839 36) u40 40) u44 44),(R (R (R u36 Z1839 36) u40 40) u44 44)⟩,⟨(R u38 Z2773 38),Z7644,(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4821 u26 26) u90 90),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,Z6346,Z1063,Z1063⟩,⟨Z2171,Z7112,Z2171,Z2171⟩,⟨Z3068,(R (R Z7819 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z5265 u32 32) u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1208 u32 32),(R Z6622 u118 118),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2377,(R (R Z7263 u82 82) u118 118),Z2377,Z2377⟩,(R u127 Z3248 127)⟩,⟨⟨Z669,(R (R (R (R Z5539 u26 26) u32 32) u90 90) u96 96),Z669,Z669⟩,⟨Z1508,(R Z6791 u118 118),Z1508,Z1508⟩,⟨(R u49 Z2610 49),(R (R (R Z7505 u40 40) u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3496⟩,⟨⟨(R Z887 u17 17),(R (R Z6004 u40 40) u104 104),(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u38 Z1929 38),(R Z6951 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2855,(R (R Z7672 u40 40) u104 104),Z2855,Z2855⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3842,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z966 u81 81),Z6086,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2025 u104 104),(R (R Z7002 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7739 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,(R (R (R (R Z5104 u26 26) u32 32) u90 90) u96 96),Z249,Z249⟩,⟨Z1088,Z6438,Z1088,Z1088⟩,⟨(R u108 Z2224 108),(R (R (R Z7156 u40 40) u104 104) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u108 Z3116 108)⟩,⟨⟨Z459,(R (R Z5335 u26 26) u90 90),Z459,Z459⟩,⟨Z1366,Z6670,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7358,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3291 127)⟩,⟨⟨Z711,(R (R Z5656 u32 32) u96 96),Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6841 u40 40) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2680,(R Z7542 u88 88),Z2680,Z2680⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z984,(R (R Z6143 u40 40) u104 104),Z984,Z984⟩,⟨Z2119,(R Z7034 u118 118),Z2119,Z2119⟩,⟨Z2994,Z7763,Z2994,Z2994⟩⟩,⟨⟨(R Z296 u102 102),Z5177,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1129,(R (R Z6507 u40 40) u104 104),Z1129,Z1129⟩,⟨Z2328,(R (R Z7188 u82 82) u88 88),Z2328,Z2328⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z5414,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u12 Z1414 12),(R Z6729 u118 118),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2518 49),(R Z7408 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3392⟩,⟨⟨(R u15 Z732 15),(R (R Z5746 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1791 u33 33),(R Z6879 u118 118),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2738 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩⟩,⟨⟨⟨Z139,Z4786,Z139,Z139⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z6266 u40 40) u104 104),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2153,(R Z7085 u88 88),Z2153,Z2153⟩,⟨(R u63 Z3031 63),Z7793,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5228 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1185,Z6570,Z1185,Z1185⟩,⟨(R u38 Z2357 38),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3219⟩,⟨⟨(R u15 Z621 15),(R (R Z5462 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1481,(R Z6752 u82 82),Z1481,Z1481⟩,⟨(R u49 Z2548 49),(R (R Z7470 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3454⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z5962 u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z6913 u82 82),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R u63 Z2814 63),Z7649,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4855 u32 32) u96 96),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1071 u81 81),(R Z6370 u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u108 Z2176 108),(R (R Z7121 u40 40) u104 104),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3096 u44 44),(R (R Z7827 u40 40) u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5297,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z6632 u40 40) u104 104),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2384,(R (R (R Z7272 u40 40) u82 82) u104 104),Z2384,Z2384⟩,(R u127 Z3252 127)⟩,⟨⟨Z690,(R (R Z5563 u26 26) u90 90),Z690,Z690⟩,⟨(R (R Z1522 u26 26) u32 32),(R (R (R Z6799 u40 40) u88 88) u104 104),(R (R Z1522 u26 26) u32 32),(R (R Z1522 u26 26) u32 32)⟩,⟨(R u113 Z2624 113),(R (R Z7510 u88 88) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3514⟩,⟨⟨Z922,Z6019,Z922,Z922⟩,⟨(R u38 Z1933 38),(R (R Z6957 u88 88) u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2880 u40 40),(R (R Z7690 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z6098,Z971,Z971⟩,⟨Z2083,Z7012,Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z7744,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u38 Z263 38),(R (R Z5114 u26 26) u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1092,Z6454,Z1092,Z1092⟩,⟨(R u108 Z2274 108),Z7162,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u63 Z3126 63)⟩,⟨⟨(R Z484 u26 26),(R (R Z5341 u32 32) u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1375,Z6698,Z1375,Z1375⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z7379 u40 40) u104 104),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,(R u127 Z3296 127)⟩,⟨⟨Z715,(R (R Z5661 u32 32) u96 96),Z715,Z715⟩,⟨(R u38 (R u36 Z1725 36) 38),Z6847,(R u38 (R u36 Z1725 36) 38),(R u38 (R u36 Z1725 36) 38)⟩,⟨Z2688,(R (R (R Z7549 u40 40) u88 88) u104 104),Z2688,Z2688⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z988,Z6158,Z988,Z988⟩,⟨(R Z2130 u97 97),(R Z7043 u82 82),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3005,Z7767,Z3005,Z3005⟩⟩,⟨⟨Z300,Z5189,Z300,Z300⟩,⟨Z1142,Z6530,Z1142,Z1142⟩,⟨Z2340,(R Z7198 u82 82),Z2340,Z2340⟩,Z3194⟩,⟨⟨(R u79 Z551 79),(R (R Z5423 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6735,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z7427 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨(R u79 Z743 79),(R (R Z5750 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6884 u82 82),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z7614 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4797,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨(R Z1045 u17 17),Z6314,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z2162 u44 44),(R Z7091 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3049 127),(R (R Z7800 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z365,(R (R Z5232 u26 26) u90 90),Z365,Z365⟩,⟨Z1192,Z6578,Z1192,Z1192⟩,⟨Z2361,(R (R Z7246 u82 82) u118 118),Z2361,Z2361⟩,Z3226⟩,⟨⟨(R u79 Z646 79),(R (R (R (R Z5521 u26 26) u32 32) u90 90) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1492,(R Z6761 u82 82),Z1492,Z1492⟩,⟨(R u113 Z2569 113),(R Z7486 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3460⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5978,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R u38 Z1880 38),(R (R Z6925 u40 40) u104 104),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2837 127),(R Z7658 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4894,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1076,(R Z6378 u88 88),Z1076,Z1076⟩,⟨Z2180,Z7131,Z2180,Z2180⟩,⟨Z3101,(R (R Z7831 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),Z5307,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1277,(R (R Z6641 u40 40) u104 104),Z1277,Z1277⟩,⟨Z2393,(R (R (R Z7277 u40 40) u82 82) u104 104),Z2393,Z2393⟩,(R u127 Z3257 127)⟩,⟨⟨Z695,(R (R Z5571 u26 26) u90 90),Z695,Z695⟩,⟨Z1536,Z6806,Z1536,Z1536⟩,⟨(R u113 Z2635 113),(R Z7518 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩,⟨⟨(R Z939 u17 17),Z6030,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨(R u38 Z1943 38),Z6972,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z7705 u40 40) u104 104),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3823,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z950,Z6058,Z950,Z950⟩,⟨(R Z1998 u40 40),(R (R Z6985 u40 40) u104 104),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z7715 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z227 65),Z5069,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1081,Z6410,Z1081,Z1081⟩,⟨(R Z2211 u44 44),Z7141,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u108 Z3109 108),Z7841,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5316 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z6647 u40 40) u104 104) u118 118),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R Z2399 u102 102),(R (R Z7292 u82 82) u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3264⟩,⟨⟨Z704,(R (R Z5585 u26 26) u90 90),Z704,Z704⟩,⟨(R Z1550 u96 96),Z6823,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2656,(R Z7525 u88 88),Z2656,Z2656⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,Z6118,Z976,Z976⟩,⟨(R Z2108 u33 33),(R (R Z7019 u40 40) u104 104),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2986,(R (R Z7751 u40 40) u104 104),Z2986,Z2986⟩⟩,⟨⟨Z281,(R (R Z5143 u32 32) u96 96),Z281,Z281⟩,⟨Z1110,Z6470,Z1110,Z1110⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z7171,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z5368 u32 32) u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1389,(R Z6714 u82 82),Z1389,Z1389⟩,⟨(R u108 Z2492 108),Z7392,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3323⟩,⟨⟨Z720,(R (R Z5735 u32 32) u96 96),Z720,Z720⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6865 u40 40) u104 104),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2697 u100 100),(R Z7561 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4768,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1005,(R Z6194 u82 82),Z1005,Z1005⟩,⟨Z2136,(R (R Z7051 u82 82) u118 118),Z2136,Z2136⟩,⟨(R Z3015 u90 90),(R (R Z7778 u40 40) u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z328 79),Z5207,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1171,(R (R Z6544 u40 40) u104 104),Z1171,Z1171⟩,⟨Z2348,(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),Z2348,Z2348⟩,Z3201⟩,⟨⟨(R u12 Z567 12),Z5453,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1464,Z6742,Z1464,Z1464⟩,⟨Z2541,Z7449,Z2541,Z2541⟩,Z3420⟩,⟨⟨(R u79 Z749 79),Z5868,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1822 36),(R Z6899 u118 118),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u38 Z2767 38),Z7633,(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3697⟩⟩,⟨⟨⟨Z173,(R (R (R (R Z4815 u26 26) u32 32) u90 90) u96 96),Z173,Z173⟩,⟨Z1053,Z6334,Z1053,Z1053⟩,⟨Z2167,Z7108,Z2167,Z2167⟩,⟨(R u127 Z3061 127),(R Z7813 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z379 u40 40),(R (R Z5262 u32 32) u96 96),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R Z1203 u32 32),(R (R Z6603 u40 40) u104 104),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u38 Z2366 38),(R Z7254 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5536 u26 26) u32 32) u90 90) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1497,(R Z6779 u88 88),Z1497,Z1497⟩,⟨(R u49 Z2597 49),(R Z7502 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3491⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5998,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z6947 u88 88),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z7669 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z6070,Z961,Z961⟩,⟨Z2016,Z6997,Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z7730 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z238 65),Z5084,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1085,(R (R Z6423 u40 40) u104 104),Z1085,Z1085⟩,⟨(R u108 Z2218 108),(R (R Z7152 u40 40) u104 104),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u65 Z450 65),(R (R Z5332 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R (R Z6652 u40 40) u104 104),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7340,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3269 63)⟩,⟨⟨Z708,(R (R Z5607 u32 32) u96 96),Z708,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6832 u40 40) u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2667 36),(R (R (R Z7532 u40 40) u88 88) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,Z6134,Z981,Z981⟩,⟨Z2113,Z7031,Z2113,Z2113⟩,⟨(R Z2990 u26 26),Z7756,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z290,(R (R Z5147 u32 32) u96 96),Z290,Z290⟩,⟨(R (R Z1126 u88 88) u118 118),Z6490,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2318,(R Z7184 u82 82),Z2318,Z2318⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z5372 u32 32) u96 96),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1394,(R (R Z6724 u40 40) u104 104),Z1394,Z1394⟩,⟨(R u49 Z2511 49),(R Z7400 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3372⟩,⟨⟨(R u15 Z726 15),(R (R Z5742 u32 32) u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u36 Z1771 36),Z6870,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2706 49),(R (R Z7566 u88 88) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4781,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z6207 u40 40) u82 82) u104 104),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2144,(R Z7080 u118 118),Z2144,Z2144⟩,⟨(R u63 Z3023 63),Z7783,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5223 u26 26) u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1179 u88 88),(R Z6562 u118 118),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2352,(R (R Z7214 u82 82) u88 88),Z2352,Z2352⟩,Z3213⟩,⟨⟨(R (R u12 Z591 12) u44 44),(R (R Z5459 u32 32) u96 96),(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1478,(R Z6748 u82 82),Z1478,Z1478⟩,⟨(R u49 Z2545 49),(R Z7459 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3439⟩,⟨⟨(R u79 Z754 79),Z5943,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z6906 u82 82),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨Z2775,(R (R Z7645 u40 40) u104 104),Z2775,Z2775⟩,Z3704⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4823 u26 26) u90 90),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1064,(R Z6354 u88 88),Z1064,Z1064⟩,⟨(R u108 Z2173 108),Z7114,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3071,(R (R Z7820 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5266 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1235,Z6626,Z1235,Z1235⟩,⟨Z2378,(R (R (R Z7265 u40 40) u82 82) u104 104),Z2378,Z2378⟩,(R u127 Z3249 127)⟩,⟨⟨Z671,(R (R (R (R Z5540 u26 26) u32 32) u90 90) u96 96),Z671,Z671⟩,⟨Z1509,(R Z6794 u88 88),Z1509,Z1509⟩,⟨(R u113 Z2621 113),(R Z7506 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z6006,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u38 Z1930 38),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2859,Z7677,Z2859,Z2859⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R Z967 u81 81),Z6090,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2027 u104 104),Z7005,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),Z7740,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z5110 u26 26) u90 90),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1089,(R Z6442 u118 118),Z1089,Z1089⟩,⟨Z2241,(R (R Z7157 u40 40) u104 104),Z2241,Z2241⟩,(R u108 Z3117 108)⟩,⟨⟨(R u12 Z460 12),(R (R Z5336 u26 26) u90 90),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1369,Z6690,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7360 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3292 127)⟩,⟨⟨Z712,(R (R Z5658 u32 32) u96 96),Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6842,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2682,(R (R Z7544 u88 88) u118 118),Z2682,Z2682⟩,Z3589⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3880,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z985,(R (R Z6144 u40 40) u104 104),Z985,Z985⟩,⟨Z2121,(R Z7036 u118 118),Z2121,Z2121⟩,⟨Z2997,(R Z7764 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R Z297 u102 102),Z5183,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1130,Z6510,Z1130,Z1130⟩,⟨Z2329,(R Z7190 u82 82),Z2329,Z2329⟩,Z3175⟩,⟨⟨(R u15 Z524 15),(R (R Z5418 u26 26) u90 90),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1429,(R Z6731 u82 82),Z1429,Z1429⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7409 u88 88) u118 118),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3393⟩,⟨⟨(R u15 Z735 15),(R (R Z5747 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1809,Z6880,Z1809,Z1809⟩,⟨(R u113 Z2739 113),Z7591,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3672⟩⟩,⟨⟨⟨Z141,(R (R Z4788 u32 32) u96 96),Z141,Z141⟩,⟨Z1023,(R (R Z6267 u40 40) u104 104),Z1023,Z1023⟩,⟨Z2154,(R Z7086 u88 88),Z2154,Z2154⟩,⟨(R u63 Z3036 63),(R Z7794 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5229 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1186,(R (R Z6574 u40 40) u104 104),Z1186,Z1186⟩,⟨Z2358,(R Z7235 u82 82),Z2358,Z2358⟩,Z3222⟩,⟨⟨(R u15 Z622 15),(R (R Z5463 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1482,(R Z6754 u82 82),Z1482,Z1482⟩,⟨(R u49 Z2549 49),(R (R Z7471 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3455⟩,⟨⟨(R u15 Z760 15),(R Z5963 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R Z6914 u82 82),Z1871,Z1871⟩,⟨(R u63 Z2815 63),(R Z7650 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩,⟨⟨⟨Z194,(R (R Z4856 u32 32) u96 96),Z194,Z194⟩,⟨(R Z1072 u81 81),(R (R (R Z6374 u40 40) u88 88) u104 104),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u108 Z2177 108),Z7124,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3097 u44 44),(R (R (R Z7828 u40 40) u104 104) u118 118),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5303,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z6638 u40 40) u104 104),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2386,(R (R (R Z7274 u40 40) u82 82) u104 104),Z2386,Z2386⟩,(R u127 Z3253 127)⟩,⟨⟨Z691,(R (R Z5567 u26 26) u90 90),Z691,Z691⟩,⟨(R (R Z1526 u26 26) u32 32),(R Z6802 u88 88),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨(R u113 Z2632 113),(R Z7511 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3517⟩,⟨⟨Z934,(R Z6022 u118 118),Z934,Z934⟩,⟨(R u38 Z1934 38),(R Z6958 u88 88),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2883 u40 40),Z7693,(R Z2883 u40 40),(R Z2883 u40 40)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3858,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z972,(R Z6102 u82 82),Z972,Z972⟩,⟨Z2084,Z7013,Z2084,Z2084⟩,⟨Z2961,(R Z7746 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z5116 u32 32) u96 96),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1093,Z6458,Z1093,Z1093⟩,⟨(R u108 Z2280 108),Z7167,(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u63 Z3127 63)⟩,⟨⟨Z492,Z5347,Z492,Z492⟩,⟨Z1376,(R Z6702 u118 118),Z1376,Z1376⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z7380 u40 40) u104 104),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,(R u127 Z3298 127)⟩,⟨⟨Z716,(R (R Z5728 u32 32) u96 96),Z716,Z716⟩,⟨Z1758,(R (R Z6849 u40 40) u104 104),Z1758,Z1758⟩,⟨Z2691,(R (R (R (R Z7550 u40 40) u88 88) u104 104) u118 118),Z2691,Z2691⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z989,(R Z6162 u118 118),Z989,Z989⟩,⟨(R Z2131 u97 97),(R (R (R Z7046 u40 40) u82 82) u104 104),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3008,(R Z7768 u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z5194 u26 26) u90 90),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1153,Z6534,Z1153,Z1153⟩,⟨Z2343,(R (R Z7200 u82 82) u118 118),Z2343,Z2343⟩,Z3195⟩,⟨⟨(R u79 Z555 79),(R (R Z5424 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6737,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2530 113),(R Z7432 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3399⟩,⟨⟨(R u79 Z744 79),(R (R Z5751 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6887 u88 88),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R Z2750 u118 118),(R (R Z7615 u40 40) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3683⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4798,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1046 u17 17),Z6318,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u108 Z2163 108),(R Z7092 u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3050 127),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z5236 u32 32) u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1194,Z6586,Z1194,Z1194⟩,⟨(R u38 Z2362 38),(R Z7249 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z647 79),(R (R Z5525 u26 26) u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1493,(R (R Z6762 u82 82) u118 118),Z1493,Z1493⟩,⟨(R u113 Z2570 113),(R Z7490 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3465⟩,⟨⟨(R u15 Z767 15),Z5982,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1897 u33 33),(R Z6932 u88 88),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u127 Z2840 127),Z7659,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4897,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1077,(R Z6386 u88 88),Z1077,Z1077⟩,⟨Z2181,Z7133,Z2181,Z2181⟩,⟨(R u108 Z3105 108),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z426 1),Z5309,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1280,(R (R Z6642 u40 40) u104 104),Z1280,Z1280⟩,⟨(R Z2395 u102 102),(R Z7279 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3259 127)⟩,⟨⟨Z696,(R (R Z5577 u26 26) u90 90),Z696,Z696⟩,⟨Z1546,(R (R Z6811 u40 40) u104 104),Z1546,Z1546⟩,⟨(R u113 Z2636 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3538⟩,⟨⟨(R Z940 u17 17),Z6042,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u38 Z1944 38),Z6974,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z7708,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32275 ok32275)
