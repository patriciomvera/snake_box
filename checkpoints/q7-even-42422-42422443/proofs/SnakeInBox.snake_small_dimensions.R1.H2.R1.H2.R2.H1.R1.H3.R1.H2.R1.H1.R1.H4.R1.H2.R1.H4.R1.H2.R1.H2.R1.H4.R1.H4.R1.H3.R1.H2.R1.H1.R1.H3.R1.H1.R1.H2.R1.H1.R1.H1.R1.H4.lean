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
private def s22508 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12483584058) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1004384089891045384) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128656686538890) (lf 1044916484390027284) (lf 128656686538890) (lf 128656686538890)) (lf 2007157)) (node (node (lf 92368641532036) (lf 774711497837576216) (lf 92368641532036) (lf 92368641532036)) (node (lf 8633913991695816810658) (lf 111063492804656) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 14832804051) (lf 120952453464100) (lf 14832804051) (lf 14832804051)) (lf 16846315707)) (node (node (lf 5570207763) (lf 102265856147496) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376620322978) (lf 74770012209160) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1135030266232520860) (lf 9002812842170206535722) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3350935)) (node (node (lf 51131384569869) (lf 123151745351732) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001394393259) (lf 7748299120674179547148) (lf 138001394393259) (lf 138001394393259)) (node (lf 136905372803303) (lf 1044938474891575356) (lf 136905372803303) (lf 136905372803303)) (lf 3293523))) (node (node (node (lf 1089541) (lf 1080943082922508304) (lf 1089541) (lf 1089541)) (node (lf 100617059360903) (lf 105012756086796) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 81371108605972) (lf 113813078204559) (lf 113813078204559)) (lf 1117027414004498644)) (node (node (lf 1946263563) (lf 16107044888) (lf 1946263563) (lf 1946263563)) (node (lf 26941055082509) (lf 990900782491205702) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577650839) (lf 101162317971492) (lf 16577650839) (lf 16577650839)) (lf 139105067245757)) (node (node (lf 46732801155093) (lf 9298239969427482083368) (lf 46732801155093) (lf 46732801155093)) (node (lf 64325255864357) (lf 8117333079141820743688) (lf 64325255864357) (lf 64325255864357)) (node (lf 876647) (lf 101162317971504) (lf 876647) (lf 876647)) (lf 3424537)) (node (node (lf 121508719763613) (lf 9150666024534118629430) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 1098955282677268492) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 1044950569519480914) (lf 7181262891) (lf 7181262891)) (lf 3178857))) (node (node (node (lf 2617368583) (lf 7600833256674315042832) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061861) (lf 12818186276) (lf 31339370061861) (lf 31339370061861)) (node (lf 794697) (lf 9002902902068126203924) (lf 794697) (lf 794697)) (lf 66528440393833)) (node (node (lf 774704907278172292) (lf 100066027552796) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169870) (lf 127558314983528) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510733373595) (lf 990907372917112868) (lf 121510733373595) (lf 121510733373595)) (lf 2105591)) (node (node (lf 14429642899) (lf 138550008840236) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 8560117987306438590472) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 1098993765584617520) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 516111) (lf 123159127523406) (lf 516111) (lf 516111)) (node (lf 1564847) (lf 1098955282677366796) (lf 1564847) (lf 1564847)) (lf 16175194343) (lf 3539321))) (node (node (node (lf 13745036271623) (lf 119856431841296) (lf 13745036271623) (lf 13745036271623)) (node (lf 127554691580040) (lf 1044940128051331110) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410953392339) (lf 1044926379994693668) (lf 120410953392339) (lf 120410953392339)) (lf 136905641238713)) (node (node (lf 1187857) (lf 8855392004271011168284) (lf 1187857) (lf 1187857)) (node (lf 26941055115281) (lf 9002641686692668473352) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510321693) (lf 9002812839971183280166) (lf 6510321693) (lf 6510321693)) (lf 8658034801)) (node (node (lf 6107389979) (lf 123156980039726) (lf 6107389979) (lf 6107389979)) (node (lf 66524279119897) (lf 8560235080896750436360) (lf 66524279119897) (lf 66524279119897)) (node (lf 16040911047) (lf 990889781804892210) (lf 16040911047) (lf 16040911047)) (lf 3326259)) (node (node (lf 2214797329) (lf 1008919572671742024) (lf 2214797329) (lf 2214797329)) (node (lf 126458200178887) (lf 8117513225325939146764) (lf 126458200178887) (lf 126458200178887)) (lf 17181843694) (lf 89619861930000)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033720928) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 105012487651336) (lf 30239724216359) (lf 30239724216359)) (node (lf 893003) (lf 9002758786880050085908) (lf 893003) (lf 893003)) (lf 66528305913909)) (node (node (lf 2885804043) (lf 1134999473395925016) (lf 2885804043) (lf 2885804043)) (node (lf 1417261) (lf 127556167467056) (lf 1417261) (lf 1417261)) (node (lf 14832803989) (lf 828760191729549348) (lf 14832803989) (lf 14832803989)) (lf 2072701)) (node (node (lf 10403094675) (lf 119858042454056) (lf 10403094675) (lf 10403094675)) (node (lf 33538930286643) (lf 891787497707962376) (lf 33538930286643) (lf 33538930286643)) (node (lf 794719) (lf 990885383758381098) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 85837127663781805736280076) (lf 1080980466318344244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9224227824150620029098) (lf 9002677717688710758412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 132506789388457) (lf 8560280150977884684358) (lf 132506789388457) (lf 132506789388457)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 9297861653864642740240) (lf 1409392645) (lf 1409392645)) (node (lf 8486322021408760414342) (lf 860278798225293332) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998018190) (lf 7305712375291212873748) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8121147479)) (node (node (lf 80999653353768227677749252) (lf 1008919572671741976) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 1004423676739420234) (lf 59926672416781) (lf 59926672416781)) (node (lf 16711950551) (lf 990895278289027108) (lf 16711950551) (lf 16711950551)) (lf 141304224522429)) (node (node (lf 117108525670547) (lf 94562832252972) (lf 117108525670547) (lf 117108525670547)) (node (lf 64325524299797) (lf 828737101985349640) (lf 64325524299797) (lf 64325524299797)) (node (lf 1925349) (lf 990895278289027120) (lf 1925349) (lf 1925349)) (lf 3440925)) (node (node (lf 121508719730829) (lf 8265069188806141919290) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 765688905688498188) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250155) (lf 1098999263142969436) (lf 16846250155) (lf 16846250155)) (lf 3244397))) (node (node (node (lf 79187223900077411688054791) (lf 819734300642934800) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57728185999397) (lf 122610311200804) (lf 57728185999397) (lf 57728185999397)) (node (lf 794641) (lf 8560280123490093989908) (lf 794641) (lf 794641)) (lf 13872528070710259417144)) (node (node (lf 3154239495) (lf 123155772080156) (lf 3154239495) (lf 3154239495)) (node (lf 131403384971407) (lf 5460866824533992112136) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675162) (lf 1098999263142838308) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056439)) (node (node (lf 963870385950048390) (lf 8265069181109560524844) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925142) (lf 8560136001704948105224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443580645) (lf 127550597431344) (lf 16443580645) (lf 16443580645)) (lf 3326247)) (node (node (lf 1319055) (lf 131955623329876) (lf 1319055) (lf 1319055)) (node (lf 15369674885) (lf 9002839847275296391180) (lf 15369674885) (lf 15369674885)) (lf 16040943791) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 138548129792016) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 105014769352746) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 846770192460890148) (lf 133605361377491) (lf 133605361377491)) (lf 17249018041)) (node (node (lf 3288473609) (lf 9298167905236374257692) (lf 3288473609) (lf 3288473609)) (node (lf 11215841098488869093392) (lf 666607514862911496) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8389369885) (lf 8560199068592405823526) (lf 8389369885) (lf 8389369885)) (lf 17249050849)) (node (node (lf 14698127515) (lf 1080963973643681844) (lf 14698127515) (lf 14698127515)) (node (lf 136351858475176) (lf 9003001974662858768392) (lf 136351858475176) (lf 136351858475176)) (node (lf 15503777959) (lf 8117459206319666413624) (lf 15503777959) (lf 15503777959)) (lf 3506487)) (node (node (lf 15100813469) (lf 1135026961187029064) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575865442438) (lf 8560280119092047478796) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 7852679251) (lf 11275624488)))) (node (node (node (node (lf 1335429) (lf 116553870278691) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 1004423672310235144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7315480589) (lf 9002776801278559600660) (lf 7315480589) (lf 7315480589)) (lf 139104933028083)) (node (node (lf 11476770955) (lf 426008) (lf 11476770955) (lf 11476770955)) (node (lf 59926672416811) (lf 990896933328093234) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443482325) (lf 1044932977064558628) (lf 16443482325) (lf 16443482325)) (lf 68727329366077)) (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (node (lf 33538661834773) (lf 74774038741000) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843423) (lf 945853783786012720) (lf 1843423) (lf 1843423)) (lf 3293453)) (node (node (lf 103914386186389) (lf 1135030259721961524) (lf 103914386186389) (lf 103914386186389)) (node (lf 1548349) (lf 801717702841630732) (lf 1548349) (lf 1548349)) (node (lf 9150666052579048063144) (lf 9003056051943247773766) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375457))) (node (node (node (lf 10000343173) (lf 756683907067609104) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174565) (lf 860285395295158292) (lf 31338833174565) (lf 31338833174565)) (node (lf 925775) (lf 7453313349478921994260) (lf 925775) (lf 925775)) (lf 16712130803)) (node (node (lf 86321394720901) (lf 8855193845887406506012) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723149) (lf 1004423677276291154) (lf 59927477723149) (lf 59927477723149)) (node (lf 16644833494) (lf 909835981346619428) (lf 16644833494) (lf 16644833494)) (lf 1153060609606779068)) (node (node (lf 116558232961156) (lf 100067101294636) (lf 116558232961156) (lf 116558232961156)) (node (lf 31339772796967) (lf 990866690986606600) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990887) (lf 990900775847247920) (lf 1990887) (lf 1990887)) (lf 3408159)) (node (node (lf 8117414157133615939724) (lf 14362001480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138551150198940) (lf 9002776796880513089548) (lf 138551150198940) (lf 138551150198940)) (lf 8389533805) (lf 3277173))) (node (node (node (lf 13355786375) (lf 1008885487811067920) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128457) (lf 7248535588) (lf 57727649128457) (lf 57727649128457)) (node (lf 7583899665) (lf 9003056024455457079316) (lf 7583899665) (lf 7583899665)) (lf 136905775554745)) (node (node (lf 11745239183) (lf 927827290380369948) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260750) (lf 6789032397843495747592) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510321755) (lf 765703199339659302) (lf 6510321755) (lf 6510321755)) (lf 2023663)) (node (node (lf 10330428896601853558792) (lf 8855419034664868462636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 31339772813353) (lf 7748524298456525225992) (lf 31339772813353) (lf 31339772813353)) (node (lf 7047274567) (lf 828760195219259442) (lf 7047274567) (lf 7047274567)) (lf 3326251)) (node (node (lf 1564827) (lf 123159932829786) (lf 1564827) (lf 1564827)) (node (lf 15302557828) (lf 8560181039900245147660) (lf 15302557828) (lf 15302557828)) (lf 8855513644349823500462) (lf 3539325))) (node (node (node (lf 79791760605869320014209028) (lf 8265069165716397735952) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 102816082665643) (lf 1004423674591936554) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 93465736462372) (lf 1744981) (lf 1744981)) (lf 8389615707)) (node (node (lf 720655664502898824) (lf 9297933724652820332584) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 32439284441139) (lf 7305577260705321746440) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733455517) (lf 1098969576329019430) (lf 121510733455517) (lf 121510733455517)) (lf 1157563659344281824)) (node (node (lf 14698111115) (lf 14227767348) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 666609713080860684) (lf 1531963) (lf 1531963)) (node (lf 66528037642313) (lf 990893080339775544) (lf 66528037642313) (lf 66528037642313)) (lf 3350935)) (node (node (lf 319523) (lf 1135039055815114824) (lf 319523) (lf 319523)) (node (lf 7047028745) (lf 9003056020057410568204) (lf 7047028745) (lf 7047028745)) (lf 16846332147) (lf 1080958479508570156)))) (node (node (node (node (lf 1204363) (lf 774698303697911824) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 1098983321566609416) (lf 127005338443943) (lf 127005338443943)) (node (lf 7315628045) (lf 891794094777827348) (lf 7315628045) (lf 7315628045)) (lf 136905641205973)) (node (node (lf 11476885643) (lf 589848) (lf 11476885643) (lf 11476885643)) (node (lf 33538124898317) (lf 122607492759602) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104422856248573974) (lf 891813885987192868) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 114852675792889672121417788)) (node (node (lf 7748434236364146507923) (lf 1134999473396187176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 8560036922513145774088) (lf 64324987412501) (lf 64324987412501)) (node (lf 12987084341976450695200) (lf 846777889042399280) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3293461)) (node (node (lf 88521223348365) (lf 136351656640566) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860077) (lf 945832893064970252) (lf 68723570860077) (lf 68723570860077)) (node (lf 1117024664621449384) (lf 990902975944425546) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162467))) (node (node (node (lf 1220741) (lf 9297915697060171284496) (lf 1220741) (lf 1220741)) (node (lf 26940786663433) (lf 122605479493652) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302198289) (lf 8117414150532183326740) (lf 5302198289) (lf 5302198289)) (lf 16577880247)) (node (node (lf 6346382602072256233604) (lf 10469408796) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12617883788) (lf 1044957723861254236) (lf 12617883788) (lf 12617883788)) (node (lf 104576584825608357357961242) (lf 1098987168514752548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1056887)) (node (node (lf 5838675991) (lf 116559775957036) (lf 5838675991) (lf 5838675991)) (node (lf 101717107957911) (lf 6789203534629336137736) (lf 101717107957911) (lf 101717107957911)) (node (lf 1089999768121016482) (lf 111057922768944) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3195173)) (node (node (lf 270359) (lf 16643981384) (lf 270359) (lf 270359)) (node (lf 516151) (lf 945832893065068556) (lf 516151) (lf 516151)) (lf 1957999) (lf 3375481))) (node (node (node (lf 13355901063) (lf 9664266256) (lf 13355901063) (lf 13355901063)) (node (lf 128104447402121) (lf 860285396503117862) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438020456222141603906) (lf 828753594659684388) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 141303956283625)) (node (node (lf 11745222791) (lf 1134992876326420508) (lf 11745222791) (lf 11745222791)) (node (lf 62125695688749) (lf 7748263089678137262088) (lf 62125695688749) (lf 62125695688749)) (node (lf 6241869853) (lf 990883183661023270) (lf 6241869853) (lf 6241869853)) (lf 9445859000902036996286)) (node (node (lf 1946378259) (lf 11677532206) (lf 1946378259) (lf 1946378259)) (node (lf 66524279136297) (lf 8117477194329896861704) (lf 66524279136297) (lf 66524279136297)) (node (lf 16040927463) (lf 8117459203021131530290) (lf 16040927463) (lf 16040927463)) (lf 3211569)) (node (node (lf 8191210140627507527822) (lf 136354475212896) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 47834057990151) (lf 8117477196528920117260) (lf 47834057990151) (lf 47834057990151)) (lf 7584161841) (lf 3473791))) (node (node (node (lf 79174032212100) (lf 9298140877041540218896) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816082649227) (lf 1098983323848310826) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 103358119936036) (lf 64327672045589) (lf 64327672045589)) (lf 16980599019)) (node (node (lf 87970662170760) (lf 927833887449972776) (lf 87970662170760) (lf 87970662170760)) (node (lf 133603213631667) (lf 666607518889443336) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218653) (lf 909820588183650346) (lf 139103322218653) (lf 139103322218653)) (lf 3219847)) (node (node (lf 18143888187405) (lf 16643981364) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399648939) (lf 6789068428839538032652) (lf 103916399648939) (lf 103916399648939)) (node (lf 108807751488355205487820840) (lf 8560181066288524214332) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3293511)) (node (node (lf 1400995) (lf 12818571312) (lf 1400995) (lf 1400995)) (node (lf 6107521035) (lf 801722100888141844) (lf 6107521035) (lf 6107521035)) (lf 16846315731) (lf 1335348))))) (node (node (node (node (node (lf 286725) (lf 1335368) (lf 286725) (lf 286725)) (node (lf 88255274414891845003001860) (lf 105012487553032) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128657491845258) (lf 81371108507668) (lf 128657491845258) (lf 128657491845258)) (lf 68727597867109)) (node (node (lf 1138699) (lf 819747494782369816) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 115461539381296) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 127550328537124) (lf 14295916693) (lf 14295916693)) (lf 16846250203)) (node (node (lf 5570256915) (lf 11274879016) (lf 5570256915) (lf 5570256915)) (node (lf 1089971177395601554) (lf 801715503818375176) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1135028616763703452) (lf 828755797172748330) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3408135)) (node (node (lf 85835946946058649289785356) (lf 131948912115764) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 102816351084699) (lf 8117234002149041668108) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506789404841) (lf 1098981670956924988) (lf 132506789404841) (lf 132506789404841)) (lf 3342675))) (node (node (node (lf 872488965) (lf 1116971880478343184) (lf 872488965) (lf 872488965)) (node (lf 6715398561535624495238) (lf 1004423672578670604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998051014) (lf 1098959680723877908) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1135041812513980628)) (node (node (lf 1946296333) (lf 16643981336) (lf 1946296333) (lf 1946296333)) (node (lf 59926672416805) (lf 1004423676470984774) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076798001593970114710) (lf 1098979471933243428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 139105067049149)) (node (node (lf 46732801187861) (lf 9298275998224501112872) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 765686710691774472) (lf 64325255864341) (lf 64325255864341)) (node (lf 942183) (lf 1098979471933243440) (lf 942183) (lf 942183)) (lf 3490073)) (node (node (lf 103914386137229) (lf 12482838586) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723570745373) (lf 8560036924712169029644) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040943819) (lf 1098993765584830546) (lf 16040943819) (lf 16040943819)) (lf 3211625))) (node (node (node (lf 4764852231) (lf 8264916043329066860560) (lf 4764852231) (lf 4764852231)) (node (lf 26940786647049) (lf 105015306240036) (lf 26940786647049) (lf 26940786647049)) (node (lf 925769) (lf 909808495837659156) (lf 925769) (lf 925769)) (lf 66528306077753)) (node (node (lf 774704907479523460) (lf 10469572636) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 91277957943849737030778894) (lf 1099005865245966440) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 120410684874907) (lf 115455969345572) (lf 120410684874907) (lf 120410684874907)) (lf 2105583)) (node (node (lf 12282159239) (lf 1080958476085690412) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 9002839845076273135624) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852630117) (lf 1044956066809086000) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 86441664369572614215221262) (lf 131955220676686) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 9002812825677532119052) (lf 581699) (lf 581699)) (lf 16175194319) (lf 3187075))) (node (node (node (lf 22541666164743) (lf 123154966773776) (lf 22541666164743) (lf 22541666164743)) (node (lf 1044936279962468488) (lf 105014501408806) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605092925651) (lf 91266713174052) (lf 133605092925651) (lf 133605092925651)) (lf 16712114361)) (node (node (lf 26939175837705) (lf 9298113862040845713436) (lf 26939175837705) (lf 26939175837705)) (node (lf 62125695672361) (lf 666607514057605128) (lf 62125695672361) (lf 62125695672361)) (node (lf 68725987057693) (lf 8560118003799113007142) (lf 68725987057693) (lf 68725987057693)) (lf 8658034785)) (node (node (lf 10537361555) (lf 131953073193006) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 945830695786921992) (lf 66524279021593) (lf 66524279021593)) (node (lf 16040911015) (lf 9003056040948131495986) (lf 16040911015) (lf 16040911015)) (lf 3424565)) (node (node (lf 6509830169) (lf 1080977167783411784) (lf 6509830169) (lf 6509830169)) (node (lf 117661570228358) (lf 8560235083095773691916) (lf 117661570228358) (lf 117661570228358)) (lf 140753663541480) (lf 927831143100301328)))) (node (node (node (node (lf 1106053) (lf 16107462768) (lf 1106053) (lf 1106053)) (node (lf 56627600613383) (lf 860285394489851912) (lf 56627600613383) (lf 56627600613383)) (node (lf 614413) (lf 765693303735009300) (lf 614413) (lf 614413)) (lf 68727329169461)) (node (node (lf 5033517067) (lf 11543085080) (lf 5033517067) (lf 5033517067)) (node (lf 26941055131685) (lf 12818677808) (lf 26941055131685) (lf 26941055131685)) (node (lf 2007253) (lf 846774590507466788) (lf 2007253) (lf 2007253)) (lf 68727732019293)) (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 909801896485879816) (lf 31339638579237) (lf 31339638579237)) (node (lf 778331) (lf 1044928579286925354) (lf 778331) (lf 778331)) (lf 3293449)) (node (node (lf 85837127663780156267462668) (lf 1008926169741606964) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227824150620029082) (lf 747674506507878412) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136904835899561) (lf 990900776921169990) (lf 136904835899561) (lf 136904835899561)) (lf 3359067))) (node (node (node (lf 2483134469) (lf 6346436645261274316816) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 860280997248581652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 8560090972305744085012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121147447)) (node (node (lf 86321394720907) (lf 1080977167783411736) (lf 86321394720907) (lf 86321394720907)) (node (lf 33538124849165) (lf 1044957722653294666) (lf 33538124849165) (lf 33538124849165)) (node (lf 16711950549) (lf 1044938474622779428) (lf 16711950549) (lf 16711950549)) (lf 139104664395965)) (node (node (lf 117108525670533) (lf 927836086473228332) (lf 117108525670533) (lf 117108525670533)) (node (lf 64324987297813) (lf 846751500763267080) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990885) (lf 1044938474622779440) (lf 1990885) (lf 1990885)) (lf 3490077)) (node (node (lf 6936696433977169445004) (lf 8855446063959214129210) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100905906333) (lf 6936741460621285212172) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772246187) (lf 1099005860212736104) (lf 15772246187) (lf 15772246187)) (lf 3285391))) (node (node (node (lf 9597689991) (lf 9664102416) (lf 9597689991) (lf 9597689991)) (node (lf 57727112224777) (lf 127556167467044) (lf 57727112224777) (lf 57727112224777)) (node (lf 925713) (lf 990873289130475540) (lf 925713) (lf 925713)) (lf 13872528070710125199416)) (node (node (lf 5301985295) (lf 131951865233436) (lf 5301985295) (lf 5301985295)) (node (lf 131403384938639) (lf 630578717038575624) (lf 131403384938639) (lf 131403384938639)) (node (lf 9224371956933029609626) (lf 127550597431332) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056431)) (node (node (lf 13745439023113) (lf 8855364991469339918380) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651826838) (lf 846751503984590856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1908965) (lf 1099005860212703280) (lf 1908965) (lf 1908965)) (lf 3162411)) (node (node (lf 1564833) (lf 138552693194836) (lf 1564833) (lf 1564833)) (node (lf 1867988) (lf 7748479264659274694668) (lf 1867988) (lf 1867988)) (lf 16040911055) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 927820693310603280) (lf 40134926016521) (lf 40134926016521)) (node (lf 32438747504683) (lf 122606955397162) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 891806189405683748) (lf 133605092909203) (lf 133605092909203)) (lf 16712016057)) (node (node (lf 82208726765350394861289480) (lf 94569274638376) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 91882494582086001678942224) (lf 6567707497755597504520) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709890978005) (lf 8560280133385698639910) (lf 123709890978005) (lf 123709890978005)) (lf 17249018097)) (node (node (lf 12550627475) (lf 12482723892) (lf 12550627475) (lf 12550627475)) (node (lf 16644513974) (lf 1044909887589253128) (lf 16644513974) (lf 16644513974)) (node (lf 9076870068535266164902) (lf 891813888537444408) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035)) (node (node (lf 15100813457) (lf 1080987063388209224) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 990868891083964428) (lf 7047028807) (lf 7047028807)) (lf 7852679219) (lf 1080956280485314600)))) (node (node (node (node (lf 1138823) (lf 123156241842248) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1044940126038065160) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 893021) (lf 801722100888240148) (lf 893021) (lf 893021)) (lf 139104664576213)) (node (node (lf 13624254603) (lf 131948911951896) (lf 13624254603) (lf 13624254603)) (node (lf 33538124898341) (lf 1004423675128807474) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832803989) (lf 97863783039012) (lf 14832803989) (lf 14832803989)) (lf 68727329235005)) (node (node (lf 12013756563) (lf 927833887450136616) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299827) (lf 1098953083654012936) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827035) (lf 990889780730806320) (lf 1827035) (lf 1827035)) (lf 3490065)) (node (node (lf 103914386186381) (lf 12214403126) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 828739301008506892) (lf 33539064504365) (lf 33539064504365)) (node (lf 1080992019110461608) (lf 1098987168515063878) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3408225))) (node (node (node (lf 1122437) (lf 7600815242275805528080) (lf 1122437) (lf 1122437)) (node (lf 22542605918217) (lf 1004413777510744084) (lf 22542605918217) (lf 22542605918217)) (node (lf 647185) (lf 8117396136133673811988) (lf 647185) (lf 647185)) (lf 16712130791)) (node (node (lf 95117487743109) (lf 94568469331996) (lf 95117487743109) (lf 95117487743109)) (node (lf 103915460059277) (lf 1044950575089516626) (lf 103915460059277) (lf 103915460059277)) (node (lf 16644833492) (lf 990900775847247908) (lf 16644833492) (lf 16644833492)) (lf 1139548161054572732)) (node (node (lf 954848892909928580) (lf 102266124582956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1044909887320358920) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 1044943972181000240) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 8117414155484147122316) (lf 14630469704) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1135011022429847708) (lf 828739301008605196) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7584194605) (lf 3309941))) (node (node (node (lf 11208351879) (lf 1080943082922737680) (lf 11208351879) (lf 11208351879)) (node (lf 57728185999369) (lf 14966161444) (lf 57728185999369) (lf 57728185999369)) (node (lf 7584096273) (lf 1098959680724369428) (lf 7584096273) (lf 7584096273)) (lf 16712130793)) (node (node (lf 13892722831) (lf 981870486714122268) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664227982) (lf 6936606350433440595976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555816989) (lf 828753594659766310) (lf 53332555816989) (lf 53332555816989)) (lf 2023615)) (node (node (lf 10330428900450345598984) (lf 8855446056262632734764) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772813337) (lf 8117459179931387346952) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047274535) (lf 9002839868166017318962) (lf 7047274535) (lf 7047274535)) (lf 3359023)) (node (node (lf 1237135) (lf 131956025983066) (lf 1237135) (lf 1237135)) (node (lf 15302557828) (lf 891789699281633292) (lf 15302557828) (lf 15302557828)) (lf 7584194665) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 8855364976076177129488) (lf 92918464454791) (lf 92918464454791)) (node (lf 96218878664843) (lf 1044940128319766570) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045651) (lf 1098971775351734308) (lf 64327672045651) (lf 64327672045651)) (lf 8389615675)) (node (node (lf 720655664502898824) (lf 95668786282536) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 92487031301390908245950482) (lf 7453151213295266594824) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103053766813) (lf 828755793683021866) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 14698373275) (lf 14630469684) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 6272559594774731063308) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 9003002001051137835064) (lf 66528037642281) (lf 66528037642281)) (lf 3547567)) (node (node (lf 352291) (lf 9298167936022699835476) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 1098955282677858316) (lf 1663051) (lf 1663051)) (lf 16443662515) (lf 1080958476085649452)))) (node (node (node (node (lf 1335435) (lf 79168327057424) (lf 1335435) (lf 1335435)) (node (lf 100616656707719) (lf 1099000913752653832) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 945837291111579668) (lf 1695823) (lf 1695823)) (lf 139104664461525)) (node (node (lf 13624369291) (lf 13825064984) (lf 13624369291) (lf 13624369291)) (node (lf 59927477723179) (lf 1098983324385181746) (lf 59927477723179) (lf 59927477723179)) (node (lf 14430134471) (lf 909828284765110308) (lf 14430134471) (lf 14430134471)) (lf 114852565098911132447113276)) (node (node (lf 1220629) (lf 8265069178910537269288) (lf 1220629) (lf 1220629)) (node (lf 33538930286629) (lf 747672312182259720) (lf 33538930286629) (lf 33538930286629)) (node (lf 17248821469) (lf 891813885987192880) (lf 17248821469) (lf 17248821469)) (lf 3326229)) (node (node (lf 103914654638229) (lf 1008906378532159542) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570860061) (lf 990868890009763852) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925227) (lf 1044946171472969802) (lf 1925227) (lf 1925227)) (lf 3228003))) (node (node (node (lf 1105927) (lf 774698304234946576) (lf 1105927) (lf 1105927)) (node (lf 57727649128487) (lf 1098983322371915796) (lf 57727649128487) (lf 57727649128487)) (node (lf 7584096335) (lf 846758101054357524) (lf 7584096335) (lf 7584096335)) (lf 16577781943)) (node (node (lf 702640716170477700) (lf 1008892084880834588) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 122610311331932) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357895706) (lf 990902974870536228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 1007735)) (node (node (lf 5838659591) (lf 123156845821996) (lf 5838659591) (lf 5838659591)) (node (lf 101717107859607) (lf 8117369107938839773192) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876069) (lf 1098989367538040880) (lf 1876069) (lf 1876069)) (lf 3227941)) (node (node (lf 221207) (lf 16912449608) (lf 221207) (lf 221207)) (node (lf 516143) (lf 990868890009862156) (lf 516143) (lf 516143)) (lf 7584210991) (lf 3424633))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 860288695038050342) (lf 128105521160329) (lf 128105521160329)) (node (lf 102158438002440724053245970) (lf 846767993437601828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 17249018101)) (node (node (lf 13892706439) (lf 8265069172313467502620) (lf 13892706439) (lf 13892706439)) (node (lf 26941189333009) (lf 8117197971152999383048) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718605853) (lf 1044926379994775590) (lf 68725718605853) (lf 68725718605853)) (lf 8658067577)) (node (node (lf 3959660571) (lf 113261375242286) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136281) (lf 909801898767892488) (lf 66524279136281) (lf 66524279136281)) (node (lf 16577798375) (lf 9002902918560800620594) (lf 16577798375) (lf 16577798375)) (lf 3244337)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (node (lf 56630687883271) (lf 8560199054298754662412) (lf 56630687883271) (lf 56630687883271)) (lf 140753663541480) (lf 3506559))) (node (node (node (lf 756683911430455428) (lf 8855446040869469945872) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 105015306240048) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531287651155091476) (lf 108856349163556) (lf 1531287651155091476) (lf 1531287651155091476)) (lf 16980599003)) (node (node (lf 87970662154376) (lf 1008898681950601256) (lf 87970662154376) (lf 87970662154376)) (node (lf 133602945163411) (lf 9002677715489687502856) (lf 133602945163411) (lf 133602945163411)) (node (lf 139103053717661) (lf 990885382684278826) (lf 139103053717661) (lf 139103053717661)) (lf 3285391)) (node (node (lf 33537050976269) (lf 16912449588) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916399648923) (lf 6936642381429482881036) (lf 103916399648923) (lf 103916399648923)) (node (lf 108807456308923179341512744) (lf 891816087560699964) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3342663)) (node (node (lf 1466531) (lf 122610311200831) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 828743699055018004) (lf 129207314800843) (lf 129207314800843)) (lf 16846315699) (lf 548916))))) (node (node (node (node (node (lf 90119) (lf 13825761358) (lf 90119) (lf 90119)) (node (lf 88255274414894044026257412) (lf 860278797419986952) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053962173398212746) (lf 1098959680723779604) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 68727597867093)) (node (node (lf 2885787659) (lf 11274616856) (lf 2885787659) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 120959097602096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1810645) (lf 7248150564) (lf 1810645) (lf 1810645)) (lf 16846250171)) (node (node (lf 5570453523) (lf 113260972589096) (lf 5570453523) (lf 5570453523)) (node (lf 1089973376418857106) (lf 828737101985251336) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135030266232471708) (lf 846770195682263082) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3457287)) (node (node (lf 85837127537679366701088780) (lf 1008919572671742004) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001260109995) (lf 8559955859918876213260) (lf 138001260109995) (lf 138001260109995)) (node (lf 136904835915945) (lf 8117477228414757322822) (lf 136904835915945) (lf 136904835915945)) (lf 3490133))) (node (node (node (lf 1409359877) (lf 85771570872336) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 1044957718492545036) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 999912930287337614) (lf 6789203541226405904404) (lf 999912930287337614) (lf 999912930287337614)) (lf 1135043461982748884)) (node (node (lf 3020038157) (lf 16912449560) (lf 3020038157) (lf 3020038157)) (node (lf 33538393350157) (lf 108864469827654) (lf 33538393350157) (lf 33538393350157)) (node (lf 15101255893) (lf 891816085010481188) (lf 15101255893) (lf 15101255893)) (lf 141304224719069)) (node (node (lf 83418980840614172431630340) (lf 95669054717996) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 33538661720085) (lf 9002776794681489833992) (lf 33538661720085) (lf 33538661720085)) (node (lf 106994141370981130044981282) (lf 891816085010481200) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375389)) (node (node (lf 121506572181645) (lf 123157785346106) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916399599773) (lf 747674511205515276) (lf 103916399599773) (lf 103916399599773)) (node (lf 16040943787) (lf 1044956067077619804) (lf 16040943787) (lf 16040943787)) (lf 3309929))) (node (node (node (lf 4764917767) (lf 8855211853688846254096) (lf 4764917767) (lf 4764917767)) (node (lf 57727649128485) (lf 105015708942372) (lf 57727649128485) (lf 57727649128485)) (node (lf 598033) (lf 9002920916466635718676) (lf 598033) (lf 598033)) (lf 13872528070710259515448)) (node (node (lf 3154255887) (lf 113260167282716) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 134153237332076) (lf 96218744414351) (lf 96218744414351)) (node (lf 9224371956933029675210) (lf 1044956066809085988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105567)) (node (node (lf 14429642887) (lf 1116987273641525292) (lf 14429642887) (lf 14429642887)) (node (lf 7010591510958326464662) (lf 7305757404690416893960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7315693605) (lf 120953527566384) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 1319067) (lf 136353267253326) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 8560117989505461846028) (lf 614467) (lf 614467)) (lf 16175194287) (lf 3219847))) (node (node (node (lf 40133852209159) (lf 131951059927056) (lf 40133852209159) (lf 40133852209159)) (node (lf 1044936279962468488) (lf 122606687453222) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 118211795902611) (lf 93461709930532) (lf 118211795902611) (lf 118211795902611)) (lf 17249018089)) (node (node (lf 1140957193) (lf 9298140883638609985564) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 6124985639985762959368) (lf 62125695672337) (lf 62125695672337)) (node (lf 8389369941) (lf 828753598149492774) (lf 8389369941) (lf 8389369941)) (lf 17249050873)) (node (node (lf 10537361547) (lf 136351119769646) (lf 10537361547) (lf 10537361547)) (node (lf 136901614297257) (lf 8560280116893024223240) (lf 136901614297257) (lf 136901614297257)) (node (lf 16577781959) (lf 1098976173398786098) (lf 16577781959) (lf 16577781959)) (lf 3359031)) (node (node (lf 6509830161) (lf 1135020364117164104) (lf 6509830161) (lf 6509830161)) (node (lf 126457663250566) (lf 945832894810177548) (lf 126457663250566) (lf 126457663250566)) (lf 17181843688) (lf 1335320)))) (node (node (node (node (lf 1138821) (lf 16912769148) (lf 1138821) (lf 1138821)) (node (lf 56628540203047) (lf 891817738707189768) (lf 56628540203047) (lf 56628540203047)) (node (lf 7315628107) (lf 6936741465019331723284) (lf 7315628107) (lf 7315628107)) (lf 112434528969722038816768052)) (node (node (lf 9597722763) (lf 94562832187416) (lf 9597722763) (lf 9597722763)) (node (lf 33538393350187) (lf 134153237332016) (lf 33538393350187) (lf 33538393350187)) (node (lf 1745045) (lf 891810587452260388) (lf 1745045) (lf 1745045)) (lf 70926889558125)) (node (node (lf 14161191059) (lf 131952670539816) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864371) (lf 990866690986508296) (lf 64325255864371) (lf 64325255864371)) (node (lf 778327) (lf 1098971775352274986) (lf 778327) (lf 778327)) (lf 3326217)) (node (node (lf 85837127663781805736230924) (lf 1135026961187029044) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 9224227824150619963546) (lf 765688905285795852) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 136905372803241) (lf 9003002008747719229510) (lf 136905372803241) (lf 136905372803241)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 756683905725431824) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 105013292957716) (lf 1384489) (lf 1384489)) (node (lf 647241) (lf 801722104780570644) (lf 647241) (lf 647241)) (lf 7986798679)) (node (node (lf 95117487743115) (lf 1080987063388209176) (lf 95117487743115) (lf 95117487743115)) (node (lf 59927477723173) (lf 111063493083210) (lf 59927477723173) (lf 59927477723173)) (node (lf 15034138836) (lf 103361341259812) (lf 15034138836) (lf 15034138836)) (lf 1153060609606975708)) (node (node (lf 85771907383428) (lf 1008900880973856812) (lf 85771907383428) (lf 85771907383428)) (node (lf 93091568025198314593222676) (lf 909801896485978120) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1876131) (lf 103361341259824) (lf 1876131) (lf 1876131)) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 13825065032) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 103916332482716) (lf 8560054939110678544396) (lf 103916332482716) (lf 103916332482716)) (lf 7584194667) (lf 3482023))) (node (node (node (lf 10134560903) (lf 79169669464080) (lf 10134560903) (lf 10134560903)) (node (lf 31339370061833) (lf 7248273444) (lf 31339370061833) (lf 31339370061833)) (node (lf 7584096329) (lf 9003001981259928535060) (lf 7584096329) (lf 7584096329)) (lf 136905775554793)) (node (node (lf 9731956875) (lf 136349911810076) (lf 9731956875) (lf 9731956875)) (node (lf 855780147877691534) (lf 630578717843881992) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956382669815962) (lf 1099005860212703268) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056415)) (node (node (lf 31337759285257) (lf 8855401020266358947884) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 9002857859474782650376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2007269) (lf 134148204101680) (lf 2007269) (lf 2007269)) (lf 3244331)) (node (node (lf 1269911) (lf 123159664394326) (lf 1269911) (lf 1269911)) (node (lf 1736836) (lf 846753703007846412) (lf 1736836) (lf 1736836)) (lf 16040911023) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 1008885487811231760) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884478223274941366282) (lf 860285396771553322) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970819895442) (lf 990885382684229668) (lf 1089990970819895442) (lf 1089990970819895442)) (lf 9445854497302812360888)) (node (node (lf 79724190736521) (lf 774711499716657192) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124826914795094032) (lf 6789068426640514777096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 139103322218715) (lf 990883184735125542) (lf 139103322218715) (lf 139103322218715)) (lf 17249018081)) (node (node (lf 14698111123) (lf 589876) (lf 14698111123) (lf 14698111123)) (node (lf 136351858475176) (lf 9003056017858387312648) (lf 136351858475176) (lf 136351858475176)) (node (lf 1908841) (lf 945857084065988664) (lf 1908841) (lf 1908841)) (lf 3391803)) (node (node (lf 123156108116112) (lf 1117015860944044104) (lf 123156108116112) (lf 123156108116112)) (node (lf 4899528713) (lf 9003001976861882023948) (lf 4899528713) (lf 4899528713)) (lf 7718199347) (lf 1080956277062393896)))) (node (node (node (node (lf 1204359) (lf 131952334995528) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 105012488142856) (lf 100617059377319) (lf 100617059377319)) (node (lf 761869) (lf 828743699055116308) (lf 761869) (lf 761869)) (lf 139104933028069)) (node (node (lf 11476787339) (lf 12214255640) (lf 11476787339) (lf 11476787339)) (node (lf 24741897609229) (lf 1044940128856637490) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443416725) (lf 1098976173398310948) (lf 16443416725) (lf 16443416725)) (lf 68726792364093)) (node (node (lf 14161240211) (lf 1008898681950765096) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 747672308155727880) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827031) (lf 1044932977064558640) (lf 1827031) (lf 1827031)) (lf 3178773)) (node (node (lf 121506572230797) (lf 123157516910646) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 846753699786424332) (lf 33539064504349) (lf 33539064504349)) (node (lf 1117020816129425576) (lf 945866979670638666) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3440993))) (node (node (node (lf 10000375941) (lf 8264898028930557345808) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 1004423673115541524) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510207049) (lf 828743702544842772) (lf 6510207049) (lf 6510207049)) (lf 16712130775)) (node (node (lf 95118293082253) (lf 8264916049926136627228) (lf 95118293082253) (lf 95118293082253)) (node (lf 12617883818) (lf 122609640243282) (lf 12617883818) (lf 12617883818)) (node (lf 1794139) (lf 1044943972181000228) (lf 1794139) (lf 1794139)) (lf 1153060609204125884)) (node (node (lf 116558702747780) (lf 11543314476) (lf 116558702747780) (lf 116558702747780)) (node (lf 93696104730989123407757334) (lf 74774038839304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 108858899480624) (lf 1990891) (lf 1990891)) (lf 3522847)) (node (node (lf 8117414157133615890572) (lf 15033172040) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551150084252) (lf 846753699786522636) (lf 138551150084252) (lf 138551150084252)) (lf 8389500973) (lf 3342709))) (node (node (node (lf 13355835527) (lf 100065222246416) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 134153237332004) (lf 101716168335497) (lf 101716168335497)) (node (lf 50033618231379) (lf 765703198936973348) (lf 50033618231379) (lf 50033618231379)) (lf 136905775456441)) (node (node (lf 11745222795) (lf 1008892084880998428) (lf 11745222795) (lf 11745222795)) (node (lf 26941189365801) (lf 7305541231908302716936) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133398294557) (lf 846767993437683750) (lf 51133398294557) (lf 51133398294557)) (lf 1958111)) (node (node (lf 10330428900450345582600) (lf 11677368366) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136309) (lf 891787500258377736) (lf 66524279136309) (lf 66524279136309)) (node (lf 7449927719) (lf 8117414167024857743410) (lf 7449927719) (lf 7449927719)) (lf 3408175)) (node (node (lf 1564823) (lf 138553095848026) (lf 1564823) (lf 1564823)) (node (lf 56630151028807) (lf 9002902897670079692812) (lf 56630151028807) (lf 56630151028807)) (lf 62129722695729) (lf 3383707))) (node (node (node (lf 92918464454789) (lf 9298113855443775946768) (lf 92918464454789) (lf 92918464454789)) (node (lf 102815948431499) (lf 105014769844266) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995624981) (lf 97859890708516) (lf 51132995624981) (lf 51132995624981)) (lf 8255135803)) (node (node (lf 79724123619464) (lf 11274715176) (lf 79724123619464) (lf 79724123619464)) (node (lf 92487031319405306755432466) (lf 8117233999950018412552) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103322218709) (lf 846770192460939306) (lf 139103322218709) (lf 139103322218709)) (lf 3187075)) (node (node (lf 1286173) (lf 15033172020) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 666609713886167052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129453998121) (lf 1044936275868319800) (lf 62129453998121) (lf 62129453998121)) (lf 3162439)) (node (node (lf 417827) (lf 8855446081551400173658) (lf 417827) (lf 417827)) (node (lf 6107553867) (lf 765693303332306964) (lf 6107553867) (lf 6107553867)) (lf 16577880275) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 9663873040) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 860268902083624972) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214727) (lf 990873288056373268) (lf 5302214727) (lf 5302214727)) (lf 1135043461982863588)) (node (node (lf 13624500363) (lf 14227767320) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 1004423675799896124) (lf 59926403964941) (lf 59926403964941)) (node (lf 16577650887) (lf 990893079265738788) (lf 16577650887) (lf 16577650887)) (lf 114852675792886373586534460)) (node (node (lf 29139004497941) (lf 8855364989270316662824) (lf 29139004497941) (lf 29139004497941)) (node (lf 64325524332597) (lf 9002758780282980319240) (lf 64325524332597) (lf 64325524332597)) (node (lf 15101304993) (lf 990893079265738800) (lf 15101304993) (lf 15101304993)) (lf 3375385)) (node (node (lf 103914654638221) (lf 8265069186607118663734) (lf 103914654638221) (lf 103914654638221)) (node (lf 33538661785629) (lf 1044912086343516172) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742795) (lf 8560280157574954451026) (lf 7315742795) (lf 7315742795)) (lf 3260771))) (node (node (node (lf 2617319431) (lf 94567664025616) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 105014500835364) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510206993) (lf 9002857866071852417044) (lf 6510206993) (lf 6510206993)) (lf 16577650871)) (node (node (lf 774698310208405636) (lf 1080949679992504348) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349415) (lf 1099000919389798492) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 1044946171204288548) (lf 121510733439179) (lf 121510733439179)) (lf 115457138689183988937637950)) (node (node (lf 5838921751) (lf 131952938975276) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 9002812823478508863496) (lf 135802102669479) (lf 135802102669479)) (node (lf 7315726437) (lf 990907372917112880) (lf 7315726437) (lf 7315726437)) (lf 3260709)) (node (node (lf 221199) (lf 116562057658446) (lf 221199) (lf 221199)) (node (lf 1564859) (lf 1044912086343614476) (lf 1564859) (lf 1564859)) (lf 7449927727) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 116557896908816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 945860936248999974) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020455122562727954) (lf 909818389160312868) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 141303956283577)) (node (node (lf 13892968591) (lf 8855364982673246896156) (lf 13892968591) (lf 13892968591)) (node (lf 62125695688745) (lf 8559919828922833928200) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510321749) (lf 91266713255974) (lf 6510321749) (lf 6510321749)) (lf 8658067569)) (node (node (lf 6107144219) (lf 117659421818926) (lf 6107144219) (lf 6107144219)) (node (lf 31339638497305) (lf 9002920909869565952008) (lf 31339638497305) (lf 31339638497305)) (node (lf 15638257863) (lf 9002920932959310135346) (lf 15638257863) (lf 15638257863)) (lf 3162419)) (node (node (lf 2214830105) (lf 136355548954736) (lf 2214830105) (lf 2214830105)) (node (lf 98531217785703672605851654) (lf 909804097791148044) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140753663541480) (lf 774708755769425936))) (node (node (node (lf 92368171745412) (lf 9298167898639304491024) (lf 92368171745412) (lf 92368171745412)) (node (lf 129205167022219) (lf 105015708942384) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832804051) (lf 111055640854564) (lf 14832804051) (lf 14832804051)) (lf 16980598971)) (node (node (lf 1204243) (lf 1080956277062271016) (lf 1204243) (lf 1204243)) (node (lf 133603213598867) (lf 747672307484622856) (lf 133603213598867) (lf 133603213598867)) (node (lf 1135030266232520916) (lf 1044928579018031146) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3293443)) (node (node (lf 51129237020685) (lf 113254932742196) (lf 51129237020685) (lf 51129237020685)) (node (lf 138001394393267) (lf 7305577262904345001996) (lf 138001394393267) (lf 138001394393267)) (node (lf 108807751456828358694338600) (lf 945859283089244220) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162451)) (node (node (lf 29140078370853) (lf 666607515869544456) (lf 29140078370853) (lf 29140078370853)) (node (lf 128657491869899) (lf 846758097832935444) (lf 128657491869899) (lf 128657491869899)) (lf 16309182643) (lf 116553870114851))))) (node (node (node (node (node (lf 155655) (lf 14631067738) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 860280996443275272) (lf 1368103) (lf 1368103)) (node (lf 761931) (lf 747678905225494548) (lf 761931) (lf 761931)) (lf 68727597867061)) (node (node (lf 5033271307) (lf 1080956277062172696) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 122610311200816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443482325) (lf 134148203610148) (lf 16443482325) (lf 16443482325)) (lf 16846119099)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 846751500763168776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1826911) (lf 891806191956049962) (lf 1826911) (lf 1826911)) (lf 3178761)) (node (node (lf 85837127663781805736280084) (lf 1080977167783411764) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 666609717912698892) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 136905372803301) (lf 8560235114981610897478) (lf 136905372803301) (lf 136905372803301)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 8264843985735028801552) (lf 2483101701) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 105013292859412) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998050958) (lf 6936777493816350752788) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 8121147495)) (node (node (lf 3020136461) (lf 131948912115736) (lf 3020136461) (lf 3020136461)) (node (lf 59927477755949) (lf 122608834936902) (lf 59927477755949) (lf 59927477755949)) (node (lf 16711868629) (lf 909830483788398628) (lf 16711868629) (lf 16711868629)) (lf 141304224719037)) (node (node (lf 83418980840616371454885892) (lf 11543150636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299813) (lf 801715503818473480) (lf 64325524299813) (lf 64325524299813)) (node (lf 1892581) (lf 909830483788398640) (lf 1892581) (lf 1892581)) (lf 3391773)) (node (node (lf 121508719730837) (lf 136351925076026) (lf 121508719730837) (lf 121508719730837)) (node (lf 139100906021037) (lf 9002758782482003574796) (lf 139100906021037) (lf 139100906021037)) (node (lf 16846250187) (lf 9003056064037875679324) (lf 16846250187) (lf 16846250187)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 95667175669776) (lf 4765048839) (lf 4765048839)) (node (lf 31338833158153) (lf 120959097602084) (lf 31338833158153) (lf 31338833158153)) (node (lf 925793) (lf 945837292856688660) (lf 925793) (lf 925793)) (lf 13872496543863466164280)) (node (node (lf 3154239499) (lf 116558702215196) (lf 3154239499) (lf 3154239499)) (node (lf 131403384971431) (lf 134155384815724) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191345281055680184474) (lf 120953527566372) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2105535)) (node (node (lf 14429905047) (lf 1135001672419442732) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 8117414143935113560072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7852564517) (lf 1098999263142838320) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 1319063) (lf 138552290541646) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 828739304498331660) (lf 680003) (lf 680003)) (lf 16040943823) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 136349106503696) (lf 22541666230281) (lf 22541666230281)) (node (lf 127555698237576) (lf 1098983323579875366) (lf 127555698237576) (lf 127555698237576)) (node (lf 133605361361107) (lf 828755793682972708) (lf 133605361361107) (lf 133605361361107)) (lf 141303956185273)) (node (node (lf 3288473613) (lf 8855446047466539712540) (lf 3288473613) (lf 3288473613)) (node (lf 62125695639569) (lf 6272559592575707807752) (lf 62125695639569) (lf 62125695639569)) (node (lf 6241820701) (lf 846767996659007526) (lf 6241820701) (lf 6241820701)) (lf 17249050865)) (node (node (lf 12550643867) (lf 12214255668) (lf 12550643867) (lf 12550643867)) (node (lf 12416630952) (lf 990866692060708872) (lf 12416630952) (lf 12416630952)) (node (lf 16577781927) (lf 9002857885863061717048) (lf 16577781927) (lf 16577781927)) (lf 3424567)) (node (node (lf 10805813393) (lf 1080983764853276744) (lf 10805813393) (lf 10805813393)) (node (lf 126458200121478) (lf 9002956940865608237068) (lf 126458200121478) (lf 126458200121478)) (lf 1990771) (lf 10940022812)))) (node (node (node (node (lf 1204357) (lf 113260637044808) (lf 1204357) (lf 1204357)) (node (lf 56628003266567) (lf 990866690986729480) (lf 56628003266567) (lf 56628003266567)) (node (lf 6241738765) (lf 765693307761541140) (lf 6241738765) (lf 6241738765)) (lf 112434676543674628493180980)) (node (node (lf 10403029131) (lf 11677319192) (lf 10403029131) (lf 10403029131)) (node (lf 26941055131661) (lf 945860937054306354) (lf 26941055131661) (lf 26941055131661)) (node (lf 16443416725) (lf 990889780730806308) (lf 16443416725) (lf 16443416725)) (lf 68727329366109)) (node (node (lf 12013723795) (lf 136350717116456) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834789) (lf 1044909887320260616) (lf 33538661834789) (lf 33538661834789)) (node (lf 778319) (lf 846774590507466800) (lf 778319) (lf 778319)) (lf 3178765)) (node (node (lf 86322065875085) (lf 1080987063388209204) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 76969035464716) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117024664621465828) (lf 1044943972449714246) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 92368640737296) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 122605479002132) (lf 26940786663461) (lf 26940786663461)) (node (lf 794703) (lf 9002812830075578630164) (lf 794703) (lf 794703)) (lf 7986667575)) (node (node (lf 95118293049483) (lf 1117024657037197336) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926403915789) (lf 122609103372362) (lf 59926403915789) (lf 59926403915789)) (node (lf 16644751572) (lf 1098981670956531748) (lf 16644751572) (lf 16644751572)) (lf 1153060609606975676)) (node (node (lf 116558702747794) (lf 1080958476085526572) (lf 116558702747794) (lf 116558702747794)) (node (lf 1499191) (lf 945830694041813000) (lf 1499191) (lf 1499191)) (node (lf 1925351) (lf 1098981670956531760) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 8117414157133615939732) (lf 14227767368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138551150198956) (lf 765688909715030028) (lf 138551150198956) (lf 138551150198956)) (lf 68726792478765) (lf 3178869))) (node (node (node (lf 11208302727) (lf 927820693310439440) (lf 11208302727) (lf 11208302727)) (node (lf 57728186064937) (lf 12818677796) (lf 57728186064937) (lf 57728186064937)) (node (lf 6510157841) (lf 1044916484659019796) (lf 6510157841) (lf 6510157841)) (lf 16712130805)) (node (node (lf 9731956871) (lf 138548935098396) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176664260774) (lf 6567671468958578475016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1810525) (lf 134148204101668) (lf 1810525) (lf 1810525)) (lf 2056383)) (node (node (lf 10330428900450345598996) (lf 8265123224305089069100) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 7453376393276635529224) (lf 1515577) (lf 1515577)) (node (lf 1892455) (lf 6936804531906789441586) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 1269903) (lf 131955757547606) (lf 1269903) (lf 1269903)) (node (lf 1867908) (lf 9002857861673805905932) (lf 1867908) (lf 1867908)) (lf 16040714415) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 1080943082922901520) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 990896932791222314) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970954113170) (lf 1044928579017981988) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 8389615723)) (node (node (lf 88520417976457) (lf 8855211866882985787432) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466419) (lf 6936642379230459625480) (lf 1466419) (lf 1466419)) (node (lf 123709890977949) (lf 1044926380263669798) (lf 123709890977949) (lf 123709890977949)) (lf 17248952545)) (node (node (lf 12550627467) (lf 13825065012) (lf 12550627467) (lf 12550627467)) (node (lf 16644513960) (lf 1098953083654602760) (lf 16644513960) (lf 16644513960)) (node (lf 66527500754985) (lf 8560280143281303289912) (lf 66527500754985) (lf 66527500754985)) (lf 3506491)) (node (node (lf 303139) (lf 1117024657037197384) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 1044912086612508684) (lf 57729259986953) (lf 57729259986953)) (lf 16577896691) (lf 11544059948)))) (node (node (node (node (lf 1335431) (lf 1080987066810892384) (lf 1335431) (lf 1335431)) (node (lf 96218610196615) (lf 122604674187272) (lf 96218610196615) (lf 96218610196615)) (node (lf 892941) (lf 846758097833033748) (lf 892941) (lf 892941)) (lf 139104933028053)) (node (node (lf 13624270987) (lf 1080963973643681816) (lf 13624270987) (lf 13624270987)) (node (lf 59926403964965) (lf 105015306715186) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761367) (lf 846777889042399268) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700)) (node (node (lf 14161436819) (lf 1080956277062434856) (lf 14161436819) (lf 14161436819)) (node (lf 64324987412517) (lf 8117315064743311228936) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827023) (lf 1098976173398310960) (lf 1827023) (lf 1827023)) (lf 3277077)) (node (node (lf 121508719730843) (lf 131953610063926) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064438813) (lf 891789696731217932) (lf 33539064438813) (lf 33539064438813)) (node (lf 1117024664621465768) (lf 8560280153176907939914) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3514795))) (node (node (node (lf 1155205) (lf 8855193839290336739344) (lf 1155205) (lf 1155205)) (node (lf 31339370061863) (lf 1044940126843371540) (lf 31339370061863) (lf 31339370061863)) (node (lf 7583948873) (lf 9002839851673342902292) (lf 7583948873) (lf 7583948873)) (lf 16712130743)) (node (node (lf 95118293049477) (lf 95667980976156) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611226252) (lf 1098993770618060882) (lf 11611226252) (lf 11611226252)) (node (lf 51133398278219) (lf 108858899480612) (lf 51133398278219) (lf 51133398278219)) (lf 1056891)) (node (node (lf 3691192343) (lf 113261241024556) (lf 3691192343) (lf 3691192343)) (node (lf 101717107957927) (lf 1098953083654111240) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 990902974870536240) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 270363) (lf 16107044936) (lf 270363) (lf 270363)) (node (lf 516155) (lf 909804095509233676) (lf 516155) (lf 516155)) (lf 110016824881924623630630956) (lf 3252619))) (node (node (node (lf 11208417415) (lf 9150404794865009737744) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160359) (lf 105014500917286) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033618214931) (lf 91262686642212) (lf 50033618214931) (lf 50033618214931)) (lf 16712130745)) (node (node (lf 13892706443) (lf 1080949679992668188) (lf 13892706443) (lf 13892706443)) (node (lf 26941189365777) (lf 7453115184498247565320) (lf 26941189365777) (lf 26941189365777)) (node (lf 8389369947) (lf 909818389160394790) (lf 8389369947) (lf 8389369947)) (lf 1958079)) (node (node (lf 1269787) (lf 100067235512366) (lf 1269787) (lf 1269787)) (node (lf 31339772715033) (lf 9002902895471056437256) (lf 31339772715033) (lf 31339772715033)) (node (lf 6912794663) (lf 9002857882564526833714) (lf 6912794663) (lf 6912794663)) (lf 3178801)) (node (node (lf 1564815) (lf 131956428636256) (lf 1564815) (lf 1564815)) (node (lf 43435608825863) (lf 7748542315054057996300) (lf 43435608825863) (lf 43435608825863)) (lf 7584194609) (lf 3408255))) (node (node (node (lf 756683911430455428) (lf 8265123208911926280208) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167038635) (lf 122606955888682) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158293) (lf 101158828245028) (lf 64327135158293) (lf 64327135158293)) (lf 16980599027)) (node (node (lf 87970662170764) (lf 92363808997416) (lf 87970662170764) (lf 87970662170764)) (node (lf 102816619585683) (lf 8559955857719852957704) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709890928797) (lf 891806189405732906) (lf 123709890928797) (lf 123709890928797)) (lf 3195139)) (node (node (lf 15944730714125) (lf 16107044916) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550600218) (lf 6567707499954620760076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66527500509225) (lf 1098979471933669432) (lf 66527500509225) (lf 66527500509225)) (lf 3260743)) (node (node (lf 1368227) (lf 9150666047623862812768) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 81367081975828) (lf 7181295691) (lf 7181295691)) (lf 16577880243) (lf 426019)))) (node (node (node (node (lf 729663413244969092) (lf 927820693310210064) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 127004935774343) (lf 1004384090159480844) (lf 127004935774343) (lf 127004935774343)) (node (lf 131405532717255) (lf 1044916484390125588) (lf 131405532717255) (lf 131405532717255)) (lf 1135043461982863572)) (node (node (lf 1155085) (lf 15033171992) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 909835989198389318) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430036119) (lf 1044936275599491108) (lf 14430036119) (lf 14430036119)) (lf 139105067245789)) (node (node (lf 46731190542357) (lf 8855446054063609479208) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339638464533) (lf 765686706665242632) (lf 31339638464533) (lf 31339638464533)) (node (lf 1153045214564941984) (lf 1044936275599491120) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3408153)) (node (node (lf 121506840682637) (lf 8855446061760190873654) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 76973061996556) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315742763) (lf 990907373990936658) (lf 7315742763) (lf 7315742763)) (lf 3342691))) (node (node (node (lf 4764803079) (lf 774698305577123856) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 105014769303588) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583948817) (lf 891794097328144404) (lf 7583948817) (lf 7583948817)) (lf 2039929)) (node (node (lf 774704907479523466) (lf 1134992876326256668) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 25841409253391) (lf 127556167499880) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003542139083) (lf 111057922768932) (lf 138003542139083) (lf 138003542139083)) (lf 2105595)) (node (node (lf 12282159251) (lf 136350985551916) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 8117396129536604045320) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852597349) (lf 115455969345584) (lf 7852597349) (lf 7852597349)) (lf 3309861)) (node (node (lf 188431) (lf 119860592590926) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 76973062094860) (lf 1564855) (lf 1564855)) (lf 16175194347) (lf 3506553))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (node (lf 127555698237606) (lf 1004423674323501094) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438020456222074355730) (lf 990883183660941348) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712114409)) (node (node (lf 7600842263877932630150) (lf 8265096193911231774748) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 630578721870413832) (lf 62125695688721) (lf 62125695688721)) (node (lf 8389402717) (lf 1098969576328527910) (lf 8389402717) (lf 8389402717)) (lf 8658067553)) (node (node (lf 6107127819) (lf 119858445107246) (lf 6107127819) (lf 6107127819)) (node (lf 66524279119913) (lf 8117513223126915891208) (lf 66524279119913) (lf 66524279119913)) (node (lf 15638257831) (lf 8560280139982768406578) (lf 15638257831) (lf 15638257831)) (lf 3309875)) (node (node (lf 6509830173) (lf 138554572243056) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 9002920912068589207564) (lf 118211393151111) (lf 118211393151111)) (lf 16175186152) (lf 10939924496))) (node (node (node (lf 92368641532038) (lf 10469212184) (lf 92368641532038) (lf 92368641532038)) (node (lf 6862972516324592599178) (lf 108864469516336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1745107) (lf 115454224236580) (lf 1745107) (lf 1745107)) (lf 16846315739)) (node (node (lf 3422724115) (lf 100066832859176) (lf 3422724115) (lf 3422724115)) (node (lf 837769598262853778) (lf 765686706262540296) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008927827197329564) (lf 93465736511530) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326211)) (node (node (lf 51131384569877) (lf 116553870278708) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399583387) (lf 7453151215494289850380) (lf 103916399583387) (lf 103916399583387)) (node (lf 108807751488355205353373736) (lf 9003002003250161090620) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3277139)) (node (node (lf 88255274414894044227608610) (lf 666607518017028104) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 119860593516682) (lf 891794094777729044) (lf 119860593516682) (lf 119860593516682)) (lf 9224480056519836713138) (lf 12215148598))))))
set_option maxRecDepth 524288 in
private def p22508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x150c70a4e978072124c1e84375876e0dd21bbc3b706ed1266286849888bb0f1c22e45198a12146273cc3bd1cf104d628981349ccb1b2c7324e6383ee398a72dc3bd1cb538ee2b48e3a811716840454e3f8bfa38fa702c5451c0937ce0fd8df29c470edc711467f8a2619fa6efc3c11bbd3a5601b83ce9d27152c6e74dd580723752167c3c1059d10ae28b842a84ff07e413f428383f20a0a140c1f90501131628984c4884b145c21244238a2e108a214c51708510d1e1df834686970efc1a5434d877e0d321c7c3bd071d0e261de8388870f0ef41c3422983ee08a2112c1f7044908ae0fb822a850b07e414242ff83f60bfa181c1fb0605088e0fb8222894714542514345877e0d121a4c3bf06910c1e0fd8306860307ec180430583f60c12143c1f9050d133628984cc8993144c26444c78a26131a265c5130995147e288851e9ca707e472941b583f606d26fbc3bf1bed3a4601b8dd29ba300e46e84e8f81f2014c11347218f7a1c82398c73103851d9e3de87669d1b014c0ec4e8b8b8a1772744c7190f653a1e36c82cb03b13a1602d856907d13a0e06c80d5003d3a0660e8d2902f62eea73fc2e105c6219273ec89913260d5c4814e7b878203446ef472d819a076225cc7730e5911560b0867508aa12e273cc67d071139de01983d09ceb157c2ca4e738b8216fc29c4e718f2a1eee3de87ba86b30d64442835b11fd0d661b1835911292d1e5a38e7102fe06045644e7195ea05ec56d4b4795de2b4c0be8b469cdf013c01880769cdb1b0436486ac9cd339a44514e6b8dce1aba1c5c3bd07151d463b887509cd3243c1ab89989ccf39847314e658d861ac2731c04f045139862b385630db10bce0fa82f29cbf0b7c4b24e5d854e0ac45c74e5b8cfa0e2a70fc6e71c3d1e963d2870b8f1e1c2a72cc55d07c9395e29282130e021e7a1c6c3bd071939561de867d071906c60b381b09ca716ac04e82849ca31b6c30386969c9f079c05a80f685a70f04169429b85362efa726c2cf1c9717342e4853884df07cc042826e9b8b3714725896706b625e2725cdc51121022e0f9808b04dd3926080802d065611dc6f78e479bd6049238cc78f0e311c6e331836e8b771dc438d41c18ad20702213c123030d0b0628880d3084d03162dd83bb05be03141604e4581a203da35ac0b5015e1ad4029801e9c8715142cf81f3010a3814136874b0e6d1d7671586e50db1199e28b851507d1030e0f580c28cab195433386d881f71f0c3ae40f581f6072407a4e4185ba211a71fc11708dd0cce1dc83329c7b015406e83e89c770cdc0e04e39803e372417d83489c6f024c1ff4e3582d205941ff4e338a2a051400f816303b11d4e3ea87529c63072c0eb80f29c5f2fdc1198c069c5b1e4c393c7cb0e4d38ae33c86770a71030e06880f8817f02fc00680c2844f07dc1134e29812610020e0c1f70381375e28b80dd1bad389e04984028cff19fc23384c89c4b00d4084801e9c4719d40b083749c430ef43428e1f8b7e1b6270ec039079d06d62fe8117060506ce0d981c50369386e2a082029c3301bc39c87098f8a1c2270bc5c50bc1385619382ad0409384e0ba85029c2306a40604e0f8dce1ab2706c5290805382e12582009c13149c1f24e078d1e11e43074e0583de00ac15782049c070134025800b1bfe38061bf81d88f531edc3d44dff833a03bc05c4dfd833a064c0ec4dfb864e37e6348860e9bef18f40a383489beb00341e74df38bf61a1c1824df188ee04040934def8a8e0cac1024ded824e37ae39e87178f561c5a6f4c64d0cb21b626f3c1390c52054c6f2c6491bc71c8c3cb87be9bc3170c2f04ddf8b8a0b4a6eec3b9026e18ac19a86491bb71d943ea87b8826b19ec264412f826a003c097408181020a8c1508ade81032b2c1548b1080ff0204005807e8ccb194c33286d88bcb042409645df8bbe1b0c2f24dd98b56027420041098212041c0ec477f8a96332a3a1c77f0e85375e2e7842685a30f041684db38a2e173c21546b5831e066405781d9020e36ca359c6b30d7e1ad26d9c1f70176007c0c781991b651de602c801e8e93145c21347018e021d223bac78f0ef11bd637a87748007000c000855304211dfe3e187a08e971f0c3a546fb8df61dfa3d1c55107b91be637c87a29bab12341e647458f8a1d126e8c54d1ba1374e2a583ce9ba312541e842cd87820b326e7c48d07a137362a58b9c9b971f0c3a1474d8f6e1d320a2c141028a007a6e4c143027e007a0e0c05b045106f60e081bd0ce60ddc34c8dc78ed61f543e3462580e601d400f461f8c4a14ac30f4dc59b8a0d841aa88949b8b26641a988a29b872ebc5d482af19fd2ebe15182a105162eba6e0cb8f190a0a746324dbf999e321c1548ba09aeb0abc1518bc09aa717642eb8d749a9f05940b4840286370cdc1b5420183de0802184c3091a9e36fc657830b1aad0c266a9831d06120c6c64a4d679ace0c7418d8c869b7f0c341908c8a9a9f353c6a9cd5306260c9c6444d5399460c3c6a94d6798ee0c9c6914d4f992e353c18b8d669b7b36e44388dbb93d6112443748718882111421688709b73110c223843113c136de36386c51b6b014c6d9c05703b10f4e01b83d29b6300d40994029805236c4011802716e136c60148ae300562b22014c025005200b45654daf85620a9c14d8ba89b5b0a6c15382ad18c9) (q (ReplayFast.packedGroup 6 0xfc42e989829eab00b40928deb04053d4e24d8f518aba0f9a7a5c5ed020a116a514ca5b077e3714514865f04be0da27a4c54d091639da514c3bf14b6371436386d314ce19b47a48a291e9600847494f4b94b6299c1df8dc50d8e1b4c336836914ba29642f585470c7e08b4101873d0f3e18342388f4b04ba0da27a4c3bf1b8a0da42c58a5d14b217ac2a3863f045a00b4101873d0f3e183423883ca94bb0da411683bd077e0c040da87550be629745148a6708ee0cac016854704061cf43cf8f490c7e0dac6e28a5a9e9f08143068f478f3e1cf21b4ca3d06d20efc7a389669e9b00cc1e74f49877a0efc18085e70be618345334f47877e0d9c7a48f4714b53d2e2a58e769e8f23d41ab889086d33d1c52c83bf06d13d267a38a59077e28f41b4c30b062e296c533866306d13d1e1de83bf06021d542f98a2914ce0cac51e4f45877e0f04027822288d714c41f2846a9e8707e40fb82ce88d711ac2514f418dd616342ee45f78bf617da79fc6730d3109ce00f8e8304e53cf62a68e949e771bbc79cc1eb0a3d3cde309861b1c953cd636086d10bb93cce314813909311de60ec81110ef13cc60b9868709911a5e36f86969e5f0334067801e9e5b056c33983749b6f1b0c6db82d28c5f18bc09e83349e570e8c1358ec09e531db43ce4f278e821cba792cd4916d6090c6654f23848e320a3e8c39b0fa12d065a08f23193e090c68f4f2384a2092c63b4b4196522d041228b049c4b02440fc8e249e4302440604f1f889a10d446e4e2d8876235a269c1df02ba134c71685189e3b1dac7604f1b86b604dc3158334977b2ef415782a919052ef65de82a317393c6678c8bb305462e4a78cc2af055231da5e3cbc70542328278bcccb1a920a845f749238ae2248a78ac1470945045631486448223045408881d891cb137c27084d111c93c4e019807c91c70aa466344dd89be138426e88e29e230034009807c9e1f002c00980c09e1b16242ef4f0b877a059c0ec4f0982ce0e32783c6bf0bc13b460348ed09e0b219c21e89c49e07173c06e842893ef31e45da829519e927b678189f7088627b2781c447088227ba780c283012a024407b4ecf87523b3a435c42f089211044354eff82ce396a213c15d09aa109a062c6750189165e2cb85270b313bf601e82129df71b2c26443778b9e0dda77cc06902a53bde2d482849deb19c434c4ea99d520632779c317166d3bc6018807884f30b3413c8dc89ddf37bc03c4e0385ee3a0a178c2f11c451d5608582fe8d2f1464701869686ef037416940c584d603143aa83769c87375c7298e1e8307390c0c14eed82da0762775c6c10d863b92774c4b903111d563b687548fa3056c33987d103113b9e01a80b884e709cc1684ee5842a0b4c0e9834a841308241a88cd29c3f037470f47d78fae0972771c1e91d793b860188def003d3b7e0e780f89dbb00cc1e64edb821604c276cc5290a6a18823ebc0f904ce033c2c1822b0a7218e43eb4ed78cf20a1274ec6e91d393b563778e1684431b9c70b416584420bdc00f416382c605943124ebf816238ca134c26902b63afa769c16302ca007a75fc39b1d7d3b4609b81529d9f059c72a45f78bee1b62766c57d1d971be439c4ec980a201e2763c67b09da1ac2762c6f30e6e0812761c215059d3b060ad8ebf8ce60dda75ec6ef0a3d3aee2a683d09d730d2c6e24eb7806e0f3275ac2cd05a617241424eb380ea02cc07a4eb18d0e1332757c0b3015a007a265c4cd099611842824ead8a560c0a755c0cf01f13aa63948721029d3a9e3c587248fa31a6425cc4b90fa13a9606980f89d470a1c15b4ea1809e089a74fc55f044d3a760f484f90a3d3a6e2ae84229d3315a41f34e87839e03ca734c15d09b619c425d4e6781a20b42716ce2d031138e60688e389cbb15242ca4e4d82b60622724c0930181390e393871e9c8337bc03d4e398b8a0b4270fc5cf05a1386e25283e69c0f152c1e54e038f561e4a6ffc23f190537ee3a8872e9bdf012c02681d880ef004c03b4ddd89c614623edc5c5059d1ad601a86b48fb30f0474347d7877e38e23eac0131c051f4e1e08e4c8f9707dc73347c98a86381a3e2c5471bf51f0e1ad8ddc88ab142c22a47bd8cf2387a3dbc2ad1cb90d661ac8e688f630b9c72047ad83de39223d1c2af1c851e5e1e187a28f1f00b46f7478d83de386a3b9c02f1bfd09b60f9826c866b0ee419a421383e2084a108c1f104210b0e1dd82c2840707bc10141ff83de07fa102c1ef04090bd60fa82f488b70f1c22d43dd87860f7222cc3c708b1117e1e3845e8977142c25d47058ee61c120e1c79703851e163cb87848e571e5c39547718f2e1e32389c7970e251c8e3cb872280131dc400447418ee21d02386c7710e191d863b887608dfb1e3c37e47118f1e1c423c0c78f0f011bfe3d686fe8ec71ef43b147898f7a1e223d5c7cb0f911db63e5876c8f331f543cc47038faa1c0a3c5c7d50f151e1e3ea87868ed71f543b547658faa1d923cfc7ab0f611d6e3db875a8eb31f143ac47338f861cca379c7c30de51df63e1877c8d7b1f6435e479d8fae1af23cdc7db0d791e663e986bc8a4b1e7429247358f361492399c7990a491cbe3cf852483871ccc0e147058e6a070a381c72f0385012638180488dff1c1402440098dfe002237ec6fd00111bde37b80088de71bcc0044e1583de) (ReplayFast.packedGroup 6 0x1c063fe8337168116b61f7803f082216b42018401096a106c22e87770f2d16b664d833718b90026293853b179217a4080852b0a520f1c004832906460c0c18287010ef61e0c3d3845b08ba125c25a83e708061d442a883ef007e0f742bd881107ea1cbc2d68cbe8ea332dc2088cb08e030dc419787510e022e9c3fe83371942325c032837918cd1ff61b88c6300ca316c1bc8c5480cb167c14e826e801304041e380650f661ed438c800880cb14ec2f48101078e183431f8a3f0f0616ec004cdf1024a25fc03287fd0142002251fc5e9020228fc22d4bc98bd2040452bc32b1b251d162f48101078e1d1452b8bc91b27092c7b3820297930f1c2f48a571b262f241168253047e2e4c5c58dcd866e08a26c9c5e902021e0c22d849707ce2e5c1f7897e97930f1c2f48a57020216ec3808125029a2e4c181832f066e2e2c5d3c5531df9295e195832906460c0c1828b9f172a2e4c197833706f22e2c5c681f10aa608fc01e859f1cad1d165d3831906562e4237bc1010a5614ec2938021001e002c37b8ba115c2092c3a28bc30bda0c5410187370e721df437c845b092e0f9c2578bd50c7e15441f7857c8e8b04045d0824b14ae2f245f98745174d33c61f885d30af52e9e1f8897e8e8b092c1928303060a2f3c197833706f22e9c5d88553007a0a5c1098df904011bde080852b0a76149c010800f078e105c6678b6f03de092c52b8d771b2635946e6832506060c146c1832f066e0de46788d0d0aa600f404282130e8a1bda6e6cccf03de2dbc6e682029b27092c0808021001617b418a82030e6e1cfc39c86f50efa1c2c37c845b092e0f9c5038d929ee70c7c181833716853d8e19b83029b9b1cfc38c812512fe01947b440639ebe018c56ecdab082e2fc2031c5290a76149c010800d0016018c6658b6b17de07bc1958add1b371e0c2dd87411be2029c3c74add8bd20404010800d0016116c22e8497096a0f9c2018d8f1b3600fc0438f6280c717a408085290a76149c20b8dcd15ba0cac0318f631ee6117425a840307f22f6a7b9c32b1ee307bc3c1877d0e821ebc3c785b50c1d018e080803f17a20f9c24b845b0f0616ec3a0812500c6080a7b1c32b03de17a408083c70de600243d787831ec53dbe2f4810103de0abc195878f1ecf1cdc39e877d0f3e3d8e22d860d092e18fc2574f5f989e105c5c24e479c8e381278ac63d1e293d7600c80c0958b2b141014df98e8a1ce26f1c5470bd6080c1798ac581f61cda3cdc1050bda1172287c50f0f352b0e331861e8ec319ac2c7408985ea1d84397404183e202240208008910705344414abf802602f255bc02f1eb92ace007801901752ab61de83af016a0ec2552c1d7039603da550c25b077e19ac1b64a9f877a0efc1b44a9788ee17a46fc4755877a0efc3aa4a95855e0802503c3f10aa200fc5034a75807e29d2548c5510ba60fac2bd4a8f80de1e942bd4a798bb215ea53ac41d07b929ce16b896294df15442bd4a6d85be223a533c54909160f4252ac99306b626e22d0c5a11bf6022a527c3bf1b89292e1de83bf07820a047af827e948f0414379411582720454521cde3029d28fe24b84ae946f0efc1b34a31877e0daa515c64312f1289e29a861c942b002c00a81309417282c2004a1386020bfc29880150455283604882869417106c1ee4a078f2e01bc21f857a93c316ac04e828686173d9c22d4307804e0c5c3c6422586163d8c4f0853b0a9615341e083bf0a4e0894116822b009e0ef42948013050e14ac00a8307140e00ec00583cd141a282c55284851eca2a84201840d153d28365258ac3157e29cc54a847f091a0a5c18b8ab314ce28da505c3bd07820a1c5068a3f14f229b453a848d090a009c5058317145629bc3c68f470f9128362a883c303e6283452a8a4f1486282c246859f0e66289c52387af06321f22506c1f307de15441e18027141a2a6c562847f0b3e0a5c55b82010bda3c9a506c1f30aa20f0c5058a0d062e1e3439b86f50e661e5c2d0859f083610045564a0d941607cc54b848d090a167c5188a910e660cac3d787c8941717ac2f4847f151d281e50c8a15141a284c5018a071416167c1e1855103de0a5c2f583170e661cdc0ff4f6d801e0f424f0c9e106151dde37d87769d9b1504766878c9ed70dd4045450f8a1e032c0e14a47890a291a7b4c7370e7e1bcc38c80a1024d3d9e3c0873e93c30f2c0eb86d71ec610a436381cb079e00cc01b8e3110d621c6242851e90d721ac43889e1086621b27b2c6cf03a211fc24284c89ec70efc1e08f618ad2016c1154a57805a0c7c0a68a569ebf14bc009822a9ebb01e47adc0130175124e01c849307993d6624d8f5780a20f9a749c54d079536c62a68db09bd712441e54db189220f4a533c5eb005a081439b80fb01fe0bcc39e879f08ee1eb4307860d0db61f0a530c3bd077e045c2fe830694bb152c7a64a5b8a960f4a52cc0391d2528f63d485b6945327741ad899686d317cc180430b947a297452c83690616296c18b8a6114cd0da65148369077e19ac1b54a638a921882530c3bf0cc60daa2edc1a51b610da61b485db04c12816048827e8bb7176c2388033140a0f3a52bc1251bd61e32502c3691452295c530854114ba296411683bf0a9a299c53185eb054607fc39e879f0c1a18fc1b545db8bb63b7450245db94c6298436b86c70bb6))) (q (ReplayFast.packedGroup 6 0x1304064c48516a502860438b0b0656028428e40498042150c3a8859b0bd211c41e381f3053a0324024873281930a740f987370f1e0322024c08503e61d2c137804904d90196019806516220326019857e80930f1c3be86f308ba116c09d80c9041e0f6c711876d0091019608282ef0016003c01080390066001c23880650b56166c2f483c703de151c2dd85af0202040c39b873d13fe27f457c8ae70e961ccc3cf82af0f8a1e8c137860f0c1a16f433986db0c4e1e743b68374820b00cc01c85ad0b7604140808aea8b7711c42a3800b001e008401c8033000e01942f485ab0b5e1cf43cf860d0c1e1b6c0f7859b078e1cdc399877d0a5e117422d850b092e19c41f385bb083218b4320c485164118b631681ef010a1e8c37983bb0b7a04ec064820f07b61bfc35e45bb96462d5404283db0de516be7028205052a2c8a2d6c0330b332c442bfc4190adf1214586406580ca148e291831706322b8a291caeb06562c0a032c5ab0a6a14bc2f483c7060a0c0c1b883bd0a462b8c5888aff02020c8c0f9808500ca2c143a783370f021bf457e845b008e125c1f38b088a4716ac2d385a30a5e166c0f7832b0a8e0c845008af915ce2bb41578065066e1d2c3a68ae50e6e1cd41008553045a16b457b4307879211c4003803300720084007800d00162bec5898a1b143204042bf8b5d16de0abc2a2817b169a148c39b8e0504020c1c18a831f045a2db459e8b430ade166429785a30b4e16b22ccc22d1432286c20084030b8637cc32a8e75163a08bc59b45238066008401c8afb02022c4c1e4847116de15140bd8b4d0afe2d74007800d0e961df42cc8315167a16bc20184b508ba179c29145af8a6a16ac1828b2506e201922ccc033004200e457d810116260f242388b6f0b3214722bfc0330792103c2bf45ad8caa16522ccc17d0aff12145b4456f8b2616642988559060a0df432a4523860a0dc41bc8065164905ee155817a8a3b37b470244c188ee17a4080817d096e37c422e877d0e29117e1f38af087ef0de414243c9800e0f2a183c541040a080418a831f045a08d459e8b43163a0cdc7b98531045105ee192817b1bda08120dec2830a5e089a0a5c32b03de11dc2f4810102fa37c438a87170efa1cf422e878f096a12dc14a8b5b1646018e2d5840280c314f454880099d960802003c037006600e4010800f001a002c2a683c90a960024003847700c22dbc20b8ae080c3002c006800f0042001c23b8add00c2018c5f9407187560ae2031c4770a762e84125852900c6080439c86f90a4e01c42918cf080e3092c03182010e6e1bd439f870b0e721be45038bd507ce125c3be810108be12d4201840917bd018e0808289052e0ab45d88bcf050a0dc41bc806317850186005800d001e0084003847700c2105c6674061801600340078021000e11dc56e85290a76092c20b814b04021cfc385871107e20394038806f000a01820a5c1010042003414482ab052a360c686828506e20de46b280638bda0c5456282f480c3047c03080a880830e9415c40079ebe001c57c84171591001e29585290a76149c020840b082e314c6018c430bd2092c031840308021cdc39f84b508361bd43be870b029630fc1f3849708be0fc4072800700dd018e125856f060e30b2020c5290a76149c5c38b711712092c1fb84730e6e1cfc39c8b830dea1c2c37c8041140e2df2020c24b143e28741f283e7093e10245bf8403098210840ec851d07e2174c2bf863f0965002629485270042003c006800b00c6002402081bd170e2dc45c485e907ee1cdc37a877d0b5a10245bf45ad8806100425a841b08b2052c24b83e716f90fde125852b0a763854183820116f62ddc14b852516e506f629585290a76149c1e3841718a6300c2f481ef049606f461f83ef007e0fdc383873700de029410043f78aa21bd4399814b07ee106c2008c42837b092c2f483e7092e16b4616856f08161cdc621877d037a100a2d6c24b0bd2041418583068adf080415582951876303c292c379060906f625a8458808314ac29483c715f22b8c57d8ac90bd2010470287370e7a1d2c3be879f0f8a2bbc0de8aeb0f3612d4201841115e506f6182837106f20194573404183de14ac29d8317064e0c845758aef15da0c0c182833706e20de45728ae70aa6167c6fd8064801314a429d85270042003c006800b0dee00240208acb082e2c42020c5e902020f1c0f7832b00822b7c0de845b08ba125c25a83e708062b5456b85510b3a12dc2928adb0f3e1c5c3078df1066b1a2470941bd865607bc3c186fb0efa1d043d7878d0f1e183c306856f0b5e1492020c32b03de366c7b785e90202117425a840308162d6a004c5e9020214ac29d85270e8a002452b85290a76149c20b8040829715441f7803f07b901062f48101078e29445268c93063216b417982f50ebe1ecc307860d0db619cc31f8641147e1e0c2dd8df1024a05ec0bc817702fa052c34c87cd0f9e1d9c0e181bd0082190c19a475f8bd204043ba878108b6117424b84b507ce100c65b8cbf0e0315441f78a748b5b17a43af80fb0f021ebc306863f147d002629d8527179200241168253047e16b46508dcd18c516b62f481010a5614a429d85270ea23ab4182823f04a616b4380475186522a5c0bd87b30e3237c2380c7010e9e1e0422d845d092e12d41f384030ea1) (q (ReplayFast.packedGroup 6 0x1b2c356470b8a263bb237fc1eb01ed16b6016832b0b590bce2f582f28df700b46f6820280c30abc03046f78f0e1ee2362c31f0405134e37184d28d33068c7734675864628aa333c4770c19189e48f84351239166e01986748aab092c101446f9e8e080a22fc2551cc5115e048828286eb15041228a7884df0c0c1c740838aaa020c24283748107020c0998419146904ce09985548107020c5294133891a0dd2054c0190265020e2aa84fd0cce020c51c826f015211bc55a426f8a2a145c2a985510d3102a6054845f08ae15040f785130a2e09bc2cd83fc8153021422f84570056150428985170e1e1cdc10086bd045a08d450b8a65006239bc07080a902ea0ffc00c812c84df0f1c3a5873304de17b42f483711532189c5634083810628bc2aa80830a26145c1fe852908323a5c54346678aaa117c0418a6a88af0abc14a8a768107155404184171471020e36a86c50bba13f437b837508be027c15b862d0e6e0a8401581ef0a2a144c28b846f07fe0ff404180130b3614bc33386fb0baa25344a8894b0fe61064558845715451bee3a0854103de2ad455383c70aa21cbc24a85e9158d1bde27e84890c5a1cfc38882a100561444289851707fe13fc041817501ce02a2346c10b025918b601585410542091410045558c5a1a3424485548b5f10742d746cd8aa600f411f82108d7b15047054699954e3a14532468d9466104451c462d8c5a12342aa445788ae0f64379467584aa1906027807c8c5f297c7428aa28c5b28d42078a328c4f17cc2dec10b060916ee28985171c6d13f62aa848b09f916be023855707b916b62f4820f1be113f627e8a25082e2b0227ec5130a2e38dc55584071572121427e459987fa14a47a6457f8a22145424284ac8adf11c42aac5110a2a12b227ec6cd0d8a144428984fd09fe14960d486ae8a3b14ac7b644c18a2a145c09e44bb890a0f2a24cc47f1ced11be28a85130a2e0ffc1fe80190a6a11ba22fc5130a2e02742d58404876f122c1bac5130a2e0ffc1fe800d0a520f42183c44711550bd628a85131c7d0bc61a6836a85df00e415fc48d0261083e744860e84170eac35841798cea3ca4178415387c60f840058527079d052e1958202827b01441f1413b89be19147388518820b07dc12f410380b63a62032cf1f1c5a2342024c1c51d0d001e01983c90b32001c18385e9079211c401081ef0a8e040c024832b02f60194177813b020a0a543c787370e7e1cf43a5877d0e321e7c22e8df10c1e18340bb817d0db619c434c87cf0f8e1dc43b58f6b097504ee19585e908e200cc010800d1c0a147439b817d0efa117425a8403090a10445ac41058042040c1838547079211c4024817b065607bc2f48033078e04143c787ad0e6e1cfc39e877d0e321e7c22e845b1be2183c306850b027205e40bb817d0db619c431486990f9a1f3c3c48771093212ec04386fd0086070c2428a0e820b01940108103060e151c1e48471009205ec1958007006e00cc01c800d051204ec08287191be219041428379090a2d1a082c5470e7e16bc1fb8b4a80cb0084081830707920124019800d00ca0abc082813b855e052a082c48516cd0196010854708e205ec19581ef0bd200cc3c787ad0e6e1cfc39e8dcb01f61df438c879f08ba116c6f8860f0c1a142c09c817902ee05f433886db0c52019417a82f3076e0d6c6f381530e3a1d943b587870e061e643178ec109320afc2aa82350143011c1084065890a2cea024c103060e151c00385e9079211c4019803900420034024852301420a84574404982060c1c2a380070bd20f24238803300720084006806500922bb419080a181420812024c00d007200cc003806502060c1c2a385e9079211c4010800f0016012410080a18e6e1df422e84b508062bcc25b80a0809308b40828dcd009104162988303066e01260248ae4820700e4019810107922be40198039090a106457a40c99e6213240b483b080cb0a24155829515de0fdc5734007860e0f24019803900ca001c0808af3081e02862428af4809308bc574400787920c1c03285350b3617a4238803300720084007800b078e001c5718af303de151c04380a10e6e0124291832706420c141818aef15da0dc41bc833715ce2b9414a826f040216843a7820b0df90286297859b078e1df439986f308b6125c1ed845e8093381457c400787920c1c032803301420c1c1e48007063207d42cd85e908e200841e3854702f60124702851d1c8e1cdc39e817901f61df4399879f05ea0bcc22e845b0c1e183433a813d06b6142c34681530c5a3c7438e4049860e151c1e48007063207d42cd85e908e200841e3813b0f1e1eb439b873f0e7a03ec3be87330e321e7c179845b1be2183c306835b019205e436d85511bcd001e10781050a8e0cac0198049020614bc2cd85e908e2001c01083c70f061ed4397845b0c1a18fc064855107b63da4101822d0b2a2daa064c00b0a5e125c1f3806500662d3c20780c8841f0414019804902061d043c7813b854200cc59a410580660194050410383de2c42024c065006601240f780a1820a2c2a024c5430b3617a41e3804901421cca024c0490042150c3a885350066003c39b810315fe2c0c2928b06820b103c2b74103855e1e3a050c02100ca14bc2f484710066002c1e3877d08b6125c1f380a10de60f6c5848b4f0656) (ReplayFast.packedGroup 6 0x2b5a5a6c9eb15e6034456a80f703d62d725a3c07f13c7152c4f14b25936e2bd616c895895e72c9416c82e311e527ae4db82e31205278e5a38ae7063a2dbc294826101ea2b5429386cb13c6174422b80d301f207140f38af300b608ac19b8af493c72aac2e78b4d13c610bc4f54b7d82e60e3a5bdc03715b92dde2da89f096df2b545a38b6f15cd2d4e5a98cca96df2dbc5924b7380b6089a5b7c5cf16dd2bf657e823b161d2dbe5558b61936e2d764e1843513ad189e3138916968f2d1c5734b5b8c5637944bf4b5998e20a3c5cf4b53852231ba5a8c29118e52ae605e874381aa2ae2366c5530d9a1d0c2bd4aff85222bfa5a7c2a905222e32589c52316252d1e5a3887394e6173c4db8b4f085a21ca5a7c43913852d362e78261042e0b1c3c48ac5958a0a4463783f115fd2d1e16c82e5108e173c42c8aef886e216a50cc6cb0d862862563c1cf158e0b3202cc059093e0f9a1bdc37b060909e657781d304f12bbe36b86d50da20764701834c94e729cc4324aeb95d62bba592c90d05aa258a529ca531cfe20da577c5cf0dae1b541f48e3d00262bba575c5cf0dae1b5424f8789002603645754b218bb2175c627432d824218241964b1d89560f32585c04f009a0d32573cae712792c0e26786ac95ef2b7439a4af5871e0eb2579c0f501f210940f387f295e30de438840b9832602e2488c25b12212bbe02c8aeb9d6a38041664ad780fa1b5c36a80131bde2b5c53b49478b62251a573c54b15ab175c56a4ae5890a3ada56ec08f0326030256bc37f1d6909be01b826e95ab17646654ac599962b145884ac98ee220fa50ec00d14391dfe3bf8643199d2aae0f585290a4e030c5554ac786fe026475a4ac587de32da560c10f03b12ae604882cc956b23ac16e8924955703e4553c0d30ba11e963d2806e943313d4356426f8d961b0c10a82c70fb21ab40d483ad01820064047826e8fb30b1c36586d50d861b441d783b502ce067450c87d8946707747544a1994660e3a1fac92505be20f21b9c3f51b310c761b98a1906392a6649f892706c2222a50cca190a9232ac15385d712792a5e24384b29523198c2594a198d961b0c3578a1915212a56315864894330a9c49e82a714312a462a58caa94f3014472c4a5385c2243251cc43d1295286e41e82e711d523c62d888f0943316c44a0431d86e614a436586c3195a28e43578a1b1942333c18e8a53051a0a9463880910506173c4b6896f086e2862529cca114a6333a526c93f11d60d8c4454a398a92332a50dc3730d961b0c3578a1b149a32b450c8cad051a31c429482a501220a0c1648ccb04b60b9451c4a4d86e61b2c36186af1436333c665858b149929de06882cc949b250449f8607124d28e651c897b10d20e7452688ce94730e8c1cf88b9149a212a50dc37319962446335859686e714a42b683731472175450d82a705220a9464b8c690122093c14182c704be244253ac9dd12ee0d844504a6b93be2774303897694730dcc2b68529147232b41528ca1051a093c638809105060b1c12f85d9121929964ee8a5f85b2259252bc2c70ba1294e18e892686e714a41b98a1b054e0a441528c6901220a0c2e78dd90812329a528c0d1149b079c07c4a1b8baa24f21b9ca3906e615b429486cb0daa32b4152828d006e31c43888091143602f4060826101da189407781671e16043c1c54a3f812202f251cc5d912792876009807894371b2c01b8a1d143528ce087830294370e34784816f01810dce1b985d5122208ec49e82a70522316c4998c6892231b2c3618a3314550dce36586c306e6176450d8911146715343574373995a08ec1288c63126631c41468372922324446564a2f805e02f2515c8ef0b6a2482488c911073e23d2512c05107c9286e65688ef047609441b98c629433277c1cf8976854b286415382a5173d28665ca82a9195924ce294852714350dce29485271622013c7508dcd058e28646498c7106e624ca078c1e701e1287e07f82f2943b0b1c22b4a1b858e089c009828294331b2c1c4838b058e285e04c8282941f0b1c14046b583ee1ad22d0c3c50b4109ce7a18272940f1b2c783416583f60592030c02b00c1280629e8cf093ff0c5c6f1417b805605ea4fecbbd1e2d25fe0f08ed08f973d143e545558a8215524a8c02b15291b1601686c4929b14f4548478181b236da0a1c1430f011af601386bc918f08fc5d3489d87363cb23c7c1ef0f1d21ee0e281cf01ed2016402842d100520461d787fd876a059c1c747f3806e39222d6c4770b591f565a08241049e2c3a3e6c4bd08051f1e04882b30096013c3ea87b39d6a09fa2adc5590ab61b62278c4f10f650cce31583328f8b024404682d08f6711843d6c16909911e8e01980788f3b0c7c1918b128f371b4436585ff1ce51e5e3cb83f107d62d423cbcd8707da2d82235c015028211aa3c4c56107c91e1e2208445088621ea3c0c21b06951dee12682531e451dde4e0843913691dd60f380cf03b11dc617289348ecf0fb465a475f8aa608423a8c751062e0c54620475198520cac6ad474f8e9e358c1958c2a8e9f0c5c18a8c508e9b0894119822f14111d162fb83048e6b145c06981d882471cd40918971023a2272091c123023e224239ac87f11720484463472f8b56027427984028e3b178c13085c104551c562e385388e230244142470f8d86)))) (q (q (ReplayFast.packedGroup 6 0x1894719873502d60eca2edc52d10e60c74108828b0546176c592461984de14b418e821105160a8c0db85270c321d1c361852d10e60c74108828b05460a7c0db85290a4e1b5c2e88b2513ae034c2ed81eb0a3e01d407b845705d2384468246198a5a09bc18e821105160a8c0db85270c321d1e2e78747144a152c12f82c71a162684683474784ba0b1c0fe89b68c3308442208b248bb714a40fe845701e907f60fe8b2284df18642ed852d036e21cc18e821105b21d1c13780750b9e2c74577426f8b160a2c151829f0a5609843ec82c70c2a2ebc1378d048e8f1d5c4b080751639176e30c85db04220b64296831d036e21cc5558b210e8e0dac53b80d104c201d42968529126203bc3a187111b922592498c2a105462d423a3c2110a5a0c74150828b054614a43a389309643084416c852d10e606dc12a8af10ead2aae12d87570b9e2aac577c9b5153310dc4e049658dae1b54368834d07060762498cb5108ae342a30cc6190421176e10882d90a5a0c7443981b70a5614a429386c30da224c42c5866d04ce097c30a87d90ba2034c30c896103d6176c07b47d985160a8c14f82c7042a2ebc3ec8d0492630844296831d05160a8c43981b70c32152c12f8aef04be099c16c89610e8e07ac2ed89fc911718ac1ad86488eaf2aac4b0474785b22c942b889648c33113421d8af50b9e26b2108c2111279176e076807500e614b429485270dae1b5436885d104560ba43128dc906920f5e08981d885d3034c5e84211926a2e9c29681b70bb6095412d887300e608b418e844d127607ac10885d90c310846070853b0a4e0aec2e780d114ee0ba451289370eae1d646e58739040200b40158747042217541eb47478dae1b547128b208c3321cc0f58529124a1d1c22b85d719de0af468545db926a14b40db8a990b16354c54c852d036e162c36886c30cda186418e825f10e614a429386d70daa222c493831f06a624c410a85d101a62e340f587470a3e2c8408485da95332f2454c8d5297a3023c049873500b210925e4c9350a5a21cc0db8ba7171a07ac12c85291532175c21b874719ca24dc2e7892508ae0af46814ba7927a21cc5558935171b113449d4b7f890a375423f8c49020236725b7c0270d7a0fbc01f8e1896b303a44374b53828e0d2a5a8c5d917dd1f0e37087c284232e8c1088bd087af2e941088bd287ab005403c421187ae0f5410841fd87e207f25a7c8530872261a5a6cb23058e2c6a577c2c70bb2342a564c6cb0d862a9e1d486b0947b28f439d4873954e21cc5538a730b9e2e5c1728aee8143155c0504aa7927a2b241fa85cf154d2d1e0d4870e95e308541b54aa788a210dc420437b82260dea0fec54b1a1506de18e81b7154e0b8c0fe4aa7954e2432573c15d1dd23bd2553c1b715e6173c218890483fb07f44bb4627969a189a291c52315f60c5459e41b7927a2ad42e781b7126d29d6361851e836f10dc49a418b831606dc0c641b9805a08020aac64b0f7e1c8c0a8c155037205420ddc1bb030d286e14f82a305422f324b4c96906560c546868af11ac925a66298c0f062e1c441bc8c2c9223294c50d893c91ff0f9406c82cc912f2dcc02d85cf0f111dfe4c38853087a263a18ecae714ea23fc18e89110efe25a40398aa704b22a9c2c588970da21d1c0e38eb8954f278c29485270da2097c1638a0f0ba208ac1bc80d30692071c07b496995ce23fc488877f13c629cc163854b04bd1d1e29485271c8a1d1a449cbc91649212644982e5109224ca47fc54b14ea25a43bf807315ce244429485270d861b4456a8aa708ae23fc2a6866d14bd2a9e12f85cf058e0f945a98ba713430fac4db4969863a2dfc53a493385ca219a47fcca1115f0a4463347c782d618923bfc91115ce1dfc57985cf13c624cc3e34857910a23fc1a988f48f8f225c5a382370f8e24323bfc54b0efd1f1e1718905086e27aa3bfc31d15ce244453a8ad50f8e1dfc486824f849e08dc630477f926615345a986c30da219b4553877f0c862d423e3c02f0dae1b54650829118ce1f1c03e48239046212640e835b06c22122411c85712f20d4c41148979e323282449c89712f225a41ad8892912f22bc1b08355112d22be4d08353115d20ce41b883315af10ec41a4a7592222b5c2a5826694e729cc17282d9108d297e53a82d914be223c1b08954969b241421d890a93a7275c46584d313a52bae02b822895af152c5b74aa7921e0b8c4ee49e3969e2d62488c9e312222b5a3a3caa701ed0bb602380e1045a0aec3af87470eb60bb256bc9e315ae2e34293807315ce2bac4fe8ad5136e0fac5a683e510f61b5c02c8735179f07ac5e4c44113ad2bde24283cc95d70c744f18b8d15aa03b40778ad700ea01cc12a8ae70a52149c36b8aeb0ba22c9422b8b5307d62e9c02c8af695d714a429386d70daa173c5638a7715d6076438880911c4a05141bc86c3136e2f24708851e979314a4258866312ee38a45d883eb19962ef62048cbc976332e45ff831919192e9e6358291196d2e5e4db82e510b102e604780b8971b278c56b831d15ce09542938b8c96ff287401780b916fd2e3656a8a73136e173c5c689fd07d628945a64b8d958e2dfe50e86d70daa00bc3b98eee969b2e5c1548cb6968f318c1548b8a94a7294c73f82e5105d2b5e5a3831d13c62b9c57980d10b9e2d34077802f0c82) (q (ReplayFast.packedGroup 6 0x19c2243c5bf0b82170c16b8159036e03d412d8bc718563712235c5c10b861b0c24382610c1607dc10d846b1ce5121e2df85c10b861b440398a25090e097c615822a890f0dac12a8f15028e2d441a6446b88c62f421b9c1eb0dfe21ec066837281970b5c0658f3b09650fd6462842f1191032e097812309660b5c4b885bf03d63c042e1815901960fd4146829f17e90fd660682911875032e58e83f5019618244b7842d12d90dce2e186d70daa1b44739814508d62f52044c08906e60b5c0f389710b7e3c040ac81b71d2a262223ec48708fa1e6a233c78512e90dce2e188c5085a230a065c9bd085a26ba044c71d05ae022479d84cf019613ac25285c302b233c41b989c7085a26ea1b9c1dd02ea170c0ac85b90db6142c05385b515ce10b44df411f823a12e2065c17502b233c406589cb023e272c4bd83b50c3e04bc3048c3c819705646788175076a187c091812f187a181c302408983ba05d42df85c302b206dc36584b30112276c40486db09d239cc05385b50fa22694065846702e613346ec83b50719032e4e0850113a20ff41b940898b86143c3718509036e05644b8871d19e207740ba85bf0b861b2c2dc875109c614643c887930f5633344038e730bce343436f87fb076a1fdc4b7896b0276032c50b86030112259a686c6cb100e39cc2df83611a19201e0fc81fb100e2df44004d0d876a371450b896a99e30e74672c3a312f51c7638e8af512e2258a635c4f91e75256e27a8f3a8edf071c635471d8b8625c438e475189c63cac4ad876f05521cac3a842d792e20b5a4adc3a31e56371c79f42d782b229cc4ad82d717bf170c4cec85b085a21624adc84702b229cc2e1843312b5266e371839d023a2f7a492c11d03ba1b6c30389248ce3170c4ce842d133512e633884db02ba12e2666c4e30dc6134c1548ef499732fd41488c0295eb05644b8844315e932d62d2828092e325c42e285cf136e10b44e149718b9e10c422189ac8c0b18144b84ca78db6329a658c2a305422e1a653c1dd023e18144924a4383ba290a64dc571023a181c0aa4187899e061a35cc6b90945325e30984b299230a446344bc79e322f1a607c2a30516303a646c58d0bbd30ae36881431bee051c3c48b5109452e9e2ac8592956b376c54a47658a460fb42ed4159956a0562315c5310a6a1742199c613143105665d3893c811318ac09b83bb0db607743b287030f323c6c1998159011112e60c384b91ca1249609b862b1249285e17c8389142e0e2a36fc6df023a30aa639c1d301f1290e08e8a4298d7074c07b4c5b8d961b4417c8c5b0699318636d8c6098cf08ac12e4c6183be06ea62dc1cd071d315630986ac9857138c0a74c29806a04b2608c4f70a3d30060fb81fb068d2ffe2d2845697bf13840a746458d961b0c35741bb874219120a7c1dd0a321e543c987210e4e06ec0a7464589c6181c322851897ab3cbc0ec4bd187ca3c525e7c5590b1d2f260138e190d791c562e5871497630e844594baf89ea147a5d3c44312692e962358624971b08541304b5183f617f429c4b4d832a0302590c02f00f91ae623184b28c9707e40fb8a768c8f192c35c8646963b1aac30f47d58c521922126c7d5049a2d02560c95905ae216235dc86305ae2582337c66f086a2412322c7950f261eec3d586450d7639424f2c3a90d5d259604a82828a1f110421789e4836f06dc56085c30b8a25942c4866f0e3a0b5421689048a171b6c1dd88c3136626c44d681dd0a1619c40ae81390c52143a38ec95b085a2562305c0f50e3a182c00580131633079c0604b1392c20b544854785885e11044d6460b81f2033c38e447b89ca04843058aef08f61e143e74aef89ca182c34e426f814e09ba337c90305aa2562106c245045e2c62044c66f041a0222563c47f09452b060db8ab58b8624dc21689348d2f24ec49b8435126904ee36d84df03c61a5c35d813a95573a8474749e384a208e41218c6093430a2c5914989975e278a4b4c04f00f125962ef81b69263186c50c492594861912470c0a7023a23820bcc62b0a1605e2470c5b509d2062c25c869c917b22f4470883d05aa211a470c82f117b22f417082db124922f647582d711e521ce30c85db07de148a3a1c7431d6921064398841117921ce08e811f1311210609088e082f30ee40bc474f88a610ec42046198e9e18644398ccc8a47148c589488f80a21092439c319065632423ecc7230f7e2a520c1c15b03051f0e0b58ac107151e960f387348eaf04dc199475183be0e5c726474786c223d20c1c137023a060a30cc74f1801176e3a88bb0830707740c1814e87eb30441458c04863b098410a836b04cd0bb62b887c285d329cc1fa893c84f32bcc55a893c84df04740c5421191420b6444741fd958e07620dbc52705d2173c296831d036e21cc10882a305160a84137861903fa289412a825b04f22e945f782ed17a509e612a8a7700ea01cc068852d0a521b5c36586d501de02443888e250c4a05ac0ec8279021e0e2c1b589770cc625a20fec5cf01c208b429d854b04c2081c10b82c7169a1e2468581fd004e341c1d9c03f0f4a29ba174c61904de0844296831d036e21cc14f82a3051614a429385d10bb62c9417480d3179e03da174c25b00ea01cc069852d0a52149c36b86cb0d8603bc22b8d051a160fac683854d15ee0ba41f380590d5a) (ReplayFast.packedGroup 6 0x21623ddc7bb12c51f1e4bf86db0fb11ae635c89b68f871cac0c547bb8dc225645ad89568f2b1b84412884b148619223c9c79310bd1c7e38f88628f27257416f89ce8e3f1c7c4eb472d90ce397c4ee4727914229b440e471f85be258235cc2df12b11466008801b0175143e1b586c30dae1b54365855b0da207e42d280910ea614e417c87ab039a1d8a27cc36112d911f61d88c5b06d50dce0058f5a85f71b2c3618c5482831b5c36a82b704ce09841b5833b0a1e0762091c12309f2050417d80891e1a170c03a8373015a20142e186d1174a39ca0a0c12309f20bec0448f3b03d612bc78685c300e60504402847d0d721dbc15b83790a311ae6076816b1d5d0dce30583728a1f0dfc2714141857202b407780ed028113e613a812287af1b6c4ed42758b86118a105c1450d7105ae36b86d5021e0f5a0a8c6cb0d8613e4105412384ea0bec044812302a2079c287816a84eb02240a881db81a6393a0b5c075056e0ae40b5851882a302240ed815102460bc431583df04ea0e9c0f5850f056e146636b86d50ea6138c396450f82461dba0b7c16f0f8d09d636586c30d5e1ac427a862083b70bec091815105e201d404482b9076205ae30586d1056e169413a837903b605aa178c1eb01a603da0edc25506d6061e6e4834c82a305440c1c9d7088226da0a8c18302a227b41b0896d089a25d20a8c1510307227c226889882a30bec4f686e10246017c044818305e20e441d382b70ea6033407b81db088e26d44ba85711192269408e815b02a2055438f86010e4e061c38744eb869209541a644e381321d4a178c6cb0d861abc54b86b083070bec4f6805f05e21b840c142f1889a14244b64183936a25d44ed8c9b119105ae28785d10ac6097a091c2fb011202b4039812302d607340bc81830da20d24137825e83070bec04480ad02d605e40e686d104aa0bc20bcc1fb022618920b5c08905f602b407780ed02820acc09180b500ea1b5c36586d50d8607640bc816b0a3e0dac0a38339095e0e3c27a83b082d70bec03a8089015a048c36b80ed0daa03bc0ec816b02f3041412f8dc90f0905ae36b82fb01da1b5407781d902af12c40a3836a82830ad43e181f90c49048e17d80ed01de022405680b500ea1b5c36586d50d861b442ad8bcf04b6096428781410a5214b428f862502121f0c0ab81d906961c2c0b58e270762371449881231862102461a4157828a0164257842509d6389a0a0c2fb01da03bc04480ad016a027c36b86d50b721b442b68bcf04b60964301852d0c4a1f0c1c8814103b20d2c385815702d60ec438784cf09c6060c4ec89b508861f5c0bc41839b8a077c0c186e30a321e543c987bb0e4e2a540c488c08283050425847c38dae1b2c36a82b50f861d4a403c8c9134a0e6c4ed47fb98060c6464941839b8a25e445188cd134e060c4cc47f781a610923ebc6e313ad1f4618b8c2c8f571b2c159838b0ea51e1602b826e83bf077c0f1887e8ec7095c17847538b4a0a1a3a8c31b04c1180e2a48bce8a17152c5e744e389c625e2230c00d1d450f862b083e087bf149c285405d802e004c005821b1b92017217dc0890d860bec0f58eb315ee147a17dc0890da212c425980f5015a0bec2e380d307be071c21284a308c2100a1efc2fb0b96022407a80ad016612cc258805907be126c0538e910c051ca64ec897506c2227a301c26104ce07dc137801f066e123408c42fb81ea0bec30187218a523a5238ec05b0f1119c613a83b0823f25d44ed88c9113e047c4e842fb811203d42df80ad0166177c2c48671038e1c740f582fb04ba07dc3eb42fb811203d42ef85890ce2071c38e81eb01f2033c12b85bf0b821b441b5834d03f614e417d8eae8e3b1b4436f81f703f60bc412e46df8d7212c20e3c1c718e51ae636886b91ce519c62e185c100aa03e40f584628cdf0adc15c83a5050d182e0fc82b68c07174428786028c0b1564301c56304c1179e6dc8b608a1f1b5c36586d50d86156c5e7850b8a521742284c8c3137631844da44e392ea25cc26988b8890f186c387426f8dae1b2c36a86c304dd11ee2d1840082f3267c4fa8179135511ae047808d03b107f636b86d5058e0b240fe44678dae1b5465a89651c01015602a83e487eb023c5a6432d93422c4216bc5a505050b56562828b0546342c68383ef16450b0e04c81d884df3984115413b85463412065c18f018102260ac89710112084404485c3113210b444d40a7838a3b7a044c08912e209e40448af512e2029c065889302b1032e74e80ca814f02240ac8af512e2029c4ee897714be232c4cd89d6814f029c06582d70d8607ac5d740a795ea022442081590e3a25c42dc89dd12ee297c46589c9073a182405384e704de28cc3948725037e1c843b187bb0ea60544196864700be0a2c2b68261040e0b0a065c08902b22bd416b89710d86277c4ee897714be29ac1cf80cb05aa0fd409d89d687eb079c60842d592ee277c1cf89dd0db627242da847a8197277c1cf89dd0db629ac47088ca811302242e189c5085a26e2044c0890196170c16b8c6b08c5032e16b80890196256c2e181590e3a0b544b883f50cde2c4a231c785138210b44da43f585ae0224065895b096206dc2e1815912e21b2c361846b090e027c1fa880508ce39cc1b0811d073a184c23186ad0d5e1e6c26783ad14660be409b89930882))) (q (ReplayFast.packedGroup 6 0x336c1188c828f87158c44b47bb846a334a3bbce9d01810ac6007801500f904e61588138852b37043bb8dc3052a2efa3dcc03315ed0ac66d782b08f33168c1fe4469999611a45f742b185622e5414b8baa85630abc1584795922e111c48a47898022005c03e475380a21e2216ec903136e0b744ac472d9a860fac69845618ac2107c512414f829e234421888d68a1f1d4c396824b046633aa106c20d0a1d1e4e23f83d08f0b158c52b47779b820a5c6e142b1853a0ac4634476b966a092c642471f8e3e33bc665823316d51c7e38f8b11046a2c6a38fc24b0e3d1d4e58b8b0d046a2d92396ccc5047e317a393c1f9056908364f1820d15f91c7e631823f19951b8e2a38d4c8dab08d476644658466119235ac5eb0c1d143e35a8b330a1e2c0235ac6b51bfe315a35ac24b0466336a324cb3304922c02301c00f1eb9143e1258235162914362f4860e8a132cd45808297163d138e4eb82dd12c1132e0e380a701f21cd402a44b98972204c223881489731104221881688fb171c71387f688d30a546854465807a0f5a230c2c705ad0f5e0138e1904050bee0fd850c8377151410141838376060a149cc8319fa0a5c6a4427593120562109cc7b052e33da0f6c8c3126a0e5c4d141bb9b5a33fc1498c84830733d4696829718f105560c18447088626d20a7c443085a23720a0c4b3158e12c209ccbcd1a0a0a54656401b8022006c060412396ba113454c411f81fe27fa057c4b308ca12c2051c6d70daa169414384e3012a0762020c6490146022408f80af03d216fc020846102460f3a08fc2750c91010604480410147022432480a30b7e02bc09c8461023e182c17d850907a1047e324811f0b861ddc227843d1359048e057808902820ae208fc11f0272022405780a30c9214242df84610c160bec1e8411f8246207409188250246192404480af0146054409c884b10ce07b430585c10b7e1b2c361811d04260e440a08863023e1b8c581814e8283192405781230112162415b8753012a28740a04139811202bc05183a70571047e64b85388147028c08f86490b86226c21c8898823f048c051881c822b01e413040a38146048c41286490b86132a051c0a3037619242e1811506c204e421c896e822b19240dd80a3022a1b6c10983910b86047c303811d02aa15b42ef415582aa191c03480e30f7e1ad43e14213811202bc15c411f92de10e44b641158c92028c2e189c7087226ea051c1bb03ba028c32485c10b7e048c0a8821307ae1b6c28487df109614e4303811d09720454430885f08d2129423e861f023e1e6c17c83b08a133c3432443d7824621a208fc50f023d084e43483a1109506ee0dd86490b8610cc4e241bb8246219a08fc12f0c3e30f2051c1bb113e048c32485c30d961c7c0dd89d907ae25d44ed860703c20d84464811d022a27340f686d70daa24944ca8147031a028c08f847b0136025c0ec41bb824619242e1871f037610f444d41df808e084a0ddc1230c92170c38f81bb087a23120ddc6490b86048c38f8f0503760d8430141bb824619242e1871f1e0a077c28486e30376180e21e896e8a13180c4bd844f0a111c7e4318151104a21a44338c611095010605780408dc31b6c6ee42698ed609a236fca0d056919ce1d084b8899710cc462418d89d2276a08fc9db12ea1b6c30383a1023a047c0c681150e5627343e784cb1ca205cc33989a48d6b13a44dd40af815e177c324468b84ce0cec13042fb89ea24c417d8e728c93192422286b88c93048c432812308862162302c2610c0a13e2314c0910569180e452836112f516e622388648a1b05ac00f44f98dae1b543c28e8d0455128e01789688777042c6144333956630a2105c19d03d904e64dc84f9113102be05785891d2902be09c83330da202bc0a1812301121b5c36a872d0c061ae43eb871d0e4e09741b0806916862c14195831715da2ce408586b5185104e60918bdf027106d6216885a8273048c0a881231096180c39681b506661b4405781430ada022436b86d50e3a1c9c12e81391bee129442e8609024230dc097810b0d6904e642383bb10ca1cb439386e1109616e43c984af0a1a18a409c8a190c921e5443487b909ee181c3cc8d770d1635ca0dac333015e1c7c36f84b082a3212c4338361103902be2ac833302a2082c2e185bf0246022436a86d10f8e02dc05781e91dc613dc0d48195095e0ad40fc8a0d0f5605140da84a300aa3c2a105c1510666048c1054151866615642b6812301121c9c38f87bb02a21f1a3ddc72d0f76210442c47c786e62adc63347bb900a1ae43dd82df0f8d21062218864900b0d6c4028a288e3b00bc03c46df8ab216242df85c31855082e25885590b12170c36f825d143a00bc5128079002e082a36fc5c303ee1c743c286de900b0b7c4ab450f8c0e182443a43338666142c28784b1095e1d8e27b8ee28a1f0dac199850b0b8616fc2c4855901121b5c36a86d10ec6143c0a380551bfa0ad2199c50b02462104199447d90aa21a442e8ca710490cce43f850b0b12095c0918089095e201415a83330a3239ca199c33308f907160e2851e90ff142c09184b11083170c2df85890ab21b443b1837307c920162c4850e8ec70dac0a38f1516a21d8a3ecc5030a3d1b8637088648faf25dc16f89548f8f277c3e389968e3f048c3eb871f089e1ae23ebc1230f0e) (q (ReplayFast.packedGroup 6 0x2e541478c6893530a2c1508baa8d6f07e44fb44eb81a60efc0a3863d09d61cd40bc808f01ed1a760f484f703591a6e34e86b70d35217624d81028fab0e2c1c386f78b52115a32dc7d50dee3cca327c64f0cb61b623e3c1c9039e06b40d780b7075d17e618b85f88107020c74046858d0a1f1a381c9c90e062172173c2e71141207e2258431103d18d61598956895b18d4256498f99e631dc14b8d2092e30d741b189788c6f1bbc2f043478c6e0d1a4b1c167070d244e0f7802b010e3b122abc1ef0a8a1674793820483bf155c0ef47bb8d921aba1cdc2410f7509a61cd8268920f344c6a38317190124162e1842291db03746d948ad8a4e14c42c081709153312c6b083191b512276485882f089e240a09ec10306ee04f23cac7870f29220661d8cad0656360a189c313064e09a2189c881180a0c4c5fc488186220ca464a45f58bea11b22b2c5650c7a3d5a314c905086e2432127c43b12250906120824f0c51219e78884008dc3219c11786e090cf2e8c1228b8a90a70144789483f886a263a415c279122202242c84819903225da173c88505ce207240cc84b05ce23d23dbced303ce076407b80ab1b911ec64228a3912a51e462948a26887b247421e891e8edb265c450835312ed1d7e30886150a711cc64c7844910a51c1648789dd05ce219a381c2e7120d0af6141827f0b520e2a002c291000909b61ba8ecb0c59001615e859f0ebe001413646fd8dfa09141178ce88dfb32f411d8c5c8dc308ec5ce46858f62258c16d88648c5f034c06684008c53090462c823b193d178e37385e284830914120460f8f8a03022ddc5c50081166631482b88b23034416943c987920f32036c6e71d1501ae1c8806b053e0a92035c7b7190a0aac5df406780ce01ac415806d103101ae03580691101019e476883f00ce22322c2cd17062a308a2b7c2770d0a0e3a25fc5a7097e100a28bc0631c3e0ffa28ac04f04b201f225dc54b0975144e25e846c87370c5c193832b184d09a61348315064a355a134cc3d061e30ba0c4c21505a5056e274815b0e4a09a415a415b82b60e6c0c4450784fe035c4b844fd84962dba260c1af1b6206aa186c30d12f10ff60a3863d1bee0d3410a836e87b3079c0d743b9877204dc3824307860e22b421888a8860f10bc18342f5844a280c11c8a4085870c6464341c384fe025416141818b0a162c29c417f8a5e14a42c8417b8a4e0f9a0bbc52f0a52163a099c3c10dde171436c408b8c6e0d22042c65f1cb9020e0c08b7502fe2ed2023c1f3010a1bca021c0431491011622389488087010c2dd8aa908122aea021c1331422010c52e84fc808704cc50885130a2e010c2cc8aa8808704cc50880430a8e3d2455e4043944604cc50884c1154601142b78f4900862af2022ca5d0105010e4e689cf0056080439e879f0e7e1c6439b877d0e96021c1e181ef13f61444283851713960cac37e817b1eaa049c30785f9008e01140218a9d03ba05dc381873103861e443b687690dc23c6c4ff8a93113a0bd40458ab114e2116c1bc83d9135104ce0998aa9076f144c28b83fd07fe14a46fa4133876e2af42a38a230266090c5434133810e0f1428a802b139e07bc10087370de6272c0998a34876f288c1db840b1551145628a8517007a00fc317446f8a8e11bc28649cf95760a8c54349cb820203fc4e544fd89fa091454349cd8bd617a44e5ca9305ea2ac2277c10108ee17a422e44d5910e22c408e88fc88ab05a40f484ef035d06c64028167036206bc01a8eda884f13542138ea708a9271e1e085cd0db127165678ae1062e2b2a0b8ce730bc505b60b8816c92ff00bc4bf49c18a92163a4dfc3b10a0a3cc24dec1730d0e0e2a4d5c859089626da0b6c16d003d13360e784cc934f05cc75849a581a610a204dc09b080502a600680a89343014438e499f80663b224cdc037012602ea4ccc0e100f10eee0d183ba932b0cac2aa42f381fe0cc4179499381de1cd24bfc093003d25ee04680930e911b1612486c48b6f1a442a185b692e7114c21f898492e332d44f087488e2b184430a871492df0efc31b86d880c7027403143e580b60f924b4c5870b0214e231ac6350cd9257637785c30a3e0724214495b9b6a08aa1f2c56907c9206e036806b1035255e1c08ef68be317c416749518a5e14a42ca493f8bee0c022fcc5471e9d17d62fc85f50db124ce19586fa9263035416845f181aa0a122f7c5f10bde1b62492c67d071d18ce3758e168c6318cc318853891c3170c37785e291bb078477c48d78dca1ab2468cb7106322e42465c6e70bc11f1e465890c8f771eec3e38249047a315a466c55b0b1d1ae635c88588faf1f5c42548cb91e60b7c41743e182060b4c2e783e0909f3d0c00f8e83009e0b4a426c57111f90906117824119c511464658451109a10dc427445188a210fc4be48cb969e260a3b8cb97107e1dc44a148c5927e24cc4ee48c192ee0b9442548a58a62015244dc07b0096014421447bb9a3e1eec63b489780720f3243fc5a707f921d627d86b290d31b2c35f85dc90c31b2c35f885b0bb9217e2c385811c55216e2c185891c5506060be8181182d138e271890a8b5b151c2d6429593120a523c2c5a50f091d5e3748bae86b70d6c3ab48478b4a283a2aac0270aa920962a28950902f18f45a948138ad22dca402c3a91dfd1dde01787768f8f) (ReplayFast.packedGroup 6 0xaec1048ce7053e0a8c6c08541048a0a2c68282a1179a0a242ec86cd12c62d2a104c4a305460a7c1458d05051a0b141508bcd01220a241048037163203e2104c2c7058a36042a0824501220f0400d802f009e213c07780fd0fd2044461d8d7d018205d476984c1035e220410486fa8947177c151829f1b020a845e689cb07e2128c5a549cb853e0a8c6c085d9051634141508bcd051228fc0178b591695272648182e110b124ce0808932938f013c590463187820b1c2af858f0c621d724c2c03701791d862ae8760852300dc51f428d930a0a241528291051a0a9c3908c70852326141528289195a0a443908c68938b0fac65249a7851a0a9c63843a3874626ea4c5c3f1160d26164c28987853e0a8c1508e911799261650d82a3053e0a244c2898710122ffc22b8d810bbe0a6c2978b2507e20fac5a58a251af5261e151828b053e34124c2c2890bbe0ba24c0c3371ec125be01e8553151d1c86390845692c700bc51f46958ef608aa085c10b003d161634786951a5d0b0e2c282c2911f012c447492d863e0c8c643427d85ee09f400f4929990e35d46a6491f98fa32042078b8e91c72e6c4718c8083a307440e581ac923b1b0436885e082f302640bc491b821e05222c2c32b0b09084e1098d34922b320467d82971a89236e5e388da8297151c016814a91b73c64690483f821e07621a3c34717e510d6494892d086a24aa2fbc5f7060510de21b88da887710ec48a8437107d245621d8987089a26122fcc02b0bf10c9e1928327184510ee4c1897d0876260244dc0f710f6046479748358b862e9a3bac7751e1d20c62ef8e911003297407a47fd827e04621c4c7fd07111a0e76e8b6484d309a44008bfc899b269444d424f899a1a0c4188915134a093a341c44d086e20d44d2891a899b245c48f8837086a269448e43fb87f61a0c266842a92b7015c02981d88bfb073c71a8d4f0b8e10a208bc1170bfa3d8a022c4310089251e18c8a1e927f204c7b083651bed234604c81d8892312444a38942892316cc5bb43ff88020ffc2d384c8831f03bc076818f03b104b62488e068087010c096411580860452327c0430c9d2336021893e8beb010c2fa47b780861eda332c0430cc9070e02181c2901f010c4e3474580861d12401c043119911ae021846a8bdf010c2f747ff8086256a3fdc04312dd1dd602187748ab7010c2ad45f7808617da3fcc0431e151fa60218e248223010c08847e580863b823e5c0431bdd1ef602187bc8ef7010c730477980861f2a32ac0430ca91d76021875c8db3010c6f4464980863882084c043021118be02186d883b3010c0ec45e5869e1dec1268648831f010c0c785e48aff010c72988090b5602740fc80371c4e1fcc51f8dd90c5e3cc40b981e70ef23c0a1dbc04f04b23a7a021c3b70afe010a3f1c45312351f8639c86f914dd1f7e00c82848fa3157c2c946b58a8e0c5c35a46d5805a1b5229bc66b06dd0ede1db85368e4f002c55f45378826101c5574533879a0f2c0058e088a4713b479c43938ff60cac3e84347970e0cac5cf42df801a01da104c4771b62360a096c02f1c810456017871d003e03bc235407988fe381a00ec4df09ae262a00bccd118ae0a5c66e40118ff2005c0088079100604543ef801d00d21f9200ec01b03f600740088523041204b40d180e71389098e1958c24841307ec4074115822a0b7c3ef81150412098c46842098fc2170c29b41158fc204542e1820904c614da104c1fb03ee1fa439383930cc20d1c10487fe822b04543f481150a5a14cc2c98726822b098c29685330b1e0452131c01703ee0044331865f04c5082627b81f7041114de29b852d119618723f0c7e30fc1203e5808ef3164d1f8e2198445101d1f863f1842d0fc124c66118c13062e2fda468c4f705b61fa2311c5490c45203676981ac901302742d58282900332bc18c8c8a8feb036c00f47ef9bae0f923f3c43f15ad1176080845c819719ec357408f811e032a3eece29134d1eae36886c30cd9120e1d581b2826300e4086848302611d363a68dbe8f33376428b879912611e264688ba08ecf0b1c15b82748e9b0a841518bf285870b0c63a472783ee083411687888d8b00b42fcc5eb0bf118d63b38b0e8b4304d41d843938a5a14cc2ca431387220c4a0fec1fd07250e1e048838685eb1d3417a45638a821b12288c48b1d2504ce288813289f3024431a447d857613dc741446788fa26921c9c5a508cd0e1e3d58bfe83e7092c5e4416183e6168209dc56309f1006e3fa801b027503160b080c485bf13dc3ef82df10150a6e06987488037006c39387ef07261fe200dc1fb03f2006c73c8800851f0a6c5d44115802e07dc008811484c701e4131426b8dd23b1a00dc4f70fea006c13587dd03f20a3c682401b80362002147c1f90fea1f7427b826b070e31a200dc01b051d0e1e1518182803707ec0fc838702ce1fd4144801a851f1f7414787f48fbb20343fa828903f607e41d187dd12c61f9a3fac7270fdd13de3fa84f70c961f7a27bc4f7089e200a27bc4f7101126a60fb81f90fb51fc649283ac8fbb1fbc40683991001182e255836e8a3319ac12e44f783f207dc3fa82cd1e8607243ed864b09ee146430582950fe2112c3ee44f78d8614b4008851f09ee0f4209dc1f9030626a4145813a935307e435bcc9119590a3e0fc86b71352))))) (q (q (q (ReplayFast.packedGroup 6 0x392c171859b05f50be60a280f106320514078828913d6244417c8a76863338e44e481450fb60be60a2874285c70ebc17c83888413004c104424d9946322418c8bfa828b177c07882891222034431881e701ee0a2407889110c62079c1e0819f032602c40a287cb00f9051614480f1122218c405880d1028a0b4c0db83ce828b187414480f1122218c40588091057613dc0f383c101a2067c0c981d91b9213e44ad84ad0dca024414480f1122218c405882bb09ee079c1e080d1033e064c0ec81451b92068c4ad891b05c60d9c12688570c7616ce2d98a2a8c7732843b08c348c3b0a2407889110c62024405882bb09ee079c1e080d1033e064c0ec81451b92068c41581c112b62bac48d85270a5e14c414283a90c3a0b8c43989ea8c6303c431d865110a618c2328c63b01e20a2407a891087fb12c41bc83fc8c770a2431cc091006e030228cc519121518c6144891101a21bfc78185e68bff0db42f9c359178d173637287fa85f7173417d457f8c0630a228cc44712190b8e47a82e312ed12b63bd8228892304243f2445f8d0214e2104c00b04110d4e1a98bc681e3177c0784393895a12ca0f1c1e310390bee15d84f70112172415fc75f0f5505e6354862e82cb18ec31c8538827b303c65c40f181e205e409e825f178e085417d413d82f226240b2813d01e2067c1448a1d12ae0aec27b83c10cae198c2d581b70b92392c1428379093217fa154c6e5057613dc328880f0ebd05e609e80f102f2097c10b871c854b169c3174179851203c409e802f04aa2ae20b2c0f102ca05e412f8bc7042a21220bcc0f10512022409e825505a603643d141658512022409e80f1054904f607883c1033e0a241308267042a04f44c4876702ca230433486630b561d341c08957119a003400c82bf05da0e4c19582a90f1105961308215040e03c41448136827b098410a826701e20f040cf82890ee21d0c1638630826f04dc3b840f181e204f422f825f042a2f1c4fe85d90ed904f6078807300ea034415d84f70782067c14480ef027a17cc3f480910c4a05e422f825f1e4206a47a68edd1e7a15fc29484ab1bae1c440b28123051225b44da89bb0922137c454445f851209542c881b71e9904f607880ef00e601d406882bb09ee0f0414480890b22399c3e28219042a117c3f486250a3205e46e28d530d9a3afc79e813d0ed225dc1f586188ed335ac1518c988d9b0a2404487c51cce03bc068819f076a0eb43bb827b0d9a12c20bcc179107d17ce15d84f7033e0a2453b8e670432085422f86cb036e392c3d585f30c2220423b0c3151aa1146628c8d53136d1d0e70f83e505a91ac605781188cbb1d7c387848507a503c607885cf0186179a078c26704c2085406883c1033e0a2435880f1076a0eb41b5867d0b550bb66588b710552300a172c6510cba18ba09bc289118a0a9c42482e505da3c6c09b88650ed21c8c46e42e590aa0b944cb46fb888e2142366c2bb09ee0f0414281450d6f0dfc0ec46b184c2085413383c1033e399c318c4f906d616ae32b86690c5d164e4bb82d912a9162e7a082e88ad7216c35841cd8396075c07c416f839a05bc0e1420f8d8e1b5c2ee4127841e049a28ac56b0a2a2d222b5c51507da35e228cca55113114561f583f1168913062b58e2a894702443ea827e883b1eac7a0435385f63d046e242fd8dce17740db80891ce618443d542fb8eda0a9c172885506a6212a153c81d05ca2282150c36114c90a7e103822503b237243ff428d8dca1aba0f6c2291da637240ec419f854213040488289033e00bc0f680bc8413005442741ed851a07b41bb819f0542130404882090512034473d874305a606dc2e68753053e164c4f582a7138a32aa153c209051207b414680d105a606dc73d85cd054213040488743033e0a7c2c98ad506ee1b2c17d8753054e270c65b841d197d07b6150819f009e1c74150819f03da177c12c89c683db0a840cf80ef005e07b428a819f009e130414682c5054200bc04882090782006c14484a3054e32ac1f582fd1949128e027802f0782332c1f58cb705fb04f41f28e330fe6375a0f6c19f041226dc1718ad504b2240a0cfc19f05fa07b410482890ee2294c130825d09460a9c58383ed194a152c3b044a384122c441f6854b0ec232da17ec28d033e0a84104828901a239ec0538a5105a60bf40db80891852128c2c58519174d162e106826115aa1352261ce910bbd067e0cf81ed8bbe3a44150419f85423a440cf820909862e5a0cfc28d054208241448a510b56067c0f682a7160e0fb465287f30fdd07b62af8b1107da152c65b803707a2163c2538102833f1304104828d0036067c65685d7136d067e4f58257042a0a24153819f03da328413d88990c62162c52a45ab84122b544db84c3880a0a9c4c58caa880b2c441f88cca8747073c0e481ae833f0e8c4614195833e06540ec42fb8b56101417d84c30b56394c17d8b510715130610489a70d6d059606883c10162059c40287f902ca256c0a2891a8947082460182a717f90bf600d874305a61b2c0db838b05fa392a17dc0910b56394c3ee8404854b1f1451742a184120a9214fc6cb003600bc077807302de0bec1c54209930e0a8c14f82a1179a0a3414482090946034416981b71d29128e14f82a305422f342518d8107d60fc46bd89a11695128e151829f051a) (q (ReplayFast.packedGroup 6 0x8943bd434d878a155a079c1eb01e50d2e0b684c6868b04e445c433f872e22e204dc16d01350c6659f8d6f04963272171c2e31a850bb62f28b4085c72cc41f78d3085c325c4170835f11450b864bc836311210b661de81d885ab10245ed414986720522155c297055e2eb2153cf490cd90a662a082988547122c30f4299804e0a6211fc23f12dd0a6612583b2851f0fc4584428b87d60fb458742818502363c1f88b5485030fac1f68b6a84f716a414042759a3231dc1568d2084b715341e74259973a0a7463741cd80f6288454582af1481032e0658504836f06dc1df816f06fe134a0dbc3bf0502070c2d4833e833f01ec284418d86da04520b2c9bb0732268a0a8cc17065634ba09ecc7919aa34ac6978d25182e154c1f5832b0da904e61ce839f119d04de03d8139026e0aac14c8c64826f01ec147406b80f601ac63c8bb5055e34b208ac07b131d02a60c688c881131514371408188de1ad4688407781de0b52021c02f00ee010a03dc0a90782022408a801100f6067c14489110b8a02042c385810dd6194c3ae81cc81030204044836e81030b640448137022a01fc0408bc7139201a40a840438ee6010a09bc13705c2221209bc115103902a61448089022a22f2044c07b011219ac0548bc700f606dc08a82a7026e0964040814d14b20bb209bc07b0173297412e40a984ea0a240cf807b011204541e080b904ba06dc15382a304b604f434c81a3015212ac13d4089833e0a2409b898904ea022403d828b04ae0b4c06a81d3036e0454008817702ca0a12145c13713120a240448275036e045403d819f178e212410a825d05a628740e9817707ee0d1209bc19f04ea0a24044807b026e095c16782d303a606dc08a81770e2200440b2c54b02ca0daa09bc1b7022a0a240cf8275078202e412e8207042a04da13dc1151b79059613d837902ca0d3213ac1b7022a29ca0dbc2751daa09d403d81b704b20a2a0dbc2751daa09d403d82e304ea0a2403d858d011212c40db863d1dc906de0db828900f61634044811506a506de03d8275036e0b8e12b828b86ee0454435420b8c7a0daa0dbc1b700f6163413a825d042a045410582e3051603a4411420b833e064c25984b1022a082c14480890f8a0f0427c82c509e2076424f8517085621aa108c21104b909d608a807b0b1a2b0414480890bc21bbc22086ba836f0a2405f81158696045418c807b07020a2413a81b707820b644c4819f1e22255c332438184ea0454579434b80f609d408a859684eb09d4319807b04ea3b5471c82d9022a067c1448951063217fc78883fd05090c6616c80f484eb0a2408a82d906321bac07a85e11e220b5c13a43198512022416c811500f603d43b785e1076e1b0418c834b0be508e6121823918bd0c6608a836e836f06dc5d342d99d2201ea16ac0ed02121892108c55f0ffd073610883ae811f00d4047411580f6297408a81cc854713e404884610cc9096e1e08e1f0b9e13e43324115822a030c0aa41cd84b607ac08a81cd014e071c39a8b25053f10b422189c284b704540aa413d85c60a2c0a6813c843b1c3c3ae411580f63a4408a4211877a18bc324845e822b03d4144807b0b1a022431b807b0b1a096412d8bc70962205c6e2407b822a01ec2ef8af2828f1adc0e140b9805e02e450e859b0e3902f60178a1d017904562ef828900f60ba41088115028d084608a821d00ea2a9414f4115822a181c10e802f04221bb457b8f38842301ec592821106310a860558ebe842301ec16c844d12c10456144807b05d20a8c08a807b0422164c15088da85470a8c08a821d00ea0dac1df829f83d6262403d819f05121dbc37f81c312ca0de42948dcf053d0a8e08a8146853f07ac4c481f9043a01ec144876f0dfe226c4b28529093105be2d48380828f27f42ec8318822b04540b78606822b28c416a821d0c0e01cc14f8289033e022425084b1043a181c07680ef005e027c03d836b0f6e051c151870b0229128607787770dd21d5c2358f39095e12840a2460780f629ca2cdc7730f950a7e2cd816f851201ec10e810504be05bc52f828a82df081c11280ed01de00bc0b7845701220a7a2cdc21d01da01cc017819f05122ab41b583b50f6e0b560fc82d510150c6603d889285f71a1c5be42a386320bea145c2a31a060a2c65042a3854622ba021c02f0172010a27bc46b0181134e0ec833f867e18ba265c11d0ce50e061c08280871326ec4b68607137108762ef821c85f3149c74a42d595aa175c2ec828b1a15088e4ad8222843b01ec53980f509a601ec5928a7315e6067c1448593006e2b74130826707120cdc10e8207044a067c14482f905aa249426581e707590be601b828904ce0d940448261066e01ec0cf880909f2115c14d82f90a520f9435383d1091a21ca1c4c07b05120e2214fc52f053d134e03d8b2514e62bcc0cf828904c2099c103822509a6087419b8593076a079c0d184cb1e7a1d92269c28900f62c94579826107133d8439082d48633067c1c882d9063229944b084d312bd0cb63bd87fe86330b6445b42fb833e0e444e98a6485f3081c112833d06ca022431742e3865a0a8c57f4179890a140a0a2c6a302f103c652581c912ca14bc3ff407b81e20be417181451c721714104807b005e2622171c0f105f2051415d84f7033e0a244888e6714ee1b0c36581b70ef2) (ReplayFast.packedGroup 6 0xb2e2fd85f281472784051416b94262334165816a8c671ffc130463184a20914586451b9b76112c223886c897f146c25f46299c3e018c4764627866e284a188c311064a31d2250c33d06d50bae4ad833b09410b3670f83e505d6229416641ab839e07240d5462384c20d943ff461f9902350c1258b308ba3174431740d781ae1fd2011c02308dd17461a985d0838b1afc0e2461d92462482303c01d1321044e0898302849f093c39845918b4e38a203ec07d0a09094e1238253198902162c880848bff38ac35745fb81ce03a456945f3976a0394595456b8dce15aa2e0c09511a1051e4b281468ad720c4008856a8b3705642f0457390b6383a2adc6a10c9d0afe41880110b7e170415f45239a5e34b43478d28853b01ec6108c0b053a2dd2120c24112d9025e04b84028a03184c30d853885b70b6c48144e380d22212266cb4306562bb2260c2fb0a01122600583e686a30d4442b4201947a0802182c8f111dd001e5668007165d0296052848915a109a66b38269060a34ba244cbc504962e4a1d0c42901b63a7a1abc55b0a710d461a8889106ae259a1cdc95b1d3d0dee32c864d0eba17bc31143638a9a37aa189c0d112c90c161908c788563043c182427580f609d2134cd671a31093e22586fa848326ec1d088c2841326e42b989b682e7122479c41678e1e13020b2c40b1b3104f62a38daa82470c4c134407d8342065c0ec406580fa2c84028807f005e019436b84cd078220c409e82dd024608bc314413d80fa2c84028807f005e019436b84cd077e20c4091822f14fa18a473e4123946e019603e8b21009a01fc017818f00fa01fc0778241027a2c840288a5d106200bc03281651e7a1eac091816682cb019403e807f01de090459087cb00fa01fc59088310562082474a852b0cae0d9c1bd8b0a80cb01f403f80ef048204f4590805114ba20c4070802f0c8201941cd8f490f56093a032c07d00fe03bc1208065027b1bb4572851e80cb01f452e806515ca01f459080510a46104c396406580fa2c8452e824100fe03bc3e58f490cae04f405a8e950a56240c03e807f005e190459082b106ce01444188b0b00ca0c140b98466827b09047a4807d1642014452e807f01de1f2c02680ed106200bc320813d0fe610940328902827b18fc1b181930ff23cf409e86b302ca24d2091c12308823c0c271438390620552120c07f1062165c03e8b2100a203bc017864107060dbc120859b15ca147c36184cd0c52059a2cdc07d005e01fc4188b21009a01440a086d1099a179a1c1c07f00fa20c42cb8b21009a014407780e1005e19045728f3d06de0e6c2bb83830a3e1b0c26685fa87070504368824e86f70c141bd83828b231a842ad4587906209e40ac8590885f06740c981d886530ca45fb4237885e252a087c10f046d15d636986c70cd9144e18489268a1314242ba42d98f9a14d428941138226043c16c83008aef17cc63b8c150656348a1aec97906ba23dc2b9898286bb15dc42642a5854a100a192c32506b913c614a837900d50d7618a8d0e86a30d741a88894873b1b94336407d89e2214c0198f4d079a2bdc23f807d00fe3c44294804b10ce161c20142a58b460a92183c3cd15ee100c23f84c880cb10ec18380650b3604741ce8bf68bf723f421888f88be724b45fb832118450ca61948c868bcb1dfc4b986fa89e329742c084f1006601f4320807f0096223c37f85e50c4d08260ac820904f100262a080088b37166c64142e185c222143a3890e82a3054463c45e58dfa102c37040a3884a108c78181c903a6028a1cec235073a337a2cdcc1f0656352a08dc11b1261164e20b840917b1161e43d8efb085116062c38581177d161e20b8409176d16062058d38889b11344da45098aee14244ee45758a12243225fc4bf0c5d155e283829482cf3c44158884f05b902660b380988a4735241f58d34886f018c4de89e080cb019446a843711cd10f6419843d10661f9c3f145179c960b4a284c5750ae2243a0b0c5eb02c113c6418807e89cf307c64183151a2909f60fc827c89cb1d34494439f80f62452109c07b04250a4e03d8292827304e41cf429987de0a62078c2c501e1134e4d48860830701ec0c142eb897a1f4a118c07b05d508be118822e86fb17ec1be43fb8b8e0fea265c6e90a4512f6325801088db12f4240852908060064295846c86a7081c1a94427878a244a0d8c3a903610e561ca842682b301ec0ac439d86560e7460f43f587ea139447444af89ba0fd446f44a181be076224fc07b17ee30841578b7485b7216416d895888bf0774265441d883a276a226c4e109be23621a4c34918023722215c899023a230a143c2b708560a1a1c1c383056910ae15b8379057110764ba83a1119102be75784b1015e3c521fece9104cd0fde1d38286846f044c0ec4231844a08c411b8a40845f08bc11240a991ca02a2136c55104d90fd627384e913e50ede748820e81330264143423984722cc466c82331901090e1218cc48767137c27088ce820b163408286e7041e3cd4456841d0f7a1d7a161ce5914f23aaa08dc11b05850e7e5d8894082d705ac17f422f94fa08bc522437d86fa0c021cec235180d08e611c8b17045e2c321ccc37d0e890c2e2f4810106150e5e2f78a628703217c32f8e6a86170c2c3c7437f87d62d5a1b1c03707e90d7e3f883b486a7))) (q (ReplayFast.packedGroup 6 0x1d5a057c5a90505023e27484d711a500d6748816b002a00d42bf80ab011e006c0e3823b02563ada01ac01502d600d405a868d056a05cc13080a706d62e341c3843705360f940574173825e00d434680a7018605cc35f838b141a14a470e416b802a068c0a3c48d025d04e62ae8140802b03d47488014823f07ac7524045888610b44a5401d8ca624ea00ac0f5002a007474e80b503ce029c0e38a510e6a011417c8622808b20c40228261095e10ea08bc17b079d007600a81e714a20074065c2f90945007600e801503ce03e452880a704c202d4058833705ee168200ec01503ce294413080b5003a0d943198e94803b00540d480b104c207dc0f380f91e5e029c52881c7016a1cd4418836b075e0c6c19e87fd01961bc402281fd095e0bec00e839f124d032e28f87930d7e14a40a38810815b1bdc1464015802a045c1b280cb015a180c78781c7014e09844188037018213dc04881eb1caa0bfc091811f1ec209bc4d2843a823f00dc322860e822f032c056801504c2029c18d836b1cb6048c19f811e8197032c08b8015015a0eb433e85ab04c21b940fb83650c0609647b185c90a5614c208bc0cb002a02b41d6867d014e2494048826108c216aa065c261014e02b41b583370c720d7a056c0ad002a045c37281390d66121406541398dca0d94053826103d6030c323832d0a5e19f436f411784c207dc0e380a71d660dac18d821b042a396c75787fd0d6204e41f040ad84c2005441882b3074e02b431380c31cce173c2f340ad802a0acc1308eb3015a0d9432b811710623a5457282cd079a121c4d285e6822f029c0f583e1018604ec0a240ad84c207dc0e380a7002a3acc1b5821b067a3abc3fe86b104c208540e380a7106207ac1f08735028a0f7c3c94015822e00540568f0f0c0605ac1b2866906060bfc2fb8681014e0b1c1c6416b8ea202b208bc0ad002a098418d866903c2260419b8a1302d6195c08b8831056a09dc1c285d108ce3cc4242850483c30ad41308217066e0b1c13888cc82d7029c0f584ab0186147c0b585030d0e0cb200ac3b5015a098419b837d022e029c418831b0cd216ac1a9864703c2260413780151ec618ac2338469090a26fa0f0c2b31062387c2f34161925e10c449541398c7614a436f40ad815a05840f08139023f0cbc091822d0be6343c5958c171a5e047c63c41e180360984053821b1d5e1ff423f8eb682c305840568123006e03040488183124d05860568eb305120dac3348ae51e72048c11b863f079a11c40f0841d08820902056c83101c202b41da83b10512029c15983710ade098417d838f1c4e07dc10d86bf0d960a6c75787fd10ba11fc2818f3902c102b61da8289014e0acc056826106d60ec4334865706e20bec1c782a50d96181c14d8f61098207ac25587d8898320c407084c102c302a40b0843a8ca7111c49e464783d6030c25141fd82de07f4317437f8c8e0fc41bf46479b220fb45b6463b89020f420a9c533094a054a319c52716f61ffa303c6cb09f2399a057c1f706d6086c0574259875a3c3c1da867d0d29058630c825902c1168609189268b0b1754118420989c208222b8c8310bcd142634985851a9913fe6a286911a8d059e3568e6d02cd032e06584fe808b01ec02244a3814e18ca101c2030a12240a1aec5710c8d0c662bb835c8423084413342f78036060c79784a305ee2812124c2490631154603182b6868b1e14317413982720d1211bc63b046d0d161a2892688d33cc42d042ab9ade2cfc1f78d6884b3150429f853d199d02260448c850a7a320a11bc8bf09c226420b0c161046d0826347894e82c3181c104855109fa323c6368cc902c232ea11bccc51b4e0c5c6af42099ab232cc18b8d8c840708b42848208837711a412c82ab08d104f610181bb02790116022823712a507866bf8ca918721b146aa41bf837e07844314641906e16c441c427784ee0ad2199c1a30665070e0e681c2837f078c44f40eb837e03aa187c30f182506260ac818905d1137e3368b36868b33941a244af8636046a0f2c4df095d078e0f281e2864b305c1928c788bef19042fb44c189820ec2303cb0d16d20c5c59d401d803a181a26ec82709be20a2268c4d713a112be26889d4803b0074268898c84a7094c43b84d710f90fd625784dd07e918ee26f84e91175164e354865284a7137c26888788493094c5b28249161908ee3ba8726800b08ec002451786e618ea25ec4130b250e6625e851685931afc1cc40f1839e03c20fdc5a50591042e0fd810a8d6b004441888148cbb004441887ea8a6314c432e41ed83ee07b2357c3bf0f6d0e0600d8380831f00d40c743998d960e6221fc7b10e9e210c21f8948825704ac094801e8d5303a40738ada8d1f136445a45b9889216e219fc96b067e249a2f9c07b124d0b261648964884b1094223844910891096421844b12a5108e21184250d8617ca339c749084a172c1f3466d86562c02163c36504c20b1c137465995d2307c1f78c18823f009408f451b8f0e146a329cb3101ca2eea328cd3d183a11dc6a3464d966e2cc42398b2e8c97066c0c887ca87ab003c1ea4649815a01da320c3bd05fd18ee0088ab312fd0dde429875306ee01021f1c26106dd0f863748f38859b3d8470f82cc81b30f8406c80dd07c50b3616683e50a4e23fa2fdc8c309b226ca2f9c1c90a3d) (q (ReplayFast.packedGroup 6 0xcac2a185e908ee3dc42774241882e0b52073c0e71555061e1e38186812b075c04a41e38dde37820dfc1e3037d07fe36782c88317188c1334185877e0baa0aec54906f50216353808482b7079c150415587220c42059c0b31366062c0aa82af113220c44db807b126a0b7415c809f016a230c0ee815d0bf625b421581850e4a1e2c21889ad08ce07fc0ad82c113760fcc73441ff823e01cc06980410ac212a4339415b83fe0ad2059c2af0316055403d893504d60ae405a896d0856226446181dd0166027c41889b7137609042d8815b134626f43468c3a83170e0c1574155855e20c44db807b126a055405a818b088e26d20c5c831059a26da0aac2af113220c44db807b126a230c0ee815513760e9c4b689a30856111c4da818b0d5613d427689af025e26cc1ca805f1362182425489b883170f841574155918613a41578831136e1b7434488c3072216c44b6842b03162bbc34d89af071212ac0aa418b855e20c44db87cf0e56111c0c589b5013e0b3617882b3886226b2157c2af0d720b6c2dd82b30c6e26d2159c44910b10abe35c8c8d05b50a3e2ef8f0d0b0614e2145c8691062004437386ad0c2605c213bc63505160a3a104c36b171a0dba0ffc2c10996018a0fbcab506b507d615c83f7056d017e0fa81ff00be297474881f701ea1e1a0ffc05f14ba2bec60282090a960f2c1e7800b03ee07fc01f8c410aba0f9c253858e8413017c52e8afb0a9607dc11682330fa230220ffc05f14ba2bec7488b8901ca3014014806f0e121ce44128c5283eb017c2a583cf001a002c6028e9117120f2c52e8afb03ee07d462981ff045a209439b86f5094a12ac7a8858f02ee1044620854f188a00fc50541ff80be152c1e581f70956165a0fac05f0a960f3c00583cb03ea31042ae8e1a83eb017c52e83ed15f5017e02f8b8918a62b942098c4c80bf314c0fa805f0f722bea02fcc2301d231440ff8b8918a61754128805f03ee28ec10483f1122e00541fe420983ee0fc443741ff882e314a0fbc5df09862e2462984bb03eb106462641f3845a01920dcc71d156e012c0268194826f06cc09b41a5841222ca011c9071a7a2eec6a38b31004632020ccc1b31165063e2478a91025e3a74561418783ea291a0a6c5230a1213fa092c1a50d65042603d88e317760abc6a24107891a3b72073c0d1042d025604a827681bf02540fd80af0ca9036606c8f0280ef00541b74061802a099a010c82d11f6114c47e40098bd2199a002c03714cd000e2f481010e2e1e7c28681250c1a1b6c0a6865a800332540308ce106fa358c11a855300022cf401383f100110006002837d1ac600041f583448003359464a807700562f0c0168c2f00020084002801100c233841be8d630aa608d42a08a9b0ba615ec3d086f51b96000c15d8ec91ab616bc1ee8d5d0836024c4cd80df0bfa0664248407780c233841be8d630aa6325411a8008800b0184670837d1ac6154c64a8235000a356c1f5800900ee0df46b180051ab60fac4188c95153600b40158c2f178603bc0768d1700ca04242ec837100e61ad4757407786fa01dc6b1400586fa358c002803300ef2cf41f88076800b32540308ce106fa358c11a85411536039c1f88b3d1a2e01ec6b28005037220946178bc305de041c0c7400586fa358c07383f1167a214c64a806104be359468b85d919c2154c11a85410e6e1ce43a58dcb0df2001420485791a02357431f81f9013a0dac2b2818681cf0184670837d1ac6154c64a82351baa30bc01680099a2e01ec004837480ef3254070806119c20df46b18b3d007a0e140f9406186fa358c68b80610baa3592030cc9506fa358c68b807b00ee356c1c58b3d0066013c4cc806080ef016c03080e11a2e039c0748bc30e3a2cf2030c38d167a01941be8d631a2e35942ea838d167a3254122807b03ee2a6c2ef838f1aba01dc6ad83eb00c20e1c1b8886f178619246174077871a2cf412a837d1ac6345c6b285d5009e3254122854100f607dc54d856907ce37dc7b082cd0576027411887590e7218b40ff81b917860c2461782b300ee1a621c7c4091ac90e361be8d6307e22a6c02f838d06fa099c00a8d631a2e35942ea85df10dd0e3664a837d1ac6345c03d84fd1ab61af439d875b048a204c15d85851ac90df6748837c8717150412586bd07de1f821c3c5410fc206e21c2c07b1a2d0df66b2841717850dc603d85d912850d164cf8d5a8653161c45e43278dce24420a8c151064e0ca20edc5e703b6146a038c37100e21534245834486e30eac15c83ab10ea3ada1afc6450bc50d6674e84b2830318440c043578d821eea1a9c6a50d3e17bc1ab4345816e0f42196ce0709f60cb219fc4fb1c0d0cb61d586b30a92387479e8482860b217c434430380ce2ca2100c54504010bee33e8aa685f30ba408d42f787960f34293848880bb0dac02e836e858f097c032427792ae07ec3174271845a01941764137826e020c459426f8d66255c46b42598b9e375c03182d0847705642c541278bd603fc09342379c62005210dc06501e9085e03280f8842b0a5427887df05fd07f61df835883c3006c2ff417b856e19c42cc4173906220ba06fc04b01bd05ae04788d8828f3454593824b18e9032e2d98304806b0cf41a24015806a19ac07a8035002a079c1b28a51019500560a38014806b00d407a412b83d6) (ReplayFast.packedGroup 6 0x7ec18980af001e002400b825d01be05da00bc83101a20a2400281fb06260334057800f0012074c0788257002e022c0bb401781a20a240028313019a03c413f80cf006e09f2004c0030011003e144800501a2202403d80a10512001418985290a5e0344066827f03f203b406981d3039e003c1e98055006e0a04797848d08fe0ab408c83790a29003e03d801701a203b414480051012003c59a84091659005e2a285411a91003e0018289000a0c4c297807b01da034406681c9039e005c01f800f007a3374073803504ce062c18d82bc801f001400b8027019a034407680cf05120094070806f001e1c1a01fc0ed055a009c14483130a5e01ec06880cd0392073c07085d3047e0a6401f82bd1a4a3354073898104cd00fe0688289101201ec01a840919ad00d600183130a5e034406680af01a607240e7883101ce03c41338061031600d200bc003019a034407680cf0512001401283130a5e02bc13f807b01a607244188d49055a34ac1bc8017007e00f46998cdb07d2039c0788df7127e018401ac0350d4e1e42012c22d037a083200bcd1501c20f5c2738317034604bc24a8d4a801f1bd41448005062614bc068880900f6034c01b800f1a721c0402a8d34801f0a24068880900f6033415684130812030469b81a91a4d001603d80ed01a603440e480e1033e0014007829307e2005c07388130a5e084c01f8025004e092c14c806f0ba61c1c37a87011c5234e2012c005002e0724073852f00f6034c0668c850812100463e401781da067c007829307e200140c1807b10620384106801703e2154c05c8c8518ca174c29e8a010b3e1fb432e823f0f4200dc3998f2f004a2fdc1dd810d18ea17b463f40b9807a154c07080270a8201bc23287070e1a372c3d388c70afa0cbc31f83550319003e001800501da067c03d80d301a203340e481cf106203841cd8017007a0b0c10983ed001e0284013823300de1c1c37a85af19f20a5c69c40a1990a102463e401780f6005a007c0030b22100423d80098cca05fa002ce91000603b479e80608007075c0e58009000a000c07b86d71eca15c43a4897b1c1a3a52002c6c7039621c2001c6d700061b1c2f08225040e075c0028261133e10a46de40058dae000c36385e1044a081c0ea86d30a96297412e866b0272163a001c00f0006089410383c10d0a0edc19486d70d8e177415c8a5900121b3c1de86c7090a122c002400f83ae072c10b400980060f04004800f0d0a019475b8e30801f381c11282071dba0982004ce07041d00160e886ad0761000e1128a41000608d40fe8a888007000c5468f490012001431f80b914fa089410383e2800b18fc6ea8a2d1482000c5468a9f14f60c541e0848b14ce001400681cd05463b640fa8926801337545168a41017229f40018a8d153e29ec18a80090cc225e2004c225017229f40018a8d040e3d243318261121d000e5208dd5145a00b411285470656000c5448553046a1e3439e879f00122a0c5308a7b0bd602843068479150a2b9454581cd069a003c54040a19baa28b431f8009150608945208003151208d4195802d0f1a1ce437c80b914fa081c1df836d04c2090453f894d151500261128a4100062a2411a8dd5145a0cac016878d0e7e1c6439b877d0bd211dc237845d1be21a2425a84db02ea05e4542400394823754516832b0a8e00b405c8a7d044a15b40fe8aa10296282439b873d1b961df43cf80a114f6298454185e9020211dc237800908b63d5436d800303ee077a050ca411baa28b40fe814b0e7a1e7c39f87190e6e1df407d8dcb044a02e453e8aa1141200f42b6832b0a8e00b44fc80ff0bd6251c1178a8308ee11bc0c3845d1e9637c40048f550db6057c00181dd04d6031c050422f844a02e453e8aa1141200f45208dd5145a07f40a587370a960cac2a3802d077a0f0423f8a5b07a228840e6800b084e3d4c5408a7f13c20f0c0238a6883fb297417a40b9949e08f454480b9151a0d3c52c8a2d059a18fc1128a41045e151c0a587370e7a03ec3cf8009150629841798a7a817308f4544865f047a2a241a78225040e02e40fe423d877a0efc11e8a7b06d208f453d8755145a29845418a8d0a7e190c19180090f6a1d042b18a40847b08f46e8856d069e2a342ba8643061908f611283310ada0d3c36386d3145a08f41538f490cea2a3211eca2d044a08f42b6834f040e0efc132888314110b361958a4082fb30fc0be8bd281cb03945df42c982fa2d9a05dc11f01750b0630e891884d70ee43e0888a83c315ac2c4835303c1091e13582471e9a2ba2123c26b045a0b0460f8bf71c5e091c73a866b182909ae2a58bf704d6307a160cbf704d708b4125806515d1090624c85271eb106ee20b8b9d0482104c5f481bb17c6003e236848107a2003400782d8837706ec2888bf083770b045c2802d08262fa42a28241065609ac23b84b500c606ec3c7873f0e7a0b2438c879f1be20cd428642c18826124c5f442058a8a1e0c3be87410f5e0b0410242c98e7a1e7c19585e90f9212145f442418812090205fc0bb0b3202fa160c5b50a190a86572803b977a15140f78241082210342ce83c517d200dc1508eb71baa11c423f848b16fe31246ce8da7005a1e3c13585e90e6e0fe4399877d0de6116c01d849707b6045c6c442a180f6350a120c2411d6e104c2428d9684d7)))) (q (q (ReplayFast.packedGroup 6 0x10a00cc02106ca1b94017852b0602015c294805300da01c432b8dd5045a006c74e808b0cf6051401a82550106006403382d08033046c37286890e22394c1378029003204c402f8023123e04f439e879f01022f042078d3a810701ec721843e80cf073c0e481d3024a06b202bc05300da375409180ac80a701c401086e5005e0d946ea801b047602240458f410272020c13d82f90a4e019c02982610f460134025809480a708ac02b8053012b072c14a892681130084322870f0342065c3dc86048107006c03880210dca00bc1b28dd501163d0409c827b05f2249c74a829480cf01c46ea818301e1010e08d80ac807f08640ef40358e1e0b3c16980d504dd00be33e89e4804b0134778402180e200840588025006a066c0d3870f005e0a541b3836f0b9a1b940a3833b012900be0108035034e1c3c0128065016201c400d8011007e11c4094836706de173431f86e5005e07fc0338911166e2c0459385f9159900fe0108035034e1c3c0128071003600fc4888327010500fe03889390042019401a81a700e200fc00d8066806b00941b78071004202c4035801b00223a7414683050849009601080b100e2006c012806b0c8a0d5c01a80d10cee19f42de8512806b0c9c1348926804b008405880710036069c01280350dca0c9c5268d211a3a10645d9403580423a742468a590725009601081a71cda02c446d82e114b20e72010c021004a1b9c3728596804b0094010803500861ab4044807b0aee02b600d80a59d3a093a044c01b00220c1474882e111b5010e19f8020806b14dc010c02500861b9c372802104060a4a010c0210112064c0ce80710752009402186e700f6006c74e8a050e221e042978535014a074416280dd006a10f2052c11b012206740708037058a05e2044c043004a1b94272849f13fa19d41b788da8087010c0628089015a009403d802100e21c3c35680f70129010e03280c50112010c056802500420ea4038801b1d3a068435180e7038632d40e9813f0b9a06dc08c80a481cf01b43ca40c580860a5401240898086009401083a900e200d4044884705290226056803501120cf4138408980e200841d48025015a010c01a80c500f6039c00d868902ea0514068829501120424272849f0cf20a1423c82df0052049a062c3430232034414a80191dad010e00d8025004206a405680710752031407c86ad00f6039c0214125821a2612021c4f90086067c40d896c81f3009403d80ad003600841d481a9018a03de47a80e782360cdc2bb40c5872200d438786ad0bba19ec27c82cf105e24044868909018a23ca056c0ad0d96009401080710e1e06840d48197033200d447a807b02360a542d28214815b009403d8021075204e42ee80e70cf203dc05640958d9205bc04a82d281ef009407b836706a2236a07bc07100420ea4012807b0236006c74e819d03261c440c58e1f0bc9039e01083a9004a01ec09c86ad01a206840cb80ad0ace061c11440ad806a046c47a402580e2006c01283270b362442017c3050ff500960128071003623ac033824700ca137a012c071124d0086010806b10ea01c400d8e9d01e224441af838109650086010864500e2006c3e2898480430d5c038801b1d3a22f407b872702a2249c0c18a3f0122115c056802f01ce05fc012802081ef01c400d88bd00d603c60a8892681c300d447a40b18346049200dc1e710623a7407b820701a6085c07c84b90036064c0d4807301a602ac05881e70c4a03840788673026a083200dc07301a602ac05881e7003637540b180e107b219cc279820d9c4e119c2978f56840f3a742b840f781ee034c2b840a585c200044258927014a23d2102c5e9040a116a002c06503ce00120fec2ff0a3a0c020fdc41708122f5a0fbc5bb0bc1001607a800501f106660c3819882fb05f46c5405f8ca207dc60d847300bd04f63c6813c815f08640574167802209844cf8166809f013c3d1413188fe04c2000c24d03f6017c18a800083f70c5c13141f995f20b2456f41e19652347c1f78d1a828f07844ab4127824e051a0fbc65108ea11e46a041f18fae02cc30c83eb0bb500fe01f8b3082430c740f888190e060b9c090805e83e30c7440c87050c121c0a001c0030f490186001806080ef000c03b41b9800606e20f6c0030c95078600185c08087000c0214015800600520efc00304390776001821083b3000c25f407d800601f20ebc0030ab507560018396810b000c0424195800606520aec00302b9074600182b0839b000c152410f8006043a0adc00302b5072e001842e828b000c0a241bd800613da0ccc0030959063600182e48317000c11141878006256a0bcc00303d9057e001864e8273000c4664131800617d2097c0031325046600187448223000c401410d800611aa07fc0030bdd03ee001873481e3000c08840eb80061f2a073c0030f7903860018e3281bf000c36c40d1800618ba067c00303b1033600188310022383c3de8500818f26742228433135903064a28361111902e6190805e815f17c41cc40a180061992045c0030b55020e29b85dc80df000c2c1883100221b9c3de81e080ab01ac0418198807f133c59b864d08f204c45744035845a019410640278b863c0c1d040178ba623ba007c1590ee2399c059400980d21c8c38980eb11b90016001828901da03440668831000a) (q (ReplayFast.packedGroup 6 0xddc0548d3c80cf001c242847f00dd00a62a5855d1ba6017c00584a71ea1001e2888eb707960f341e48533112e381c76e80290a4e14ec005800d00b20f9c24e849b00d601b4003806700df105c2098be080db105c5cc406780da019c2e9841717ce2e044ca873b0e721ea437c857b0a4201bc03d8bb880df08042db81fb0d122f2c20f842103b201f2036c41717c5001e0dd824b048a001a035c3c91c0e3b741e6800b0796149c1f3849b1d6e06ec1f88067882e2b6202fc5950046163a02bc037017d015640f88ab08662082029cf030145013e2a5850b1d36163a026c8890b62221a025cd71005e3282021cc350826105c6198ae516f1008603d8021106224f4010883104f2019403d8447018624ea010c0211221006602180190999010e582879d15c5006e1b9804d003500fe0bd83b500a900e607480e4805f00b40174035973e2e1c5f98029005e2f92018ccbf188600be0a5873f0e321cdc3be832b08de13bc26d8df0804729647488e0700f212ec2888dd3001a008c503891d106200442b985890b1a00bc37781330ec607dc2f085bf0f360a1c16b83b5026d00be418886a8047281c41880110ae629740f18023005e00c43d681e509a2276a018c0a907663cc440380c9059500be12987ad004b137427084e910f9008e0f185931062218c2208858804301ec41e89350872113c49b81e31275006e02581ca80330c7c05c401786360f8a004c00900e2006400d8e9d00420ea4012871b004600bc03282ed00620b8400b843d022a390c28340318022075c38a843c805f0194176806d0bc632d415f82e1022a23aa012c0190012021401040238022244404282fc80430064004871b00e2006c008802102b2244419382fd0702122c0ea40218032002438d806500e2006c01082e104ea0c0a00bcd2105da347c2ef80168043002403280190e36197c17686110dca006c008861502e23a743ca40099d3a006400d81bf004a008430b802f006200e401189d710c6276444f87290c0226d401a835d013e00243df4039804600fa01ac03900d63714258863d006900fe00d85b8807301ac46d84b1041600d635386a101a100c60118e9d00e20072017c07100f6008c00d8e9d0849008e01288ca8043009400c80210dce3d040ea85e280430d6401180350062009403880190036004437286150c220bec01786a10cf238ac0d980af05d200e41b28139004100e6008867903021854715825f04ce087c38e402f803200940af40238046003475d8018804700940388019003600e414a81830d4e1a8401180d1145e00ba01cc039004a01c400c82850cf2057c76c4039806200940388019100a3b3c1d482fb036213c404886e51db20a0c0218eeb1b8a09d201ac035031e006201ac019004a006c50a80111de2099c12e855f02ba2702018c02500321a7c0af802500321a9427d80ff0a9a1882017c26704c206342504025805e00940388019003615647038159002214042d18580805f00bc01285590032152436586c30da200c430b80cd022100c600c80250a920f4a017c019025a009600c801b002200942e585c70a023a74548802e804b009400d802f84be013c1334025805e2b240388019003600440188f37196a186c14580251d3a0a5421f40319d260062017c3630031009600c8db10d96006400d8e650326067401285c9055200bc18e40259cca06740c9801b00620984012813a8063006c7328193033a00be075871c804b0984345810d0309008e06f81d48043249c1928155061e2fda00cc0710046008400d80250062069c00c802f05d1006601a80250062069c00c8268806300d400d802300620ba400c8576806b006c01880a4805f19141ab802e806300640108105004a13ec1ac4025804a006400d80230022008438786b31cda00d474e82e90aee093a012c025003600fc02940258d6600e4018819b0322006c008802507aa035a012c025019d00e60108019007200346e9826680731acc73680230032008401c819b0322015c0ee810b0691015e0cd819103da050c0ee403f8042006c00886e70ae61c3c2ee40238046008401f84d31c1d00fe038801b1d3a00fc1d48e431b7900fe35980238442008c6eb8056804713cc3978e1f0f310066011801907520eac721803f00af006c029ce9d1b79010e0e48af105a5008e00d803f00320eac1d480231d3a10942ab8dbc807f247400c83a90756008c6ea80210036004474e803502b21c3c2e185c509f632d414a84350236189c76e8e0704c100d60a285730bc50066010864506ae0064017c06f06bd006600d80231baa0ae403581ab0032008401780f0804700d404680230756006c4c240358046006474e81570395008e00c801b00221acc01a8091004606541b583391b920cec40280b70f65008e359803510ea008c00c8dd50042006c74e8291065a02dc01f804302460c6c0dc826080871f5c23e83d5024100fe0a8824e806b191401180191baa008400d82b503060dac0788ec305d100be0c4836a80471b9c010801b0022008c2b9885b0a49008e373835f168e177200cc66b0dca00bc01083650036195c03880530032008c27d81fd006a015c0ac8144806b1b94017802106ca006c32b80530032008c27d81fd00da375402140238dca004401f81668033014c036807100421b9401783651baa14ac180801902b2) (ReplayFast.packedGroup 6 0x1c059800b0c521e6425e80030816365c6c2826d1975000e5f58001800e00dc74880031dba11fc74a852b0a5a000400b801500321ee429480050fee006c221843112f9006e41889768033000c3dc8e950a5a3b7423f8037000e14a40008005002e0194039834b0fee20c4083825b1d22046c2ed861908c6053c2ec83eb005e04ac4f389f1114e117c4f7401780022adc001401580ca03bc07680730226043c78a86251d5e04340148341058d001628b8e2700ca0014039816c8003130c0ba80031d2a14b42948edd08fe11c43dc8107006e096c7488007002a01941168163000a389c000801700610006001803704b6041c00a80ef01da3a5429680ab00ca18940878019000e1ee476e847f02c6001423380b500f6118c0b08045005e03040004019800e000c00a87b91dba11fc74a852d00ca058c00284670ae2000c00a80ed1d2a14b4032803700e61abc017836a802f104c2038d38802b000c74a852b0a521ee401b8a1d017a00543d183d500360ad401a81e901d6026453a884e802b01fc001cdd500063a4400f8267005a00bc170803b00122b941768015006e096c0038eb708e211fc00b8903009a19040f080690032206201dc0031d220bb4133803704b600ea016c0031d220bb4133803704b600b401dc1731baa240c176826711ea138c00c402d802a266c57280031d22007c1768267005e00dc12d8eb708e211fc24682e10086005c26a803b0baa0c6200fce910082005600a800307fa20c474882ed0a31005600a80031d220bb401b825b00c200bc08f8831000e375474a8eb715ca14a4238847f1c5200b400b80cb016a007c4588921122e13a4155402d80c20b8200fc5b105820a8200bc01f1ad900560f587571d6d000e00b8003005e00dc12d807680072b940168017006e096c001867b11ae01da001c003005a00dc12d8017002a3a4400380a7000a11fc01e83f50c3e18c41218682807b20c428c40058992131c3658093134a0ffa001c02d006e096c00b8015016a05a40e3800500061a5a016c03704b6005c00a802d005e0dba016c007002e119c2314017805a005c74a85290a5600d6008828f0a3500c660e8d471a86320469e853f1265005e01b802f15ee005a017c4ab1d6d005e016803704b63a44003803106663adc238847f1d2a14a4295822d00220a3c104801703e2046c4b6879704ee0dfc32c802f05c500c602b81e9002200dc0038dd5074606bc02e8ed2805b3adc3058e91008100a678781490379007e61a804b1aed002e00584d902d5002e04789e8800f007c0058e950a4e016429685291d6e2b9401b80290a22177c003805100de267c0778a2501da056c07d81bd02da0a24035805b0e1e02a2003c01f0052001c288802d00623c94122876a80631444014801f0bbe146c0308518805b177c6658b11080a321428d8ad504a2018448b401f82a6002c74a85271d6e12941f380db002601bc02c852915ca00dc6ea80bb039607a422a851f1c4e01b2005c067000e007c57b8485001600341e583c90a66149c1f3849d005a2f942058d95083e0762016c511000e019c014801f090a1ee457b800d07920f2c2948dd5188e368c6d08b631986265439d875b04962f9469f80e3005a00c415d85d9046100c614181f50cde1412016cbe516c634fc071807b1b46330c19582b7005900ae22280b2803f019c003803d003e00aa014c0291c0d00ae20a8be4803f0f242468471000e144401e801f00de019c01481030e3e105401a401f879200a42468471007a019c0038511003e00c40158bef15be092c01a402b882a00f200fc3c9094a125c014848d08e200f400385111e9a00cc0288065133e14b403c802b003e00c620a8b9e805710545f9401f845a00bc2f48c4f170e00ac02387370efa116c22c80fd096a12dc00f8031013a0a7415b81a4808f18b4610403d80ce001c2888beb198e36a46cf83c90bd211c42468029189636941958101007a125c22d87830e8215540a581f316cd00f608083c7198e00ac0f7810300de33b42878b67007a052c39b877d008e1bcc2778d09010e12d40318d9880cf126c23f82f680b7001c2888da9198e3b74083824100de11c46258d9f092e0c2a016c02100c220ea003c0070052016c01680418bbe146a016c04100ce001c242848d08e214440388497082e104c5cd8b8317da0404016832b040901e60f3880c80e3010403780f480b7010400384a502a6016c06980f300df3d342938f5680b7001c25281030052267c1308007090a1294014806f02a6010406c86850826105c5dd404180ce001c0148485091a144401b8e950a4e016420985df008212940a981031eae045c06c8261023e036c1b9868502ea072c6408d47183a05342d64041800e00a42ef84131d2a149c2968529006e1214246847f0a22016c204804080b7146c0328519014e08e430f824900b6204c0e087c3004238ec3fe82728083146c231805900c201447ab806b025e026c25385cf008234da037c8e102a501b6361874880d701640288f57144a129428d812f01360a6a033c0070052121423f851100ce01ac0368413198101b62ef806d0bae104c6ce8b5f048a0fc4074891700c221ba036c4131a7901ae74a852700b214b42948037090a11fc288805100ca3d5c51284a5094e267c076812f01de13ac0ad816d0136096414d8f610e1e))) (q (ReplayFast.packedGroup 4 0x1fdc4d286d10d861b2c00585cb0b8e3c0c001848d09161eac0068049046e132428c84030026089c38f84130a1d003600080331e9a0194356852d10f601cc03c803f060d002e52e8dd30092003426481cc80131dbc0a04005890a001c0028f390d86269414f82b3136d00164d584451081000e242848d091600040038003000a002434e85fd10f612f421184510016101c20a8bdc801712f40b2834680130014001807b03b60072002c5df00061d8c004848d090a00040d980070a96374c0118463004220d421483a50f8d000e2428001000e000c52e854b10020014011800b08c6227441a80270472232c22684450049002e001800500460004400854b090a001c2558ebd12ba39d40e48ddf055e00ac0da40058006374c006800110022974242848d08fe001c28d84ab02ee0014201804f097a053c0be81f900720fb442c40059e62002a001c48508fe000400380031e62177c002800b8016003c78182f100a60adc174400f853e376415b800e8017131c0e284c4800b11fc2428f3100f60004003801d08c6014c15b40038bbe000c03d8001000e0074231851b0aa21fda001c485091a122c000800700061ba409587570392177c38786ad085221fc0a78055097a11441a3811d082a312a001c5df0002000c2228443053e0bc443240038002) (q (ReplayFast.packedGroup 2 0x3d403a8003079900167038003800620c40638003090a11fc00385c312ba10a40e7800507f619fc2ef81cf09921b240e988310022001c4b48140800b001c00185c30852241404b852f0a52169c00280a100bd00162ef80038006001428d4003800a118c00389a50da20004004800108fe1214003800508c6) (ReplayFast.packedGroup 1 0xc2218000800700142228002800b00144db40038006001600285de8003112c000885880072194000c0010436))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22508 : (runProg 6 (evenMask 217) (s22508,get4 s22508 0) p22508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h40 h76 h82 h88 h90 h96 h98 h100 h102 h104 h108 h118
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s22508 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4470 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z887,Z5960,Z887,Z887⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7050 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,Z2965⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z4921 u76 76),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1071,(R Z6370 u88 88),Z1071,Z1071⟩,⟨(R u98 Z2167 98),(R (R Z7211 u82 82) u88 88),(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z415 1),(R (R Z5247 u32 32) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1283 u90 90),(R (R Z6750 u82 82) u88 88),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2398 u102 102),Z7422,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3328⟩,⟨⟨Z691,(R (R Z5547 u90 90) u100 100),Z691,Z691⟩,⟨Z1482,Z6895,Z1482,Z1482⟩,⟨Z2678,(R Z7730 u118 118),Z2678,Z2678⟩,Z3704⟩⟩,⟨⟨⟨Z35,(R Z4748 u76 76),Z35,Z35⟩,⟨Z960,(R Z6046 u88 88),Z960,Z960⟩,⟨Z2016,(R (R Z7093 u88 88) u118 118),Z2016,Z2016⟩,(R Z3015 u90 90)⟩,⟨⟨(R u38 Z256 38),(R (R (R Z5009 u32 32) u76 76) u96 96),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1088,Z6586,Z1088,Z1088⟩,⟨(R u108 Z2225 108),(R (R Z7236 u82 82) u118 118),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3210⟩,⟨⟨Z475,Z5311,Z475,Z475⟩,⟨Z1303,Z6789,Z1303,Z1303⟩,⟨(R u49 Z2514 49),(R (R Z7510 u88 88) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3434⟩,⟨⟨Z713,Z5650,Z713,Z713⟩,⟨Z1519,(R Z6916 u82 82),Z1519,Z1519⟩,⟨(R u49 Z2719 49),(R Z7840 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4791,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z981,(R (R Z6178 u82 82) u88 88),Z981,Z981⟩,⟨(R u40 (R u38 Z2041 38) 40),Z7144,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,Z3073⟩,⟨⟨(R Z298 u102 102),(R (R Z5116 u32 32) u96 96),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1153,(R Z6704 u118 118),Z1153,Z1153⟩,⟨Z2330,(R Z7279 u82 82),Z2330,Z2330⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z5372 u32 32) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,Z6826,Z1381,Z1381⟩,⟨(R u49 Z2545 49),(R Z7556 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u15 Z738 15),(R (R Z5728 u32 32) u96 96),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6958 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2837 127),Z3864⟩⟩,⟨⟨⟨Z146,(R (R Z4854 u32 32) u96 96),Z146,Z146⟩,⟨(R (R Z1019 u82 82) u88 88),Z6282,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2110,(R Z7185 u82 82),Z2110,Z2110⟩,Z3112⟩,⟨⟨Z353,Z5175,Z353,Z353⟩,⟨Z1194,Z6730,Z1194,Z1194⟩,⟨(R u38 Z2363 38),Z7331,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u15 Z634 15),(R (R Z5460 u32 32) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1410,Z6871,Z1410,Z1410⟩,⟨(R u113 Z2632 113),(R Z7628 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3561⟩,⟨⟨(R u15 Z763 15),(R Z5764 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7023,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),(R Z4010 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4538 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z5974 u88 88),Z922,Z922⟩,⟨(R u40 (R u38 Z1927 38) 40),Z7067,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,Z2981⟩,⟨⟨(R u1 Z206 1),(R Z4936 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1076,(R Z6390 u88 88),Z1076,Z1076⟩,⟨(R u108 Z2175 108),(R Z7215 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3177⟩,⟨⟨(R u65 Z437 65),(R (R Z5263 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1289,(R Z6755 u82 82),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7484 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3352⟩,⟨⟨Z695,(R Z5569 u90 90),Z695,Z695⟩,⟨Z1495,Z6900,Z1495,Z1495⟩,⟨Z2686,Z7791,Z2686,Z2686⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,Z6106,Z967,Z967⟩,⟨(R Z2028 u104 104),Z7098,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3024 63)⟩,⟨⟨Z268,(R Z5032 u76 76),Z268,Z268⟩,⟨Z1092,Z6616,Z1092,Z1092⟩,⟨(R u108 Z2274 108),(R Z7244 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3219⟩,⟨⟨Z492,(R (R Z5330 u90 90) u100 100),Z492,Z492⟩,⟨Z1307,(R Z6794 u88 88),Z1307,Z1307⟩,⟨(R u113 Z2526 113),(R Z7518 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3454⟩,⟨⟨Z717,Z5683,Z717,Z717⟩,⟨Z1536,(R Z6932 u88 88),Z1536,Z1536⟩,⟨(R u113 Z2744 113),(R Z7851 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3813⟩⟩,⟨⟨⟨Z113,(R Z4813 u90 90),Z113,Z113⟩,⟨Z985,(R Z6220 u82 82),Z985,Z985⟩,⟨(R u40 (R u38 Z2045 38) 40),Z7167,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u15 Z317 15),(R (R Z5144 u32 32) u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1171,Z6713,Z1171,Z1171⟩,⟨Z2344,(R Z7289 u82 82),Z2344,Z2344⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z562 u76 76),Z5393,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1390,Z6836,Z1390,Z1390⟩,⟨(R u113 Z2569 113),(R (R Z7564 u88 88) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3506⟩,⟨⟨(R u79 Z744 79),(R (R Z5735 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u98 Z1758 98),Z6981,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u127 Z2847 127),Z3874⟩⟩,⟨⟨⟨Z159,(R (R Z4858 u32 32) u96 96),Z159,Z159⟩,⟨Z1023,(R Z6294 u88 88),Z1023,Z1023⟩,⟨Z2121,(R Z7191 u82 82),Z2121,Z2121⟩,(R u108 Z3116 108)⟩,⟨⟨(R u40 Z372 40),Z5189,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R Z1203 u32 32),(R Z6734 u88 88),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u38 Z2368 38),Z7374,(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z648 79),(R Z5518 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6880,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z7656,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3578⟩,⟨⟨(R u79 Z788 79),(R Z5782 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1817 u97 97),Z7031,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u49 Z2920 49),(R (R Z4210 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4561 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z6016,Z940,Z940⟩,⟨(R u38 Z1934 38),Z7081,(R u38 Z1934 38),(R u38 Z1934 38)⟩,Z2992⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1080,Z6434,Z1080,Z1080⟩,⟨(R u98 Z2179 98),(R Z7224 u82 82),(R u98 Z2179 98),(R u98 Z2179 98)⟩,Z3195⟩,⟨⟨(R u65 Z447 65),(R (R Z5267 u32 32) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1294,(R (R Z6762 u82 82) u118 118),Z1294,Z1294⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7495 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3378⟩,⟨⟨Z703,(R Z5583 u90 90),Z703,Z703⟩,⟨Z1500,(R Z6904 u82 82),Z1500,Z1500⟩,⟨Z2695,Z7795,Z2695,Z2695⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4774 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z972,Z6118,Z972,Z972⟩,⟨(R u40 (R u38 Z2033 38) 40),Z7110,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,(R u127 Z3045 127)⟩,⟨⟨Z284,Z5070,Z284,Z284⟩,⟨Z1096,Z6660,Z1096,Z1096⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z7257 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R Z3227 u118 118)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5341 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1343,(R Z6802 u88 88),Z1343,Z1343⟩,⟨(R u113 Z2531 113),(R Z7535 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3462⟩,⟨⟨Z721,(R (R (R Z5711 u32 32) u96 96) u100 100),Z721,Z721⟩,⟨(R (R Z1549 u90 90) u96 96),Z6945,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,(R u38 Z2767 38),Z3847⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4822 u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R Z6227 u82 82) u118 118),Z989,Z989⟩,⟨(R u40 Z2049 40),Z7171,(R u40 Z2049 40),(R u40 Z2049 40)⟩,Z3101⟩,⟨⟨(R u79 Z334 79),(R Z5149 u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),Z6719,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2350 38),(R Z7293 u88 88),(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z589 u44 44),Z5409,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1396,Z6850,Z1396,Z1396⟩,⟨(R u49 Z2597 49),(R Z7576 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3525⟩,⟨⟨(R u79 Z749 79),(R (R Z5743 u32 32) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7006,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,Z2855,Z3879⟩⟩,⟨⟨⟨Z167,Z4879,Z167,Z167⟩,⟨Z1051,Z6336,Z1051,Z1051⟩,⟨Z2136,(R (R Z7200 u82 82) u118 118),Z2136,Z2136⟩,(R u63 Z3127 63)⟩,⟨⟨(R Z400 u88 88),Z5207,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1236,Z6739,Z1236,Z1236⟩,⟨Z2381,(R Z7397 u118 118),Z2381,Z2381⟩,(R Z3316 u96 96)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z5535 u32 32) u90 90) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R Z6884 u82 82),Z1447,Z1447⟩,⟨Z2664,(R Z7683 u118 118),Z2664,Z2664⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5787 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1837 40),Z7035,(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u113 Z2943 113),Z4302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4735 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,Z6026,Z950,Z950⟩,⟨(R u38 Z1944 38),(R Z7086 u88 88),(R u38 Z1944 38),(R u38 Z1944 38)⟩,Z3005⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1084,(R Z6444 u118 118),Z1084,Z1084⟩,⟨(R Z2214 u44 44),(R Z7229 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3201⟩,⟨⟨Z455,(R Z5276 u100 100),Z455,Z455⟩,⟨Z1298,Z6776,Z1298,Z1298⟩,⟨(R Z2477 u44 44),(R Z7501 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3418⟩,⟨⟨Z708,(R (R Z5606 u32 32) u96 96),Z708,Z708⟩,⟨Z1509,(R Z6911 u82 82),Z1509,Z1509⟩,⟨(R Z2699 u100 100),(R Z7813 u118 118),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3765⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4783,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z976,(R Z6164 u118 118),Z976,Z976⟩,⟨(R u40 Z2037 40),Z7124,(R u40 Z2037 40),(R u40 Z2037 40)⟩,(R u127 Z3057 127)⟩,⟨⟨Z294,(R (R (R Z5104 u32 32) u90 90) u96 96),Z294,Z294⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z6692,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2318,(R Z7264 u82 82),Z2318,Z2318⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z519 15),(R (R Z5366 u32 32) u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1370,Z6806,Z1370,Z1370⟩,⟨(R u113 (R Z2540 u97 97) 113),(R (R Z7544 u88 88) u118 118),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,Z3489⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5715 u32 32) u96 96) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6953 u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2806,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4849 u32 32) u96 96) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1006,Z6242,Z1006,Z1006⟩,⟨Z2104,(R Z7176 u82 82),Z2104,Z2104⟩,Z3108⟩,⟨⟨(R u79 Z343 79),(R Z5156 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1186,Z6725,Z1186,Z1186⟩,⟨(R u38 Z2357 38),(R Z7316 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5454 u32 32) u96 96) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1403,Z6859,Z1403,Z1403⟩,⟨(R u113 Z2621 113),Z7601,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3546⟩,⟨⟨(R u79 Z757 79),(R (R Z5748 u32 32) u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1783,Z7012,Z1783,Z1783⟩,(R u40 Z2878 40),Z3884⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4897,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,Z6346,Z1063,Z1063⟩,⟨Z2155,(R (R Z7204 u82 82) u88 88),Z2155,Z2155⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z5227 u90 90),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1274,(R Z6746 u118 118),Z1274,Z1274⟩,⟨Z2390,(R Z7403 u88 88),Z2390,Z2390⟩,Z3320⟩,⟨⟨Z682,(R (R (R Z5540 u32 32) u90 90) u96 96),Z682,Z682⟩,⟨Z1478,Z6889,Z1478,Z1478⟩,⟨Z2669,Z7702,Z2669,Z2669⟩,Z3649⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5899 u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1880 38),(R Z7040 u82 82),(R u38 Z1880 38),(R u38 Z1880 38)⟩,(R u113 Z2955 113),(R (R (R Z4378 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4514 u32 32) u96 96) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z888,(R Z5962 u82 82),Z888,Z888⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z7051 u82 82) u118 118),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,Z2976⟩,⟨⟨Z194,(R Z4924 u76 76),Z194,Z194⟩,⟨Z1072,(R Z6378 u88 88),Z1072,Z1072⟩,⟨(R u98 Z2171 98),(R (R Z7212 u82 82) u88 88),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5258 u32 32) u96 96) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1285 u90 90),(R Z6751 u82 82),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2399 u102 102),(R Z7432 u118 118),(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3342⟩,⟨⟨Z692,(R (R Z5548 u90 90) u100 100),Z692,Z692⟩,⟨Z1490,Z6897,Z1490,Z1490⟩,⟨Z2680,(R Z7732 u118 118),Z2680,Z2680⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4749 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z964,Z6088,Z964,Z964⟩,⟨(R Z2024 u104 104),(R Z7094 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R Z3016 u90 90)⟩,⟨⟨(R u38 Z262 38),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1089,Z6588,Z1089,Z1089⟩,⟨Z2241,(R Z7237 u82 82),Z2241,Z2241⟩,Z3213⟩,⟨⟨Z478,Z5312,Z478,Z478⟩,⟨Z1304,(R Z6791 u118 118),Z1304,Z1304⟩,⟨(R u49 Z2515 49),(R Z7511 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3437⟩,⟨⟨Z714,(R (R (R Z5653 u32 32) u96 96) u100 100),Z714,Z714⟩,⟨Z1520,Z6929,Z1520,Z1520⟩,⟨(R u113 Z2738 113),(R Z7842 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4795,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,(R Z6182 u82 82),Z982,Z982⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z7150 u118 118),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,Z3086⟩,⟨⟨(R Z299 u102 102),(R (R (R Z5138 u32 32) u96 96) u100 100),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1155,Z6706,Z1155,Z1155⟩,⟨Z2339,(R (R Z7281 u82 82) u118 118),Z2339,Z2339⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z555 79),(R Z5379 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,Z6828,Z1382,Z1382⟩,⟨(R u49 Z2546 49),(R Z7561 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u15 Z741 15),(R (R Z5729 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6970,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z2840 127),Z3866⟩⟩,⟨⟨⟨Z149,(R (R Z4855 u32 32) u96 96),Z149,Z149⟩,⟨(R Z1020 u82 82),(R Z6286 u118 118),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2112,(R (R Z7186 u82 82) u118 118),Z2112,Z2112⟩,(R u108 Z3113 108)⟩,⟨⟨Z365,Z5177,Z365,Z365⟩,⟨Z1195,(R Z6731 u82 82),Z1195,Z1195⟩,⟨Z2364,Z7340,Z2364,Z2364⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z645 79),(R (R Z5461 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1414,(R Z6872 u118 118),Z1414,Z1414⟩,⟨(R u113 Z2633 113),Z7631,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3566⟩,⟨⟨(R u15 Z765 15),(R Z5765 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1813 u97 97) u100 100),Z7024,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R (R Z2910 u88 88) u104 104),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4542 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,Z5978,Z927,Z927⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z7068 u88 88),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,Z2984⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4941 u32 32) u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1077,(R (R Z6394 u88 88) u118 118),Z1077,Z1077⟩,⟨(R u108 (R u98 Z2176 98) 108),(R Z7216 u82 82),(R u108 (R u98 Z2176 98) 108),(R u108 (R u98 Z2176 98) 108)⟩,Z3185⟩,⟨⟨(R u65 Z440 65),(R (R Z5264 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,(R Z6756 u82 82),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7486 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3357⟩,⟨⟨Z696,(R Z5577 u90 90),Z696,Z696⟩,⟨Z1496,(R Z6901 u82 82),Z1496,Z1496⟩,⟨Z2688,(R Z7792 u118 118),Z2688,Z2688⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4768,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z6110,Z969,Z969⟩,⟨Z2029,Z7104,Z2029,Z2029⟩,(R u63 Z3025 63)⟩,⟨⟨Z275,(R Z5033 u76 76),Z275,Z275⟩,⟨Z1093,Z6620,Z1093,Z1093⟩,⟨(R u108 Z2280 108),(R Z7245 u82 82),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3222⟩,⟨⟨Z503,(R Z5332 u90 90),Z503,Z503⟩,⟨Z1308,(R Z6795 u88 88),Z1308,Z1308⟩,⟨(R u113 Z2527 113),(R Z7519 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩,⟨⟨Z718,Z5702,Z718,Z718⟩,⟨Z1546,Z6935,Z1546,Z1546⟩,⟨(R u113 Z2745 113),(R Z7852 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4815 u32 32) u90 90) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,(R Z6222 u82 82),Z986,Z986⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z7168 u118 118),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,(R Z3097 u44 44)⟩,⟨⟨(R u15 Z320 15),(R (R Z5145 u32 32) u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1174,(R Z6714 u82 82),Z1174,Z1174⟩,⟨Z2345,(R (R Z7290 u82 82) u118 118),Z2345,Z2345⟩,(R u127 Z3254 127)⟩,⟨⟨Z567,Z5394,Z567,Z567⟩,⟨Z1392,(R Z6837 u118 118),Z1392,Z1392⟩,⟨(R u113 (R u98 Z2570 98) 113),(R Z7565 u88 88),(R u113 (R u98 Z2570 98) 113),(R u113 (R u98 Z2570 98) 113)⟩,Z3517⟩,⟨⟨(R u79 Z745 79),(R (R Z5737 u32 32) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z6986,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R u127 Z2849 127),Z3875⟩⟩,⟨⟨⟨Z160,(R Z4860 u100 100),Z160,Z160⟩,⟨Z1025,(R Z6296 u88 88),Z1025,Z1025⟩,⟨Z2125,(R Z7193 u82 82),Z2125,Z2125⟩,(R u108 Z3117 108)⟩,⟨⟨Z374,(R (R Z5197 u32 32) u96 96),Z374,Z374⟩,⟨Z1205,Z6735,Z1205,Z1205⟩,⟨Z2375,Z7392,Z2375,Z2375⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5521 u32 32) u90 90) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6881 u118 118),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2645,(R Z7658 u118 118),Z2645,Z2645⟩,Z3589⟩,⟨⟨(R u79 Z793 79),(R Z5783 u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u40 Z1824 40),(R Z7032 u118 118),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R u49 Z2921 49),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4574 u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z6018,Z941,Z941⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z7082 u88 88),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,Z2997⟩,⟨⟨(R u65 Z227 65),(R (R Z4976 u76 76) u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1081,Z6436,Z1081,Z1081⟩,⟨(R u98 Z2180 98),(R (R Z7225 u82 82) u118 118),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z3196⟩,⟨⟨(R u65 Z449 65),(R Z5269 u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1295,(R Z6763 u82 82),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7497 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3397⟩,⟨⟨Z705,(R (R (R Z5598 u32 32) u96 96) u100 100),Z705,Z705⟩,⟨Z1505,(R Z6905 u82 82),Z1505,Z1505⟩,⟨(R Z2696 u100 100),(R Z7796 u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3759⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4776,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z973,Z6140,Z973,Z973⟩,⟨(R u40 (R u38 Z2034 38) 40),Z7114,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,(R u127 Z3049 127)⟩,⟨⟨Z285,(R (R Z5077 u32 32) u96 96),Z285,Z285⟩,⟨Z1110,Z6662,Z1110,Z1110⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z7261 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R Z3228 u118 118)⟩,⟨⟨(R Z510 u90 90),(R (R Z5352 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1364,(R Z6803 u88 88),Z1364,Z1364⟩,⟨(R u113 Z2533 113),(R Z7536 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3465⟩,⟨⟨Z722,(R (R (R Z5712 u32 32) u96 96) u100 100),Z722,Z722⟩,⟨(R Z1551 u90 90),(R Z6947 u88 88),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u38 Z2769 38),Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4823 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z990,(R (R Z6228 u82 82) u118 118),Z990,Z990⟩,⟨(R u40 Z2050 40),(R Z7172 u118 118),(R u40 Z2050 40),(R u40 Z2050 40)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u79 Z335 79),(R Z5152 u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),Z6720,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2352,(R Z7308 u88 88),Z2352,Z2352⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z590 u44 44),Z5412,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1397,Z6852,Z1397,Z1397⟩,⟨(R u49 Z2598 49),Z7577,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3536⟩,⟨⟨(R u79 Z751 79),(R (R Z5744 u32 32) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R Z7007 u118 118),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u40 Z2871 40),Z3880⟩⟩,⟨⟨⟨Z173,Z4880,Z173,Z173⟩,⟨Z1052,Z6338,Z1052,Z1052⟩,⟨Z2142,(R Z7201 u82 82),Z2142,Z2142⟩,(R u63 Z3128 63)⟩,⟨⟨(R Z401 u104 104),(R (R Z5211 u32 32) u96 96),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1259,Z6740,Z1259,Z1259⟩,⟨Z2384,(R Z7399 u88 88),Z2384,Z2384⟩,Z3317⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5537 u32 32) u90 90) u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,Z6886,Z1452,Z1452⟩,⟨Z2665,Z7684,Z2665,Z2665⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5849,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z7036 u118 118),Z1871,Z1871⟩,(R u113 Z2947 113),Z4303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4737 u76 76) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z951,Z6028,Z951,Z951⟩,⟨Z1977,(R Z7089 u88 88),Z1977,Z1977⟩,Z3008⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5004 u32 32) u76 76) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1085,Z6446,Z1085,Z1085⟩,⟨(R u108 Z2217 108),(R Z7230 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3202⟩,⟨⟨Z459,Z5288,Z459,Z459⟩,⟨Z1299,(R Z6777 u118 118),Z1299,Z1299⟩,⟨(R u108 Z2492 108),(R Z7503 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3420⟩,⟨⟨Z709,(R Z5613 u100 100),Z709,Z709⟩,⟨Z1510,(R Z6913 u82 82),Z1510,Z1510⟩,⟨Z2700,(R Z7815 u118 118),Z2700,Z2700⟩,Z3769⟩⟩,⟨⟨⟨Z88,(R Z4785 u90 90),Z88,Z88⟩,⟨Z977,Z6166,Z977,Z977⟩,⟨(R u40 Z2038 40),(R Z7126 u118 118),(R u40 Z2038 40),(R u40 Z2038 40)⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z295 u102 102),(R Z5111 u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R Z6696 u118 118),Z1129,Z1129⟩,⟨Z2319,(R Z7268 u82 82),Z2319,Z2319⟩,(R u63 Z3237 63)⟩,⟨⟨(R u15 Z530 15),(R (R Z5369 u32 32) u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1375,Z6814,Z1375,Z1375⟩,⟨Z2541,(R Z7545 u88 88),Z2541,Z2541⟩,Z3491⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5716 u32 32) u96 96) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6955 u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2815 63),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4851 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1016,Z6246,Z1016,Z1016⟩,⟨Z2107,(R Z7177 u82 82),Z2107,Z2107⟩,(R u108 Z3109 108)⟩,⟨⟨(R u79 Z344 79),Z5168,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1188,Z6727,Z1188,Z1188⟩,⟨Z2358,(R Z7317 u88 88),Z2358,Z2358⟩,(R u63 Z3265 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z5456 u32 32) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1404,(R Z6861 u118 118),Z1404,Z1404⟩,⟨(R u113 Z2622 113),Z7604,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3547⟩,⟨⟨Z758,(R (R Z5749 u32 32) u96 96),Z758,Z758⟩,⟨Z1785,Z7013,Z1785,Z1785⟩,(R (R Z2906 u104 104) u118 118),Z3885⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4898,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1064,(R Z6350 u88 88),Z1064,Z1064⟩,⟨(R (R Z2162 u34 34) u44 44),(R (R Z7206 u82 82) u88 88),(R (R Z2162 u34 34) u44 44),(R (R Z2162 u34 34) u44 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5231 u90 90),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1277,Z6747,Z1277,Z1277⟩,⟨Z2393,(R Z7407 u88 88),Z2393,Z2393⟩,Z3324⟩,⟨⟨Z688,(R (R (R Z5541 u32 32) u90 90) u96 96),Z688,Z688⟩,⟨Z1479,Z6890,Z1479,Z1479⟩,⟨Z2670,(R Z7703 u118 118),Z2670,Z2670⟩,Z3651⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5938,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,(R Z7041 u82 82),Z1911,Z1911⟩,(R u113 Z2956 113),(R (R (R Z4379 u32 32) u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4522 u32 32) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z889,Z5966,Z889,Z889⟩,⟨(R Z1923 u97 97),(R Z7052 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2977⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4926 u32 32) u76 76) u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1074,(R Z6386 u88 88),Z1074,Z1074⟩,⟨(R u108 (R u98 Z2173 98) 108),(R (R (R Z7213 u82 82) u88 88) u118 118),(R u108 (R u98 Z2173 98) 108),(R u108 (R u98 Z2173 98) 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z426 1),(R (R Z5260 u32 32) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1286 u90 90),(R Z6752 u82 82),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2400 u102 102),(R Z7442 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3345⟩,⟨⟨Z693,(R Z5562 u90 90),Z693,Z693⟩,⟨Z1491,Z6898,Z1491,Z1491⟩,⟨Z2682,Z7772,Z2682,Z2682⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4757 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z965,Z6092,Z965,Z965⟩,⟨(R Z2025 u104 104),Z7095,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R Z3017 u90 90)⟩,⟨⟨(R u38 Z263 38),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1090,(R Z6594 u118 118),Z1090,Z1090⟩,⟨(R u108 Z2269 108),(R Z7239 u82 82),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3215⟩,⟨⟨Z483,(R (R Z5316 u32 32) u96 96),Z483,Z483⟩,⟨Z1305,Z6792,Z1305,Z1305⟩,⟨(R u49 Z2524 49),(R Z7513 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3451⟩,⟨⟨Z715,(R (R Z5659 u32 32) u96 96),Z715,Z715⟩,⟨Z1534,(R Z6930 u118 118),Z1534,Z1534⟩,⟨(R u113 Z2739 113),(R Z7849 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4796,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z983,(R Z6186 u82 82),Z983,Z983⟩,⟨(R u40 (R u38 Z2043 38) 40),Z7151,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,(R Z3094 u44 44)⟩,⟨⟨(R u15 Z308 15),(R (R Z5140 u32 32) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1167,(R Z6710 u118 118),Z1167,Z1167⟩,⟨Z2342,(R Z7287 u82 82),Z2342,Z2342⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z556 79),(R Z5380 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1388,Z6830,Z1388,Z1388⟩,⟨(R u49 Z2548 49),(R (R Z7562 u88 88) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3500⟩,⟨⟨(R u79 Z742 79),(R (R Z5730 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6979,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z2841 127),Z3868⟩⟩,⟨⟨⟨Z150,(R (R Z4856 u32 32) u96 96),Z150,Z150⟩,⟨(R Z1021 u88 88),(R Z6288 u118 118),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2113,(R (R Z7188 u82 82) u88 88),Z2113,Z2113⟩,(R u108 Z3114 108)⟩,⟨⟨(R u40 Z366 40),Z5186,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1198,Z6732,Z1198,Z1198⟩,⟨(R u38 Z2365 38),(R Z7341 u118 118),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z646 79),(R (R Z5462 u32 32) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1429,Z6878,Z1429,Z1429⟩,⟨(R u113 Z2634 113),(R Z7632 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3572⟩,⟨⟨(R u15 Z767 15),(R Z5767 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7025 u118 118),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z4078 u32 32) u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4550 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z935,Z5994,Z935,Z935⟩,⟨(R u38 Z1932 38),Z7071,(R u38 Z1932 38),(R u38 Z1932 38)⟩,Z2989⟩,⟨⟨(R u65 Z221 65),(R (R Z4942 u76 76) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1078,(R Z6398 u88 88),Z1078,Z1078⟩,⟨(R u108 (R u98 Z2177 98) 108),(R Z7218 u82 82),(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,Z3188⟩,⟨⟨(R u65 Z441 65),(R (R Z5265 u32 32) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1292,(R Z6760 u82 82),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7488 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3359⟩,⟨⟨Z697,(R Z5580 u90 90),Z697,Z697⟩,⟨Z1497,(R Z6902 u82 82),Z1497,Z1497⟩,⟨Z2691,Z7793,Z2691,Z2691⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4770 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z970,(R Z6114 u88 88),Z970,Z970⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z7105 u118 118),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,(R u63 Z3035 63)⟩,⟨⟨Z276,(R Z5051 u76 76),Z276,Z276⟩,⟨Z1094,(R Z6622 u118 118),Z1094,Z1094⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z7246 u82 82) u118 118),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R Z3224 u118 118)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5336 u90 90),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1314,(R Z6798 u88 88),Z1314,Z1314⟩,⟨(R u113 Z2529 113),(R (R Z7520 u88 88) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3458⟩,⟨⟨Z719,(R (R (R Z5709 u32 32) u96 96) u100 100),Z719,Z719⟩,⟨(R (R Z1547 u90 90) u96 96),Z6943,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,(R u38 Z2756 38),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4816 u90 90) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z987,(R (R Z6225 u82 82) u118 118),Z987,Z987⟩,⟨(R u40 Z2047 40),Z7169,(R u40 Z2047 40),(R u40 Z2047 40)⟩,Z3099⟩,⟨⟨(R u79 Z328 79),(R (R Z5146 u32 32) u96 96),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),(R Z6717 u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2347,(R Z7291 u82 82),Z2347,Z2347⟩,(R u127 Z3255 127)⟩,⟨⟨Z579,Z5405,Z579,Z579⟩,⟨Z1393,Z6838,Z1393,Z1393⟩,⟨(R u113 (R u98 Z2575 98) 113),(R (R Z7566 u88 88) u118 118),(R u113 (R u98 Z2575 98) 113),(R u113 (R u98 Z2575 98) 113)⟩,Z3521⟩,⟨⟨(R u79 Z747 79),(R (R Z5739 u32 32) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R Z6990 u118 118),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R u127 Z2850 127),Z3876⟩⟩,⟨⟨⟨Z161,(R Z4864 u100 100),Z161,Z161⟩,⟨Z1046,Z6298,Z1046,Z1046⟩,⟨(R Z2134 u97 97),(R Z7198 u82 82),(R Z2134 u97 97),(R Z2134 u97 97)⟩,Z3119⟩,⟨⟨Z380,(R Z5198 u100 100),Z380,Z380⟩,⟨(R Z1207 u32 32),Z6736,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2377,(R Z7393 u118 118),Z2377,Z2377⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z657 79),(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1445 u76 76) u96 96),Z6882,(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2647,(R Z7676 u118 118),Z2647,Z2647⟩,Z3591⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5784 u100 100),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u40 Z1825 40),Z7033,(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u49 Z2932 49),Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4578 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,(R Z6022 u118 118),Z948,Z948⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z7083 u88 88),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,Z3002⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4980 u32 32) u76 76) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1082,Z6438,Z1082,Z1082⟩,⟨(R u98 Z2182 98),(R Z7226 u82 82),(R u98 Z2182 98),(R u98 Z2182 98)⟩,Z3197⟩,⟨⟨(R u65 Z450 65),(R Z5273 u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1296,(R Z6765 u88 88),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7498 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3412⟩,⟨⟨Z706,(R (R Z5604 u32 32) u96 96),Z706,Z706⟩,⟨Z1506,(R Z6906 u82 82),Z1506,Z1506⟩,⟨(R Z2697 u100 100),(R Z7806 u118 118),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4780,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z6156,Z974,Z974⟩,⟨(R u40 Z2035 40),(R Z7116 u118 118),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u127 Z3050 127)⟩,⟨⟨Z287,Z5084,Z287,Z287⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z6668 u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2295,(R Z7262 u82 82),Z2295,Z2295⟩,(R Z3229 u118 118)⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5363 u32 32) u96 96) u100 100),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1366,(R (R Z6804 u88 88) u118 118),Z1366,Z1366⟩,⟨(R u113 Z2534 113),(R (R Z7537 u88 88) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3467⟩,⟨⟨Z723,(R (R (R Z5713 u32 32) u96 96) u100 100),Z723,Z723⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z6948 u88 88),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,(R u38 Z2773 38),Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4827 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,(R Z6230 u82 82),Z1004,Z1004⟩,⟨Z2084,(R Z7173 u82 82),Z2084,Z2084⟩,Z3106⟩,⟨⟨(R u79 Z340 79),(R Z5153 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1183,Z6722,Z1183,Z1183⟩,⟨Z2355,(R Z7309 u88 88),Z2355,Z2355⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z591 u44 44),(R (R (R Z5420 u32 32) u90 90) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1398,(R Z6854 u118 118),Z1398,Z1398⟩,⟨(R u49 Z2607 49),Z7584,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3538⟩,⟨⟨(R u79 Z752 79),(R (R Z5746 u32 32) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1771,Z7008,Z1771,Z1771⟩,Z2872,Z3881⟩⟩,⟨⟨⟨Z179,Z4888,Z179,Z179⟩,⟨Z1057,(R Z6342 u118 118),Z1057,Z1057⟩,⟨Z2143,(R (R Z7202 u82 82) u88 88),Z2143,Z2143⟩,(R u63 Z3140 63)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R (R Z5224 u32 32) u90 90) u96 96),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1260,Z6744,Z1260,Z1260⟩,⟨Z2386,(R Z7400 u88 88),Z2386,Z2386⟩,Z3318⟩,⟨⟨Z671,(R (R (R Z5538 u32 32) u90 90) u96 96),Z671,Z671⟩,⟨Z1470,(R Z6887 u88 88),Z1470,Z1470⟩,⟨Z2666,(R Z7685 u118 118),Z2666,Z2666⟩,Z3642⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5863,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1873 38),(R Z7038 u82 82),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R u113 Z2952 113),(R (R Z4326 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4740 u32 32) u76 76) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z6030,Z952,Z952⟩,⟨(R u40 Z1978 40),(R Z7091 u88 88),(R u40 Z1978 40),(R u40 Z1978 40)⟩,(R Z3013 u90 90)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5005 u32 32) u76 76) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1086,Z6520,Z1086,Z1086⟩,⟨(R u108 Z2223 108),(R Z7234 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3203⟩,⟨⟨Z471,Z5289,Z471,Z471⟩,⟨Z1301,Z6778,Z1301,Z1301⟩,⟨(R u108 Z2493 108),(R Z7508 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3432⟩,⟨⟨Z711,Z5628,Z711,Z711⟩,⟨Z1517,(R Z6914 u82 82),Z1517,Z1517⟩,⟨(R u49 Z2706 49),Z7837,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3771⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4788 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z6170 u82 82),Z979,Z979⟩,⟨(R u40 Z2039 40),Z7127,(R u40 Z2039 40),(R u40 Z2039 40)⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z296 u102 102),(R Z5112 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1130,Z6700,Z1130,Z1130⟩,⟨Z2326,(R Z7269 u82 82),Z2326,Z2326⟩,(R u63 Z3247 63)⟩,⟨⟨(R u15 Z531 15),(R (R Z5370 u32 32) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,Z6817,Z1376,Z1376⟩,⟨(R u49 Z2542 49),(R Z7553 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3493⟩,⟨⟨(R u15 Z732 15),(R (R Z5725 u32 32) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6956 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2824 63),Z3861⟩⟩,⟨⟨⟨Z139,(R (R Z4852 u32 32) u96 96),Z139,Z139⟩,⟨(R (R Z1017 u82 82) u88 88),Z6270,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2108,(R Z7180 u82 82),Z2108,Z2108⟩,Z3110⟩,⟨⟨(R u79 Z346 79),Z5169,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1189,Z6728,Z1189,Z1189⟩,⟨(R u38 Z2359 38),(R (R Z7318 u88 88) u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5458 u32 32) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1408,Z6862,Z1408,Z1408⟩,⟨(R u113 Z2623 113),Z7611,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3553⟩,⟨⟨(R u15 Z759 15),(R (R Z5750 u32 32) u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1788,(R Z7014 u118 118),Z1788,Z1788⟩,(R (R Z2907 u88 88) u118 118),Z3986⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4900,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1069,(R Z6354 u88 88),Z1069,Z1069⟩,⟨(R u108 Z2163 108),(R (R Z7207 u82 82) u88 88),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z406,(R Z5232 u90 90),Z406,Z406⟩,⟨Z1280,(R Z6748 u82 82),Z1280,Z1280⟩,⟨(R Z2395 u102 102),(R Z7408 u88 88),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3325⟩,⟨⟨Z689,(R (R Z5543 u90 90) u100 100),Z689,Z689⟩,⟨Z1480,Z6892,Z1480,Z1480⟩,⟨Z2671,(R Z7721 u118 118),Z2671,Z2671⟩,Z3697⟩,⟨⟨Z875,Z5957,Z875,Z875⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7042 u82 82),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u113 Z2958 113),(R Z4393 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4534 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,Z5970,Z917,Z917⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z7054 u88 88),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,Z2978⟩,⟨⟨(R u1 Z201 1),(R Z4934 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,(R Z6388 u88 88),Z1075,Z1075⟩,⟨(R u108 Z2174 108),(R (R Z7214 u82 82) u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z434 65),(R (R Z5261 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1287,(R Z6753 u82 82),Z1287,Z1287⟩,⟨Z2401,(R Z7459 u118 118),Z2401,Z2401⟩,Z3351⟩,⟨⟨Z694,(R Z5563 u90 90),Z694,Z694⟩,⟨Z1494,(R Z6899 u118 118),Z1494,Z1494⟩,⟨Z2684,Z7784,Z2684,Z2684⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z966,(R Z6102 u82 82),Z966,Z966⟩,⟨(R Z2027 u104 104),Z7096,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3023 63)⟩,⟨⟨(R u38 Z267 38),(R (R Z5018 u76 76) u100 100),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1091,(R Z6596 u118 118),Z1091,Z1091⟩,⟨(R u108 Z2271 108),(R Z7240 u82 82),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3216⟩,⟨⟨Z484,(R (R (R Z5329 u32 32) u90 90) u96 96),Z484,Z484⟩,⟨Z1306,(R Z6793 u88 88),Z1306,Z1306⟩,⟨(R u113 Z2525 113),(R Z7514 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩,⟨⟨Z716,(R (R Z5661 u32 32) u96 96),Z716,Z716⟩,⟨Z1535,Z6931,Z1535,Z1535⟩,⟨(R u113 Z2743 113),Z7850,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4802 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z984,(R Z6218 u82 82),Z984,Z984⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z7161 u118 118),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,(R Z3095 u44 44)⟩,⟨⟨(R u15 Z314 15),(R (R Z5141 u32 32) u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1168,(R Z6712 u118 118),Z1168,Z1168⟩,⟨Z2343,(R (R Z7288 u82 82) u118 118),Z2343,Z2343⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z557 79),(R Z5381 u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1389,Z6835,Z1389,Z1389⟩,⟨(R u49 Z2550 49),(R Z7563 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3501⟩,⟨⟨(R u79 Z743 79),(R (R Z5731 u32 32) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6980 u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z2846 127),Z3873⟩⟩,⟨⟨⟨Z158,(R (R Z4857 u32 32) u96 96),Z158,Z158⟩,⟨(R (R Z1022 u82 82) u88 88),Z6290,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2115,(R Z7190 u82 82),Z2115,Z2115⟩,Z3115⟩,⟨⟨(R u40 Z369 40),Z5187,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1201,Z6733,Z1201,Z1201⟩,⟨(R u38 Z2366 38),(R Z7351 u118 118),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5510 u32 32) u90 90) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z6879 u118 118),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2635 113),Z7642,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3575⟩,⟨⟨(R u79 Z786 79),(R Z5780 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7026,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,Z2912,(R (R Z4146 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4558 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,Z6013,Z936,Z936⟩,⟨(R u38 Z1933 38),(R Z7080 u118 118),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z2990⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4955 u32 32) u76 76) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1079,Z6426,Z1079,Z1079⟩,⟨(R u108 Z2178 108),(R Z7223 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3194⟩,⟨⟨(R u65 Z446 65),(R (R Z5266 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1293,(R Z6761 u82 82),Z1293,Z1293⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7490 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3372⟩,⟨⟨Z702,(R Z5581 u90 90),Z702,Z702⟩,⟨Z1499,(R (R Z6903 u82 82) u88 88),Z1499,Z1499⟩,⟨(R Z2694 u100 100),(R Z7794 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4773 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R Z6116 u88 88),Z971,Z971⟩,⟨(R u40 (R u38 Z2032 38) 40),Z7106,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,(R u63 Z3037 63)⟩,⟨⟨Z281,(R Z5054 u76 76),Z281,Z281⟩,⟨Z1095,(R Z6624 u118 118),Z1095,Z1095⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R Z7247 u82 82),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,(R Z3225 u118 118)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5337 u90 90),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1341,(R Z6800 u88 88),Z1341,Z1341⟩,⟨(R u113 Z2530 113),(R Z7521 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨Z720,(R (R (R Z5710 u32 32) u96 96) u100 100),Z720,Z720⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z6944 u118 118),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,Z2762,Z3842⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4818 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z988,(R (R Z6226 u82 82) u118 118),Z988,Z988⟩,⟨(R u40 Z2048 40),(R Z7170 u118 118),(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u108 Z3100 108)⟩,⟨⟨(R u79 Z331 79),(R (R Z5147 u32 32) u96 96),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),Z6718,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2348,(R (R Z7292 u82 82) u118 118),Z2348,Z2348⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z588 u44 44),Z5408,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,Z6848,Z1394,Z1394⟩,⟨Z2594,Z7567,Z2594,Z2594⟩,Z3524⟩,⟨⟨(R u79 Z748 79),(R (R Z5740 u32 32) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),Z6991,(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,(R u127 Z2852 127),Z3878⟩⟩,⟨⟨⟨Z164,(R Z4865 u100 100),Z164,Z164⟩,⟨Z1048,Z6334,Z1048,Z1048⟩,⟨(R Z2135 u97 97),(R Z7199 u82 82),(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R u63 Z3126 63)⟩,⟨⟨Z390,Z5205,Z390,Z390⟩,⟨Z1235,Z6737,Z1235,Z1235⟩,⟨Z2378,(R Z7395 u118 118),Z2378,Z2378⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5534 u32 32) u90 90) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6883 u118 118),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2656,Z7682,Z2656,Z2656⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5786 u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R Z7034 u118 118),Z1828,Z1828⟩,(R u113 Z2940 113),(R (R Z4270 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4710,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z949,(R Z6024 u118 118),Z949,Z949⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z7084 u88 88),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,Z3003⟩,⟨⟨(R u65 Z233 65),(R Z4988 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1083,(R Z6442 u118 118),Z1083,Z1083⟩,⟨Z2189,(R Z7227 u82 82),Z2189,Z2189⟩,Z3200⟩,⟨⟨(R u65 Z452 65),(R Z5274 u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1297,Z6775,Z1297,Z1297⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7500 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3417⟩,⟨⟨Z707,(R (R Z5605 u32 32) u96 96),Z707,Z707⟩,⟨Z1508,(R Z6908 u82 82),Z1508,Z1508⟩,⟨(R Z2698 u100 100),Z7812,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3763⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4781,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z975,Z6158,Z975,Z975⟩,⟨(R u40 Z2036 40),Z7117,(R u40 Z2036 40),(R u40 Z2036 40)⟩,(R u127 Z3051 127)⟩,⟨⟨Z290,(R (R Z5091 u32 32) u96 96),Z290,Z290⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z6670,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2300,(R (R Z7263 u82 82) u118 118),Z2300,Z2300⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z518 15),(R (R Z5365 u32 32) u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1369,(R Z6805 u88 88),Z1369,Z1369⟩,⟨(R u113 Z2538 113),(R Z7542 u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3488⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5714 u32 32) u96 96) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6951 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2775,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4836,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,(R Z6238 u88 88),Z1005,Z1005⟩,⟨Z2096,(R (R Z7174 u82 82) u88 88),Z2096,Z2096⟩,(R u108 Z3107 108)⟩,⟨⟨(R u79 Z341 79),(R Z5154 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1185,Z6723,Z1185,Z1185⟩,⟨(R u38 Z2356 38),(R Z7312 u88 88),(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u127 Z3261 127)⟩,⟨⟨Z618,(R (R Z5432 u32 32) u96 96),Z618,Z618⟩,⟨Z1402,Z6855,Z1402,Z1402⟩,⟨(R u49 Z2610 49),Z7587,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3545⟩,⟨⟨(R u79 Z754 79),(R (R Z5747 u32 32) u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1772,Z7010,Z1772,Z1772⟩,(R u40 Z2875 40),Z3882⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4894,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1058,(R Z6344 u118 118),Z1058,Z1058⟩,⟨Z2146,(R (R Z7203 u82 82) u88 88),Z2146,Z2146⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z5225 u90 90) u100 100),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1273,Z6745,Z1273,Z1273⟩,⟨Z2387,(R Z7402 u88 88),Z2387,Z2387⟩,Z3319⟩,⟨⟨Z676,(R (R (R Z5539 u32 32) u90 90) u96 96),Z676,Z676⟩,⟨Z1471,Z6888,Z1471,Z1471⟩,⟨Z2667,(R Z7687 u118 118),Z2667,Z2667⟩,Z3647⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5869,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1874 38),(R (R Z7039 u82 82) u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R u113 Z2953 113),(R (R (R Z4377 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4743 u76 76),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z953,Z6032,Z953,Z953⟩,⟨Z2015,(R Z7092 u88 88),Z2015,Z2015⟩,(R Z3014 u90 90)⟩,⟨⟨Z247,(R (R (R Z5008 u32 32) u76 76) u96 96),Z247,Z247⟩,⟨Z1087,Z6570,Z1087,Z1087⟩,⟨(R u108 Z2224 108),(R Z7235 u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3209⟩,⟨⟨Z472,Z5307,Z472,Z472⟩,⟨Z1302,(R Z6779 u88 88),Z1302,Z1302⟩,⟨(R Z2504 u104 104),(R Z7509 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3433⟩,⟨⟨Z712,Z5647,Z712,Z712⟩,⟨Z1518,(R (R Z6915 u82 82) u118 118),Z1518,Z1518⟩,⟨(R u49 Z2707 49),(R Z7838 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4789 u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R Z6174 u82 82),Z980,Z980⟩,⟨(R u40 Z2040 40),(R Z7143 u118 118),(R u40 Z2040 40),(R u40 Z2040 40)⟩,Z3071⟩,⟨⟨(R Z297 u102 102),(R Z5114 u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1141,(R Z6702 u118 118),Z1141,Z1141⟩,⟨Z2329,(R (R Z7270 u82 82) u118 118),Z2329,Z2329⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z5371 u32 32) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1377,Z6825,Z1377,Z1377⟩,⟨(R u49 Z2543 49),(R (R Z7555 u88 88) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3495⟩,⟨⟨(R u15 Z735 15),(R (R Z5727 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6957 u88 88) u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z2834 127),Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z4853 u32 32) u96 96),Z141,Z141⟩,⟨(R (R Z1018 u82 82) u88 88),Z6280,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2109,(R Z7184 u82 82),Z2109,Z2109⟩,(R u108 Z3111 108)⟩,⟨⟨Z349,Z5174,Z349,Z349⟩,⟨Z1192,(R Z6729 u118 118),Z1192,Z1192⟩,⟨(R u38 Z2362 38),(R Z7319 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u15 Z633 15),(R (R Z5459 u32 32) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1409,Z6870,Z1409,Z1409⟩,⟨(R u113 Z2624 113),Z7627,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3560⟩,⟨⟨(R u15 Z762 15),(R (R Z5751 u32 32) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z7015,Z1809,Z1809⟩,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R Z4006 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R (R Z4910 u32 32) u76 76) u96 96),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1070,(R Z6366 u88 88),Z1070,Z1070⟩,⟨(R u108 (R u98 Z2164 98) 108),(R (R Z7209 u82 82) u88 88),(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5236 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1282 u90 90),(R Z6749 u82 82),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2396 u102 102),(R (R Z7409 u88 88) u118 118),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3327⟩,⟨⟨Z690,(R (R Z5544 u90 90) u100 100),Z690,Z690⟩,⟨Z1481,Z6893,Z1481,Z1481⟩,⟨Z2673,Z7729,Z2673,Z2673⟩,Z3703⟩,⟨⟨Z886,Z5959,Z886,Z886⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7044 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z2961,(R (R Z4426 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22508 ok22508)
