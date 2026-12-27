import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 828755796904312874) (lf 57349)) (node (lf 1400875) (lf 112163071557696) (lf 1400875) (lf 1400875)) (node (lf 15839494349) (lf 990873288258060308) (lf 15839494349) (lf 15839494349)) (node (lf 16040943823) (lf 828743699054886924) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 3490145) (lf 8707773031077955321912) (lf 13624500363)) (node (lf 1482805) (lf 9298167918430513791028) (lf 1482805) (lf 1482805)) (node (lf 135804116164759) (lf 93464864260138) (lf 135804116164759) (lf 135804116164759)) (node (lf 16712130743) (lf 6979878924) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 136349106503696) (lf 1098997064119550032) (lf 85771907383428)) (node (lf 105565532897460) (lf 9298276018015710412876) (lf 105565532897460) (lf 105565532897460)) (node (lf 1008927827197264028) (lf 6375997508) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 141304224719069) (lf 81369229721620) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270363) (lf 8265006121918684200988) (lf 270363) (lf 270363)) (node (lf 1468229559387742214) (lf 1004418174752014344) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 16040911047) (lf 1062968266563772504) (lf 16040911047) (lf 16040911047)) (node (lf 3178761) (lf 8117459195324550135844) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 8117540263416377835562) (lf 1409359877)) (node (lf 7315218469) (lf 138552156323916) (lf 7315218469) (lf 7315218469)) (node (lf 53331750412365) (lf 105014366863396) (lf 53331750412365) (lf 53331750412365)) (node (lf 17248952557) (lf 90165322481676) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 3375473) (lf 9002983986652628320312) (lf 9731956871)) (node (lf 12148170901) (lf 8855446063959214129210) (lf 12148170901) (lf 12148170901)) (node (lf 136354476007638) (lf 1004403883919212594) (lf 136354476007638) (lf 136354476007638)) (node (lf 66527500640313) (lf 134148203872268) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 963870385950048390) (lf 105562780467216) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260044443) (lf 131955757547606) (lf 138001260044443) (lf 138001260044443)) (node (lf 70925010313297) (lf 134155384815684) (lf 70925010313297) (lf 70925010313297)) (node (lf 909407) (lf 6567788577942053109796) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 117658213859356) (lf 1269911) (lf 1269911)) (node (lf 58829979639883) (lf 91265840758796) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742795) (lf 765686706262343688) (lf 7315742795) (lf 7315742795)) (node (lf 3375385) (lf 8707836070477622345764) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2617319431) (lf 3178833) (lf 9002839868166017318962) (lf 2617319431)) (node (lf 131403384971407) (lf 131956428636256) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 1004423674189283364) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1098969576328445964) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035172900632860393480) (lf 3219847) (lf 6979977284) (lf 10035172900632860393480)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 138003407855771) (lf 101161445654584) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056315) (lf 7453223277486374420500) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 119856431841296) (lf 6107144219) (lf 6107144219)) (node (lf 138550948823196) (lf 9298167939321234718810) (lf 138550948823196) (lf 138550948823196)) (node (lf 876647) (lf 122609103142986) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 9002776810074652622884) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 532513) (lf 123156980039726) (lf 532513) (lf 532513)) (node (lf 1053955576194228362) (lf 14965932044) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1941613) (lf 8707601867903835865096) (lf 1941613) (lf 1941613)) (node (lf 3195173) (lf 828753595465138214) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188959098322862084) (lf 3211609) (lf 101160439021624) (lf 1188959098322862084)) (node (lf 11289668611578937106450) (lf 105565196386356) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1089990970954113170) (lf 1004411579695415334) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905641205941) (lf 1098976173398310924) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10403094675) (lf 7600761199080276983824) (lf 1062958370958999622) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 9298086866831360507980) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 972878680957845560) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732084845) (lf 801722102096216084) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 18143888187405) (lf 1277980) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581217) (lf 122604673400840) (lf 1581217) (lf 1581217)) (node (lf 7852630117) (lf 122610311200848) (lf 7852630117) (lf 7852630117)) (node (lf 17249018097) (lf 7748461263454904713252) (lf 17249018097) (lf 17249018097))) (node (node (lf 15302295717) (lf 105565330604086) (lf 15302295717) (lf 15302295717)) (node (lf 44535388872717) (lf 1004393986301149204) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399416036) (lf 7969822176946659196936) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359023) (lf 1062940778772955174) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 155655) (lf 3440961) (lf 93463857627178) (lf 155655)) (node (lf 7181131819) (lf 119859653066816) (lf 7181131819) (lf 7181131819)) (node (lf 61028197556295) (lf 1062972117538930708) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 972858889278226444) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946296333) (lf 3260771) (lf 990893079265935416) (lf 1946296333)) (node (lf 29140480991253) (lf 7600977392753112088630) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 122606955659306) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781943) (lf 108858631045132) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966516703364) (lf 7600869285471334072336) (lf 134148204068944) (lf 98966516703364)) (node (lf 136352328261814) (lf 131955220676686) (lf 136352328261814) (lf 136352328261814)) (node (lf 1135030266232406172) (lf 118753631862852) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249050845) (lf 9002902902068126203924) (lf 17249050845) (lf 17249050845))) (node (node (lf 221207) (lf 112160655638556) (lf 221207) (lf 221207)) (node (lf 15503909063) (lf 1004423672310235144) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 122610311299164) (lf 15503777959) (lf 15503777959)) (node (lf 3326217) (lf 909817290051633188) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 1062942977796407338) (lf 2483134469)) (node (lf 164933992267788) (lf 136353267253326) (lf 164933992267788) (lf 164933992267788)) (node (lf 53331750412305) (lf 1004411579561197604) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852679219) (lf 1062939679260966924) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 3539313) (lf 1098979471933636664) (lf 13892706443)) (node (lf 134702322573461) (lf 112163071557696) (lf 134702322573461) (lf 134702322573461)) (node (lf 67626206978123) (lf 1004411580500721714) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775554745) (lf 1062968266563715084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3825475605) (lf 9298023783451228373008) (lf 3825475605) (lf 3825475605)) (node (lf 16980123835) (lf 131956025983066) (lf 16980123835) (lf 16980123835)) (node (lf 106390194929471084095537184) (lf 122608834707526) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 747687703466000420) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 136349911810076) (lf 1237135) (lf 1237135)) (node (lf 12175328513094859710474) (lf 105015306240012) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 8255266891) (lf 990866690986311688) (lf 8255266891) (lf 8255266891)) (node (lf 3391773) (lf 1062939679261524004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764917767) (lf 3293521) (lf 7453376416366379712562) (lf 4764917767)) (node (lf 16174817455) (lf 138554572243056) (lf 16174817455) (lf 16174817455)) (node (lf 1522266157846519826) (lf 1062939679261188132) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 68727597867109) (lf 93463857414156) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035389081661512712200) (lf 3506557) (lf 990910671452045380) (lf 10035389081661512712200)) (node (lf 101717107957927) (lf 136352327729216) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 1004411580903374904) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 8707601874500905631764) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 8855446040869469945872) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 9298276029010826690656) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 1004423676739420234) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 7453286336677250744356) (lf 8658067553) (lf 8658067553))) (node (node (lf 6510092321) (lf 102266661453876) (lf 6510092321) (lf 6510092321)) (node (lf 44535388921925) (lf 122610042732556) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389533805) (lf 9002758780282980319240) (lf 8389533805) (lf 8389533805)) (node (lf 3162407) (lf 7969822193439333613606) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138699) (lf 3391835) (lf 101162049634360) (lf 1138699)) (node (lf 102816619602099) (lf 113261777895476) (lf 102816619602099) (lf 102816619602099)) (node (lf 47834326425623) (lf 1004421475300212774) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135043461982863540) (lf 101160438923276) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161207443) (lf 9297861653864642740240) (lf 1062958370959196230) (lf 14161207443)) (node (lf 3825655861) (lf 131955086458956) (lf 3825655861) (lf 3825655861)) (node (lf 12839492374438441746460) (lf 105015709335608) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68727329366109) (lf 801722104512135188) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10478164982626875818004) (lf 131951865233436) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 178127595208773) (lf 1004396184519131144) (lf 178127595208773) (lf 178127595208773)) (node (lf 7852564517) (lf 129749620613200) (lf 7852564517) (lf 7852564517)) (node (lf 17248952513) (lf 8707691955289546227748) (lf 17248952513) (lf 17248952513))) (node (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 828743699524943892) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399366860) (lf 9002839845076273135624) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3195187) (lf 6789203553321033809962) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 891806190077001770) (lf 1138821)) (node (lf 129205167055019) (lf 138551351017536) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717255) (lf 860278799299035172) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856913489) (lf 1098959680723648524) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 81000833945388945089052676) (lf 3211625) (lf 7969939296925250109496) (lf 81000833945388945089052676)) (node (lf 64325255864357) (lf 117659958689846) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769431) (lf 1004423674591936554) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393833) (lf 990902974870536204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175955) (lf 9297969740255699828752) (lf 8707854113463434182744) (lf 3691175955)) (node (lf 12550824107) (lf 8265105228598277226574) (lf 12550824107) (lf 12550824107)) (node (lf 778327) (lf 12818645060) (lf 778327) (lf 778327)) (node (lf 16980484317) (lf 81370840432660) (lf 16980484317) (lf 16980484317))) (node (node (lf 516111) (lf 9150503880653881835548) (lf 516111) (lf 516111)) (node (lf 14564253833) (lf 1098953083654496264) (lf 14564253833) (lf 14564253833)) (node (lf 13282196226605860044900) (lf 129749620686943) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375377) (lf 972867685371740196) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 7305739413381651562546) (lf 4630814725)) (node (lf 11745452199) (lf 1835104) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418129) (lf 90166329475108) (lf 62127843418129) (lf 62127843418129)) (node (lf 7718199347) (lf 91264028819468) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 3309941) (lf 111056043720772) (lf 7600842263877932630150)) (node (lf 101716973625493) (lf 9150503900445091135552) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608357357895706) (lf 1004421476105519154) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641107641) (lf 134148204068876) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825475593) (lf 8855355968876922372112) (lf 3825475593) (lf 3825475593)) (node (lf 12953493661) (lf 136354475212896) (lf 12953493661) (lf 12953493661)) (node (lf 123709890961569) (lf 1004423676470984774) (lf 123709890961569) (lf 123709890961569)) (node (lf 2056431) (lf 6789167521225479897124) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 9150593952646429409308) (lf 1826959) (lf 1826959)) (node (lf 113813212455051) (lf 12818350092) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726091) (lf 6789068426640514777096) (lf 15906726091) (lf 15906726091)) (node (lf 3522845) (lf 765703200681836582) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208302727) (lf 3227987) (lf 1062947375842721842) (lf 11208302727)) (node (lf 16107700398) (lf 105564793733166) (lf 16107700398) (lf 16107700398)) (node (lf 133605361377491) (lf 860280998456541222) (lf 133605361377491) (lf 133605361377491)) (node (lf 13724918087124272316468) (lf 1098971775351734284) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1204243) (lf 3408255) (lf 120953259130948) (lf 1204243)) (node (lf 135802102669479) (lf 9298167925027583557696) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555817037) (lf 101160438980664) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980598971) (lf 9002758786880050085908) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 9298275985030361579536) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 122606552866852) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 1062972121162809418) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 8117369123332002562084) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329809) (lf 1474612) (lf 12953329809) (lf 12953329809)) (node (lf 51132458688581) (lf 6980100108) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091627) (lf 6789203534629336137736) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326247) (lf 9002839861568947552294) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033271307) (lf 3244381) (lf 891813886658396216) (lf 5033271307)) (node (lf 102816619585683) (lf 117659824472116) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 1062954526560845862) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023543) (lf 101162049536012) (lf 2023543) (lf 2023543))) (node (node (lf 7748434236364146507923) (lf 102264245534736) (lf 1062960569982255178) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 8265105227498765598796) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766861) (lf 1098983324787834936) (lf 139103053766861) (lf 139103053766861)) (node (lf 14020102025499227553884) (lf 7305739396888977145876) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361557) (lf 8264952078723155656732) (lf 10537361557) (lf 10537361557)) (node (lf 1459221259950268420) (lf 1004403881100640264) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 16443547813) (lf 1004423677276291154) (lf 16443547813) (lf 16443547813)) (node (lf 3187075) (lf 90165322743844) (lf 3187075) (lf 3187075))) (node (node (lf 1324114369164140550) (lf 138550679928886) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 100344827939109294114947084) (lf 1004411578487455764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584211023) (lf 1098953083654275080) (lf 7584211023) (lf 7584211023)) (node (lf 3326259) (lf 8707664936990316838954) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 93465468338218) (lf 1204363)) (node (lf 128654538793098) (lf 119860458373196) (lf 128654538793098) (lf 128654538793098)) (node (lf 999912930287337614) (lf 1004400584444756004) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 828752495148040204) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301723147) (lf 3195245) (lf 9002956965054864048184) (lf 5301723147)) (node (lf 101716973740197) (lf 8855301948771138011194) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549304248956297302) (lf 1062972119015325738) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528306077785) (lf 118753162035212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14429642899) (lf 7527109330774125920272) (lf 9003074076237361938520) (lf 14429642899)) (node (lf 16845856939) (lf 9298167932724164952142) (lf 16845856939) (lf 16845856939)) (node (lf 1827031) (lf 129755190755396) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 9002983966861419020308) (lf 1007735) (lf 1007735))) (node (node (lf 1319063) (lf 8265069172313467502620) (lf 1319063) (lf 1319063)) (node (lf 14497136776) (lf 105014366601228) (lf 14497136776) (lf 14497136776)) (node (lf 1621361844068098150) (lf 1099008059235991647) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3178773) (lf 1098968476817162276) (lf 3178773) (lf 3178773)))) (node (node (node (lf 90169886703749) (lf 3490125) (lf 7969822200036403380274) (lf 90169886703749)) (node (lf 16040452263) (lf 119861129461846) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220432) (lf 972867685841567780) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16443662515) (lf 972868784883023884) (lf 16443662515) (lf 16443662515))) (node (node (lf 18143082815497) (lf 3449251) (lf 1062960569982206020) (lf 18143082815497)) (node (lf 16443154597) (lf 8265069192104676802624) (lf 16443154597) (lf 16443154597)) (node (lf 138003542139083) (lf 1062972119552196658) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 6567779561946705330196) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573028832359645192) (lf 8265069165716397735952) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 105565599989916) (lf 138555109113976) (lf 105565599989916) (lf 105565599989916)) (node (lf 1153045214564941984) (lf 1062972120894373958) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 7969759141945038684196) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 102266258800686) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 122608834625548) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 6567779555349635563528) (lf 16846250187) (lf 16846250187)) (node (lf 3473695) (lf 8707628905994274553894) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3359063) (lf 1098976173398753330) (lf 11208417415)) (node (lf 16107700368) (lf 7084369478396991160372) (lf 16107700368) (lf 16107700368)) (node (lf 133055538446547) (lf 1004403883113906214) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905641320629) (lf 972875381952888844) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5570207763) (lf 3539327) (lf 1099008059235991620) (lf 5570207763)) (node (lf 135801968418967) (lf 8043708269816829296716) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398229021) (lf 945860937456959544) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 765693307493105684) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 102265050841116) (lf 1286173) (lf 1286173)) (node (lf 1441222253865320504) (lf 122609103093823) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315726437) (lf 118753631862864) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 828752495953510436) (lf 17249050873) (lf 17249050873))) (node (node (lf 1351717) (lf 131953475846196) (lf 1351717) (lf 1351717)) (node (lf 51132458688525) (lf 134148203995148) (lf 51132458688525) (lf 51132458688525)) (node (lf 132507057823949) (lf 7305739390291907379208) (lf 132507057823949) (lf 132507057823949)) (node (lf 3391789) (lf 891803991053746214) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11476787339) (lf 3375457) (lf 9002902921859335503928) (lf 11476787339)) (node (lf 1089973376620331187) (lf 138550545711156) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 119311441649815) (lf 1004400584847409194) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986667575) (lf 111055641018380) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 1179664) (lf 9003074068540780544074) (lf 10182836931262867980292)) (node (lf 106115288719541) (lf 8855446073854818779212) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709890863261) (lf 122608834625604) (lf 123709890863261) (lf 123709890863261)) (node (lf 139105067180253) (lf 8117396136133673811988) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506840682645) (lf 9150404801462079504412) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687883271) (lf 909801897895477256) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986815079) (lf 1062972121699680338) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 1062939679261229092) (lf 3293443) (lf 3293443))) (node (node (lf 126456052433063) (lf 119859250413626) (lf 126456052433063) (lf 126456052433063)) (node (lf 14765629642) (lf 945837291984273428) (lf 14765629642) (lf 14765629642)) (node (lf 16175194347) (lf 1098953083654569992) (lf 16175194347) (lf 16175194347)) (node (lf 3391803) (lf 7453313361573549899818) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 8707691958588081111082) (lf 90117)) (node (lf 3959808043) (lf 113262583201856) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 1004423673115541524) (lf 1695823) (lf 1695823)) (node (lf 16040943791) (lf 81368424022028) (lf 16040943791) (lf 16040943791))) (node (node (lf 909820593553129611) (lf 3514795) (lf 9002920936257845018680) (lf 909820593553129611)) (node (lf 31339638579237) (lf 7600923349557583544374) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 122606955561002) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 129749620391948) (lf 16577880279) (lf 16577880279))) (node (node (lf 98966516703378) (lf 138548129792016) (lf 120953259130960) (lf 98966516703378)) (node (lf 1116998273120780468) (lf 117661569302606) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1135030266232520860) (lf 14965932100) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050869) (lf 1062930883168206868) (lf 17249050869) (lf 17249050869))) (node (node (lf 270359) (lf 8855301932278463594524) (lf 270359) (lf 270359)) (node (lf 14430101703) (lf 972852292678778888) (lf 14430101703) (lf 14430101703)) (node (lf 16040911015) (lf 1062972122102333528) (lf 16040911015) (lf 16040911015)) (node (lf 3211529) (lf 891802893152731172) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 8707836073776157229098) (lf 2483101701)) (node (lf 7315218445) (lf 1687630) (lf 7315218445) (lf 7315218445)) (node (lf 62127843434573) (lf 90166329376804) (lf 62127843434573) (lf 62127843434573)) (node (lf 140753663541484) (lf 972867685371379724) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745239183) (lf 3457393) (lf 990893080071340088) (lf 11745239183)) (node (lf 16443154611) (lf 9298167921729048674362) (lf 16443154611) (lf 16443154611)) (node (lf 1794139) (lf 105015306387506) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 115455700910092) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1543675913) (lf 8043645186436697161744) (lf 1543675913) (lf 1543675913)) (node (lf 9224227823600260169882) (lf 136353804124246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555735073) (lf 909835982755938374) (lf 53332555735073) (lf 53332555735073)) (node (lf 115457138689183988937637950) (lf 6789149506826970382372) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 119857237147676) (lf 1269903) (lf 1269903)) (node (lf 50033081278475) (lf 122606686879756) (lf 50033081278475) (lf 50033081278475)) (node (lf 7315742763) (lf 828737101985054728) (lf 7315742763) (lf 7315742763)) (node (lf 3424537) (lf 9002983975657512042532) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3211601) (lf 97861904138290) (lf 4764803079)) (node (lf 131403384938639) (lf 136354475212896) (lf 131403384938639) (lf 131403384938639)) (node (lf 63228026216531) (lf 105014367158308) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 828755793682972684) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389073414974177288) (lf 3375485) (lf 129749620490308) (lf 10035389073414974177288)) (node (lf 31339772796967) (lf 119859653066816) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407790235) (lf 122607895085112) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 738671708118220820) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 123154966773776) (lf 6107389979) (lf 6107389979)) (node (lf 138551351476380) (lf 9298276025712291807322) (lf 138551351476380) (lf 138551351476380)) (node (lf 942183) (lf 1004418179181199434) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 6789203550022498926628) (lf 2105473) (lf 2105473))) (node (node (lf 794657) (lf 131953073193006) (lf 794657) (lf 794657)) (node (lf 1053962173263995018) (lf 115455096930316) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 7584194667) (lf 9002749773083725561864) (lf 7584194667) (lf 7584194667)) (node (lf 3260709) (lf 7305739406784581795878) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9731907719) (lf 3227993) (lf 945857082321043512) (lf 9731907719)) (node (lf 11289920815357227335731) (lf 8265006135112823734324) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 1761367) (lf 1004413778718703654) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 101159633616908) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013707411) (lf 85771570872336) (lf 1098987168514834502) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 117661435084876) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718491165) (lf 1004421476508172344) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732084829) (lf 7305712375291212873748) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 51129505521677) (lf 117658213859356) (lf 51129505521677) (lf 51129505521677)) (node (lf 2105537) (lf 1004384089891045384) (lf 2105537) (lf 2105537)) (node (lf 7315693637) (lf 6980100176) (lf 7315693637) (lf 7315693637)) (node (lf 17249018081) (lf 7969822192339821985828) (lf 17249018081) (lf 17249018081))) (node (node (lf 15302172804) (lf 112162400469046) (lf 15302172804) (lf 15302172804)) (node (lf 59929625501773) (lf 765693306889125908) (lf 59929625501773) (lf 59929625501773)) (node (lf 1080994218402152652) (lf 8117396129536604045320) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3408175) (lf 1098969576328790054) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 155659) (lf 3473729) (lf 93465468239914) (lf 155659)) (node (lf 58827026554891) (lf 123158187999296) (lf 58827026554891) (lf 58827026554891)) (node (lf 100949364644900102929465358) (lf 1098983322371915796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 990873288056143884) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42333143965709) (lf 3309923) (lf 101162049732664) (lf 42333143965709)) (node (lf 64324987412517) (lf 8265060179407863906358) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798002144061472918) (lf 1004418177033715754) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 1062958370958917644) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 98965710602256) (lf 1099008059235991632) (lf 1237015)) (node (lf 136352328261812) (lf 136353267253326) (lf 136352328261812) (lf 136352328261812)) (node (lf 1826911) (lf 122610042732612) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 9002920916466635718676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 7896125283639350624284) (lf 221199) (lf 221199)) (node (lf 14430036103) (lf 74773770788872) (lf 14430036103) (lf 14430036103)) (node (lf 1108016365720617126) (lf 1062970465587028060) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244301) (lf 909817291662245924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 1098971775352242218) (lf 4630618117)) (node (lf 164933992218636) (lf 138552290541646) (lf 164933992218636) (lf 164933992218636)) (node (lf 62127843434513) (lf 909817291058266148) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986896947) (lf 1098968476816801804) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 3178869) (lf 9003074058645175894072) (lf 11745222791)) (node (lf 12416622757) (lf 8043699256020504772672) (lf 12416622757) (lf 12416622757)) (node (lf 51133398212635) (lf 1004413779524010034) (lf 51133398212635) (lf 51133398212635)) (node (lf 136905775325369) (lf 1098997064119549964) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3825377289) (lf 7600977371862391160848) (lf 3825377289) (lf 3825377289)) (node (lf 12550840477) (lf 136354072559706) (lf 12550840477) (lf 12550840477)) (node (lf 106390194929471084095471648) (lf 1004418178912763974) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105567) (lf 8707610890496253411364) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 138548935098396) (lf 1564823) (lf 1564823)) (node (lf 12175328519691929477130) (lf 122607492284428) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7181262891) (lf 1062924286097981448) (lf 7181262891) (lf 7181262891)) (node (lf 3440925) (lf 1098968476817358884) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4765048839) (lf 3342673) (lf 9002902918560800620594) (lf 4765048839)) (node (lf 16174669969) (lf 138555109113976) (lf 16174669969) (lf 16174669969)) (node (lf 1522279351986053138) (lf 1062972118612672548) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 68727597867061) (lf 972870983906312204) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956873) (lf 3539325) (lf 118754235842628) (lf 9731956873)) (node (lf 101717107957911) (lf 138551351017536) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 909832140437930040) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599027) (lf 9002749779680795328532) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 9150593946049359642640) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 9298276037806919712880) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 111057654505546) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 801730898994544676) (lf 8658067521) (lf 8658067521))) (node (node (lf 10805813393) (lf 105565196386356) (lf 10805813393) (lf 10805813393)) (node (lf 51132727140427) (lf 120952655151116) (lf 51132727140427) (lf 51132727140427)) (node (lf 7584194637) (lf 6789167505832317108232) (lf 7584194637) (lf 7584194637)) (node (lf 3211559) (lf 8117396146029278461990) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006739467) (lf 3440987) (lf 1062950674377506872) (lf 1006739467)) (node (lf 100617462112403) (lf 8265069185507607035956) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215151174) (lf 1004423674323501094) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1117027414004498612) (lf 945857082320945164) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013756563) (lf 95667175669776) (lf 9003074066341757288518) (lf 12013756563)) (node (lf 66524279136309) (lf 136353133035596) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890977997) (lf 122607895380024) (lf 123709890977997) (lf 123709890977997)) (node (lf 114852675792889672658419804) (lf 8707664924895688933396) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10478164982626875817996) (lf 136349911810076) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 178125984538628) (lf 1004400582565707784) (lf 178125984538628) (lf 178125984538628)) (node (lf 6778560549) (lf 134148203995216) (lf 6778560549) (lf 6778560549)) (node (lf 17248821441) (lf 9002839860469435924516) (lf 17248821441) (lf 17248821441))) (node (node (lf 56628540137479) (lf 123157516910646) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132458639373) (lf 1004403881905946644) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 74772159954952) (lf 1957999) (lf 1957999)) (node (lf 3227955) (lf 801734196724121642) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 891806191687614506) (lf 1204357)) (node (lf 129204361715851) (lf 113263388508236) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 1004393987374891044) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 747687700647411724) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1171471) (lf 3228009) (lf 8117513249515194957880) (lf 1171471)) (node (lf 64325255864341) (lf 123157516910646) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288983) (lf 105014769811498) (lf 6510288983) (lf 6510288983)) (node (lf 66528440295481) (lf 111057654333452) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838659603) (lf 7084369458605781860368) (lf 9003002018643323879512) (lf 5838659603)) (node (lf 12550824091) (lf 8265123242996786741326) (lf 12550824091) (lf 12550824091)) (node (lf 778319) (lf 6980100164) (lf 778319) (lf 778319)) (node (lf 9445872513900345131228) (lf 1062930883168305172) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 778255) (lf 9298077833243826683932) (lf 778255) (lf 778255)) (node (lf 1769670) (lf 1099000913752653832) (lf 1769670) (lf 1769670)) (node (lf 13282196226605860044900) (lf 129757338239080) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457297) (lf 990882084149657636) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000343173) (lf 3293515) (lf 7453313365971596410930) (lf 10000343173)) (node (lf 11745452175) (lf 1966192) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192721) (lf 122606553006116) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 891803990382395404) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3342709) (lf 972888576092618820) (lf 1187857)) (node (lf 134702591025317) (lf 9298077853035035983936) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510733439179) (lf 1004423675128807474) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956054201) (lf 1099008059235991564) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5973155849) (lf 9150503874056812068880) (lf 5973155849) (lf 5973155849)) (node (lf 16980123829) (lf 138553498501216) (lf 16980123829) (lf 16980123829)) (node (lf 1153045214564942040) (lf 108858631249990) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056415) (lf 765702101170208804) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 9150666010240467468316) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314784459) (lf 6375899148) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726059) (lf 666607517010395144) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 7305676356389798494246) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355786375) (lf 3277139) (lf 1098976173398556722) (lf 13355786375)) (node (lf 16107552912) (lf 9150449847353957941294) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 860285396503117862) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936101522781798452) (lf 828760191729549324) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1543675923) (lf 3441023) (lf 1062970465587003460) (lf 1543675923)) (node (lf 135802102669463) (lf 9150666030031676768320) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057755) (lf 105015709139000) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846315739) (lf 6567806583544469602324) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 95667980976156) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 14965833791) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 1099000918181838922) (lf 1990891) (lf 1990891)) (node (lf 8657969249) (lf 801730900605157412) (lf 8657969249) (lf 8657969249))) (node (node (lf 15100813457) (lf 117659824472116) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 14966128652) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 801715505831755784) (lf 132507057873101) (lf 132507057873101)) (node (lf 3162411) (lf 91264834371622) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2885804043) (lf 3277149) (lf 7969885253729721565240) (lf 2885804043)) (node (lf 133603213631667) (lf 119858847760436) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415315) (lf 1062972118746890278) (lf 135804250415315) (lf 135804250415315)) (node (lf 8121147479) (lf 1062950674377408524) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220629) (lf 105562780467216) (lf 8707836091368343273546) (lf 1220629)) (node (lf 66524816023605) (lf 9150548943038434689100) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733389981) (lf 1098979471933562936) (lf 121510733389981) (lf 121510733389981)) (node (lf 14020102025498824900700) (lf 7453313349478921994260) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 121506572230805) (lf 8855247889082935050268) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 74773166587912) (lf 1630279) (lf 1630279)) (node (lf 134156258156708) (lf 115455701016658) (lf 134156258156708) (lf 134156258156708)) (node (lf 3195139) (lf 945846087204765732) (lf 3195139) (lf 3195139))) (node (node (lf 100617059360903) (lf 112162668904506) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939107644646129676) (lf 1004413777510744084) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584210991) (lf 990866690986868744) (lf 7584210991) (lf 7584210991)) (node (lf 3424567) (lf 9002812842170206535722) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 80273610948740) (lf 3293509) (lf 1062942977796210730) (lf 80273610948740)) (node (lf 128655344099466) (lf 123158993305676) (lf 128655344099466) (lf 128655344099466)) (node (lf 1071978770998050958) (lf 828752495617966116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242064) (lf 90164517175308) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301723143) (lf 3244397) (lf 8117540271112959230008) (lf 5301723143)) (node (lf 101716973740181) (lf 9150449853951027707962) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101272279) (lf 1098983323848310826) (lf 15101272279) (lf 15101272279)) (node (lf 66528306077753) (lf 120952453726220) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159239) (lf 9150422809263519252496) (lf 1098999263142936668) (lf 12282159239)) (node (lf 16845856923) (lf 9150666037728258162766) (lf 16845856923) (lf 16845856923)) (node (lf 1827023) (lf 129749620613188) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 1098959680724336660) (lf 1007727) (lf 1007727))) (node (node (lf 1319055) (lf 8855364982673246896156) (lf 1319055) (lf 1319055)) (node (lf 1769608) (lf 90166329114636) (lf 1769608) (lf 1769608)) (node (lf 1621361844068098148) (lf 1099008066416705644) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3277077) (lf 945846088681275428) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3359055) (lf 8117396152626348228658) (lf 1105927)) (node (lf 16040452239) (lf 123159664394326) (lf 16040452239) (lf 16040452239)) (node (lf 101553901350691461298487312) (lf 1004421475165995044) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16577880275) (lf 990883183660941324) (lf 16577880275) (lf 16577880275))) (node (node (lf 44531361882121) (lf 3506553) (lf 115454224498756) (lf 44531361882121)) (node (lf 16443154581) (lf 8855365002464456196160) (lf 16443154581) (lf 16443154581)) (node (lf 121510733373595) (lf 1098983324385181746) (lf 121510733373595) (lf 121510733373595)) (node (lf 1121531563521802424) (lf 6789140490831622602772) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10330573028833030750216) (lf 8855364976076177129488) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 138551351525556) (lf 8265123247394833252438) (lf 138551351525556) (lf 138551351525556)) (node (lf 1153045214564909216) (lf 1098987168514957382) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023615) (lf 8117333094534983532580) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 112161863598126) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 111057050353676) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250155) (lf 6789140484234552836104) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 6789203551122010554406) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 9003074055346641010738) (lf 13355901063)) (node (lf 1466419) (lf 100067638165556) (lf 1466419) (lf 1466419)) (node (lf 119861130453138) (lf 105014501081126) (lf 119861130453138) (lf 119861130453138)) (node (lf 139104664576181) (lf 990889780730806284) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5570256915) (lf 85771570872336) (lf 8707773038774536716358) (lf 5570256915)) (node (lf 135801968320663) (lf 8265069198701746569292) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605853) (lf 945857083193573432) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 8707628896098669903892) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 11806492703664705568800) (lf 122609640030271) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 122610042732624) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 7305739405685070168100) (lf 17249050865) (lf 17249050865))) (node (node (lf 1315106070263537668) (lf 136351522422836) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 59928551710733) (lf 134155384815628) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104396091597) (lf 7453313342881852227592) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440941) (lf 8707755006783841157158) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 909828285167910968) (lf 13624270987)) (node (lf 1089971177462849682) (lf 8265105214304626065460) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135804250415255) (lf 860288695306485802) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130803) (lf 5369266188) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516339626131) (lf 119856431841296) (lf 990910671452045392) (lf 99516339626131)) (node (lf 136901614297269) (lf 9150593979034708475980) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103322218653) (lf 111063492804676) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599021) (lf 828743702276407316) (lf 16980599021) (lf 16980599021))) (node (node (lf 14832378013) (lf 7527136358968959959068) (lf 14832378013) (lf 14832378013)) (node (lf 1468229559387799623) (lf 1004413776705437704) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7047274567) (lf 1099000918718709842) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 1098968476817063972) (lf 3318163) (lf 3318163))) (node (node (lf 126455515504774) (lf 123157785346106) (lf 126455515504774) (lf 126455515504774)) (node (lf 15839371466) (lf 1004418175557320724) (lf 15839371466) (lf 15839371466)) (node (lf 16175194343) (lf 738671705165299724) (lf 16175194343) (lf 16175194343)) (node (lf 3440955) (lf 828755795293700138) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 9002839863767970807850) (lf 155653)) (node (lf 3154468875) (lf 1572928) (lf 3154468875) (lf 3154468875)) (node (lf 44535523139655) (lf 81370840555540) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911055) (lf 909808493555515404) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140957195) (lf 3539297) (lf 945857082321141816) (lf 1140957195)) (node (lf 31339638579221) (lf 105565330604086) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571270) (lf 1004411579963850794) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 134148203773964) (lf 16577880247) (lf 16577880247))) (node (node (lf 98966046916740) (lf 7084360451406527102992) (lf 1062970465587003472) (lf 98966046916740)) (node (lf 1116998273120780468) (lf 119860592590926) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9298167940976811278492) (lf 115455096930372) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224653533) (lf 1098959680724041748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 9150449837458353291292) (lf 270351) (lf 270351)) (node (lf 15503843527) (lf 1004421473286946824) (lf 15503843527) (lf 15503843527)) (node (lf 16577781959) (lf 1099000919121363032) (lf 16577781959) (lf 16577781959)) (node (lf 3227913) (lf 8707755005684329529380) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 990885383489945642) (lf 4630585349)) (node (lf 7315169293) (lf 123159127523406) (lf 7315169293) (lf 7315169293)) (node (lf 44535523155985) (lf 122606552907812) (lf 44535523155985) (lf 44535523155985)) (node (lf 1990771) (lf 990882084149297164) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 3482023) (lf 9003002001051137835064) (lf 13892722831)) (node (lf 99517816152213) (lf 9150666026733141884986) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133398278219) (lf 97862910771250) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445145505848) (lf 990910671452045324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3825393685) (lf 8265006115321614434320) (lf 3825393685) (lf 3825393685)) (node (lf 12953542837) (lf 138552827412566) (lf 12953542837) (lf 12953542837)) (node (lf 106390194929471084095537232) (lf 1004413780866187334) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2105595) (lf 747687702660694052) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 123155772080156) (lf 1564827) (lf 1564827)) (node (lf 12175328519692063703115) (lf 93464864047116) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 7449960523) (lf 74771354189832) (lf 7449960523) (lf 7449960523)) (node (lf 3490073) (lf 990882084955062308) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3244369) (lf 1062947375842623538) (lf 2617368583)) (node (lf 8781505959233624260750) (lf 138553498501216) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 50033618214931) (lf 90166933577764) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 93463052107788) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035389081661512728588) (lf 3391869) (lf 134148203872324) (lf 10035389081661512728588)) (node (lf 93696104730989123407855638) (lf 123158187999296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675210) (lf 891817741928415288) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 7969732111551181389844) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 136349106503696) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 9150666047623862812768) (lf 532543) (lf 532543)) (node (lf 942187) (lf 972888576562495562) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 801730898189238308) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346513) (lf 138550143057966) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173398212746) (lf 122609640030220) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8389501035) (lf 6789149491433807593480) (lf 8389501035) (lf 8389501035)) (node (lf 3309861) (lf 7453313359374526644262) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9731907717) (lf 3277145) (lf 972878680487919672) (lf 9731907717)) (node (lf 11289920813158069854226) (lf 112162266251316) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 48934106587207) (lf 122606687223846) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982863588) (lf 891813885987192844) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161191059) (lf 8264843985735028801552) (lf 9002983994349209714758) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 119860458373196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861196) (lf 990896933730746424) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889558125) (lf 801722102901522452) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129237020685) (lf 119857237147676) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526433) (lf 1004392885984198664) (lf 12953526433) (lf 12953526433)) (node (lf 7315693605) (lf 14966128720) (lf 7315693605) (lf 7315693605)) (node (lf 17249018049) (lf 8117396144929766834212) (lf 17249018049) (lf 17249018049))) (node (node (lf 125356406513796) (lf 113261912113206) (lf 125356406513796) (lf 125356406513796)) (node (lf 51132727140365) (lf 1004396185324437524) (lf 51132727140365) (lf 51132727140365)) (node (lf 1135039063399416012) (lf 828737105206640648) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3457327) (lf 9002983976757023670310) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1161938600137375748) (lf 3506497) (lf 1062942977796112426) (lf 1161938600137375748)) (node (lf 10994736881380318601226) (lf 131954281152576) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 100949364644900102929432590) (lf 1098959680724262932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 81370839941132) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 3342691) (lf 1062950674377605176) (lf 5167521805)) (node (lf 64324987412501) (lf 8855355989767643299894) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 1004421475568648234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9150697582724241866934) (lf 111056043720716) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 450583) (lf 8264952072126085890064) (lf 9003074072938827055186) (lf 450583)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 120952655151172) (lf 794719) (lf 794719)) (node (lf 16980549869) (lf 972858889278717972) (lf 16980549869) (lf 16980549869))) (node (node (lf 778267) (lf 8043699236229295472668) (lf 778267) (lf 778267)) (node (lf 127008023109831) (lf 122604674154504) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 1062972122370768988) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293453) (lf 8707773020082839044132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 9003074050948594499626) (lf 2483200005)) (node (lf 1433647) (lf 1753174) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1004413778584485924) (lf 62128917192781) (lf 62128917192781)) (node (lf 8255332435) (lf 765703198936973324) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706439) (lf 3195253) (lf 108857020432452) (lf 13892706439)) (node (lf 12416622741) (lf 8265060184905422045248) (lf 12416622741) (lf 12416622741)) (node (lf 50033349713947) (lf 122607492530226) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283609) (lf 1062970465587003404) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5972860937) (lf 112159850332176) (lf 5972860937) (lf 5972860937)) (node (lf 16980074677) (lf 138553095848026) (lf 16980074677) (lf 16980074677)) (node (lf 106390194929471083827036192) (lf 1004421477447696454) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105535) (lf 9002758795676143108132) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 9298140883638609985564) (lf 1826967) (lf 1826967)) (node (lf 120410416455883) (lf 105015708942348) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960235) (lf 1098953083653816328) (lf 16040960235) (lf 16040960235)) (node (lf 3473693) (lf 9003074047650059616292) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9597689991) (lf 3162451) (lf 972875381953134642) (lf 9597689991)) (node (lf 16174817425) (lf 6715425586424339398702) (lf 16174817425) (lf 16174817425)) (node (lf 1522279352254488594) (lf 1098968476817285156) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 13724936103172250681444) (lf 990885382684229644) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805715081) (lf 3359103) (lf 1062968266563715140) (lf 10805715081)) (node (lf 135802102669491) (lf 8855446067257749012544) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 909828286174543928) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599019) (lf 6789149498030877360148) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 9298167898639304491024) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 12818571276) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 122609103339594) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 7748434241857140441124) (lf 8658034801) (lf 8658034801))) (node (node (lf 12953329821) (lf 112162266251316) (lf 12953329821) (lf 12953329821)) (node (lf 59928820162635) (lf 122610311200780) (lf 59928820162635) (lf 59928820162635)) (node (lf 8389501005) (lf 765686708812726280) (lf 8389501005) (lf 8389501005)) (node (lf 3227943) (lf 828753597881057318) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1812045835) (lf 3490139) (lf 1098979471933341752) (lf 1812045835)) (node (lf 133602945179827) (lf 8855364995867386429492) (lf 133602945179827) (lf 133602945179827)) (node (lf 103367511432038939215151126) (lf 105014501376038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135041812513980596) (lf 972878680487821324) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161240211) (lf 98965710602256) (lf 972888576092667978) (lf 14161240211)) (node (lf 4362543159) (lf 138552156323916) (lf 4362543159) (lf 4362543159)) (node (lf 139103322218715) (lf 1062950674377728056) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619436) (lf 9002812830075578630164) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10478164980977407000588) (lf 138548935098396) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1459221259950268420) (lf 828737102455177224) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 16443613413) (lf 134155384815696) (lf 16443613413) (lf 16443613413)) (node (lf 9482761497348356702400) (lf 891802890871013412) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1324114369164197927) (lf 131953610063926) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 59928551661581) (lf 81370236354580) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 74773770567688) (lf 7584211051) (lf 7584211051)) (node (lf 3277107) (lf 801734197529428010) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 8707755008982864412714) (lf 1138823)) (node (lf 102266259726474) (lf 1671244) (lf 102266259726474) (lf 102266259726474)) (node (lf 131405532717199) (lf 765702102982148132) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 765702099425329164) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3154255887) (lf 3309929) (lf 945857083797553208) (lf 3154255887)) (node (lf 64324987297813) (lf 138550679928886) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 93465468461098) (lf 8120901719) (lf 8120901719)) (node (lf 70926621122665) (lf 1062960569982205964) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838921751) (lf 7527091316375616405520) (lf 1062968266563846232) (lf 5838921751)) (node (lf 16845856947) (lf 8855446074954330406990) (lf 16845856947) (lf 16845856947)) (node (lf 1843423) (lf 14966128708) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 1098959680724140052) (lf 1056879) (lf 1056879))) (node (node (lf 86441664369572614215221262) (lf 113260167282716) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14497136776) (lf 105013292728332) (lf 14497136776) (lf 14497136776)) (node (lf 1621357445551800420) (lf 134148204068959) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490065) (lf 90166933454884) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 828760193340211250) (lf 11074084997)) (node (lf 16040452267) (lf 2031736) (lf 16040452267) (lf 16040452267)) (node (lf 12396716473473078771788) (lf 945846088077295652) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16846332147) (lf 909818389160312844) (lf 16846332147) (lf 16846332147))) (node (node (lf 9346855575561) (lf 3252619) (lf 990902974870536260) (lf 9346855575561)) (node (lf 134702591025301) (lf 113262583201856) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003542139091) (lf 97863514972210) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284696) (lf 6125057704176870785044) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10330573015638220111880) (lf 9298077826646756917264) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 16980123805) (lf 136355548954736) (lf 16980123805) (lf 16980123805)) (node (lf 1013431976714764448) (lf 122608834904134) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056383) (lf 7305676355290286866468) (lf 2056383) (lf 2056383))) (node (node (lf 1318945) (lf 98967723868206) (lf 1318945) (lf 1318945)) (node (lf 120410282221707) (lf 14965833740) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 9002677715489687502856) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 765703201487142950) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3293523) (lf 8117540267814424346674) (lf 11208351879)) (node (lf 131954281660560) (lf 123156980039726) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605092909203) (lf 1004400584578973734) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250566708) (lf 97861098684428) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1812111379) (lf 3473791) (lf 129749620686916) (lf 1812111379)) (node (lf 100617327796375) (lf 9298276011418640646208) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555816989) (lf 101161445752888) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846315707) (lf 6789167512429386874900) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 98966515908636) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 12818571332) (lf 1581121) (lf 1581121)) (node (lf 133056612319460) (lf 115455096930384) (lf 133056612319460) (lf 133056612319460)) (node (lf 8657969217) (lf 8707664933691781955620) (lf 8657969217) (lf 8657969217))) (node (node (lf 15101075617) (lf 119858847760436) (lf 15101075617) (lf 15101075617)) (node (lf 42336231399437) (lf 129749620613132) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 9002812823478508863496) (lf 139104127639757) (lf 139104127639757)) (node (lf 3244331) (lf 91266444984358) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033287691) (lf 3293533) (lf 891813888269008952) (lf 5033287691)) (node (lf 133603213598867) (lf 123157382692916) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748119) (lf 1098983323579875366) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147447) (lf 1098979471933243404) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 112159850332176) (lf 8707854105766852788298) (lf 29139004465171)) (node (lf 8120639541) (lf 8265123241897275113548) (lf 8120639541) (lf 8120639541)) (node (lf 139103053766813) (lf 1099000916973879352) (lf 139103053766813) (lf 139103053766813)) (node (lf 139105067245805) (lf 828743700665794580) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14832345243) (lf 7084369465202851627036) (lf 14832345243) (lf 14832345243)) (node (lf 56630687948871) (lf 122604673859592) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 122609640210514) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 990882084149559332) (lf 3219847) (lf 3219847))) (node (node (lf 127005875364007) (lf 113262180548666) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306960629963) (lf 81370236452884) (lf 130306960629963) (lf 130306960629963)) (node (lf 7449960527) (lf 1062924286098538504) (lf 7449960527) (lf 7449960527)) (node (lf 3506487) (lf 828755794488393770) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1098971775352045610) (lf 1089541)) (node (lf 1053944579064422538) (lf 131955086458956) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1071978770998018190) (lf 860288694903832612) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13577380161132323209296) (lf 891802890870751244) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301985295) (lf 3309933) (lf 972878681561825336) (lf 5301985295)) (node (lf 134702591025331) (lf 123157785346106) (lf 134702591025331) (lf 134702591025331)) (node (lf 16711885015) (lf 1099000916034355242) (lf 16711885015) (lf 16711885015)) (node (lf 66528305946681) (lf 6979977228) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642887) (lf 7527136352371890192400) (lf 9003074078436385194076) (lf 14429642887)) (node (lf 102816351084699) (lf 119861129461846) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 129757338239044) (lf 1843297) (lf 1843297)) (node (lf 974959) (lf 9003074038853966594068) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 9150512887853136592924) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 122606552645644) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 666607512983797768) (lf 1925227) (lf 1925227)) (node (lf 3293461) (lf 8117540260117842952228) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 828760194950823986) (lf 1006706695)) (node (lf 96218744414351) (lf 123159932829786) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078771728) (lf 990896932388569124) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880243) (lf 91266444738572) (lf 16577880243) (lf 16577880243))) (node (node (lf 44532435656717) (lf 3539321) (lf 118753162035268) (lf 44532435656717)) (node (lf 134702322458773) (lf 9150512907644345892928) (lf 134702322458773) (lf 134702322458773)) (node (lf 138003407855819) (lf 1099000916571226162) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410315055288) (lf 738671707312914452) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10330573028833030733832) (lf 9150512881256066826256) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1135012671697354908) (lf 8855446081551400173658) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 765702103586127908) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 113261375242286) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398221003) (lf 122609103093772) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15772246187) (lf 738665110243147784) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 801731998506172454) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3490135) (lf 891813885987291192) (lf 13356032135)) (node (lf 32439284441139) (lf 7527136372163099492404) (lf 32439284441139) (lf 32439284441139)) (node (lf 133055269986450) (lf 91265841004582) (lf 133055269986450) (lf 133055269986450)) (node (lf 139104933028069) (lf 97863514603532) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 6641530507245635469328) (lf 990900775847329862) (lf 5570453523)) (node (lf 7010591510958326464662) (lf 8855365009061525962828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057741) (lf 1004418177973239864) (lf 68725987057741) (lf 68725987057741)) (node (lf 9298289549712696230074) (lf 9002776801278559600660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51129237069845) (lf 112160655638556) (lf 51129237069845) (lf 51129237069845)) (node (lf 1441222253865320480) (lf 14966128703) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047258181) (lf 120959097602128) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 7453313358275015016484) (lf 17249050849) (lf 17249050849))) (node (node (lf 125906229436549) (lf 138550545711156) (lf 125906229436549) (lf 125906229436549)) (node (lf 51132727140421) (lf 1004392886789505044) (lf 51132727140421) (lf 51132727140421)) (node (lf 139104127590605) (lf 828737103596027912) (lf 139104127590605) (lf 139104127590605)) (node (lf 3457325) (lf 990883183661285414) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11476885643) (lf 3440993) (lf 7969903268128231079992) (lf 11476885643)) (node (lf 1089973376486105234) (lf 8265123228703135580212) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 135804116164807) (lf 1004403883382341674) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130791) (lf 118753161936908) (lf 16712130791) (lf 16712130791))) (node (node (lf 99516339626117) (lf 123154966773776) (lf 118754235842640) (lf 99516339626117)) (node (lf 136902151184567) (lf 9298167931624653324364) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053652125) (lf 111057050353732) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599005) (lf 8707691946493453205524) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345237) (lf 7600923335263932383260) (lf 14832345237) (lf 14832345237)) (node (lf 1468220762757849094) (lf 74772159913992) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7047274535) (lf 990910671653404760) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 7453376408669798318116) (lf 3326211) (lf 3326211))) (node (node (lf 126456052375686) (lf 131953878499386) (lf 126456052375686) (lf 126456052375686)) (node (lf 129757137707210) (lf 972858889748545556) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194319) (lf 765693303332175884) (lf 16175194319) (lf 16175194319)) (node (lf 3473723) (lf 7969822195638356869162) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 891806189405896746) (lf 90119)) (node (lf 7181033515) (lf 117660629778496) (lf 7181033515) (lf 7181033515)) (node (lf 61028331806791) (lf 122605479460884) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 81369229328396) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946263563) (lf 3162467) (lf 972878680488017976) (lf 1946263563)) (node (lf 64325255864371) (lf 8265006136212335362102) (lf 64325255864371) (lf 64325255864371)) (node (lf 8191327264458147414166) (lf 105014769614890) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781975) (lf 108857020432396) (lf 16577781975) (lf 16577781975))) (node (node (lf 810733704834072708) (lf 7527082309176361648144) (lf 129749620686928) (lf 810733704834072708)) (node (lf 136351858475188) (lf 123159127523406) (lf 136351858475188) (lf 136351858475188)) (node (lf 1135028616763637916) (lf 122609640030276) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17249050861) (lf 891794095449096212) (lf 17249050861) (lf 17249050861))) (node (node (lf 778273) (lf 7600977378459460927516) (lf 778273) (lf 778273)) (node (lf 13893165191) (lf 990866691188293640) (lf 13893165191) (lf 13893165191)) (node (lf 16577781927) (lf 120953259155548) (lf 16577781927) (lf 16577781927)) (node (lf 3293449) (lf 9002902910864219226148) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 8707854088174666743850) (lf 1409392645)) (node (lf 164933992267812) (lf 131955220676686) (lf 164933992267812) (lf 164933992267812)) (node (lf 62128917192783) (lf 891802892548751396) (lf 62128917192783) (lf 62128917192783)) (node (lf 7852679251) (lf 90166933094412) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3506545) (lf 1062950674377801784) (lf 11745222795)) (node (lf 134702322573477) (lf 7600977398250670227520) (lf 134702322573477) (lf 134702322573477)) (node (lf 51133398278171) (lf 122607492431922) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775554777) (lf 118754235842572) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 2214764553) (lf 9150449830861283524624) (lf 2214764553) (lf 2214764553)) (node (lf 12953542813) (lf 123159932829786) (lf 12953542813) (lf 12953542813)) (node (lf 106389051217826615441096736) (lf 108858027147334) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105591) (lf 7305658340891777351716) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 131951865233436) (lf 1826971) (lf 1826971)) (node (lf 12175256455500821782538) (lf 122606955347980) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7449960491) (lf 74772159496200) (lf 7449960491) (lf 7449960491)) (node (lf 3522841) (lf 8707854084876131860516) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4764852231) (lf 3260753) (lf 1098976173398458418) (lf 4764852231)) (node (lf 12953444497) (lf 136355548954736) (lf 12953444497) (lf 12953444497)) (node (lf 1522279352254513235) (lf 122606553202724) (lf 1522279352254513235) (lf 1522279352254513235)) (node (lf 2007157) (lf 891806189405683724) (lf 2007157) (lf 2007157))) (node (node (lf 10035389081661512728584) (lf 3416479) (lf 1062964968028782660) (lf 10035389081661512728584)) (node (lf 93696104730989123407757334) (lf 131954281152576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8191345281055680184474) (lf 891813887665029176) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255266907) (lf 738671709728833556) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361547) (lf 9298140877041540218896) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 9298240000213807661152) (lf 516155) (lf 516155)) (node (lf 1594336947366314084) (lf 990902975072010314) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 8658067569) (lf 7305712384087305895972) (lf 8658067569) (lf 8658067569))) (node (node (lf 6509830161) (lf 100067638165556) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 118753631862796) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 747672309497905160) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326245) (lf 828753596270444582) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79174032212100) (lf 3359067) (lf 990893079265837112) (lf 79174032212100)) (node (lf 11289920815357093109778) (lf 8265060178308352278580) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 65426781003847) (lf 1004418176765280294) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618513076) (lf 909828284765110284) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013723795) (lf 8855139796094808195088) (lf 8707854103567829532742) (lf 12013723795)) (node (lf 1515577) (lf 123158993305676) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406604316) (lf 1004423675531460664) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 70926889558109) (lf 7969795161945964691476) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10477894764999764770828) (lf 123155772080156) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17248559289) (lf 1004393985495842824) (lf 17248559289) (lf 17248559289)) (node (lf 7852564549) (lf 129749620490303) (lf 7852564549) (lf 7852564549)) (node (lf 17248952545) (lf 828752498369429540) (lf 17248952545) (lf 17248952545))) (node (node (lf 125356406513796) (lf 1490998) (lf 125356406513796) (lf 125356406513796)) (node (lf 59928820162573) (lf 1004400583371014164) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 8707691939896383438856) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3162419) (lf 9003074048749571244070) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 1098971775351947306) (lf 1106053)) (node (lf 102816082649227) (lf 136352327729216) (lf 102816082649227) (lf 102816082649227)) (node (lf 100949364644899552838074382) (lf 1099000914557960212) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129856946281) (lf 1062930883167813644) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5167620109) (lf 3178857) (lf 1098979471933440056) (lf 5167620109)) (node (lf 31339638464533) (lf 113261912113206) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 990896932791222314) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 972888576092618764) (lf 2039929) (lf 2039929))) (node (node (lf 712727) (lf 8855247882485865283600) (lf 990910672257384536) (lf 712727)) (node (lf 11585104751532957843482) (lf 8043744299713359953998) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778331) (lf 122610311200836) (lf 778331) (lf 778331)) (node (lf 16980549853) (lf 990873288056635412) (lf 16980549853) (lf 16980549853))) (node (node (lf 188431) (lf 8265060165114212745244) (lf 188431) (lf 188431)) (node (lf 1035945575865442438) (lf 1062972116733624328) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66528037642341) (lf 1099000919389798492) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326221) (lf 9002920925262728740900) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 828760192534904882) (lf 4630683653)) (node (lf 11142328850567594852366) (lf 1785946) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 105014366961700) (lf 53331750395921) (lf 53331750395921)) (node (lf 8255332403) (lf 828753594659684364) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892968591) (lf 3277173) (lf 1062958370958917700) (lf 13892968591)) (node (lf 16443187381) (lf 8855355995265201438784) (lf 16443187381) (lf 16443187381)) (node (lf 104576584825608357357961242) (lf 1004418177570586674) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 129749620686860) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5973155861) (lf 8265060158517142978576) (lf 5973155861) (lf 5973155861)) (node (lf 16980074653) (lf 131956428636256) (lf 16980074653) (lf 16980074653)) (node (lf 141302345474265) (lf 990900776048754758) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056439) (lf 6567806592340562624548) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 8855446047466539712540) (lf 1564815) (lf 1564815)) (node (lf 129206509478091) (lf 122607894986764) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 6789167522324991524902) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10134560903) (lf 3195219) (lf 97863514849330) (lf 10134560903)) (node (lf 12886327440) (lf 102266258800686) (lf 12886327440) (lf 12886327440)) (node (lf 12470512453668972421138) (lf 1099000915631702052) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 112434676557187077582389300) (lf 93465468026892) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 87970662170760) (lf 3383707) (lf 1098997064119550020) (lf 87970662170760)) (node (lf 101717107859607) (lf 9150593972437638709312) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810525) (lf 1004413779926663224) (lf 1810525) (lf 1810525)) (node (lf 16980599003) (lf 747678907372978196) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 9150666003643397701648) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 122605479125012) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 1062960569982378058) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 7969795170742057713700) (lf 8658034785) (lf 8658034785))) (node (node (lf 15100813469) (lf 113261777895476) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921869) (lf 12818645004) (lf 44535388921869) (lf 44535388921869)) (node (lf 110016824881924623630630988) (lf 8707628889501600137224) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309863) (lf 8707691956389057855526) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2885787659) (lf 3539291) (lf 7453376419664914595896) (lf 2885787659)) (node (lf 133602810945683) (lf 9298086853637220974644) (lf 133602810945683) (lf 133602810945683)) (node (lf 103367511432038939215052822) (lf 122606687420454) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135043461982748852) (lf 990893079265738764) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14161436819) (lf 100065222246416) (lf 990902974870585418) (lf 14161436819)) (node (lf 8120639543) (lf 8043744298613848326220) (lf 8120639543) (lf 8120639543)) (node (lf 123709890977949) (lf 1062972119954849848) (lf 123709890977949) (lf 123709890977949)) (node (lf 14020102025499227619420) (lf 828743699860488212) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10478164982626875768844) (lf 8043591149838238384156) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 178127595151364) (lf 860288693024784392) (lf 178127595151364) (lf 178127595151364)) (node (lf 15906676901) (lf 990907373118521426) (lf 15906676901) (lf 15906676901)) (node (lf 3162371) (lf 909817289648930852) (lf 3162371) (lf 3162371))) (node (node (lf 1324114368627269638) (lf 136351656640566) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 59929625468941) (lf 122605479165972) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211047) (lf 1062924286098440200) (lf 7584211047) (lf 7584211047)) (node (lf 3309875) (lf 801734199140040746) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 990885382684540970) (lf 1204359)) (node (lf 128655344124075) (lf 117661435084876) (lf 128655344124075) (lf 128655344124075)) (node (lf 1071978770998051014) (lf 1004396186398179364) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926084153425) (lf 801730896981164044) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 5301739535) (lf 3342697) (lf 8707809059874974351416) (lf 5301739535)) (node (lf 12416622771) (lf 105565599039546) (lf 12416622771) (lf 12416622771)) (node (lf 8120967257) (lf 122606955855914) (lf 8120967257) (lf 8120967257)) (node (lf 70926621122649) (lf 115454224498700) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12282159251) (lf 9150404794865009737744) (lf 1098997064119681112) (lf 12282159251)) (node (lf 12550758555) (lf 9150593980134220103758) (lf 12550758555) (lf 12550758555)) (node (lf 1827035) (lf 129749620391999) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 8117540251321749930004) (lf 1056863) (lf 1056863))) (node (node (lf 1319067) (lf 7896134290838605381660) (lf 1319067) (lf 1319067)) (node (lf 1622152) (lf 122605478772748) (lf 1622152) (lf 1622152)) (node (lf 1621361843598311524) (lf 134155384815720) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522833) (lf 1062939679261327396) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 7748461271151486107698) (lf 11074183301)) (node (lf 11745419407) (lf 2064508) (lf 11745419407) (lf 11745419407)) (node (lf 12396644407632502292496) (lf 1004418176631062564) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16443662547) (lf 91264834125836) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 3424633) (lf 111057654333508) (lf 44531361898509)) (node (lf 12148056213) (lf 8043708263219759530048) (lf 12148056213) (lf 12148056213)) (node (lf 121510733439131) (lf 122607492726834) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284664) (lf 6272631656766815633428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573028833030750228) (lf 113259361976336) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 16980025501) (lf 138554572243056) (lf 16980025501) (lf 16980025501)) (node (lf 9445746397716005191840) (lf 1062958370959122502) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 765702101975515172) (lf 2023663) (lf 2023663))) (node (node (lf 270365) (lf 100067235512366) (lf 270365) (lf 270365)) (node (lf 129207314800843) (lf 108858027065356) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 6272631650169745866760) (lf 16040943787) (lf 16040943787)) (node (lf 3440927) (lf 765703203097755686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3342675) (lf 9002983983354093436978) (lf 13355835527)) (node (lf 131954281660560) (lf 6863008549512073887796) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361344659) (lf 860288695038050342) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028083) (lf 97861903990796) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3422724115) (lf 3506559) (lf 134148204068932) (lf 3422724115)) (node (lf 135801968418983) (lf 113263388508236) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605901) (lf 122607895183416) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 765693305882492948) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 100066027552796) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047669792) (lf 122608834625599) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1876069) (lf 122609640030288) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 9002812838871671652388) (lf 8657838145) (lf 8657838145))) (node (node (lf 1008911880453062800) (lf 123157382692916) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 59929625469003) (lf 129757338238988) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104396091621) (lf 828737102790721544) (lf 139104396091621) (lf 139104396091621)) (node (lf 3375405) (lf 1062940778772856870) (lf 3375405) (lf 3375405)))) (node (node (node (lf 5033517067) (lf 3318163) (lf 8707755016679445807160) (lf 5033517067)) (node (lf 837769598330101906) (lf 131953475846196) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 135804250415303) (lf 1099000915765919782) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 108856349327372) (lf 7986798679) (lf 7986798679))) (node (node (lf 3557007381) (lf 113259361976336) (lf 1062960569982451786) (lf 3557007381)) (node (lf 8120705081) (lf 9298140910026889052236) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218701) (lf 108858027065412) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599029) (lf 7969822183543728963604) (lf 16980599029) (lf 16980599029))) (node (node (lf 10805813397) (lf 100066027552796) (lf 10805813397) (lf 10805813397)) (node (lf 47834057990151) (lf 1004411577682149384) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449944167) (lf 1062964968028889170) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 90166933356580) (lf 3285391) (lf 3285391))) (node (node (lf 100067236438150) (lf 1523770) (lf 100067236438150) (lf 100067236438150)) (node (lf 129757137707210) (lf 122605479264276) (lf 129757137707210) (lf 129757137707210)) (node (lf 7449731119) (lf 1098953083654373384) (lf 7449731119) (lf 7449731119)) (node (lf 3359035) (lf 7305739408983605051434) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 872488965) (lf 3162439) (lf 945849387216158762) (lf 872488965)) (node (lf 2885984269) (lf 136353133035596) (lf 2885984269) (lf 2885984269)) (node (lf 8781650092016033906830) (lf 1004403882979688484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194349) (lf 909817289648668684) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 3285391) (lf 8707836081472738623544) (lf 9731956875)) (node (lf 12148170917) (lf 8265123232001670463546) (lf 12148170917) (lf 12148170917)) (node (lf 16711950553) (lf 860288695843356722) (lf 16711950553) (lf 16711950553)) (node (lf 70926621024313) (lf 129749620490252) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 14429905047) (lf 7600923328666862616592) (lf 1099008059235991656) (lf 14429905047)) (node (lf 138001260109995) (lf 123159664394326) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555800657) (lf 134148203995204) (lf 53332555800657) (lf 53332555800657)) (node (lf 974943) (lf 6272640672762163413028) (lf 974943) (lf 974943))) (node (node (lf 1826977) (lf 9298086840443081441308) (lf 1826977) (lf 1826977)) (node (lf 50033081294923) (lf 105014500835340) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449976939) (lf 738665108095467528) (lf 7449976939) (lf 7449976939)) (node (lf 3326229) (lf 972867686445547556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1543577607) (lf 3539279) (lf 8707691962986127622194) (lf 1543577607)) (node (lf 131403384971431) (lf 136354072559706) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755344) (lf 990882084351082532) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16846315731) (lf 1062940778772611084) (lf 16846315731) (lf 16846315731))) (node (node (lf 44532435656713) (lf 3187075) (lf 120952453726276) (lf 44532435656713)) (node (lf 9002839869819446395028) (lf 9298086860234290741312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 120410684874907) (lf 105015709040696) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410180837560) (lf 7305649324896429572116) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 3959660571) (lf 117657408552976) (lf 3959660571) (lf 3959660571)) (node (lf 138551351525532) (lf 9150593986731289870426) (lf 138551351525532) (lf 138551351525532)) (node (lf 942181) (lf 111057050402890) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 8707628904894762926116) (lf 1958079) (lf 1958079))) (node (node (lf 270353) (lf 1425454) (lf 270353) (lf 270353)) (node (lf 981897982156300426) (lf 6375997452) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224444023324234301610) (lf 738665111048454152) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178789) (lf 9002812839971183280166) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3539287) (lf 909828284765208632) (lf 1122313)) (node (lf 30240126951443) (lf 7600923348458071916596) (lf 30240126951443) (lf 30240126951443)) (node (lf 133055538421906) (lf 122606687125542) (lf 133055538421906) (lf 133055538421906)) (node (lf 139104933028021) (lf 1062947375842476044) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659219) (lf 7084252365015470014480) (lf 108858631127110) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 9150512914241415659596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555702301) (lf 972882535221231672) (lf 53332555702301) (lf 53332555702301)) (node (lf 2072701) (lf 6789203541226405904404) (lf 2072701) (lf 2072701))) (node (node (lf 51129237069837) (lf 113260167282716) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581241) (lf 12818645087) (lf 1581241) (lf 1581241)) (node (lf 7047258149) (lf 120952655151184) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 828752496758816804) (lf 17249050817) (lf 17249050817))) (node (node (lf 12080947332) (lf 102266795671606) (lf 12080947332) (lf 12080947332)) (node (lf 59928820162629) (lf 860278798225293332) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298240007368016167116) (lf 7748461248061741924360) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506477) (lf 91266445082662) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13624369291) (lf 3473761) (lf 909828286778523704) (lf 13624369291)) (node (lf 1089973376620322962) (lf 8855446060660679245876) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 118211661586583) (lf 105014769516586) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130775) (lf 120952453627916) (lf 16712130775) (lf 16712130775))) (node (node (lf 810733704834072708) (lf 131951059927056) (lf 1062968266563715152) (lf 810733704834072708)) (node (lf 136902151184565) (lf 9150666036628746534988) (lf 136902151184565) (lf 136902151184565)) (node (lf 1135030266232520908) (lf 122609103093828) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719085) (lf 9002839851673342902292) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 990879889489084564) (lf 105563585773596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1468229558850871302) (lf 74773166686216) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 6912794663) (lf 122610042863704) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 891802891542118436) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531652230) (lf 136351925076026) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129757137707210) (lf 1004421474092253204) (lf 129757137707210) (lf 129757137707210)) (node (lf 16175194287) (lf 801722100888010764) (lf 16175194287) (lf 16175194287)) (node (lf 3506491) (lf 8117396148228301717546) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p39591 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ee3b3853aa427252c04489b0a41f483c099812d1c01483e736812b1c110f5e90783d71cfe0f4c75643d7a41e0f5c1e88e82a42315741b743d787ae483e74a8e9107d239e2906c3e507c20f3c85a520b8e5e1c9435e520987b20f548695207805647a240dc877103548162b886668f3b21dc3ce52038ada1c3433352018e1e19a28ffc3eb02ca460c8cb91fd903a1e7e401879ea3f71cc4392856f0c4547e62a785510db947de2a5854d0db944ce2c491328e6b1cd4398872f03ea0b940d4824488371454052841aa3eb1dac29c51f38be60d2c04a822ea3e317cc2e4861aa3df1d2c1ad51ed8a1a1d4c219852a857b0af40f251eb87be47a62b1836ca3cf1f9c3cc51e5a37e1d643a051e38a3614641c751dd8ed647728f0c24500f602bc1e047e7917e1f9a8efc2b103cb00dc0f251dd8a2a075429d51db814a033a8ecd1d90ad2159486c51d99ef215847bd51d7a3ae430c2b3910aa3af15842b190c4a3ab03bc23042c586920b128e9c783102944861a29120a3a300941b651cf80ae02bc1c751cd80ba472e11c81faa3930b2489951c7a17a0fb474c51c588a62c12495c433084e24aa8e1c8050fc3233c3f041af833a06bc06751c190f61ea646387a8a2bf457c41d51bf8d9a1b2e3658554a37b16d430551bba1e2430c8da90b0a1e343c41ea83d31d3d43c687883ed1d1946e60c580c4a36f050425851b587b60f4c73d51658a3602bc8b251b3a366430c1f58e9ea3670fa41f78e7aa3633a6c88283ed217d46be4068881910622028d6c34f0db246ae2fc8740a34f145c1a786db0e81467632180ef04f5466e31985550cfa19aa8cbc28d01ae03e28cac55f03b546362bf804b070146260a6801aa30b01843e0878391821e0a3b8c77121391dee3e2877b10360dba8b0c81306dd1afe36887408d771afc39386baa1231d6c389477790b2233c3d04771873641943bb877120fa02047fe91891cd920ae8ad88128ee31dc41e490868ee31ddc8c290a122c2189c848854500d200642ab854d06d2204c3b8882b0756128c22f5161a2c241948bdce6d07c2421a8b0d161213e39b42ab918521421ddc832836910361dec3e2856f1ec6463400c854d22f63ff40ed82810516462c81c517b8ade087c7b151618eee458483e8081233a3ff28b0d1951ec641948bd91970ee245841c95197a0ca1ddc00891852142204c8c19196a2c316843bb91951ec641948bd8069003200542a68549105621341d583a90946100c1c7845f08c61534671909122fa112c06e80d92072458477b51958b8246140ec85728eef4614850877723363d8c8d3919520c946a63748652a34f0a541458ef7207200cc8d2c0e3003546568d287c50ef6206c8cd8f63006246528d2d19b1ec600c42ab81daa347206c3bd91a18f8a076a8cdc777006a15bc84f9065230a155c73683ed00560dc40ef82810ade427c01a801b01a242842a588130ee21f9c14f90390c52099c186821b04463ff2429c28103bd1dde007877710a641940179197a28e3bda429c8530eed46362b788539ec600c483247778eee39b240fc31703651dde8d08ffd232e41948cd8f630ade427c02990730af600ec00b800f0aae0fb41b688130ee2207c1bf84030aae15bc84f83ed06da4614850854b231a15142d0907d078a20643bb856f213e155c0ef8281056e214a8c6c55706da204c3b888870a8e18a48c69038913722d444d51a1a32e466c7b1856f233f427c8cec2231cd9466e00b91852142155c2a681db05020a2c81c827d062246667fe821f1cd9465e83287c50ef6206c8cac55706dd464e2a5821890a7214c77b51858ae23d8c2b69185213d45ee1ef908690a7214c457917b0ca61ba484d51918eee22bc329518f8d16047c170518d8a9a0a7c8c5c31104f94626111821f213e15bc7b15187905622fc4095185844a39b28c1c567230300bc1b8517f81b203e28bec68b023e12228bdc4a309664244313917981b211323cdc7c3113e1e6a8bbc4b1032a21a446387b4a2eb18942aa48bb8f4a220c45d41098d9e1322081c1090026040a8b9c5150a7545161e69144a2e3038407f516f8b7a02041e0516d8ca2150c2cb516b85720a7c776516984620862070c0e101be06ca8b3c7e7117e22aa8aac57d22b2165c3e4d1550f914596304841a883f146c304841ea2c7016c00d512d855244b28a2c00322891f4628d841a8eff1dfc3e8482790ee209a8b0c2a504f5457e46788a0a2bb22fc415515b8ee2207a8acc00122af15f40f75155917e223a3e9c8bf0fa5454e156914ea2a32084416514f86be0c2a8a6c77710a5452e00091498af60dfa448c5970eeb1dd44485147856e077a3f6c7770fd920863ba8820a28b16841d451438562077a3e5c7cb11821fa28a0c8c10f9544fe071810690671dec419513d917e1f223eac8b50fa944ee2be8596a27303243c9c87f0bd322943c9411d8232047400d45e58bd2152c2f251378236045c00d51358d9e052c264513380ba07f20c8c19103161b1418786f122631fdc46788c286bb0d141ae466f81120302334c66f0a9a19a2897c23d042944b6071912b8c7209ea579cafb09262bca894c14702960f0a893d12721020fb482f512787b60f5483551258ab61a6c326512385920c126ced1231b3a007c0118dfa9b3b448c6d780291b39448e0108027005a367a890c1c906b5) (ReplayFast.packedGroup 6 0x201a97ec803095d4bee0e2808d25c14be6101830e9117222c97bc85b08dd4a9e0e492a6a5374a6c30d52f58a5a49cc09d52ed81124bb296fc75525bd4bce3ae84f725394bc63e3881ca5df1e4c29652ed812a080c06291f30fc31f843c852eb8d920e7c25852e986b61e9409d52e7a26e0b8a972c4e123d94aa636d84cca3db06f4219808923da4aa443f818b0bd20312971c11508dd4a962f892a4a5c30d7495780c484eb1b540a6827506454b7e95d92dd9152186a96dc7a90f69232e37887b18f62232a724c2251c914b660a186c9061d392e725822520454b5e13882dca5ab01440fd5285a50a0d228dcd1b902d54b4e087813aa5a31d2c1ae52cf8ade0782966c14b09954b2e0d180cea5930d8c3b652c781020fe2954c1bd25514b161d88082a5870eb48b252b98e8e4ae48f648d78d8a235c2f98203252f22843f087f7252e08ba0c8c6c50de2064446187e1045d4b060e784f90a714afe0aa86db09954af61c1841d0e6e122a95dc1bb256d4ae643d887f115e228c95952b78eaa0d7295ac4ef0a714ace378871b0c354ac62ff8622a55f1e54406529989f64a62115c35d04561f7440552ad8eae0d72955c03503cd4aa68f691c102d54a9e3ab835d235e0d22952c09708154a8e09f816aa5431b3c26548a9901e22a294fc76f10254a760e98538a5374a4c2965299839e14e23d2c7a510194a5e0c5830ea52b0d24949c881114d4a4641d8790a51f0d7c1a1528da29a2062945c3d51ee14a2645788cca50f14a4942c6f1250722bc43d52818f26031a93fc1cf22e5493e40d87baa49710041fd83ad0a0548d61c78396a41301e404087d0a40f013402781b2a3ff1de43dd5139886644e48f651f5832a22323cbc0c50c361e5c45451f18bfa10728f7c56724cd46de2fe8622a36b0e0c24551b3806a077a8d8c7492357138429451a99146186a8cbc801110945ae077864304f945860078017020d23662b3916084870d4c12148d78e8e47c246ac5612351234e8d991b08cdf06e433748cf8a2e493a463c3db241123161f692069183009490846cd8d9a46aa45fd24b246922e628a91f4916b0d148f748a5805e47fa441c50f236d21de1e691b490db00bc8cb452b856e45aa117c34b045d0d26286852a858f0d24163435b868a0d6a1acc34506b10d5e1a28356902300bc1b544b18a1e12c2205c51308151ede40887b6901f20444074801902220023d3c8110f4d1e5e4088796832b220c0ca47af91061eba41cc883107120f6441883c9007220c436479591061e523d2c8830f490036401800c8f8f200c3e3478f90061e3a3c4c8030f111fc640187f08ef321dc3bc487590ee21d2424c87710911e3643b878c90ab21dc42a48a3914a228a3f2c8a50fc91f7645287dc90b722e442d48af918e2312434c8c710d120de46388368ff3231c3fc47d9918e1f62444c8cf11111df6467877c90cf233c4334859919e216241dc8cf10751fde46787f6913f227c4574873913e21ca432c89f10c921c645a8870908b22d4422482f916a20ba3c5c8b50f1521864608860908723044214887917e221a3b7c8bf0edd213645f884c8e47235439148d191b21c8a466c8d10e45223646b87229117234c3914889919a1c8a2a3c8890a8d221e44385468f7b22342a347bb9116151a0cac7bb03291ee63dc81948f6f1ef40ca47b38f6e06523bec7b3032900363be800c8ef31de400647738ee600323b7c76f001949f620083c2861f0d1c18744af8a1e12ba235c51108d511b6288846c88df1444237440f8a26103a206c513081914a628685288a4b143429245278a1a149a92cc51724b1494e0e492528213145c084453b8a2a14ea8e4c589239147b60e391eca4f71d5c89051d58c86475289ac4f5226949e601b9142848b0d4c12244c58a2e131220cc51b0831105e28d8416883b146c20e42df86a20b7a171c35105c50b961a882e486470d3c191512f80f244ba246c5190919122e28c848a8913146424442dd86a20b72170c35105c1121628c8484890f146424345378a2a14da266c5170999132628b84c8898f145c26344cb8a2e132a29ac5150a6914ce28a85328a73145429c42bd8ae20af28bec51922f9463e1a8918ea3cf035c13291e701f149de0be8102a4eb04dc939c87d0f4722e43d152718c2a3d7a8e6c58923991ed63da8194a4df00bc1b7526d81f247f41b7485d910621723f9c8b90fe549ae8b38264a4d3498c32852678ca249961b79263903622c2930c23324bf01e410c525d8b0e1ada92dc5d10bae155292cc1530211090e3a082430365495e02e8589071d495605580a70035494e28687570a5124ae216892aa4a300d4914854903c5493e0a9809f03651ec640887b0a477072491d452d8a1a14b2926c5fb0bf2155245bc8b9116d492e17b82ef13c149260dd923b1461491e0198066a48b08c410b52438fce204a91fc643247d490628c86870712122a91fc0ef08b948f69128554a47714343ab8529235e0d7291cc5bd0aa948de01a805100cd48d650782ed13dd48ce072845ea4634894914522f80660404916c01700cd48ae28c8515094148a602881fca44f145c28c8458a44b161c2c18740a447039422e51ab8eb646aa910c56f03c5487e44a878790ee1e1a90ec5bd0102086a90dc7450c961bba90cc55d0b2d485e2d185ab2171485630386030aa9)) (q (ReplayFast.packedGroup 6 0x153c2f35417801e078a628c21718a20852688cd110abe15746104d119a2215ac621541582fa0cfaa09c60d0bc9316e2b686650aa6177a526cc5b149950462a4854f0bc5503e0879387281b22ec09b540b8ada1c2c3325409913e1942a03c4b308b1316e62d93cb072d4f7e9ef89c6a80b206c46053fd80624ff40ed54038d36276aa00c5530ccd4ffe386866ca7fb1f043ba93d2a7f700c4948c77b03b5183e01287c5103647448f583ed07a615ec02187bf0f8a1f048ad87870eea45240308595037e025c3079290a7f30d3c1a993f78b7a020410e53f590ba22329f9d3150b292bce2d1888681db2bcc0768af0a7e316ac1d44af388c612545794c6d8ab60a3463653eda29a209298bc55f262e465263ac513013a0652636c62918d9316e1a883530b1201740ff4c518a9e00540ff4c11a3460dc25cfc57b06f529365268c1118b6314410f8b9e98db1a643284c5b949a30449f78c5a98af18dc3324bdf81de190c13f4a9b8b62177a529c57103c529369f88c57149a0d3c396873b06a60d3415c8c7517be31b435b869b1536294c1018c5118a7085c10a854b0022078a5efcc6d149a0adc5ef82b918ea0a7c62993f118ae0a042ad93eca7e30aac52653ef869e0d4c98353ed8c52035c17682650fce22ac17b8650a7d718e413c53e18d620c129edc70b0cd94f661a7834d06754f5e3478304a7ab15ec02183808f371e6c0ed53d38af648629e6c471244531c631880dd0895295e0728104949b295c62993cd14992966328889f0f85295e52c8c1106a20d349eb8a4d86a20d4c9ea8a4d069e295c52c8c110406314410b85b318b731c41128b9e94b34cdc9f48c5318b64f541a8834d18ea4f645ef93e127b6296431482650fce22ac32882f727a54fa61a7835104f209dc2a693e78026079a9edd3cd051a314a9eccc75069e0d441a6936327b6314c1438c5727b20c0a62dcc6d0aba316a9eac351069a0c049ea53e58c5219429f1c70d06754f861a7835101a2035c13b8c52a7ab4f541a68c5727bf0bb44e553dd86a20d3418053db98ea0d441a68c6d27b2276c181869b18ad4f6639683510e760d3418086b6a7ab4f346298351069a4f5460893d785064f4a9ead3cd18a60d441a693d518ea0a1c9e953d5a79a314c1a8834d057a2f7c14293d38602315a9e8c035279f15c40f353cd869e0d4413c827726c6153431c801317be079c63a829518214f2e1a88353279301440fb539f892a4e7a9e3c3470d8a2222970c1c525c1115622a848ca637190498d53c58d8a1bc29e1cef5211e0a547af426f84de03c431b82bea783022c0dc816aa77f1d9c94e53bd83a614ea9ddc07b07f5458e0d980e922c54ee6339810f038604dc3d08859276f11bc9dac373072d4ece0aa86db09914ec63b186b8a75f027c050801aa65b1d7499653ad8cde4abe957835aa757075445c53a98d120b929d3c74909a60d229d2c4d1073e108487753a383a645ca94cc1c708524a629d0c4e102d54e7e087867308d94e762708a36a73715ac1b75399a26e006c13582e0a72f136c59950f585de43d29cac2ef021a19d41635393a726429c34e911ea7271a6435090aaa723125458f538fa43a133403e938d829e006a9c5c11f09194bd60e192f4a7131b0c8f953878ce61a8a87ac10d129542d61eb88c7216a0fb487a40ed892e2bca074c0ed01d206ca9c2d0f31d520f54866538389ba137c26889aca70300cc080537f89ba137c4d5494b8e9e070c24b92f4927b4dfc4a5842112794dfe2178425162d4df63a586c309ae4c0a9bdc34f029206ca997c0ad0bfa4cba99fc14b0766132a58dc2190c024cfa4a7d37b168a253c2148b1aa6f74dec219842b162d4dee4a5842712794de630480af08394dde931864ca58b02a49625375854a07929b9c17701c14dc609081b2a6df4d441b6536d8b6608628e1d1c3045d4ab60e492aca37318e433551a989c6171c3a381bd085a4c348d491f28feb06e43ca87af23710b1608a8679032a1fd41625321a64203129b2d365029e09da9b5c56d0ccd4da602081f0a6cb46749b28278a6cf16ec10d49b18d861bc24c8c9911362138c57d499189c213744c853658c8213229b1c0e304ed4a1608f848aa5074a0c3774191840606428f9c74925091f8e10191f30fc60c3a9b0c3ad26b920fe3db883ea6bf053c0d9535d8e4a1ca426581a30fa14d6e3d8816aa6b31ebc3ff47e38ff21f8a465c13f0d8a232c0b553578f461eca95cc5c908664ae28d4c87f0e3646a29aac78f10394d4e94f836ca6a3165c9a7c77510294d360e79308a697038408253498066481c00d53478706105a9a2d20700cd4d0e9418528a6831e8c404835aa67f16f43e8533d8bb6188a99dc03302094ce62a585530cd54cde2b881e0a66b077c0f0801123254cce01a93318ade079a948d29108154cbe1c3841ca65b13dc29c53118f264c42401c80309614cae0e784f926114ca61ae932782d61ebc4065299812e031231ec75d2531051e31e868c828b05140a3801aa64b043409d532383660b5412253218bd21ee298fc74b25f520ee41d840aa63b1a0c3a0531b8c7a1d0298cc5f7045d4c5e2cb93158eea1f02989c80d110214b2948d29101894c4604a80c4a61f1cdc122530d89c21d241a4530b827e1b1418753098ece14e2983c5b3042d4c163a5930386ba4c0637892ff915e) (q (ReplayFast.packedGroup 6 0x125c9c844af980e365c0ae8627022a159c1b88819113e19343288281095e49dc6c444af894a1ba46a68d9329da325ca738bd282bb04546cb856706e2206444f88130fce20745ae85190a16145c6ba91d5196e53bc022c6290f3e159c146886d01ae194c32881b70282528c133826509b612bc086886b10de1fcc40087b7272a011498541159b2e159c1b88819113e20743cf88130fce2d7428c851724ea35d48ea8cb70c5253c46c494c9180e0a3443680d70ca206dc0ae8265022a138432941158a2a146428585170a362cec5898115273e026c42d87b2a9e3365c40c889f103a1e7c2b394f10dbe146428b91d5196e1454a648503180e056443654f19b2e146428b91d5196e18a428a864d0d1e2c7425094f0a4eb365c2b383711032227c409884d0c4e111c22680d929fa53fc93a864d29a71a3c24a94d2a9ff1cac39c82e70d6e53fc24994d2a9ff145428b8b26a4eb145428b8b27021e070c249874924ea14a2a7ecd970ace0dc4409884d0c4e113406c80db0016111c0878819113e20743c78b5d0e56145428587390a2e146c5938b0529e2070c249922b0d1e1adc32682e709c204dc3d0877d17a6025c04854fb8a96086aa7cc05323c553de8c88818a8331524a0c54f5858632daa79c3d506e153c628a8517164e1cac39c8d7f0d6a124459554efa992301aa59c5190a3635fc9f194b2a9db145c28d94eb810216f41e254e98c7209f2a73c21f2962311aa72c70f0a05538e2028d64a9831b7ca60409b8132026c3b754e1913e1932a5ac19f034e52d40bf54df86220ceaa6ec5190a2e4752a6dc311067153661f58370a9af038c08254d5855e1c4aa69d22b1afd534631c866ca967119469a54a9833e069c0bf54a78a3645bca57931997a6325c1118d92a387027498c51b9857a311a430c861102944863ab9121013a17dc8e1478ba95e2f4c1f68d928f0b1e2c3c24a7b8eaa0d62377d2ff0ddd0ad65e994a7179229eca5994a90d1e1a845d782b5035a146439c851b060e46e417294cda4ae0e4a8dcc56d237152a653d94b317a61574a54889510360dbc01882bd173952ce53d94a717922f4c2ae8bdb0d32533414094d12966499aa68c5190a2e18943138bc5299f039423054cd8aba52a444a881b06de23040188b6126662e72891c35f224529eea538bc917a615745cb802f06de20543ba8a7b17b61a64a544a7b972e2f4ca538a7b0d1e00bc2ae836f102a1dd4a5454c58b2218342f04a7b972e00bc2ae836f102a1dd4a548bc90d422ebc1578bc9172e29ec901863917560a24a624a7b8a2a146424b849514f5529ea538bd2a993146428b94c8a9971adc91552278c6e489aa64c0e508b5531e28a851924ce1a3c25054c5a59e2e72a61c711298305f428154bf8ade52f615581e0a97300d491054a7a94e52e2a5dc29503b552e6a59855d06da20543ba94a9296f1a3c9154ba39772495c5d154b58ade0792a59c031005e2e745cb94b18ade0adc0f254a7878e52bca5394ab179952be28b851b295b16c41de54ab8a2a145c38884fea953157428c851b27a62ee492b913b1745529e1e88bbd87d62ef2a52c5e50bc216c41fc46f38e921bca981c74b0d864c0aa51c62f0d8a099aa50c7610d791afe3ad86bea93f4d3c2ca549d8aba452aa4dc0e908b94b2e0cb92caa9330c3410d5497809607baa19c07107b250ca6e7c21f1b9d520e2d99482a92b09f4a49c55304355246188921ca91f4ecc1e2548d90aa1fbaa45c7610d6a522639b8622a90f112c0048380a90b0d7c19d547d8882133ca3e54838622086aa40c71128f551fe34c8498a86b16c4a1a547d898a12941ec8ae4a8f716cc2f354798b66178aa3bc23126d951d63438554a8e716c41e054718432153c0fd546f8b7a0f0aa36c011043151ae27f814b0a1151a627f850902961332a33c57d008207baa32c28b1dc9516603885a128b1518e2bd804306fd518616481fca8bf15f49b4545d8af6165aa2dd1410ee551661ed83a8a86f0fb41b6538b8d164e2a9f1c38f00a60e6a6d2c029004636928dcc2a923712e669468370972b15ac3e5c03103b514fe1a7834d055e4f8a10ec21d176107b65ca87bf03b614fc29e82650f9607b25cad13d0fce50da10ecb99043a2e525d4c2af0cd1087610e8ba90512514aa2bc2af0d624802994c1bb2651515614a9290a8a715ac9fd479b8f3603e2a28c0dd0c62113263acc751119513e2b6866ca89b16c42f348bd901e22f23dec2670fe21ef2a25c7510d4622f4407835aa8931d441ad544787d247a2039c4b3077d01160398045001951160728100a8871f9c13254418e1e50eaa1fc54b287b154c332543b857619a2a1cc77f103950de0f6854304c9087610e8b9927d30a7c9f44bcf85324fa210ec1d91a2208745e754358e22179a9b1c041283d326e2a685530bcd08761a78351043a0a849b14a4f8d36194210ecb9517620874018877b232908765d88031149a15f41a7835106a60a0414a827704f2006431285530c72087464d836f1026221c1038209149d50ce25283aaa86315ec021859500c210ac1bf542f8af650b630a8594a857018490f8594a2a32ec410f8c7ea2971a842cb5145880a45148a8914aa85315ec2ca5427a2a20ea2a12c63708b9508e15d8104a8430a440ed541f804a0dbc8e98060a83b209c3dd541b902a1dd41779218a833) (ReplayFast.packedGroup 6 0x169403686910d2a16a439188a30b42150401484a50c4e156c1ec80710dc6215c42788510f8e1dd44178871232a16541d3864b09ca109c30d46e38b4a142c2d4888d10ba1294223844d02264eda0aec1630172057404845779a425324683862700da156c1ec807116a6123c2858a8f194e2cec61285770a8216ac64186e3112222b2371c64d0ca21b7c140829119860c44a424577894a189c2ad9433106220cc44f914d0f761934223844d0aee15e42bd86e30dce044c4454b3b80e20f642ad8a8f194e12943138b530a162cec223844d02262d74a1988311066227c3dd864d0aee15e42bd86e30dce222a5aec5a10e66347259dc851105e0eac2d094b11a392a3e25286270f0a2144426882f11560eac32885a10516347452ad4b118490796316844300da1cac39c86b503ca33fc6908d0b0d32295425294c91a0d295628b8b2a892312ac25491f483cb1ce4221872b0d6a18b4036855d0056536440e87c70922079434d869919c629545478b850082507c05d8d5a951f00cc5478c3b232a0a0414594d719612a3e019914294ab146428d94cd18d10796015855d29b220543ba8a5503c921ae28c851b18d2495c696449180da12442be857b12811246036802b0aba53646a988150eea1ce439586b503ca12444358551151e2ca61b98392951f146428d93e31a7912466c285150a32145c6bd84a5164e124458e4a558056157428a85170a8615f42bd894129b22cac598881909a653824a0c5190a3631dc92b8d3c83cb07946a994c90a2e35ec2528b2a90d7146428b94ce83cb00ac2ae85150a2e536440c889f03ca2cac59884d309aa193432a8b3913521894314862705020cbc657878b81c609f20f2c55d0a32145c8ea80e508c218942a9854d0c9a194436f86e9050207943c5828b298a32e23c5c55d298a312a316c4430c5a00ac687462d9b1e53246b8862700da156c6a4807107f2343c1ea85190a2e146c5718ae515ae0dc422283a10c5a204a399c56f26e912c628c851b0afa15ec257cc6b24ae34c2221c06d0f1612c42578d0f07f2110a316d15d0c5a0ea2221c3d5005601b42ae92271ae201c428c85170a362b8c5728ad706e2110c22283a1102618b63b7888700760ddc31644af89621ccc1fc89410aba51f41ec9227095e21ac6bc4941a44e1ccca3e8d06910b16cc2f0486fa526186a258cd4919fe0fac2588d5107f221ae28a851715ca2b9c269870d15d91e2e913819f034e145c6018bf302fe2fec25289a317e6300c9138bfb094a1ccc28a851728fa2c9c2708b2d0e1a0ff23c2c4a528a119de3ba8590895f0fbc015837110264574257462d8aea478c69842a98c72038c154827c8963089415e8c2c895f1684a198225057a30da1bcc3f5295d05763c2806080eb01d428a851902ba2c8a03ac5150a322002036cd1500ea0de4036802f006246e460343798aae158c2b58d93188e01d41bc83a3856607821bcc07519d60de465b83a305722742203ca0505da279a1d1c2852962301a1bcc0750c720a9c9ff406d80ea489c6ba806d01a2036406e8c07196e0aa431c827d020a00dc5e98c47043e0c4464b406d895e0dbc40986770f1634d403a8519091e21349138d750a2e146c1bc8b05163a113404d83770c5a1dbc1d1806d00ea489c6ba85170a322c74233810f0a362c140e18b5d0a161edc6b284070a4223421d1c5170a322c74087851b160a070c5ae850b00da1edc442852724a610a42138ac312820934594406d80da2f4a1bcc4af06de204c33b878b1a6a01d49138d7506f20e8c25384ad1b12353493a94a6874719dc28a85190942538c0e1884d22b601d49138d7516ba142c04d83a30896150c3128631070232dc258862d009245da258c0750a32133c26984d5164a268432f832f04fa038ca5443a388860e8a1bcc4af06de204c33b878b1a6a123c6b283790ede12c46a694ed192e01bc5e944b180e22f4a1bcc075244e35d428d85191606119c221810f03862d74285804706f2221c2ce886b0f6e0654442886f096212942d08d890a52364c3a4870b161912c63638b5d0a16353425894ed0a42325c2d3888c90d7145c28d84a7095a36246a6927507791ece025857f06fd1e2e03a85150a3212843588ceb035a1ce428d9257072231bc1718b8d1aca04ac020941f180e10a489694f5151d19de28a8a308747145c28d837706ea1dbc4438069074616741e28d4c895f0dbc4098075244e35d439e81b10a2a146428b851b1afe12bc5938b1f160e110c2328d3524ae52cc2ba888707423534a768c97048a081c52a44af9afe124c28c8a2c80eb01d41e38d150f1635341ea8bd280eb01d468a415d89262cc208ac72b0e720b9ca65407580ea00ac5e940759b2e159c39585150e720dc44098819109a227c08a815d0c4e12bc06c844b167619343288281052a0a4c07b8c4719d619dc3d98075091e124c35a8b308f671b94a5f8d928cef365c28a8d8909a61ba44d294b51b2501d636186df06e2204c426844b021e20743c78b5d0a2a142c28b851b099e13fc93a886b1a9a2f4c03a8071160e02441d0809b0ede221c0df87b306ee19dc97b5275895a3534435d4ed10d501d60e1852910fa21e43d188670efa04ec2588075016a024259dcd9702ba189c2b383711026213425780d929a6112a435c3f5263112be28a8519095e1a3c9158d7f1003)))) (q (q (ReplayFast.packedGroup 6 0xdb2024c4450092026424894c9094e05f42bb8d791b36189c0368d1d081e12ac625821f19320e8440e88190f8e227c2218d9b0a8a0d7c23483390dbe0c44329828b197115de0be85150a2e53922a2ccef00da1cac39c8d9b0d6e1a6c14889da89230264024806d094e15641128491095700dc8a344a9935202244a24491a99201b428a8517184a30dc0be85030dbe1c3c62783a10922189c9bb44a7805200ac00e91471849111604c844500911296014840a89231a3c34c922b187511b60338b6488d30d7c1568342888b145428b94c288870a048ca440f8abe15742ad8c25057a3482205c01d0056488461244098b66086a1d0d4f306e20f846a0437b8afa15ec162cc1324ae30a214dc1c90eae0d6c8d7925282bb16cc188924482230d7c12c40db806a096419881de813b1c3c27f409997de01245f9807100da157401583d506da036c60485a1013a1b7c04c40db805615741b688150eea20743c7851b03ca145428b859501b6140c0ac809117ee10cc2158b0681b71574015836d102a1dd40f285970d1e1c2c607869924562ffa04ec81711360f542ae85a10b9e18545fb409980922fcc03683d5005615741b8881322ba01c41d4881d0f1e1cf439585150a2e17043118bf707f61854282894b15f101260368519033e069c285851b088602646018bf3169e05fc607807107b2156c5f7802b29b2204c40e8815227a45743c78775013a123c0f28049075616942d480db17e2495c1c88be116c601040ae876f243207c408886910d361a543d3813681b7303c6018bef0ab600aca6c881322ba0f64038819f034e05fc2478049074e10145fb404983ca156c01594d91032227c409915b169e14642858517094a12a45fd91d517ce18a406d86910d2a221c2d283a1111a217414d846b08da01241bf429b8a2a146428d8b1109aa265a0f2c5190a3615f42bd8be124ae2fc206dc6290c9a19443748287051630245f594bf17b902766078c0300da1cac28a87390a2e2ffc35a869916562cc426a89a8813318b4221806d03ca53242bb855d00560fac04c809d1a86354c31383711026221c28c851b0afa15ec63192571a4902761f5802b00da1574a6485190a16146c03882c516b635ec06d88c1013a204c40e881522b644f48ae878f0eea0eac1d4815d09520a6c695925718ce15f4020945f03de165c2ca86750be6043434a8490853715ec021840905360e02162c3eb005650cc089d18706e1036e036855d29922e041c883711a56204c8ae83a9080a355a04cc62d088607942bb83eb005601b42ae94c9091e145428585170a3615042a2809916b6350c6bd80710b4a16a41b88813103a20643c7889f10e6036c5c083911a56044c023804907f2355c2028ad915b612ac26985230efa44943d0813a822753241c88d2b22b6350c0388d7b0a8a15043b783812292034408983a10e45036ea6480db0176355a14dc5970d221a549fa939e81b70fac04e802b0aba0dc440e878f02ba20543ba8b5b0a1602440af9219283e1a4434a803f23e902762ae803d058902662a285410c5a110c0f2857707d600ac036855d0a32142c28d8371102621343998b591aa60a6c5bd809928a2111c226800b0012036c1bd809d18c6495c1cb42c5816a507a0b1c83f081505761f5802b02c602e4048409d902644f41f5802b28be07bc0ae941b013a0b121bdc5170a361b9a04ccb5907d600ac2ae8371102a1dd4409913d22b6150428c850b0a361b1c253809928c6349492b8c630082517c0f78597283e165433a85f3021a1a5405a80b923e902665ac83eb091e142c04c851507f22b9a04cc5f5094e1b1c1f5802b0aba0dc440c889f103a1e3c409884d22b61514269864d0d221a54444888d10f220f404c840f06f611a459d4099830a026442c852c86f720f40ca852308150a6e22187331aa62d6431681e50aee0fac015806d0aba0dc440c889f102621348ad85450a82142c14d86c7094e0e44692837b0bea2cec222846708d2026c1fc8b5309a6193434a888d032a148c6a04b538a2a2b9a3d3c7a711a12cee2a28541290d2a3e22283770edd21661f5802b09aa21621bdc3911a4a017c5ac848f0a2a142c28d837b06fe11a402383f91a822b6c291935702690a6e1f5802b0aba0dc440c8873113e20743c78813109a145c28d9451089a32ac00580d105361b9e1fc8ad8853700cc02f848f0a2a145c373869b199e0a6c1fc8d4101fe2bd44a5c15910b310a404847338c5a110c0f2857707d600ac036855d06e2204c426915d0a8a150424780710b4212943c283a7088e113400488591b3632f43998c4f12962e4c1c88d3d080a35b24a5c8150eea20743e383eb0056157490c91950b2a05743a682f5281d21662a284430c5a07942bb83eb005601b42ae837110262134252844d088e044c068915d00e20e9c40a8775103221cc44f881d0f1e150439192190d36123c1fc85150a2e4ee457a472380e2123c28a851700be00cc37386910d360fe457a894b027210143d0885908dd1b9e32686510dce0a0407f81590122139c371c429012e071c97780c68aef5324247806d19fe348468383d90ab6189c25285770d36330c39188ad151e16843718d1d184a15bc8ef4a8fa86620cc3dd48ad8a32146c2be857b1117317c92b8cf88e4733fc28b851b072233e41fc8d03080a2b62371c50b16a6) (q (ReplayFast.packedGroup 6 0x89469c437b8af204a41bd85510a924ffa2bcc049004e07940948a591852157c2bc809b05022d4e9f981da94b30ae49e8457983ca04a41bd854f0a92183430a8d3905671c342f041e58a32146c92b8c6503ca304c01a82b30c2a488463942b38a36146492b81e51826317c1c8886b16a621642ae802f06de20543ba812906f6152404d85910d422cec15992aa83cb2d4c42c851b0a32495c04d8c5f072221ac2ae802f06de20543ba812906f615442a7854916220894639870d0bc218342c8868f0d42199c1578b3a82531cac39c8941024a07941c88b5d10d5049628c85170c4e18a409291d5025107965a78579185225042ad802d052a079459d869b14b2076a0f2cc6100a225042bc8c2917461f9c14a8b6703ca07da5d1c55b0f7e2d3c5bbc02d297515e61bd8549096300d40f1437ba9f215e409494dd06f6049459d84b118521e9c5bb894105261a6c67c86270aba00bc93344b1a9f231845d184b1169d2e8ea7c8cf90abe53e401881db0f8a206c58894f3118a53646928d3906f234c22bcd4f918c201440d6873904b615e417081fc915b1f9c44382670b3a52622bcd4f918c248a496a8b4f0af230a45b48941051a2da44a0855b11592da615993d0915b31843148b670fde206c9378cf88af331840f2cb110462087c642409b8aea15f42bd81e516b653e404d8b4e86f753e42bc409b8afa15ec0f28b5b01360a042ba8c6109620dec95593d10a9a2504149828d16762da409444b185120a3c09484b116750796456812d03c92da66308b59859209ec00b9460915b15ec2be8b4f0af615f45ac8941115a026c1408575052a0a341bd812916d2003c0ef4b69a3c6518463041298a32146c0944b598af615f44358a55115b07942bd857d02562cea0f2c57b0afa2d3a04dc8ad013615ec2be81e510d62d644a086b1245621aa5b3c2c1059232a406b826496b32d64017857b0afa0794435853d0a86531a5acc53d16b1079639c848f0e5607945aec6b500e915e663084b180a251820f2c57b0afa0794913812483cb22b42bd857d0a7a150c0f284b10af22d663d393fb06f52d5e40b889b0b9d15e629e85430a2a0364017836f00ea204c40e884d0f3e112c22680f9092629d432f939683cb145428b8b4f01b200bc1b7807510262074426879f089603e4249815914ea197c281409b8afa15ec59d809b10d61a8439c872b0d7a28d2094cca924ae315204dc57d0af62cec04d8b66824b146428d8c6724ae34aa04dc57d0af62cec29e854316b207945b4809b12821a6c93388ac81372d742bd8b5903ca2da42be8b3b0a7a22b43bd94dd0af60e446958b6901b22d5c24785790a7a150c285836f102620740948125109a1e7c226844b01f211bc0a0885f0f6e026c5c682a703b60dea5c6c51b14d12dde2b882a725552da601788ac96bb15f42bd8b3b16b207945ae8c61035a1ce41708575245215f42bd8b3b16cf2d640f2812b16b52d762be85190a36495c1c8812b16cd2d6e28c851b16ee495c5b34b598afa15ec5a9c0f3169f01245884b4386be0c0259dc5190a36332492b8c589623146428d8ba295e744f43c0437b8a32146c1bd4ad98ada4ffa52ac6b12455265e3c4882892970a043588baf020a0a0c0718baa911b01245da485d80920ad242cc049172d214e1648278907f1eec40d83688f4f01245cb92790f4d20f68ad918c8f4f2ebc15a8bd700da1cac39c82bd0d6e1e9c30a8bc08f67071c89c47a7857a2f6c036869b056a1cf4395862316690ad615a8bb48f431564579473384f60c8a348c2f108db4d0409b440f8556077a205c4d116850ac606e86310f79041e2ae83691032205444f877522d9012628b851b0092041c15885b1078a0044348840b081e145c28d85b1078a00540348011295e0f1c0368a55013220743c7846d0122056428b851b0b620f14391c01900220402236c0b3244211b2207c40f017652c4619440fa95e146c1e3806d0a32103ca588c33184a0db4409881d102a456c3c4877528620184614804124ae304a348d22117b90ac61588691009253b41118be48d230ac408380490d2253b434ac223182d1a46158804929da1a54036804905621a4439987230f4253b415e8c9d0ab200ac01b869910a6499a3d0c22305611ccea6494ed0e651c8ea6494ed0e461cce399822319151ccea768627057a088c64e4723a9da1a54a768223191a52dc2ac87230e651df69a792188e47145428b88c51032227ca60864c8d2301b42ac94ed0d22088c6488c832992322c4628819113e1df431387228efb53b4399c2bd19391c8e374864c8dcf4d3c1b6469180da0af434846958446320a348d4ed0446327434d927918f90e862b891de8563041c0368c0918960ac42ad869085630e8403681071812312c1588d1c8d230af46cd42b1a99235e415e8d9b0c4e17d414082b124ce1a6c67746778c4e19422fac03703bd041e024810729da17d2316c281020517d6112821f1931041e014806d0abe0124a7685170a3652bc2d883c7078a00440348015043e2f946418c8906da20743c7810702b2024405980bb00ce2da2221c56d0e1a5342083c06d295e0f1c2af94ed19060db440e87c70a2e146c2d883c50032004422181068b53037413345a5880a1eca2a2d34f06dd129e33b8814892300cc9168104888b05f41568102874300ac68e40998aba) (ReplayFast.packedGroup 6 0x3a7434d8ea0a9530a3414a8f52a94f0ca4199827c8eef1ddc09d4783893631ca3b9c7830ee54a8e0de92a2829f132c262814f08b9528e339846e8a4b1d4c2924ebf98263b1a623cc471d7d527627684caa93722d497f89b0a93315ec98b549789262c82a43c04324ea50a2a42c0e1024151f61c1860aa6af4d5c09b512781d606ca1e9d1271ce6398c1e98e66917704ec45d86a2a8cb223c89e942ca8c300c40148e82a867047c171542f9a4a42e2a16c57f292d4c660759318a6b703a422f4183902a34920c0c14126b626c20b7c421143905b618882be827b05b40c0816e827304f40c18138831306240b44ccf89c2333c8e0816ea83f4864a07d34f06d14ffe266850294db29b4487842914fd4ff6188833ea7f71d447a353f591fe23dc9e9c42711f94f46501842714154ee602c81fca76f283417689eca3170a8c8c552e988c604827a3c1c125d13afe7c38ebf051a3d1a9dad16b05c94eb60e18d92a7430aac8d94ae995d21724576539789e21c4a9cac4e105354d7e9af8b3495772abc566842115754e460aa8322a71301740fd537d855e1ac418553758b92172c510536f8082474a4a4c57d28ce1f242ca493b927625242108930a6c30d6c45e86a4a6bf125c597533f82aa052c1a05319862609f293dca4124f62832989cf99050e3d2a986d4391a994bde3348572a5df1f3c413918ca5d7072493d52b5862e086a949c1c1092e49ea942c0e304f549ee3ab931324f549d690f8060a4d71a6c88c51d3804a01848e991d0a4cf206c645423f847e182a929c3df07ce386a918cf7107da38828f1c0e704f5478601291df8082519c579caf300c146e650e91778b9a29228acc57d0b2a223c44a913d103645641b6516da43a0fea8a1c62901ae099a89cd49f06d944d6a1c836ca25b035c1bd5125802a0862401c74b1005412e2ae936e9dd3489ca4d4ee3838a4eb26d2c5b524f9293e2ad8a4e9b2f1564a164d9389a64e226c4c55d27f935fe0de93a09aeb4f2c9184d6586a647825f9c1bd17e52d9e0168b66856715b41594d51805653ca6a6c55d24dd222e146888a8d7f0d3c35f4d438afa52726a0c02b29b134d62ac942e9a5b13549cb4d2b82864baa692c56b195534560188da488ab1a0c22a4ceb839e4ad266ec4f3267d333e0de930c9173074445c4cb781e61e9a657c0a523e131be28b9134928325046374cab80620db264ec57b0afa3f6264cc33b192f0d0c0a48322991715748e84c89942610a450d4c858ace0dba63bc4b307851f2e2ae87ca98e71a2c9424c6b89de4d32634c14b0991319e0e7853498cb1cdc39886452499318e369814b08a213cc2644c618b6a0f1262fc057036531660e580a10365315662a8289052a414a62ad4651e29311e623828b05123c22623cee3052a412a609cc1320b20a547744c1385160a2478d4c09a63609f2603c51b014a06ca601c589237d2fce26a852897d718042aa4be589d60eb49b08539032e066c26587310fa1103604b842b0be2103229bc1d50ed614da5f0c07f09760f0a5e9c7290e621c4a594c7590d692c4628b935e9007135c36189b126fa23240c08802929706f40b541078d360a44083479b9aa653b464e437b8c52099214ec295051a3062094c12916520492094c129053a347442e8129053a34742b6837b184a157c9138d0701b22ed4386894b0f360a0414782891986329c35886678c72199a3cdc02d0f35252e28a851702b205942818d0e853b04a4681812906f63094092829d10b22954661894b228a33fca7682211905252e2af942f112e1f1c8ca82210506320c5f28ca6853b04a41bd8c250abe0494a1788970f8e25040168b67232a330c14486b1053a329a3bdd4ed04422e9a307ca231462109c519437b86f604920f2d1fd01f104a658881290c1e1dec0f288590576252a0f2c129162207942ae809b005e03641b7881d102a1e7c3e3877516ce165c5e98be09297145428c804910b221745ce8bd7006615dc5e684a108020fa44a58a648c1f04942ae80250256012442c885d173a2f5c30781db050608845d58ba717cb0c44154477b8aba2d845b28049004e1dec5b3412996220b9c0f2855d01361e9c52c82b9005e03641b7881d102a1e7c3ba812b0b2e2d843479201025205945f0c2f501f12f4e28a851702b253945ce816518812ebe2b882b903c12c462ae809b162200c452a8baf06de20543ba8225043e16546778c7d0c1a2e062b685b305652c462ae8b81173a1e9c0178b1097031574024802716230dbc40a877501362c420f2d227178a2e040f24ba38d622d3a5c0c049004e15741b7881d0f8e009c0958b8116ce296461b4b67851e076a5adc56d24061c342a985e0853b0a748914b4f855e453a588d4b70b2d25060928c5f162215741b788150eea2504634922b0d1e4f4a59dc6df0a092c4601780310f4e304a4a0c12506e6123c1c9488b81ae18a49358c6c8af3108c51243a38ae20e8a1bdca592769079652a8cdc8253339c0958b88824b049416287a702522d6c0f288c1102a1dd41bd922b01361a3c90c437b96b604b443542c58a32146c1624125824a2d3a0f2c5190a36222a092c1e510d604a45ad80230abe0dec0ed87c3113e04ac59d8a5512820494a5b865086f707944358295051e250452a8b3a83cb04a40968b5a825307946948b1103ca04a452c8c2906f6))) (q (ReplayFast.packedGroup 6 0x4b2c304849d0e5254543479593091e1b7c14082ad2b6a16b42f183c704a21824303822d016636ba8ffc04b23fd56e62af85691d62087c815517580de05940484daf872e554c01d91751b5d56d6398854d0bba0e5caa98015002e51cc22e84cd2b6956de573842715ad56d69248a2f1462134450a55b3ab22564cab48737048e56c618495af852e0b92ad6c5671f5556ae2498a16ab53287c17b8a00a39710145114f25866e49226fcc3970b0215526f8c5630aba3ea22b2c55f0aca15ac86a4deda42a09426e4c58303f5371e24792489b87160c8e54daf9e4a371c6de8daf2b12370a6e3cdc90abe371a6e4cdf91bda00c48f74dc79b8e193c6f88dc9006246162be93169b8f22ac458913d103634948ab8dc69e4b4614ad48f250aba156c7bd55a99f563ddc796c02523dd3c96792864f1ef647847964f25915622c489e881b28ce47447925185a30a157c2b4856b21ad558e1849562a49325849248a04ab4f18a4329554587be55129e8d3d1158d569617188beab47189c32955a1a30e0ea2acfc0d9253d56763049590ab37198c32d924cab33290491d8a0cab2f0c2414b94cc90d31d441a58868ab2b197c59455938472564619982509b4336841108d9eab1b563411282231e6e185479e558da05208846e08da0a053389c30a8e209b8356341108e2c8ee736ac3b98dc120523ea42ad870f1f5940a62af8dcf843e40a26e0ce290abe3aba6d5cdab1b9e37023b9c2812b22564c1568772ab273cfcac78fb88ee7007c037821f1e563b24020829700c21dcc7aa55919c5238fcac7c041230954c62db95309c970884725558d808215948c2c023230a076aac5c4112379562601791eeaabb190caae55878aca076aac2c70f057d1dce06b8772ab07158c8ec55819fea08847ac557f8cc615caab1d563057d26060e08980aa6f1cc43949536a9ab1cc439494d4929706f44a5552f89aa2b923d8cab1155a54bc3d8556d8eaa172cab6861aaa9b39cc1e79080aa93429ca06c2251ecd4a6e177940c92f30bdc4bc47b193021ec43a7929b15512b36a978ac89303070c4c047b1959a5524aa687b0aaf71cfc39e80e908b54a6e21685cb25352d160e08b450ea20d729adc73f0e7a4d6aa94c7310e6e54a24c1c98309412abe3aa861a9533070409a4983a9ea14023d8caaf130655ec3d88a98aafb1d4c94d557b955e137c4c1557983921d5c29691af255955de4518618aaeb1d5430c55738e521cdcab8c65f0d6d55be3aa86192adb22a495b556b843e3e72ab4c1990352033a5a2c1c1255a4adc5a255678d8a04fc0b455658e620534580832282d305a4378497985da25e2ab1cb0104fd51f62b68666a0f70f5483d50b58b0251f2463c4e3125d0f5e1eb90b5118e0fbc1f590b8aac345ac9c55557809607c28d5c745092e46aa898d13126154e1e3a89556962b109458a48bd8c961d140e282f3116a22f49c3555fa1161a6484750fda10e440434d90fc8dd722bc375555d81de117aaadd55b05e20bd4493555b93b60bdc4824917922e0bdc1778912922f249c1768916aab3065c29c552baa56296a2d4c6290b5153d6398873729e9252e09f894aaaaf1d145684a8d955e555c546534389c24d0aaabc10d27f52c0639f873d01ce449a4c8c75506b5102e20589911691102e4c88b011322102aaaac471072d554e2c0838eaaa30e0c250554f814a1062aa6c74f0ea22b32aa5c01904f955260e18accaa8f1524aa34981836e260255dcabb2a922ae42118aacaa93109c2168aa6aa8f152c30555458ac6474aaa1c5b50781481631c920490d319d44344c899912550c47b481f8e7e1cf4a96925f103d550e21088f4aa83003c00880b0aa7f03ac1898276aa7b16dc10c553b89be2852a9cc07d036554de15c8712999f06f46675535853e0c8aa99c5f92a630cb410b552f892e2b128e0c69b222544c689893c48d47192c3a786a28f631ec42944d7f89c247046bf552d8b6e085aa95c0f712ed54a632d8644aa4f4f8c1c9552584da545aa91c4510c8954860e384290a5934ae2a885530c1521a62898d2b0d9221a2a8fc1990a71503608686752819547617889daaa370664244551989fa176c5e9551785c20b7c08d81faaa2354441725515893e4e8aa89d2730a5154460d08322aa1f16b42f04189836e14a443e887b0f461ea40c481368d471a8c294486990d22332a86c5ad0bc52fae3028beaaa1704ac76155098e7e1cf4a83c0e1020111b6178846caa0b055419f446d838203dc2365327a64e0d6aa81c6430aa9540613682e0a9ff0a347a7521b8c9628da351c87d10f622dc45786a30e32486a4a5c94b0a4d53f622e84cca9eb13340d0848c8f6321ec04787a9254505a63d88168a9e7043c7a354f18c962742944d28913614d0e9a193c4a97722dc45794baa5270bdc94954bb8c9652eaa77c2f713954bd63a492f4a9cf15c486c54e589ea4b32a06d40d0d45538e1888216a9c31d3c29654d98032005c05854d3893614eaa67c269231d533608f82e4a65b07549964c898a3a10bc64454cba5aa4e241cb54c7836e1d1427084970de74d0c37954c58e224eaaa61c10d021e27a2a60c2fd0d6d52a60e181bf11f947068e085289d7f1d3c5234c1398263afca548faa98ab31547cc8ec3051a3d2a4a5d1c11295265e4cb8060a9771bb438c86a2a96b0c9413f82bea967) (q (ReplayFast.packedGroup 6 0x1ec6846906b07c239ca2f5c48f0e7e17ac54689832a860ef427688cf0f62042c3aa8f469307123c4c1849b13f24fea6f6d00320ee3bf48559097214e41ac840857b2306189c2d5924e930714042298983096e020a44cc8990cb621a4abf83332b3637b2924c2251e612c061b68d250056386244cc869091e0ccc3988729066e1c4c267889925e64922557c74f0a51226655785f903da1ca439888690e261dcc03280cb019a0cdca8495852afe17eca8185ff2a6617f43068b01099e018c1c8848f2ae60ccc00d8899077a13b4924489981661cdc04181a1091a0f4c36f84a10a3a37046db8dc72b0610fc2e78843113140a6136924c955f07b4394873110d21c4c3b984cf00c6370c24795730666017c128935f155e4bcc8149598955f180c303957f0e521cc43898609155e0ef427694d4955f1cdc1e98aaf151a40a66db8dc10c2a40a2557c2df04da1552546ca8d15fd21a630f81ed2ae61c34394886903a64a52434c8690ee652e42e081ed0666541c2ee959304a24d7c30495952332183c55755958e6e22fc16f959184da48528ccd1991ec5558e10f8ffcaa0f07b41998773066e0cb443494b900ca018c39f873d0e6e54342a695930196033412883930c12554ca1995072ac555ee24b8af8a9ab05bc80dce691ff63c9610f8f5e90d307b419982510c12564c2e0886892cb0fac1ee8e6890d30cdc24785eb0e6e1284a1988bf12c907b60f68869277a406c2ff953105561cdcaca8fa090d30abc3b981ed2036033406582ab2afe5354031829710d2127417d937118c921a680d877303da0aac24785ff2a625354ad9824d0bfa17e4173805f10d2042c79292f309da0ef46db93fb21720f7c722501b8c3e07b26dbcdb7203507b6ace81ec9f4339244374e459c8a08941118f329c8b39141108e1a83db1cdc0f695952b261dcc03183332b2e56da0f6c33303d9160e2da83bc83db09443b980630b064bcc7d08dc329aa13b424f82ab091e0ab4173805f0502091c18488690582042c165935f2af636dc11681eca05340a411182251e7940a681482211c9d07b69fd83e707be07b2abdd57b20373a7c80d821f1f2d55ee30183bd21724fea6e7cfa91b9e3aba9fdd3fb143d42e6abd83cf07c242e2abdce8307923a529fdd3fb1401160e7d085830cbe0a5c3b982fb093a0bfc155957f29aa09440518063019a56449b8c73f0e7a03a4abd84b726e1564639887370c8a48522c1c5832b21114e28084a12a86006c22989828b071cdc12382972b26160aae4d0bd2b830fac74c4fa186663e82adfce9921da0f5485e5497a92e2cba7d0cfa10e6e1c34ae095beab8f2b144bf84d51585571690e83f8ab833e843b9959300c61cdc17d959704a21824adbd55307251e9609d87a506ad56ce0288dc8ab631394ad7c871102d3a361e88e8ca997136426f8b269f430ccc7d04c118ad600c46084fa19f42074c39492958e2214e2932ce210792387a7d0cfa104a1408e2b383689f43123c17383370c1217042f589649e4b0a5c39b85829c97059407c800b012107b67188e1b1c06395401680d703d92d1601780311d8515e62b3802f24ca19520b7c16f2b6e10b42bc49659302183c5a2486f9c963e823b9c773073521a681183088ee70cdc3b987371e4a55cc12695690bfe17f42f5929503a64bcc9df94d309da033c19684cf012602846e482e310d222fc502886f068a06ec1ab880d0f5e05ac5118513032a023c4fc486992ca25ac4a9895b12be255c4ac886912b94a5630f848f252a133c92452958e621ca4acd87129e4b1dcc126861f091e1ca4a6a84cf252a0c24a8a8f24a52b1dcc2ff95690bf6532c811c7372b5d3ce60e991da93f3043c50b486f828204fc4fc45258ea621bc2924f378ea64a5430d4e49946a125c518458386125334250423f8b0608fa6e3c5a10b463fe26dbcdb7044239226dbce2104463cda6d7ca0105da278a3b9c7731b5e0ccc12880a3019e074c19b9537099e371c1cd4773a0461dcc19980b30e6e564c9af8f39050236846db8f3104463862811c33326be408a9a9cde71f9e41ac8f090a6a047408c6d7877306660adc14f82b90e6e564c79c8e73211a379c8018fcf20d63bf481f90ab003e01bc02083e101ae159c9a950238666408c9afc23504a1408e3b98daf2b26408c6e0cdc11ed1408e39b83331e7355cc9af4dc19ce6087c8014db7844a37023b9c7370ee657026d0cdb71b41392e7258f390446388a0b7ca2702de29026dbc223044a36da43bc87707ce0f7c73c4fa1a0463aa410f8fa0ab1b0f9c1e68e8e8ee7564c39b8773093e56c23b9d5931b5e02ccad982ff04a208d415582ff091e535426782812b325634155877329a9570e23880f0ab6355a419995b0ab835654ad955a58146033a9afd5692b4922a645492b6a5bf291c17b8a0ca4f7551ca864b45a5be49ea557c5eb26be2b345a288a991522abaadfcb2906114fc603b93f09b5f36bc1cd55bda4b251ca96fd2df2afa259a96fd57d25be282aadcc3092a53047c2504daf8e1a16b419982511b5e181c30492210ade003c2aa83972aa611c414f95289b5f1cdcac995691b5e0b8c0598251045a08d4adc4af380822bcaadcc2812ae622fcadc8dbb1ece3c8c8f08f58ab7356e46d1821f1b9556e6adc958f2b7738bcadac21f1f5d36be15595b305fe094405180cf0396) (ReplayFast.packedGroup 6 0xf84af595cd0c1a1c442f28c9509d613ccafd55fd80665112afdc089134957e638885e4abef0fd42f24bd18a26143cafc4085972202142ab8b8b2bee361c1ee8d9501762f42afbc557004a561c6b98c951a97144c28784b31a960f248e8881322ba0e9c0388bd0810b2e442ab808507be0da4409881922ba21344398c0d1b3233cc6a58d731b0e32d62598c958a26143c288850d160a2c74622cb27180b0e0c24d83928327035c161837a810b3114af495eb2b9a3114692881322b620743cf915d00be144c2888085180a064c01d805306fa34ca0c9c5570062561c6b980331a4a2064439881322ba143c28695f71b0e139c0ac9444810b1c84289850f030e064c38b8619114e1e54060866f043e02144368c95074e32d4188921d1a9557de2a685130a1e00cc0729233003612cc03483a71a9531166c8856f188957a61f08bd0ab0f0dbc9468d998a1e144431384469b2b144c28684371a7756dc1b44d1f852a561a679c50f0a1a33ca5ecc50f0a22189c5ec91e899e71ba42724bd9a51a111a5c8cb9117b2347a5c8cb911a3d3136289851114260e0c50b4c0d8a26143c2d083a4973f144c2888b9e972334ec606802f2bee2e4467985130a1a20544218435086e18340598110972334ec606802f0a2614346ca855d06da207440a87c710862d9c21a8437189a18546cc94b92bd22e42afcc071074d57de1b6855d1b2957d60b284e68893143c28880d9089134ee69d8d1eabe7039400d55f18ece14caaf7c767236d57ae289850d2bdd34eeaf58c4d1a762e44289850d17b2349440a88432bd210da69dcd3b17b30f845ec4d3b806657ac62685130a1a3494409881522b6210c21b80b300ce144c288803b00a60df469d55ef9a4a56dc21b55cd8a261434ae655ebabd62f62af6c05300cd57aeaf58b9100560f84289850d297236648f58815108610d430a8d94abd700ac1f080370a26143405d8437108620548f592211b3157a605d8bd8abcf15f4a2f82ef0b2d57963188264abc716841d5541b803e01829b4c57d1026506c89e9368a41317f4904936c94d710cc2158a6aa7ef54b49fb87d0abc313b49d555df8cae19745f555dd86a21a043a0546f810251baaedc67f0d6d575e3b385fd0a72066c20e4ee1abae0a541458ee0abb31a1c245536786324d9aaebcebd051a3d12aead31b04f14d6609f930b26b24f02ae9c63f0c761d02ae8c6830e8218fc24655cf95da29943258aeaab9b3494adb8434ab9710fcadbc845102d567e31a86330e8156760dc808902d5566e368832299c703ec07e925499bf338c66f81b2ab3319f433d8554ab2b17c4215861a818f071406355938ce6125435251b5870646d4957c1a90839031e95780c6a947043c24a94a2ab2302bc304950722c956063a99580ab071d64389471d87064de230ec71d0c3956060e384330a5955fe6fd828d1c2d55ee0e5871102fd55ce32b8b28aa6f123c1cd55338eb6188aa98c67f091554962d883c4aa2b16143a0521ba43628d2a84c54b0789541e90e8244a61f4c3c172550189f2319aa73c1c506b909be137801aa87b15b4a1e85e0a5bb17c496e54e58a92153c2f054d5a7560962a4ec1b901120602a19c5b907794fee2d785e0a76b1cc43928622a713047c639917d11324ed29c3c12900d94dc63b19172a5bb1d5496e8358847f16dc11f4df18ad637c29afc5c12b054d6e3a79386a40b0a9c90253238d9e527294ac6852a0142e62b794e699bb008c8ca4b018ec654524fcc6cf29c922763459432913316249c4445582321152434c6d719b9058e289816290230d4c99147738c1217f412845eb8e1a0afa229c3e7079a399a0f6c77303da55cc19985eb117e018c39b8453053e370c16f445383da1dccab983330bd622fc229886900c61cdcabf88112866463cac88dc890231cdc1c9957f0b024f8c304952517d517ae22988690ee607b403288990f621b7c14082b703c6155c2a586630ee20cb444e85eb046a085a2f5c5eb1bda27e430a8811102a205c3ba889b0b9e15042d185910d324012408d1eb102200ac7004affaaf62bfa44ed06b1dfa4e4c2bc90aa913321a40f687b10dbe0a0444c889d046a54c244ec5eb0ab227e430a889d0b9e39142d18c111e61227644e881b1602560244ccf69182241aa229c8690ee607b4ab9806306661cdc6e18453117e0b7c136829f2afe5654926825090ef46ec41fc8772171114e434877303da1ec403180cd1b86032c1c8957300ca1cdc44c9537056e078c2ab854d0cc60cb422992f307f613c4250921d26b6118c246811d00d24a542f58ded107e4d7c4c1483f9c8639d47328e6b0b4615ec313883ea6bf00ac8f58223107b204c7fb883d1f5d4a5683b8efd212e429c8358fcf009600bcacf8d4c8bd739c4111900088a721a43b980651132078c1968663066e152c2ab81ed00c603346e18737053e0b7c15b95370f62032c1c895730666017c22985ea9bdb398c1118ff48f631ec4546ca8d07be0f9c7314a8d9cd20fb483044538bfe54b42fe860d0dbe02cc229851d29a613b49b883bd1bda371c2e7889d109210fc4fcce691307088c7fd4453891e1cfc2808453119e042c9fd45eb83da0ccc128860926be21a43b980651132078c19683370a9654dc2678063019a370c39b829f05be032c1c8848f2ae6017c2f583d3077a13b43d885cb2b31))))) (q (q (q (ReplayFast.packedGroup 6 0x143c272cb8709c9218e5c8843d10620fd42d883c70006144c2888bb31a1a218c67b839116e6113c420884d1b3234142388b0f1929218e289850f0a1a2e7c412882310e621145e54831887a2e4443183c70ab62de4b008bb319fa2f444188b8390ca3052431c43d078e2e442ad83f510c634245e383691b2a206405d8873170652e45fe4863887a0fd42d883c71722156c00185130a1e1434b008c151a1a218c4228871179710d4272860d170f1b7c2f04b799a122f1c0898d4496ab2f2c2278b8695eb113c5e88b78889f144c286844e95df21cc27349f98b5e16c4262498b8b6215524c3c8451045113e05d8436887b2e442ad850f0a2210f4227898b07c200acb0081132b0e0db46c08d4f1aee204c4c3915b1b162e7c2598d3708e22bba4c5c43d089e2f524c3c55b2c02143c2678369199a2f8c2288ae4822700ac0898bd0889f000c22783e107ba0f245dd9435179522c630f874090ab2154458444f80062e4428985110a1a113c5aa8437086a18342f1950d0b3a16c44fc8c230112261c9a3898a93f3143c286863d13f22bd2611c55b0a26143c5dd83a522ba204c1b44b558ab634ea227cb910ab6144c28685e50c1a57fa21ecd1b17662d54001850f0a16144421e8841108e456c8ae884d10e62e7c67b8c23079e0f9467e8d0d0b62178c2f3861f0c421be43a08585089e1552611cbd119fa16c42f386df0a1e143438884e51a1910f6001843d01762dcca5c8cf3184510f6289850d087a10dc30683cf0bc616c467e444f8c4a4c6cae98ca51a0a03742274cf38006144c286821f190251e4a40860d1a1a0f9421a4ce1854a535a66dc75d2745331e2f185e70bfa1d6c367874119831a0ca3a4c3f8526293a61cc75d0a6530d6289850d079a303421a8c2b908620b2600c5fd17db1d8431148358ec219fc35a4085802e0402001cb910006021441a8bed1a362fe61f38bb297db15bc6118bb3079e33f41e3854b0a26143438885e50c1a023410f843d190221040408c771802341241ac08500062e4441a8bf8909f05f41508102906b1c4468985130a1a20d467e83f50bca183421a884122b62e7c6268cf6906b15bc6118557106a2f445d948358e22144c2868835105a1f1c4218437086a02cc3068bb3005230ac5f6942102fa213a615cb67022233025fcc0031a362e44289850d17662fe41fd8d130c2a10d44238865182a342468985130a1a346c30a84351082456c5cf8cf7227a152c1c88b73044632040408219045a08c4a338c5c97f3000c68d8b910a1a144c5fc8437108245746068cfd109a02142a582231902020463b8c279b32341260ac5110a1a51fa5fcc0031a36144c28680b301762dcc68985730c2a00d421a884122b62e7caf68cf68933004403340858006344c0018d0d172202141f28bb2810b3434289850f0a2214340428d090d321264431884510e210dc27380891765213e2348cc0810b144c28785110a1a02146828627088e213c4108843173e10dc67b8bb301cb02ec1c88b72810b34340428d1b17f230542a680851a36144c28885d901ca2e7c67b8471161e1162072c0851a362ecc289850f0a1a20944118873108a139c21b816501ca2fb260ac5130a1e1434666847119ee2e7c412882310e6211427284350dbe504a5fcccfd17660fe45e88ccd105a11c44108b9b973e33da072c54d246603945aa850b097e2e6c1da8bb301762dcc019934902ee51125cdc0e5176602ec5b980332676511419b85e4810b144c2868615086a211c4398cf280072e442a68557010a2e6c0018bf907ba58041b4881317c630064268d9897f3155c6c5886187be34ec4304be3902620548ad8843173e21846c58d771a6e0f746c0847108b22e862898511199a0fdc587c3ad16052186289850d07be185421a40038aae15bc00183dd187e00c45878861174235f2430c5110a1a1a64430836e9743155c01895871ade15349e6945518012c3e0188d2f020f2e7c8ad88d88007155c289850f06d2204c8ad915d173e041c1ce8bd1074e000c0348077161e2edc2ab95872c022f1c5e1854d0a964f342388459257e086c5f1829518212c3e28985570ade0da4409915b173e58042a5850f0a2230e46138c35182a11c410d8219257e459458741078ade2e8461395eb2b9a041c059860d0222331a5d0c5572c0215bc5fc8c2b178e2e8461a80312b0e2f0a61acc351b324a341b44ccd8a222b8a615cc2b2bd6573408380b30c1a04446664bf98aae58042b785110056561c1b6881910e62ff45fc8ba108e20fe45714bf98a1e143461a8d6f020e13942738cdb0dbe05640b2846917f12ff6287850d187235f408384e509ce338436f815902ca11a45fe4ba188e215342a4851108b2117400b838f075a2b8a5cdc085172215342ab85130a1a2e845cd83e100565804ac3836d102620548ad915d10862e7c5e884350c2a58142b78c35184e30acb018c38ac0b35dc69b8d4f1b02580e259847108b12e6e5d08b9b01095806288850d0d320da4430c86109312e6e2ab85130a1a2e6c2b78bd507be1854affcd3b08692e860428b9103b215ccaff8ba107920f1c2ab80312b0e15342a58bc3177631dc259801908bd2e862ab803106da5734409860d227a45745d095f8974b126c8ee4ba18a96144c28783f517760e9c003806900ee2e9410c8231045a455c5d055ff8a1a) (q (ReplayFast.packedGroup 6 0x2a6a2e3ca39132a00043b3875d17ca171c297935d076e2bd40c685c71472126c5f28ccc8b8f2c2451c8be5132a1dac3ae87670ec6000462d85c69473143c2868a3d0a22143c51c849b1613218c4ca4af183a614d22efc5df1612113a2efcaf1132a1c9439480010c6e2c841d685df0aa6063437f862115e92bc659189950e4a1ca4000863716420eb42ef84c903461074288850d07062bc2591c9950e4a1ca4000863716420eb42ef84c9034610742a687670eba2a6c0c683831999177e58485df10c12c8620b8b550fa1177e5f2899500021c043b387630ed62c242a9854d0bbe00042e3c6690a222c945918b2115822b8c2e382f7055e33b2584c995000218dc3948727108f0e0c423841c932b14344ca8a3095eb15b42ef4995932a14445164995893645cc0cc819b257912161c1848493171c3c9d548318c6a18dc634472187ea513238bc56d0c450e361f08bd4831b06341c6441b91fa10c4520438d9a1a0f7c6c5418d87ba0f8c68d41878ada262a072c0010ada000e5bc8d4f0792346a000c18716e600040729173033a066c0cc88310836000c285838d031a1cdc5f584510911063636b87410fa21a0c1db8554830f2dcc418800101ca14cc27584cf24fe4e8c8ee8513031a1c5c55a8995126e2bd456b40e588362dcc41880010006144c392876716be039429a81970332074c26584c92482114458489370aaa10c41d98ad681cb00044188b7316be1d743b391dd01ca1c84289818709d62ad45868b0915ae171cab74b79879a0f7c67e4b5f8002106c431c7290e4e46d21c6c551071a2d7a20dcb730a22106c43187631645218e5b98831000214cc27584cf24fe4e8c8ee818d0e2e144449f89a115c62bd4560441b8a261444581883116e62f94431800101ca000c2888ae316f21d9c3ae8b21164a10c42e3893f08362a6c6c84b798a224774560818d030e1c5c29993a324fe133c49f89a101160bdc993486396e620c400085110e5214cc9d184eb15c6218c1be4b7389ca14442868b731706139400085110a1a2de25c1c4e51062000400185110a1a2e0c27285110a1a2dca5c1cb1f08a22d7a5bcc485163d2dce1c18b1e96bf2fac20b841d076e06a4aec855496ab068c20984cc890b121c24281a90e6e10725a6c1cb23b52c3e9b8867f2a350d6e980835a9063113c00088310a26143c587838316092c3e289850f161e06640cd848b0e6e10745824b0fa2e61c9c394848b255e1052302c3850c0a107257ac08b26510ebe1d78554908f06a4246464982aa4aa2000c0030002192457a85130a1e14345838b270706211ca7a845117d52bd632488618a22143458f4649893e126c227849b0a220df45f2864915c520863ae88608c930004324882119fa0f746a3482187920f2c6864649893613b45c8837d000214445928b230c92208420b954f10c717f449f8431164120860728b91072220846898d4b1715218627695592645211e20b87d108e20e340d1871f899a1b5e36986d70aa910f62fe87d080031c7c24d843d000203942868d871a260f74573471f887a0004288850d0e3e2bc40728d8707ba344a38fc49f00024eac24780e50e3e061c38b85111646211c560443d8a26144421e83ad160610f41d6849b09c9211e17b9360887b10f422748318a1e143459343a5814a1072000c0e517220e94259800086fb144c2888b028003208428985111a6635cc68985672b0e366400093ed06f920861c88b8b1a2635cc01285672b0d0e9622783a5087b143c286849b164d1056289850f16090e961d284b30976211c41083b9087a14c429780e51ae62d7c001850b106204740d98413082a1234ae8947490632e442b3801d2b0d10f6410800301ca0e94423843d0a16143457383df07c22d346638d9090430394423843d2bd220c221ec5130a1a13ac1d68b06874b03942d8843d07660edc41083a51061211e0728d129063144c56b443d8b6210f4410c0e51b2110f621e85130a1e0ebc582443d81ca143c68983df15c90e961ef8d1281cb2e441d2843d17f20392272c5130a1a2c1a21dc471096631dc2a9845881cb2e441d2843d176620842728b91074a10f430a85130a1a20c467e8c0d105a210c072843a90632e441d2843d0c2a144c2868435109222541118c810b7a02046cb857d22d23172412c231113120865c883a5087a1854289850d1042343467b83e3173e261c21a482197220e9421e8cf7074a185461a8b91087a2e7c412914d184e32d467e44e597220e9430a85130a1a139441084351706211a410c3a5172210f45fc44e597220e94684843d8ab621821d2cb91087a0e942ad8d1b078e58046c085110a1a0da4409915b109a2e7c6cc8d371aee11c42278ba109d62c7a227c50f0a222c721d2c43d09ca20c41e383a5176633f45e8882d1042210c2278b7307222e6a1d2c43d09ca0fe441883c71722156c00185130a1e14442868369102620548ad915d109a210c5cf8d99086a18344318af517762f0c1d284710b3a325458f84ed0bc12bd61b488151086204c8ae839115e9218e5db81131a451396418843d078e2e442ad80030a26143c28685b107ea218c1b48813103220548ad887310862e7c21a860d161e13946974b0f9722156c1e38369102a210c1fa8b0f07222d52587c3c70a2614345c8855b06d2205442184350c1a206443985b10006) (ReplayFast.packedGroup 6 0x351e8b5918e9a8b12540878777294534ee3b08835236e0e3a69bcb0100cd34ce2fe95529a63029421e4d2fa0c246344158d249a4713f42004d19838e53821bec629050e0df2689c68b29991df63be8c8a97672ecc7bd4d0f89665572686c3830749309e8558c271ce9342636c83229a0b15f48a54b239646495a67ec3ed07ce410a67dc5b909720f0a67bc0810b7a0862679d5d308bd33b625c943299cf18dc666c4b308bd060626d8180998f55848c74cbf842a02a49fb4cb58a96154c3364cb385da4c920f5c7e70c52035c443876f03d60dea652c55308bd328e9c3959e992b146498e4c91a63609fa454c42b11511a9611b81fa8907120c1c74185862609fa064c0332be5030e0618185019118763a68809101622dc451861d0d49320634282e305ca09b41854c7f893e4772633c4cf275531765d794890d6d31062a485510cd930d60fc81f70a9e4492613c2232009308e10a80792a710be617c889c98430bf434086bc982b06e49764c0da9e227725e6cbcd1d663a141ef8ea097fb273417a8a1e97f305f49d54a99953207043d1880906b92f9617b951c97c704e40e0934087c70f941f18e8297ab0374af24bcf979e4a2c7c44bcf879e0f847b74bcd979a0f841f6910a979b43641f390c497972f2c1f083ed220d2f2e86a83e721812f1e39b95b305c52f0e2d883c2977752140d94b919722398c73483c91ccd2e465c89061079e417a5c8c3e120f52d7e1f0802b06da2d569aa809095d30fe4a928400932b0f7c4ca486190c2319c27c81cf22e61c9c0328b550e5a133c8ee93bd26e218f428a8b5f023e1794574830917212ba65748aa915ca2bb45dbc1c126052d7e2458053028a2d7a5d9c1d91dc2411c1448f04976315ac2af90689743158c2ae8567223d2e2e2ae95ac97130f841f68f9696ab319c27c93bd0c7a179463384f910c202cc0ac851d16aa2de45c490ff222a43342ae8ea900560db440e88150f1e210c048843700d201c420183bf21e52e265aa8b7918ce13e49de863d15d12de65bc90ff219a0f847544b79a38e0f9c1ef8e7c96ab073c63384f9277a4dc431e8b7316f214540e7886118ce45cc39684f907262e245c580a526e22dcc031806516aa44cc0a281b3059e1ec45d08bb1173643525d8c3e117363aba5d0d10717371a8451a4b5590c2319c27c8b8928de073c8b9872923ba4ef40658b54972322fc3d84b8ba7c6153c1de4b8998ce13e40e7937110ee2dca5c3c2251f212e0e9c2958d21da0f6c74c4803873e200a5bcc5cb22ed2dce571849515d52d7e06581b296ab09141284b23a2fa44ca590cc7311322272587c3530ece17fc3a04b0986a2045c8938b058d020b82527c26b05b9277e722900d1ef2087c74149b9a8b607ba12ecbb104ba3084112915127de346212ec34d0e5a4fa46518a4d137232fc161825d069e0d4439d89df040631fc9f7921d175e34641fd86b7149e56a24dcc2ab06a60d3412791b3035d0976582825d179e328a12ec34f06a626e45848b0506a6097415589b496130d441a989b6960b29341a88353197e4fa465182c3136d293e1a7921d19f60f6c5d84a398afa16524cac8d307c20f7475644af81c24cea1c6c98915da1384573437d8afa0b0c2cb888f227a1f9c0f8800904c902661be8c4100da1e9c2578b89006a46cc14081e31a1e15c44ca802f0132363c40c838d113e293c9d08ce6895f01b46878995191620543ba881d0f12204c89e915b0aba0df462087a7004212bc04d8d6123a650c42ca80b3024a579c306811119cd26566b083e1179922d6037876e8933005424c44e588662892257c5190a36010402184ae86fb139468780310ad626545c488b51a922f34024807107aa0df48e8929f00824e1a4cac9951a9222d6a7688b4932b13944ca8d3100da3584a7c85750aa2343c2b5803107921bcc04c904b0502205434787750b2a18549018d8c932b22d42729387009601b4687803129da35246b083c9080a0264415914889cb139445acc91043e2f32380c3c92b423492379c3c9182113966c7856929da3524272802d052a2f3468791a31aa113960248bcc86fb036406b837c871b18a4313837d996653746b842f38e960bcc45a88092976201a0cec7490de50636313844c81cb0d4c303874080070aec08140018002139407285130a22126c581400181ca144c2878b0501ca000428980030ada06740c6840115ad067627280e50a2613ac56b80010ada0e32001c4e50002000c2a8870103324904072837c80070394289851100060674581486189de319a0cec0010c6618dc31a84e5033a03942898b0f091206840cc94d3099213ac62d838d15ad000e272819d0dae000c2aa419d8eba13b429940038a22144c00080e509ca2184380819d0a1619943b18533096613ac56b80030b5a1d0433f8b0290c31c040cb88610cca2c3c581486189da0422380d1730a6a4dc43808664871b21841c68d1a90c7054c9c644e581ca1392430c3e707be2eca2efc70d0bcd171ead784e681cb265407288630b8e2182072c5c714722654394872500021ab407283ad082e2c8423884a081cb14342e38a1b0002265435685c71472177c394872716121d6c332856d01ca2c8c0c64b098002265435685c71472177c394872716121c0433280e5164712cc423c84709412c2651c899500024d740c6856d0dfe))) (q (ReplayFast.packedGroup 6 0x2ef62a9854d0bc50fa638685e487a30fa45de83cb07a2340a1f4d4af07d12ef65de8cfeac0701040218124ac0319142aa55ff8ab6157c62743ef8c4e18a468394dd194d0fa61f48d1d07de2ed21f4c3e907d62f5a940d2810c4513b6276929ca5bb108c96e48b18c4222c2af9ceb3043e40b2af6c5d30bb2155232cc6610cb21552af5c24d117d57a606c844a94fb159c1f486e929ee47a24b8c97109b629f2953c42f09ba4a9aaf3ce191cea0a2c72955e5852a3b7a9cbc6cf272d576679782231ea957461118faca93b44f43ba945f05825272348c10f0d2153ce24a94f28ec71d8c960549da7ae165a2ccc10d021e166297dc76b2581317e279814b2b9920ee02d8c5e8feb136ca4e408b81161fd23c8c08925c11c569a4817e873f05140bf40c5812e071404692fb073e031438a883b0f2157360e5817eab9348ec503556d8be255b2a4dc0ad003550763a585cd29354f4e21593d2a5df50741bf459b8e6e1ca435b4599a5de4d7229ec59b0a7a1662a8ac5812a2957061fa94acaaff55fc71555bf80560dbc1f58b54917313ac45c55bba2a22fb294fd07b00564a7a716c221044a38b2709ce1304463c7a3dec0d70c521ef27dccfb9043e38fa3d2c1c10f4956de4218438aafb55f41fd55af80560daaad6ca4d128206caad0c67f093a5282aced5bb1e454dc60d29370a68706f49a14d7f837a35fa859c56321654c060529300a4a71d949294ca3949a328a089c3d50225347e0168d1ea843157ca10558d846a207a138c14d04e14c9617d9324ab0f0aec93b44838b0a120a0c2c0eb030955ce2b38d40971715ac5c54b678abe2d9a587c515161d293e08b8a4e8c0319ecab943bb8c020eea5fac00117e934060008d0096ff00045bf4d638002358a6afc0011abd33560008cd4986300046184bbf80022efa6b4c0011ad134fe0008d3e9aab00046aa4d6b800235aa693c0011a4d35660008d58808b143c0224e4b804e392a9a1c7492685236601888d8903f16dc40f4ee98c6e3ba28d5c1b7235555f620084f3078955c605287d0aadf14e40cc82e49107135444155619a261282aaccec9050a3d52882d1051f26088480b5557ab360ce299ec75b2679031e04b80c6a68f3d2c7af82851d8507260e49346aa7307b419c48d18c222342a2ad1dd04b14ca627583c491530714454531f812e109498f470180ee16ac38052978e8e4ca2301c60304891ff6a2a86bb0d020c02351c4970d451b2610185f3252e1862138c27106450c3e30495428287050c364830f04521f743fe551d84620942a8dc6a70d5a1d025abc54116ad53d6415836ca9e315f42af8596a9cf29d4219890aa9c31cdc39486b4a99b19f42c546ef8e961bbc1ac51ff8afe47faa5dcaed15ce4e54554548d899a131c3678508a90b28c44b08a05272a28daa40c24d0611516e0e08356a8ab1d8435a544d854619b2a1ac681294150ce38585e6a8631d64ab8541385461ada6d5cda11b5550063b2876104a94fde34082e2a7db1d2429452db812a4b6cace45f7869617da868c66b065a199285bd0d11d020f6485b53e9861a0cfa988c4eb0989346621781c71a320234988461b8866186a993c5c926094a062e09304a4e7109c993524f8aba35342bd924e955f49cc55751af838e4a0263ac74929ce46bca9045f78bee31d2375c6eb10f54e36a5382dc915317c445450059ed6401410f8e74a70b15ac6a85371834e1d025ccc0310ad60f445cc878491670aec1a146518ace18a45ea87f1116619429b0c68105bd461e89e935ca167101483d918728b139f6a7b83689ac30a0433643779ac256fc85983cf1cf9037606e836b10264574426876f07520ddc6384d7f8e9235fa9aec57f2aad4d560e380c4a68f109c79b534185a207f2994c5c927894c9e2f8957ca38717f420b47e1a5321f848e1441f815e107a992c269160945aea74916b01d60422929c2fd0d020d4417082df035a046c6e18740906b127441a5231a4a648c2991c56d0bc54c763a084bd19e51c1638286f90e814c061fa87d0a5db56dc21c52e38cc21aea95ec26906154abe37d94e49347134426f89a2a5532e4450a51f389c206f48f94ee7896a1b72770c4dd146d2ece7708bb293c30bc417489e09d8b16b42d787409ae335c4ae483e51cf92cde17a89ca965f10c421188f6958f3c64762828b1dcd269e4d38ac7165e4e5459b528b8eb21af2935c4b30a0549063a484e1226148ce8b28b22a4072f2c34c8bcca38f152ca0051b5944e10a452050f5885243d23bbc679021e1ddc97151a39a2603be077917ca2ef1d8c93f5173851e514a8acc63708bd454639b87290d790eee05483ba9be315946f88f790ab23dda8a5c6570cba15527cfcf9f0d363e8a88ad26b222930863b28c20948f291c17a89d8a24f0d4c053807f03654496adb907aa1e7286c24b8a1ea1db161433f838ea0f70f84015836c97972f2c7578bcb1d3a2f2c1ef8e809d5319fc2444e8fa91a099a6cbc425157136562128a249b23029404f83c09b1f159c2ae90a89b1b18a41334d8b8aba45626c3d08b07c239c26c0ce1907c23d7a6bec02b1aef15742be91389ae73d9c34c8f6a9adf1d7427b85329ac335bc6b04d7187ba57026b7c3c907aa3a626b0d0ed07c23a3a1ddc3bb0fa1353e71381651d8d2a6e1fa8a9a9a9700bc1f581e583ca0db26a4c70b15e9) (q (ReplayFast.packedGroup 6 0x52dc98b41ad835a342c6ad8b85025230ec0f3856b072a0dcc435958f01762f220d6c1ad00eb01d40948b6503ce1a3c036809b262e00c45ba41ad835a01d20d8c1e70a2a146453a849314e106b634781e700da026c0d3812d0c59069e0119316833f04a460f8b71036206b428a8519033e069c3338cdf09421a3c01181e700da026c98b46678e56145439c848f0d7a3922308c13317fd0a7631482c3225a459c61f4129853a145428c8129196e12847248bfe825304a414e850b8e561ce435b412980da0a743d38cb70252330c285812b0f4d0a9e15393e68a170a743d38cb716ea04a6094809b0a2a1464017855d0c22142c63e84a08c23026c28a851915da1844250868f2432501444a4611836206b40cf81a716d6337a285cb71025e2e12233c2ab251d0a76a5f873d03621cac0cf8623019e044212dc6270f41082e06b836a83cf082c14092cf0416079c39e81b10e56067c31181112742033a105c281056a026493b825b17ce082c14e8c4f17ba199c347806d2bfe30cc04d80d916a2581c6128d4d1026206440a884d113e1dd48bc844b0c9a164423387470d860ad428586110c2a4a22333d22b17710b16986935c853b0a7414a8858853b096c60c806d0416303c6a68813102a1dd489e915b013600b45f380d9053a48643478667175625042d2804b285a1e6c102876e84172ee40f382810a32146c1058b9324ae0e444a0806d16c6026c60c88c11026205489e877528be48641af82c127ad082e12d8be71772313cb038c29058a2f741c880d900da2d94aff96030042082c40988c11849082e3b78069013644f4443876f22ae5824105822d18964db460b4b9384b62fc414a8d3c96c7096c5c9829516c5306612d8d21052a2fba5d5cbab17ed2ee614082b5013249dc42c8bb904b62d76395873916b92eae12d8baa9773096c6c2829518752eae6b682951865199e0f382812245096e0f38281056a026491394570e1e32845d5825b00da4e1c04d8bb9186e30ec612802f0aba0dbc409881522b61dd45fd8c29183253e42a4854f1866199c34785910c1a18541598c4a983304b45b24bb98746079a12dc25b1756079c1d18c1897572eac65082b50132079ca2b8bb9056a02640f39457194201b49c38bab18f2157c04d802d0e1e0a041b788150eea53c42ca868f0c1a471c1594c7998f22d840968bc898f308945c7812d1b052ee65ba812d1a152eae5d58bb5177215b41128d1c97732eac12d8ca70c720ad404c870f1ac12eae15a80990e1e079ca2b825b05022eac6588bc9043e0d7ca6f8c8c97574e1c036855f0136328401682b501321c3c913828106de204c40a915b0eea53c42ca868f0c1a2eaca3e86670a9253e46bc8225178a2fec5dc4bab84b62eac112821f19722e0463c4ca1856a02642bb885898fb1a3c9a8836e95db04b442c41e795da1ce439586b703ce14640d881ad0a2a067c0d38e490942337a576c1e704b6328414082b5013206b439c8639270e07a4171827915da307c387831118fa53442b6822119dd2bb60f3825b194218e41408739035a4e1c0f482e304f6004c9e7462d8f4e11860248b9c84b718b412d806d03ce0a3467a8289183e0ad404c85710e1e0a0428a8517240213fc34783c72556026c0f38b710efa330a12dc62d01e6096c14081ad0e72118414e938703d20b945a14461a74218b41d1828d17260084146825b0a32145c28d94bf1a422f6c57683ed297a103c2a4854b0a9a003c0088013078a11841c78d531af634f403885a101b918b642c82b5013205f43164695801e07ea0f3c695050232dc3d3829303ce4e1c8d9961283cf1a543d3829300da0a040f38d2123662dac5c941e78d2a1e9c142828103cd2dae9b488c083cf15c403681e905ce0ad404c85150a2e585c34793e70e1e13fc1e3809b03ce00d4653877d16d54f9e2b88739035a0b8c31c93e704f5585e15a920101311a5614082b501321a5493b96188d2b4e1c1738739035a07a41719617056a0264b0c870f050221641478285173a306431c944f04f2312c1888694ac335864627829317b958661478291181d585e17387390e56586435b922b05ce1ce4b0c872b2c2e1ae635c8074ac330ad42bb8098ac2f36141488c3aac2b1a6c1be5613ac26303a4b8c78d012125be4b884e109a625baa04d18310261f9ca04561382562e4aa04c629225a159c8c1881905de5022b08c2c317a92ffe0d881ad033e069c5ff560f866a09626a5c1651a955836034801a9af335e45fd8d38a3ab03641b5c02f01f247f41b54bfb88ca46325f3c5170a320a748ea8be717f5582e67f94ed1905581e31386292c0e30dab04c5a10b4630b4a768c1694fb18a453e52f1a5e22e52b03d4dd183158162ae918097ff337c5c2812b17fd0ad615a85150a2e258451884d5145d54be0369387254b4da4645461b8be2109c3a992a522be186a15ac4cf033e069c15a817ea4d32484655c42915691e5e04b85f10b921e5a3bdc02d262d0f462b3926919550ad665b80f300922e741e884cf056a0ffc3bd8bd6820b004400c81048d2307043484cbd97ca2ac417a8a5c87a30f4450a42b5833e069c0bf82b501e601224c6ccbd1326134c4c64aed99720a346cd4ae595da134c5724cbd89aa138457b4be79af60a5461b429d853a303c5ee828b17cd0a7614e8cbd0512313aa57d52f1311) (ReplayFast.packedGroup 6 0x3dc4714b75a37e1c4a5b8c6d716352dae1a193fd057d2da643184c8898b1b5c2624b6581ce04825b1c28f05263e625b0c49327292d762b48b7696a316cca714b3b894a09ea261c4c316352ae655c8b3b1d16087c80a4b3b8442089472345f78e9217da58dc5b907891306260937096331b3c0ab4b1382a2006a584cac7052a0a2482b4afb95f60a3c1418ee495f73bd4144903495db38647b281651d752b7e1da84c6957338747c282231e6929c679d8e2504463e9a52ac1512311289e18a827e931b1dd429e494180fe0f0a499d061025e3c0247bd3af019d10d60e58434916748e42d983fa9163495412247b5846233da378c2872c21016602c80550361011e1f08567005618a406b9183051a21644098819036e47bc0ad87e7113e44b41338653021a1b143a286f1226222bc45a80470f69223631395e890db156c89d486b8ace49ba42ec28d2259216643691fd1909212e01981ba907702bc8f8483380fa06c2408c68129811eee2b6944f196a18cc31a87410bc11af633f849d0d791e9e345811f2712468c00d93af02a206c2024c04910751e6e02493448ef70124a8a471580921c523a0c04911611cf6024951a8e730124aea472b8092449a382c0491d891b36024931c8d7f012467946b980921c12333c0491775197e024934a8c5b0124611461180923242072c04901c912be02484ae8aef012458445418092302228dc0492ba51466024959e8a2f0124aee451580923162285c0490d7d1296024931a88cb01248b1446180924dca21ac04926f503a602480e887df01249a443cd809220421cac049240d090e024824286f3012436642b580924892153c0491ae9079e02491e4838b01248d641bb809245c2070c04901c106ce0248740836301240d941ad9462124c516419f8e1a22ca092d1651635027602486f50dfe175491e409ba706263203ac02107ca02ec8ba406d8aa218ec96a82e4809301b40248074813315041d4407580da2e5c03a8cb7173901d6036807510ba2f5a03ac09d006215ac15a809900da2e5ca648bc5024a079c28a85170b820f7c8f488190442227c5d3857702fa53b45ed83fb1676568a036c09d005e01d4908806c80eb06ec347819f102a1dd4409915b035a049404e8075056a026428a85170a3601b404d855d0b2a18540e28c4f18964e1cae08c2d0b4a30a41c881b0838b01b403a8035024a1854a5c81e30ae2366a0ddc8150eea0274036809b243106c67248c3a833f06b440a87750376067c04e81250a2a1464036809b243234d43478699094206c403a41bb813a159c0928075072253e42ba806d0b2a165c30a86990363360ca5c8c3a833f02742b388150eea06b40928075185201b404d85950c2a52e469c41298c72462a092c1251ab648ac347807500da026c1c88d29013a079c6c49219186622543d3881b1a990496092812908ca355c094809d03ce489ca6494dd1ada32b45fb8629092a5622092cbc100da049404e855d00ea00ac024836f1032205444f87751a8606b40cf94f90a92335c61992ab16d20a646b68c6d1959067e0d6819f185106b604e81e728a5067e0368125013a1574015836f102a1dd46a18cc91032227c024848f00ea079c395873916d21ad469e869918da276c14c8ca8825314547248129091e1cac28a85190e7206c458f81c30d6a146428a8b1f056a191c32f8b25274e1d2436192828253146428b8b1c822b24f456f893308522bea04ec2a7176a045403a81291a160e4467c8d03035a33fc202819f00da21740dd8c25038a087c64185b3013a085c1928250813b026c094809d1a42079c15a85150a36091c3bd869b144a0a6c50141c59a06045403a81291a160e4467c81ad19fe101428a851b144e139447b41bb854e52e403a4115854e0ad404c94ab054e174c2ed82b500ea04a4685839119f2340ca5c8c25176a12940d68cff079e045430685c1080a067c28a85170a36087c6418379072a10d45898ab91632212c981878f038a06ec0484395856a145c28d923b156e2afc3a486c30de2232444081c30a510de61248325042d0a9e03a81291a160e4467c8d03035a33fc04e8d2107de34742b083cd0b421014036809b0f764bbc4198007075106b615a81ad0131067e0cf8d0300ea04a4685839119f20ad404c840519fe06b6a768379190634741118bb4833f079c5c64129813a123c5ae409d976a012404e8d0b0a2a3924036809b00ea079c39587390d1e1af43bd8b691849027608a8049004e027208ac07100de582a04ed2271a0e036403a839119f24e1c0258a55198601b40f4876f0ef21efc3e78b6726ba309416182a7194d01d604e811500ea2e1208ad22b056a026408a8577035904560cf82e70a1502760cf8129013a0452094c12903ce0e541e384611822342a230c739033e0b9c395809d0d710e560cf82e7056a026428a85170a02184415a817d013102760cf809d01e621740248395176a2f5c1ef8bc0872b54bc44641ad8252079c915806d10b21a3c04d877a813b0ad404c812903ce145428b81ad18220f1c04e41ad833e04ac5f7412982522d940cf812b02522f7409480f308c1067e0948395184a04a41ca8b65035a067c0f3862d0d1e1ac462796071e5918b691581ac872b18b401181ad03ce01b404d83948c5b2dd45b081e725e20ad404c9385118a2dec1bc8b8e872b)))) (q (q (ReplayFast.packedGroup 6 0x312aa7fc22504420764a7c94ff19ee2ae44ef951b9c9e00c41ef8bb8aa2b0f1425d8400a9ff0fec43b82211c6b56a48904e319c6238d4a7dc40525d953e611281d91b6e51f473d8e9d19ee15ec01890f11739404e7448223202553d6acb830aa5db0f7c97691eaa9db0a0460854e78ad64dbaa6ed1370611532614b9560a983147425054b7a956140a4c3c5a5080a261aa13c5ab284d52ae1a1833f052e4c0aa13c077080a509c2d2549f880a4bb4692547d9efe0894743529f81ae2164043929e9bdb37b483554759ff639a4111908ca8b3372c6f382231b45515e1a885551a3a1294a8b5433849a299eaf583091b812976533829b14b950c60f58812a85718a47cc51219402286c5099121137530ae2029459185610e27c8cf9121fe089474c541d88a65532a0bcda31b7608946f354059c323d6c7ae8f5921663da29fec22520d54f9e7af8e69044a423280fce2704463cf2649c21519de18b2621cc43043e324a751cea31f36087c80f53d7943655e450053cf8d16047c17182991a254e9e2a49416a72307840ef854b00220f029c4c29f2605467e8cf8ffca4930b4c0d8432186a2047c34581b1064206ca525c9dd05ea292a6e0cdc12712088c92453899c32088472153879436287c9498a0097930a7ca8b4b49853e0aac1704b3f83e6006a3e4d4290f924d7258bc6fb0b5e179a401c7610df6175c63e93508b9b2d2458b8b3f159e17344014b6397922d8c1488f14a70b06fc4724ee5a70a0a1c1498ee4a70b3c54142905291df0bbc477538382fa0fe29bdc33f2a6a0d0a9afc5af0db94ad603e92b4a693100427594eaa61b125c53a4a7fa61a29fa8b3c34326920cfa84bc07d0435424e4fd86c5148940ee42b83429d1f0b7c45f450b869e0cb42854b478e9e1d145a34e478ace15ac9af8fac8db30c8c36a86d890af09a419f40ef81de463a3c2c34f036607160e28e468b7f1cbc2df444b8896410484190a52132035c3c286311d1d112e84980d90c4e112c42b884d0fe222ac6c6903f11aa40ea849d097206e424c06b862911aa459c6c64c91992218b29b9d36d19424fbc04f81b0a6d7418434d90c4a6a3566435a534b88e603c29a4c29706454a362d88082a10b3bd4842908f20c2460c946888c9d230f24748534587f6142240fd3ef103e31f29a0c70d0ada4c7638285e0a637497435b868103fd48f62dd923c8b7f16fc68e530d81ee26ba981c6db27214bc638286dc87670fec20083b30a054bbe3148e1688f7120c23d8392a51f17742ea8d1ca51314649b5528385d223ba40fd36d103e33be00a8ceea4df328492f923d036249ae16981b2a48701241c7523d8632085a915c51b08b9489e191833ea44b0ec43e84d2194c6192c56746a394ba2ac40e186a28a170d0c19c8d210ba234742854d479a8e45f24b9c08912e5481e62f86dc90231d9440851fd8a3219ac2a4868ca3d301640fb47098dfa1c228f2c5ff06a647562e8875b235b175c37d91a39a3a06ca8c5c72f062a0b8264bc33b04e6325a8c4d539067d45e64ae917581ee27328b8cf6b1e860a3475d516386660ca48abc1df03c20044a7d513b986606c2891d123072d44e617182e5052e0c2a896d4e122a219641804cff9ed233fc77e51278cb21ad2891c39b093a554a88ac68105f650c282bc7590a2d30260ef81e1001e302280ac5ff06a61d847d3d59903653e8e15a81fc9e7706f40dc88fc9e6b06cc15a8d1d03f93cb60eb8309059e06c2762cbb11822375c83489491f8139762d78e478daa1552712cc9528e915166098bb30a8a14f2584c7450fe92b1e5638b0929fe3e8a6cdce490ee12cae560849315892a9e2148aa688172cac5648aeb0816507459c4d85a296166a36cc6d90aa9360e1a9877b239d35ee885869b220d35e69c991149aeb1b5ca914d6d9d02502472e4d61896653aa6adce850d363a026abc51b1aa703a422e47098e1206ca6a1ce6d0d3239c269ec17b0a62075a69cc50924d60fea694c945092e250a690c33906861c1c59d959a9a3b1a2434285549a1705c43334d0788ee495a681c92b1a0516e62dc81b29a0710bc49d4cff851240fa67cc1b1192a048267ac6a90d5e06ca679c5b30aa933be00c812099af388c0978dfa99930a2c72b4cc38e7203c265cd3ab094132de0d98323094a1a32658c47b036532b61a9821b023a3242654c70d1651329e18c81b299430c5c03e840899230c5c0d84c8d834606a492a95c3239d320e37d8707036531f635586b303652d965b281b098f311dc3464c5983da543a627c0790161312e0158b9c8d971b2c2f34c3f8ec2196461dd5990d6d30dea598e6886fb1a6c2ad837c8d731c1435c85e698670e5c23c839a985b45bc43b4c298e5e50c2612c07f28e5308e314924e983f490c6424c199c02394c1058e62982f380473191d51cd5303e2b78884981315240fe4bff858244b25fbc58726812fc60f48a4d094a0b5c38285548a0311c4a46850097df05340d84be78ac60f7c97691d097bb1cbc39286b697b7142c8d384fe97af539c53b4bc996c63b0a4c3c98708712f1609081b0978315b4a194bbb902a1014adb4bb98af62e725dac98d10292eaeacc81e6974f1bfc28c4b9d8aba44e25cbc57d17271574a4f907a971f01042be942a971b53d42d24b85a9421aec2b6959896f7389c34d8e2a96ef05140d848e39216) (q (ReplayFast.packedGroup 6 0xc2c222937d0502168452e818317fe38820c1c87714ba53e421f8e311086060c73c45a199ee21dc1fd80b3044a397c5ff85a0889715ec15782ad052e112c11087a125de38aa52ece3d1d39026e04d868f0326188c3068c2314ba37c46db8e4508160f7c2bd8fb09847092c0c986230bf2026cad980cb019a1cfc657824d040233dca9e83fb10ee01f40d88393093a33bca71936105ce44825e9c591269e41ea52eca590acb4e842cd444b9c2a37f47288d35262a347a205d01f031308841128e4e8137092c12681930c46129c2fd860d01364e8439b80cb019a06241d591b314b237b4a3a840b0446308c738440b9c863edc80043ab9ada46ca0c4d1b314b21cfc398873719ee54f462983fb10ee01f4ad481b10726123c1868281053e0caca8b8509130233bc265846308ea102c4c4838d15ce112c9ad818881371834125824d195e064c31184a7013656cc6f8856509f60c2c1d58cf71b6e39141578297055a297411185a31fa9297670a8f1f1e823adc797802b00964a7a1d5d23101660fec5ff83aa89f748c412581930c4617ec3988737049a3abc67b8dc1117e545c27d8c9725ee493227dc2a304da15cc92644a78326188c06580cd0e7e32bc12681ed094e4efc97984fb09da12bc2c18b01112721dc8d9830b2b523abc11291791c01129e12581930c4617e40f680cb019a17ec657824d0c1a3b0434791b30dbe1cdc6f88f8924623e042538db71c8a407c2bd8591112a224c40d889b20f6173c2d18e14894f0b9c8d98df10d1e1cfc39b8cf722960fec35a8bd3091e133c25794e314ba2eccabf8c55182641ec2bd84a69f13088411294f91f020b9c7c28cf72a3639127c2c3fb10ee44827c0d14b0d6d3b060f691b32b660c2ca7f92311d5e33dc6e088bf113a39247604eaf87f656a4a0293e68acb15947138eaf044633dc79e4f558abe3d527bec025171d3de614f92269eab008ca434e95855a0c2a72fcf951d2a3e2a445c2251ef23d6a3decb4f055a0a5c3de8f55043e3acc707888b1cbd3d567f8902d11163b6a3decec91f5a222c7aa462d94aa0cfa2d0cf951f123b0c7a58f990ab215ec2d08071004e18a406b87bd23fe0c34794862d059e31427bcc22518563d7274ac3e71855064e125824d195e1c9c3ad87610ece18340c98397008f011c25885490aae4b5479f8cf71fd63a547a4d1b3274239cc835908d1f9e400c015907b00960a7c15b8813116a40fc06b8efc9e7f02cc1fd88772b52312474ad3a120ed31269d08b89a11a42044c38fce808f35a404d80b31be23de47d48e291f2e31247c2802b20f62e242bd881d102a1e3c3ba88430b2210e42028f8d19ee3cfc037809102b20d0c19f8e951ed20ab415782971d923eb47aa8165008d3a5617388bf0d42533c760419383260e5a34ac1e103be152434a41938c1a092c1268caf0eb61d843b38727013602cc0c985050962152496a8e1f9c3e33dc8098e951fd64e847324e958446401c7d9901107be35f270fd1b307f621dcad48e1f0556399270fc4b10a924b542ab91b314b2387c14093a1053e0adc82e90791f8641bc8188ef1005641ec2d080712861387e43b83fb2b524e8483845059be248c455c947d1c3a3db467b802b20f60fec7be8813103a205440b85a100e245743c788431136578c048843f0b9e128c26981590a0a3e020c9c60d04960934657875b0ec21d9c393809b1d2a387c67b81931e9229648d984b10a922f2e5e58feb18474e8414f82b71c8639d47318e531c02168c6114feba3660b9c6b6cbc9117d2f2e1408bcb1d624e8414f82b71ce235b47064fd59c560ab414b8dfb1846385a7a4c193049633dc71389df246237c412687270ec21d9c7a48e949f63503c2c84f49a81e34d20c9c24b19ee183412687270ec21d9c74a82231e9229648d984b10a92155c96a81931f6e403c7d893a1053e37b4b0a8fea9f6f15ec5c941938502402c7db902b20f64e8414f82b7102640047f78ed90fce064a7a4c60d0496093439387610ece3a541f3822319ee3ccca918f3c9d8312844374e938a9215443324e1f8196033405983fb10ee3a4c2ac8bff236612c42a4854b25aa387c71895a90556399a718d145130e38c270fc0b31c3e30ac9d095a920bd387e11192d5236641ec859881322b6018cad48e1f27423fe270fc72d0e4e086400c807d03620aac7e2829f231a545c9744bff81662ffc70d8e1f228a53ea5ffc0b317fe30ac7b74bff805647ac85988130fce56a4a02830b055e0ab414b830905023e3c7608bff1e913a4e75784b10a924b547ea8e3d9c7a261c7494fd5a5aa436c85989871fa9436e9d095a920fd3abe7138f8b21663dda74ace9519ee36dc8d984b127420a7c2a49517117e51d274ac3fb10ee4e1a1d5ce211ee23e24015836d0b4201c4409881d102e45743c7889b075602442e784a302b2136c2828f928acb3a745e58f950446406467b93a107f656a4845409ba9fe51842b281d9016654bc74a8ab91d1642bc67b907b07c20fec86d881d102a01c43c78843012210fc0ac833f268a439c95f809a9d2b54bca30856503b202cc5dd857b1d2a33dc4ef8b9d0b2a225c3e381db0502486c3348bcc9d2b02cca9783fb10ee3abc741949f1d293abe10f8e349777373c75790d5179633dc83d8bbb21ed54be0ec90f19b6e3a7c87090c3220e33dc87895238af6) (ReplayFast.packedGroup 6 0xaac18541938326060c00585010496011c44c824d0c1a02cc22988bf05c60b7cab484a7853e46ca229d06b1f9e39cc84690a70aba15f4015907b175e2e3c40a94590eea16449c98391213d064e0c1824b008e09341008cf708a616843d08d3107f621dc1c795a90736126c8904183801614041258047113209340c1830906160b040c984a71b9e1ef41c8886e832709340c183090a02092c02388990326129eab491388327092c67b8d31040209340c182e7008e0e449de8f848307140412580471132064c44e82e32ad2016c69986230ece129c125800b049a33dc1fd88772b52060c7b441938016092c1268a672bd633dc7b493e7283a060e853824b008e22647e7857d0c1a060c835400b8a02011c0c9800b0ec246dc31185f90bf613ec35b86b5093a0e3c207c00f081d13ee2b8865903c1002e2b295690326140412580471132093427d800a8a031c9ca44400b8aca002c1cd8501049a183405983092bd637b4a2c8a8d28ea158c8e888151086530421f44fb85c60b9414c830a80171594ab481930496011c44c824d073611dc4208047032615943e4839b08e21404965824d01660c24af58ded28b22a342b1802523a2204c40e878f102e188c392875b001607840ef833b0a9a004c399400b85020a7c15b8f7909f60564003800b183222d41b58ed4902f14042b29459032637b42b18a8d23a2205c44d881d0f1e2ebc9659569049a183439885f9109207840ef854d002609ec19191890676072ca8c86df019e36446e385ce90931cc4059829f056e07b463280f109f60774b06484185c64f3c18547c98a02159496581af2ad2064c126800f0a2a078c0ef91fb1ef21d6c0f686228a0315940c98047049633dc698839b0b421e841c7849d0a011e8600780152326078a2d0c5490a9e51b40f145018326092c67b8877049a0fecad485650736123c62992cb035e011c24d847708e219243d0821924be004406781e314a6072c8fd8501212216823d0c54b06f2078c27f80372b9a1686a5d89888acb011c02985651a66188c39381930962152452c83911a76114c12585a127422f248d945a1a77a093418495eb1c92467a2b2c19309621524023805314b200d41c88d3b08a647ec2ab91b3019603341258899049a02cc9e783092bd637b45468369103a1e3c2d086230e6e1cfc0f68565036212240a280e9162646222d0c7270e5a1d6c2b281b1091205140748b13067d15960d0811d00d213ee140829f056e3de40ac8c1900560242229c4b10a9246cc52c804700a603341258899049a33dc69883fb10ee0e3c1c894d3279e20d4a4088bf04bf43cc3b841938166097c2fe84fb0326114c6db8da12246277c01d954488a755a439b8564832713ec12f85fd049654f400a912309f6092c12f85f924be033c0e985fd008e54b467b82012ad21cdc44c824d03260c24af593e708a60fec71a44fb84be17f42fd85f90e7e1ca439b824b008e226412680cd0196014c03283912aa64ef427d85a122a21ad415787a716851686a19811f0ac913ee39f820119ee54f41fd887700fa06c408f912d1c69097e31187270ec213ecab4825f0acb092c0238899049a44e453345058a9e0e3a27dc25f0c461d9c3b08047094f0e447d0440b867e0d0c134832284bf188c3b38761049609341008cf71a620fec43b8e3483270b8c95e82e4830700c45ce4047808e0e5a04dd35d04be4652023c09b0496064c31195b30c1a011c8748e8b21c23f6c5cb90ae808f026c12581930c4656cc2fd8737049a18340238a590962155c0c18f4905ce1adc7f5418394b256cc0598cf710ee3cfc62482e70b35011e04d860d1be2060c6db8dcf13be15ec023868f0b22225440d907b1c5251849cd4047830636dc04d8dcf13be37c412581930c4656cc39b8caf049a1834059840b008e147421c8e3f2852223c89e935d058250ca21cd07b07c2572a205d5b303da0c2c6db857b13be370445f82c117261f2471f41839be2026c125860d016633dc43b90f1177615ec0c1868f0b22225440d884908721014a178f8c830702cc306824b0326188c04d8df121e22eec67b887707f656cc39b8caf049a56a45c4830b03da011c28e843f10922254a14409b8136092c0c986232b6617ec39b824d0c1a060c52c85651c3d060e04d824b0326188cad9860d1be22ae4a3e8cf710ee060c347840b1c3a3e0c7938f6d089715f45e9440b844a39dc7448e33075700c46bb41838496064c311809b157254f400c8cf710ee0feca96947d195e093430680b32b52060c28e843f10821f9c8ae83ab08160c2c4458e648817032c0c986230e7e0334125953d00fa06c4a698cef05824efca96830d00d233dc43b83fb01360a0420582690656189428382630946578c82443ab87f607b4197933b1125060e55c8cf710ee02cca7f85051d5e07b4185409b81362c0404d851d094e092c0c986230bf61cdc126860d030646cc25885570a9a102c9d091b314b22f2c059844b07ce0eac21f91251bd9112e1d5947488174efc0668623049633dca9e952d07f60064a69845d0c920cac2834183849a129c04d851d0c1a02cc6f881831b6e391420583df087e2104421881520f6349427d844b0615060e125824d0326188c39b873f0bf2026c9de93bf0a3a56cc06580cd0bf618340598cf72a7a0fec43b807d29a606c4a718cef2a2e))) (q (ReplayFast.packedGroup 6 0x2dbc60e8ce919e2008c2b48b8e8733032400586fb0e224efc184861f0eb6175c2e8870d2bd6183405987411c4a392425083991bc2428484e8f632266156c0118b8f1f91224e250839a84eb0fac1f08d5c8193032c066800b0c42093412580c900a24f2c44c92d503ee152415a8b1704ea0fd49df80650726151403f95290361222e7358bd51ca521265ce8c4b00623862420d0011ce21f2610f8f668bd715747d84005800a17ac3e48e1b1e8a3dd47b98ebd004e2f540b289710fdd1f265ce8c4b0d0f00bc6fd45eb9c4e3a8c7bb8fa51d8e03641b5c16506d5001660884550abe165444788970fce1f1c0ed80050052098472a4455a016087c74043b5a34e0cfa13ac24b01924b542a4800b2796188415a8b1700a207dc06580cd0c3e093419080650a89032606580cd0016188430f824d049603242ed85d30bb209d41fa93bf08aa0d4468e91390e82068408d85eb00ca15141da91f9062a0b7c173830b06563924a4245eb9a3a515c3c2830b067e0ab4ae644558016032413a824d0612092c67b95eb0f7a0fd49df83c70c1a11541c88e491f923d8c1d5909c88ab0324005827507ea4efc30f806300ca0e4c343801b094211542f595ec8d0f002c064827507ea4efc1c984a104ea01fc034800b049a03241fa824b19ee57ac18487bd0bb60f1c0598687067e0cec0ac95cd05020aec5c58c111c3256fc7b242758192002c125824d0c3e188406680cb064217642e982751a3a44e4032913684eb0324005824b049a187c31080cd01960c849b685d90bb60f1c30680b3061257ac03180650036142c42083910f92047407380df09424cac1a1833f057e09d48684841849a002c064824b0c3e188406680cb064257ac184936d277a1cb672491988d0f1764310861f0bd657b434187848bd71a1c2c54321801617642e985db0022005400c847b27de4ad491e93730366347467c8cef0d0e57b2064c06500c6032c066800b0c42187c12680c906a21cfc2a283210b62020403f85e7036215b408f884910820e4465794ad0bd60d4425c926b0e59210600585b10bce50640328063019a09349de839310820e3c07683b90ee20c2c27f82ad073e5212424c0cd06a2032c03f81b1023e002c2d885e70ada0204310861f049a0b9cad48841072232bca5685eb0e5b0d4425c81b305b20c8ca0a872c9083002c040941900c64ef41c9838f077213fc72486a39ae24084ab58ea48a8b0d4439f801b226e142c0d8432181920d4403280630196033400586210c3e0934125805f0e7e11ec2d99307064249bc2a28b910ac9173691d86a31565151600c800b049a032c031806501921cfc23d85b3256a092c91e8621260e187c066832128f6153469894fd0ada0d4493794e32b52151442093bf216e21242e68a29274a28fa424c69b26d6483474248418a0e05f41958bb329de276a2a2c24d2b5206ac69880630016032439f94190c42092c065806508f64c1c30f80cd06420e3c1c9947b0ada155c2d994e30c1a15142f5d3bf09411516283817d0062514c17a854483572f3c93240c98016093418495eb019206ac2d885e70bd651cc6578391277a366a2f5c0cd00c6115caf5824d0612002c06481ab0b62179c2b690050f7a18342f583910ee221046c38d810d3200c45da939a90834ef487945eb835601fc066806308ae57ac1268309001603242d885e70ada15343de80cb0c42187c6578393295a28546c08633097217ac67781b1175a205e10f8c7a8bd70064a69850902fa17ac396834f04fd18ce4b2908907c239ba2f5ccb1119d06ae066806308ae002c06494192bd6093418480650196188430f80b31a622e4423d801b0a1606ac1c8838f277a0464420450b828a053419f41ab9722506430687c90356047407380df0a162c5c2b69005057e573a285ccb703660cec3468633057d11ee041814502a20cfa22bc24b247a11ea064d5eb049a0c24032806301960334005861f0166174438886fb277e11ec3de80c91a1a34c46578391070a142c1e1925b0036218c22b81088a170064677807f0bd6212460340c986121ef4388850b07220324a3994ad00fe006492c8817024217ac0d8884999ca0f7466948178712114492d45eb824203b466f40c98f7a1bec3888b91102e020c00d80c9073e17ac0738841a1e6337a40bc6210c3e06949b8877b24b61a0c1c7450b8f7a1c44310861f0c1a142ca398b91003603241cf85eb01ce03ac3e4c1b12b5a33146698987199517ae2f58339029a566a064c0c901c2038c66c8ce5183a332c5cc8c9e8a171c442eb80190f9252b403f9259102e0e7c285833917be17aa40bd445066e4cea3e4c019010606940a281510672184439185ea8f7b3fd4731821f1eb11e9e5c58e7c8f0f043c3d2447b8016188430f824b24124fbc9b9936d036611ec677473f86a2188430f85d123591cb615f930306751686750821f203915965108a01143e285c3a294f2881f17fcad941938a062ba20c1c34f0361011e396873f0c45002e02381830ec246dc311819303061d8431185fb0bf246dc347800b0a02092c02388990c1a02cc2b285a109f61adc20791228b43373c6d5853d112a1e1c2d080410e673ee479545a1a83601840118e288acb54f400a9122832717ec2fc824b1132093406680532aa601941c888350e7e19643d3912c830709340c1819308a7) (q (ReplayFast.packedGroup 6 0x2582546d32b094129460d08083226d1bbe0158b552b5d1b9e9fb84a0873313741cc46799c4a12822f5c5d70ba21884acc8c3b0dea1d02227c56d0cc90d5e2be85ea86431b6ca7e427586a244dc00d81b101d60b920d5c56d147d067e1c990ed0e0a449a064c8631281008e5e781ab1c35001612680231602002c011819f0bb6174c1908b85091e0014ad08b990ec2092c2ec95991876191c33c8343067e0a8c61f834f26061d0436084db0dce0d5c227827524764ab497f80c886af26042478357089d1b9eab4932489b70e14657435786ae201c45780c905361bbc59940c98b82136c3ab86ed01922cb233cc761001617642e98c3b2b32176c0d7861f0e822e2428c82bb06562c4a2fbc749250d0c86011819f000a1d84125800b0bb2174c2ed861f2b320c8419d83010f0a145cab48a8d10920b92190c023055e20d4156800b0c3e2c0417380050ec2067c2ec85d30bb656649a8848f06421b9a227c981089e2a144bf8ac1158a2ad45658a511586043433c81410bed1b9ea428515a5965732190c2ad160215149808397035e55a4965833f18fa145462f91f9071d08762ae86e70b210016011819f043a002c2ec85d30bb61d845cb82810046067c10e8b990642002c2ed85d3170a0e44ad0806500c61d8412585d9078e1834059861f019a032cacc8c3b187e0a8c15d8575299a0e7c9e581f7067e3ba41609399061a01a40024b998496002c2ec85d327de48f4acc87408643008c005819f0bb6174c10e85d90ec20c845cbc33b069e2e263dd8c3a8643067c011821d00160fd42e98b850722019403187610496176430f80cd01960c84acc8c3f273207dca6645458656469c2814457899e115a29fc10d0f49087606580cd0a7e017c005819f0bb6008c347860d00c601941c88545149a4fbc9ec825d1a220ab410e45458496002c30f8c7d247a176c5c483431686197c1cf81450a8a0fd40414b898d56123c17387610496002c2ec85db05f607dc2c58785067e05140d8810b0f4a28125b2c2af0f7514fe0058023033e17642e985db16ca0abc29f87ba96cb1d849a8479f8ada14fc5b2473b9462115c7708a1488af28c414d8a0484eb282c17689ea833f002c0cf82752832008c58083972ad20e6c247849d0896072c1a1833f264a101ca42444ba59606bc8ed9242833f032c066800b04ea008c347860d033e115c39d8a4d27de0974688821d843a310c225879e8e77067c005861f00461cec2b68b65962e33d239dc00b00461d8413a861f019a032c0cf845700ca018c580873b06860cec5a1839f0d022f6a39dc02300161d8413a80cd0196067c1738b0100be1cec3978b170d6a0c6c2478391036232bc08587a514022d9450892f514152d96501842114150f2e1f283cb07ba39e239dc063019a067c01182fb106a002c13a861f019601945808c7d0e820e4c1b990ed1a621cec3bbc07f0a16006a39dc2e700be06c408581ad0f4a2a145628ac103861dda257cae7155256ac14d4457855a4f64257419f80ca018c06580cd0016187c13a8c9b2832008c3b0860d2b42067c22b856d030e2c5ca3d8d31071e0e4c39e8a4d04ba08746218b970f3d115e01195a1001609d464d87610d6e2f7439d868108ae118415f8c9888c306145b2419f993650645c4856d030e0aec0cf958728f611ec9ec817108c21c525c4c6b70e761a04685810181c2040240fce7b043e402218dc31b067e052c8fb479f990e087c6174655872a2f1213ac00b0df6175c2e880230ec209d430f81af1f4d09d600580230df609d41a886810e8109d600587110bae008c37d85d1202a1c3436f87610d1e02cc41a861f019a4d4461d8301055a207c40182811a22097410e82750caa323c10f8c3c8cab00ac1b8881d10321e7c3c7889f1c96195460544db9666136c5934b6f95ce268e4d194ae969b54ec4b0484991320e5a011c24d0045136e26984db1349032669689aa8047032401188490d1255a489c8589072d2c4e903833e909303240118849001617642e985db06a23474ab491390016187c965824b0c4207ec3c28515067d2a3618a91f9067e0cec4b8c2a118bd09ce139833a9093032401183511092074c00593bf0e225064a6989709093093401180c9072e0e6c424824b11322a34a64830a951b002ca0c824b11322274546838f169a0d0c19f82692ad20b72546c35102364b2c16e85152075212639f800a80470324005860d2bd6008c1e385db0ba621240e9824b2656033c0d792cb24c209348f48309068621043de828112c928fe28c866490930934184824b004657ac064860d072e44cc51f884894cf30cc2504849878e0fe467b8848947f0324126830900460e5c899839b2bd6002c30f824b078e18349809569035e4b2c51f81cb26e6212642087bd109215f4ace4a3f8bb2176c19f8a3f14bb0e242504a3f9cba188430f874108ee0e3c65b801526d9008e12680228733138c4b340238016008ca0c80c90732074ca6981af12e325c41cb4a29867e469c283497183a64b2c79c9242873357ac18480c90c1a02cc1cc8a4d16de33a46888f7d04b90e6600580c92bd6008c1849419049607e41cd84a1001603241cd83970496183423b8741162e48f42b68399108240143de921b0c6625964248c110afa3c8a1ccc4ff09724aa2011c24d00160324184870d2bd618340598399149a) (ReplayFast.packedGroup 6 0xed618582af076914165e1941922ca549a1dac005049e387c184839105ce14141da8aeb127b39242ff893d0c462de43ad8fb6927b17fc39f833f0a12506464d91cf2a4e11741229165276651ba1dac505000a093c2ff805309320c241c882371e5a2fdc1188feb127a495c724916510de188464183b5178524f600281d7070645f426087250eb618846b68ff9077e002a282c005049e17fc0298499061624f45758bcf03520cac092c245243a0494282821a979f0c2c184829722720cac9d48501239e10249874aeb86121a2ca7a493d800a093c2ff805306160c241c8837305ce017c11b8bf7059e08c419b8ff1127a392443786a38c42326c5e781b1036a1a8c571cae31a8a2baa49ec00507220e0c8be8fef1ff22de4901893c9ff343cc4374ff182f605d40d84fef800a093c2ff8e1f09321884a3987410d7e12d40058d1e95af2b5c371892c9fd72fdc38485089fb7218c2664fd5a74639227dcc68104e93ede1c684ae9f6748cc44c45bf8e6e16fa4e3c9db05de271a7d8c27d1a5615025f7cbef00353e9e017926c9f1b31e400d4f89823a12241c8848c98f3039c63c4f8588fe11d41c94e3d9c7a17927c0d17d07224e2a285c35129ba09d400d81b1251e142a5c1cb8314290cf6189817506793df638182a69e9315b438286f50bc13cfe0fa94cc8dd716d41de44c189821baa0c1d12b0c7203ae07580e7030609e2652c5b5078527be17489ee97a71d6435b4adda296140a2dcc75f17a516d62da85b895b732941e248ff91fe2b6a536d1591d5129ae5188a33086623e2495c4b308b50f6673d83d9216123fe495893108522b7220dc41b085e10b447f490d9426287421588f4921329b45358909084e243253bca69085629da698cd31271504e609c81c32a252cde65a8af4941f2f9459b8a0e9e57415c1804f278dee35ba78fc5171f453ba639b957121d93b06ad58a1a9d5f145c1804e918bca1d6471e86b49cbf397c67b4af980622be2745c75918753a261a891a29cfb4de46164e79987a128267dd54319f606ca73bc681273122ce2a7854b0aa622ca687c4a1231e343c9c54e5fa6f245ba42bc857057d1a1e015868695f300a40168e0295b724bc56d842b15f135be39787250d6934e669c840096e735bc5b94d6199ee0fea685c3fb1ac210024f2cd0b08010bb64f282ed1405302e3ac8c0a9cab12bc8b7948d16dd393e4d28493134126be2a685e09337061c1fc48e79336239c21489ae93fb25a45248a41268627f2272d3f5236a4fd49e984e49c972fac20e4e45943a23d42198a1a897b12f425a83f89c7b15b437f87050bc538d6275852f1c6747e415a4e3195522bac5718dc78ea2371a712c32b09e647da70fc01324592eee0f68c828ffb1d841a88c210d02145c17d8bbb0ff932060d48c812bd902762ee809c853b0a4c14e4e1d851a5022062c42501893856211956c9b8f0bdca794c198e4e306262cc00518b1216601788589b43138c9ac4b478e9a2d1a56fc1bd2361054e0a98ade9b0f045c96b44ed8eba13b26c0c0312735120e02d84828fe30a7c188854d0a96552c10d42b583d20ad2022c7f1008935fe0dc92da9ae3001412741c98be207226b6d505081535762c4925716461144af64d3ba2ca2262556d23b24d12a9e48e8aa715593126926858a936331244d889a49a6b361c8344d31a31e07d4a814d21a77602c2616c3c71859347e5738ad7085224b2688cd390a1219141d985549a174ca41fd4cf996c64f0a678d51507f533965188a371afe258266fc185057d33664e682e913c5334e50582f113ad2b569ad874915a9332e89b82e08797002c8778e9b07aa42fa005c3cb001533160a092fc996f153c00a81fa996328d417b8a0496470e445914caf94160bdc5214c959b023d62647cd2115a1321e91184cc953f18cc54f83e51cc531ee50d92eb140131e607581b098cb41948398e6d213e421c859907c98bf1d8435b4a9f8c66419a4d8c4e316651d2e4d88a9e86b71d2c1ad4c559ae23a9487d83e12191312628e937f07191bae07486be86931d2437583488017002c9068e90988713745654c3d9c4a06ca617c1c105e5308e0fc93a703ed30663978d1d054d302eacc93510dea06ca5ffc07f077d2f6e02c81fa979f052c5e74435868610d419d4bd38d9e06ca036d55d00da117a5bbc1cb0196018c0328b7681f703ec07e801a979f06949b8814925e12f2e0e580ce97931d045ddc7050ada1bd42f34bb785421e2a5dad55706852e262e985d9171118b60a2862c973317e42fd86590b352c4e9d9923f26050ad652682b49007187c2e8870d100519e63408b290c021bdc32e924d20ad136e31191b718c1093625c84fe849701fc00d41af8b0e2d22005d0bf241a39fa002c005001652e41cd81af0c4215bc0f0861f0556092c2e887110df617ac9df86790e81092e002800b0ade078415594b92ad2092c1cb8899053e0b749108011035e188412680370b822e642e98bb50aa2136c3bd8b130db62ba42678a37145e2edc5024bb5849a00140059221001e52e4ab480110ade0784155824b072e226414f82dd0c422ebc5cc85d3187622fc1cd848f035e187c2aa8bb5071e325424d8b7108ae0fe25dacf392aa12e66002800b29720e5c1cd81af0c424884007856f2832326c2f385b10e0a34c48768c78972f074c0674b55a73a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0a1f9d51105960c4c0d8419f8722008c0a1948b04b2008c17d9133072235bca7081430ae6522c02982e7019603340328251048a0ab414b83f30c5a06c40cf847f023a19fc1c482132c01067e1c894e100a601942b9824507e618b45808281033e0cacae6921d099e0fec43b84ae87e72ca4300867d24723ba20cfcb0100a60e4403294e1048a35bc2b9948b0d1e18b419f819f0caa1194186821101a2566435186450aaa15d41c28c2d1caa064c25183f315f2304498b90d5044a3a021f9cdf10a7e0fcc40988ab06d24f947a2453f9f5a3e6430a8faa87e721343f3818d1b1a3d320cfc0190caa01fc1fd88771f6d05ae47c8a37140a4a9c518414380460e4402982e702d6001406580cd00ca2c04128819f07e62d0c8998281055a0a5c15794e1048a16cc0a185dd1815050e06580cd2266001412894e1048a32840d883c701661704029805f29ca22142ab8143071e4b0c980817f0cde1a8c35a87850a7e1cfc3cf453fab8e34b429f8b2709262c723cfc1ad21911e163a9874716651cfe4c082011822089c3ef87dd1102202c95d8ac51656571c29446b595222a545428b6115251a8ea4b89a68cdf25dc727853f12fd050e1008d6f078e1a3c231867f08fe047435a80690102083c3a184cd067e05640a186ef0cde3dcc7a28f7b18e221549f2466f95f202443c691a0828708a43ee880b06b22b0c0a18a9687e71a0417d83f31f7232a4282c00504a20cec21a820f023e0ed412243f3800a094416791cd018a10d20cfc0050bca3a4439b8ee917ee1a042d88d65243a0cb45a1416b80460e4412c88030ec205ac2ec85d316ca4d420b5c05304b2187c01187611006093c70f84990b820e441738c9b28321ff43cf8b43245235bc41a8281033e360c2829165076e09141ce921d256a0804195845d0992133c02f8a1502d6514c11387df0fba1ebc3ca880b28b624844bf93c1031619ba0b5c8f9011a08a41f988390fbd008e02983090046094412c80cb019a01940b5839110c22bc49d187270e4a1ca43ae873f067e459c0d8820f226d142e37f86f51d1109d6304955282d7008c184839100a6094412c80cb019a01940b586a30a160fec13a82450102487489b8bee84eb1cdc1da8275023e1caa285c30b0612094412c850b052e344c1da8245018a0204a7295712a4d1a8e0b5802304a2096403280cd01960c24029823917ee0b3c0d886a308021cfe384862c8d470b3c0d880c50c590b96a37916482d705ac011825900ca032c128830b06120e4402982e700be0a5c1728d13076a0914351832d243a55c443b838f01da4ea47c8810b06351a8e12c80cb04a2091418480cd0c5a06c489b80811c922e0a1dac7732aa50c6e3d28aba85cb05ac0118251072208c47d0416b8046094412c80cd01960c2c18485e5024b07b4062cc8305a60b440d88ca10489008e1848391000a126470f8023018a57c429d876709d6066c46f40c58046001412785ff267a031424c830b06120e4414b8125030218847248f90824b0c2c14b8b4f00a60014923839102b2392485e8f0d209a216488040238722008c29d819b033206d40e787672be2014c002830b06120dcc173805f049e17fc31185c1052e04949878d1302d50496002824f0bfe188c184873f17ee28a2011c005049e031470f830b06120e441738297004604941da893d0636093a092c0230a020c2c14b8005049e17fc062805309320c2419586a306360b940d481248d47093c1dacd13063708c46db4023800a093c2ff849906120e44310873f2832008c0eb833f063614148e791a702aa492218dc309000a1cfc19f862106160a5c12785ff0d16344c3a08785046e0c6c79640238612001439f941906160a5c12785ff018a014c24c839106e60b9c02f832b0812008c8e782451c922fdc1678ff10d45008e19584090706047c6899473046e3fc41da93870046207c474c3eb1d190ed674d8f93043e405a062c0051c3e12641848391076a57c429d87670336031427588df8fb2187c2ec85d307ea35c435f8e891f664d9c12247d989b60fea0c0c005049e0cfc2ff8b250c4503161da830b06120b9c14b83910a7606d40e78767000a12641b9805f049e17fc31185c10e7e0cfc0628505260605ae1008ae302d606045648d4515810606a2d88070fb2023c114416b934235144d440c58ece17fc31185c10a7606d4af884cf039e00141c1917d0d16110458791a70d822474062816b011e06042128abf156e2c2455e41819246249c4948745030105aea2d9305101a1ebc3ca808f02d6062c0a0866f128d031606288df084a25f2062d305135a267c06288e8923b188c2e0800512f6264c48e8ab315622c245554993a8b64c144068cc515ed25ee4c9928112f50ed618582af07690ebe1c283ae876b0ed4002824f0bfe4cf4029924709320c2c18482e700be0a5c5758e49163e0cfc5928501276a15cc2008d11099e16241c293a9155a042c3d28ac4964b17fc31085d90ba63474744878526ce1cd258fce49000a093c24c839106e6017c0ac832b163e115c2004b1f9c9217fc99e86210bb2174c2048e890e6a1b5ca93916507ea2f3c5928b1f0f0e2b12592c5210a462c940878d451e8e2b22592cb2509a62c725e7cf172192444c42c905495d7001412785ff267a0e0c08f8d13046e08c45758ff1296d2bae2008d5d15d1) (ReplayFast.packedGroup 6 0x268650f82ef13c5267e4be8244932b02bc12249938abe2522479c90105ee23ca4bfc9eb05de290a4bec89d0352473c34482e292f7080c6d042178462093c1928217196e08524bbc245049d251e1188c34927b06cc3bd868c924700540ab8058810b003c042491f9a3a0b7a48ec24f04b2028c12248e99c5657447a048dfa6f2094a469c55d0ac6429a457c025005e36c242acefd1daa088c7004839862a1b7241ac36306c248f4628952d225e06cc16d8c90903f31e413f48078f7a408c80248039a76495a206d59522be10323fac5c90e8e1fd23fec24911311f7e6a18e748e9f17240e1874f09c246aca6385f710fe1a6c38d95768f5f0bd44f7479fa13a37847b1853d262a33723c3d5ed17d91e162e48a368f070f9ca274777846a54f239fcffb211a08847af46bfa11e0a2c7af46b3a42a094a357cbeb2ae119fe33f94a088cb0d3423245838eca160a354c2e913d1160e3b082588a8b31e413e4521a6ea46e2285ca9f0c66418227aca4308662402011d3a1004501b608f806d1f01008e011846586a6093e232824e82871a040a144bfa43a459225bc4b7097e0fe20a1d215028512d620083fb09722c6a1f3c553135d0ece1d98cf087b355f469c40738bfe174caf68d1d03ea162a011c07300462d3a1d2d34907f506062b685b3110a3164285402380e6008c3588392818b347c63d4073818a008c1d283e706121e0c7c08181049e4de424c83d9078e21dc039825087b3093c9bc8e1f093212d456d84b30802397c1ec44b58612093c9bc868b023e0fec89c823107b3347c6db425191a626541ec4181874a0f9c184868b04a21d047c080c51c3e18840118c730c3e1afc3668417096a123c3c1805f0302002c9c38ae715ae148455643f388622c521f3c3a5018a20d412c43e387c610bc210891e87c7365c49243d987c6434c1f38e7e8797188c8db9542874b008c1c9848f05ce017c502878714590b3e2af857d16a5002e00583cb11d20f620c0c6210c3e0c2424c85d904ea174c6b88d1d1d124de49b383a5046e0b3c16481f503022dc47f883f8874b09142c58c80867b12841c942758bb60962138c92119562b12128c0c504b1079e019817902e61e6a062c023000a032c066806300ca0314354827506160c0413881e704a24de439f81b1059e0b2c122860306361cc42c1833b067213d4ac1431ba606092c1de87310749079e00280cb019a018c03286a904ea0c2c18082710d02031420081e70e121bf427e8dc307e60ce20f3c0c5080209d418580050196033403180650d520c04138831b04a210d40f38c9886370b2c19e81b084e30204a8e8fb884970c8c138824a84eb1aa40328063019a032c2a2830904ea047c7c081b101d2092a13ac54506121aa4062806500c60334065800500460b9c02f825126f21abc13a916f0e7e06c408582cf048a1ca439881ed0b06459c675831b1b6d09d600282510a8a0c2414b80c500ca018c06680cb0d6610043bb827525e612823bbc4f909411ace06286a90a8a008c002825126f21abc03280630eee0cb43594777800a09441848297019a032c13a832b0d67487443746af800a0944184829700ca018c06680cb091e1abc8b7873f03620b3c12287291fa91abe247800504a20c240328063019a032c1e386af04ea2dcc72445458d5203140118545093a0e4a2a2c00504a24de417d82ad00ca018c06680cb0d6615141958b77073e13cc90e8cef0f091ace8b7873f024a06c467783c08a8b001412882fb1602019403180cd01960e4c35986ab080215140f687088a8b1ddc19f85450caa08d4ab24785824a0f123a5d4cb13491cfe4318bfe8d6b127463946af891e218472446a9818a0fec351c877142919be7ca8e9d044a441a300cea51f3a0894888427584ea0cfc316820f29ba06c22b9c807115e20143fb85730c022a8496c8b3c8c03172494b874a8ae72a8c96c8b408a7f1274a984505a8563d2a0cfc75117c504962a792290c0503160328063019a032c0028023024a09445bb819f046a14141858301072631f40628319067514160028251046a0ab419b839f0bca221427c8e25072631f4adc419f824a00145bb806500c60334065819f06120c2c52882ad066e57dc1cf419f824a018c0328005028a2ddc06680cb033e0c0432f8a51073e55ecafb419f804604941c9848f1602019403180cd05ce0ab422b839e824b019406680cb000a008c1288125046a067c1c98c7d0df60c6419f419f994206c418494dd018a083c19f4125800a09449bc806500c603340658393033e0c241858297024a09d619f862d064606c40f3c731059e09120cfc0051602127435581e71776067c2f241e786020d0c19c8c830df6370c1f9419f85f62eec31694ab036233bc0c941439e7e079a011c2750046067c3578143095f093c958825884eb008c0cf839100a6032c0668065095e0c0413a811f22fa06c4074886314d909d6257830100ca032c0cf80230722014c29f846504ea33d45bb91371e4e0b3c282453f895e0c040118b0100ca0334065819f0286014c23282750a7e09147dc820f067114fe35786a9059e162492b81b122ca218c03f85b515ba49f2257c2af033d11960028250833f050c01183912916096401183911ade53840cf830120ae014c065806508ca2ddc1678505226d11961c880231ade53840cf830120ae)) (q (ReplayFast.packedGroup 6 0x27bc19283c712fe23bc40389b7085e137c4a589fe91e315bc30f9221049e22fc008897d135a0912475ce211d3a369c4c98e36832702ac06281930c42187c5fe8465141e1ebc2e985d904920d8468e8e8928ae0b7c1718551062a06a42a2419383260314055856f053e084413748db85be0b7468e81a90b622942137d5a9117e174c48f4211853e03142b783970736188430f834d06620ccc910800f0422506464d8b170bce1d042d88477071e1a343e881a905b90846008826e832702ac06283970c42187c2328193049e56a445f85db0ba617644be824504222d9419f419388ca0314310861f0b8254dc1988333064a064c320ca1b144225749a189f283270ccc198839b094217642e98397071230f40c98a3f2bda190415f484183522942137c26f0735201e4b582ef12ad173647588f111fa236c10192408acb15942e680bb1bae35f46e246d3a5022cca2e6cda31cc600943698e2e8acb379405d8e708327176c3918192815703141cb839b000a183405583c71722142c69a85b10e222f042f385570ade325468a82f3232a0a0493b8cf92aa22baa291d0050f7a2d7422bc3e11c010bce3e287c110361dd42ca857d1f823f1c83d8e2e81571194062839b0c42187c22b80c50156183458f8465072e0e6c2e09537000a159452e833b100e17344e68a21143e280429182f2900f188430f85d30bb221022b2c0c50c3e1884055846525124b3c3068b1f000a09242b289cd1442287c575864b241240122b2c361018a187c31080ab08ca4a2496783970736174c2ec8565138a12841cb860d18660e0c1c48c3d0dae201c0be817107f22ba4533c07b0361201e6ce8806938b0e6c1cb85d30bb20d04420c9a70941201e8028841100e271440e857d0f8e3c8c5ae8ecc938b21045ce87bc934f0e2472e8c3c8acb0d84124861f2412498454b8483192102ae23280c50736188430f80ab08af1bec2e885d71cf102ae30680c5163e11941cb839b0c42187ca9b80ab244215bc255829f001e00440098565049e08b453389c50ba6269c1958b65048a068c0cd845702fd269e062861f0c420e6c1cb8465049e27142e99537000a075c19f8193134e26549818ae9099e2ab4564d5fb11f92716a3d85e7162e091438284771b05269e650926104222f122b2c0c50156488400e84ab0b8254dc002860d04920cc419289a7167a298c2b288f1011238bc73886d38afa2b222b2c20313824d0c4e2426f8942064e2e9839707060e2461e81930da657b2055c60d018a2c7c1cb800512ca093c1168a67015623d457580bb07061592055d537018a25941278465072e0e6c30f85d316ae0cac5b28245034606a405380ab19c600e41374b658736498490e83f91fe230cc5464b57a90a2596140860d04920c94983884112ca1ef2564ce71173a398a52eca43141629144eb94a905e509be1378a5c95272e9c37a877b24b5252684590611f8e37742ae894894bb2974af64a6392a6080c4ac43b394c60bd41788ace818b03145648a93000a0ecc1cb40c58f620312564ca93018a1ec42808b7110ed2a4e062834d06c60d844bb499f96c21eba4bbc3c70a02094443b91b70dd633ec25d8b5692031b4419c4729a7120d0a062ca93000a0e5c48080c5076712bc12788bf0e52267a062c39707362a4c1d995512a6e001406243b392020e5c54983fb076617f42098976876718344808dc1076608b45338ac909562d921d9c39b152600142008d3d12020e5c9da804716a61d6c1d98a8d18660e2c6908ff0876737041fd83431ef201fc1d949018a022a4c48095a907f62dc690e83111d1d24061cb839b2aa22402533ce7114ce398a58fd08b20c23f1c6be8e68920300145498047120254dc58f4901873610041fd8d3d19ee53ac25d823312012d961118b3c95270d841b18249069a001428091b716a62a4c5b28b2517fa0a7c16f89a096cb188c2fc92b52b1a30cc5944a9386c646dc0028a9315d651d2549c363236e092400289a719ee2a4a5b0c89d09412d5e594807b22752d4e31185f907f62d0403f8cf096830e5c0238005165201246198d210361299e6c58e2e9203299c0d848ef91de2402531c9db05ee298a59ed0011fea3ebc457c8af1aed2cae51b8a05146223e463a8a229653188c1cb80491a6508461088e891a3a0c7c16f49e386da2d5c5ce49b785de23bc4f189eb1a3226da3f0c9bf146223e43f08a22964b36dc575caeb1a3d2c7e062916f07a52c6e8308c111ebd2c567ad8f311ebe3c8ca138f5c961f419c6088f64812b4d5494c809513792bde9b089e095e328b424a8a34954f146c22c49c7946a0bd44e847af8f5e271a1f1c3e3154d27864f093de95d732246ca88fc95c710a453a4923802e248a4c4d07f0d32420a496c9ef131202244964add8b761b724d3c249134e4cd256dc2b517b52b5eaa48e70959339cc83590a71f9e27a46f344818902354a560c1d32b492aee23281aa956f093c559c76725612ac6af882588d7f1afc81a4aaba3fa06ca551c769236d2a862059132953f07cc1274a9786c648f40d94a93a7ce507468f4a918542536a542c08126cd084e1098244883f182420f80af2a0d130626081b094db34741714a29a8f2543412249ef811e023446d49e9a8ce47843e7808d24cd26be3048994935b188430f85b326da092445f93671d11269e124832518a5) (q (ReplayFast.packedGroup 6 0xb9c6bc45ed8bda17bc4434941928229d2473c609015225e21c3cb0725262c2a054c3870151238685f8c111f2520de47388370866239c470883695134634415907a94f729741fc4a678eee06ca52ed21d010233dc9d9952500360e1c9bc4a51a31e128251fc84105c12656a37899485cb0b944d74a1faaba116422f8d13046e03a246ec08d11b927fe73194531c310906120925e93e708ec12a49f19066299c5e149ef8d3621b24cad4ad178618244ca801503f90ece1d9955b085e32f24e2c3930736014c92349bba1fa557c34e86a1221126de9b590c09313262483e49b1a14a426c34c90a2935b31e413b49a3893e45da4cfd1cf24ae091212bd16504ad02b68b28899015926665f587d093274c640bf456982ee05c41ca44c18ad22e2c7bd855b1eed11ce23a84730981263e2be89858aba507a054c0a9083922ee33a810d117525ee1a7827692f3006c0549224828f16140a3493b8eba4a7247fca37145e134c5184173a61a276a042c173010902b620c8417015a37221f9c8ff1a060fca49cd43928bd01ee03d947287e70fcc49c84231275106e20d8e448e932d1c3a487531695182e30581b2815302a4a4d4977883a02a45e148e1884e23824bad5bd29591be62f985f1137905e6642856726ed05ce0bc81730361182e15a860a8c7f1be431f8ee692d71a648c24965a2664734744461d8c3a29ea2b4cb8b0ad2157c86b49579c6607ea4a5c51b2445252639183c2928329e42698a72925f2d54518474b93461d2c5b74915aac20c22478ca31140a28cc4788a14871b26c41c648f1885a4baa475ca3125d62812208c3f908222ba2472c2791a561ce241cc02b1c4120de47388e508562662419c5b1128103ae075827a8e574de489989ae861f16c46b2872b061d1f863bd85548f2744cc1c946cd823e1a2c260938a83f307e415a86d103d229340fc81f723d20ad400a8017163117ae90d8c0d13b5149e4978089131d148e5458a89085224521e9c79315bd0bce1db8d1c84df21a4631855484d30cfc1509302840701e441940c5a4be3242055c0e30a81011e05582f3018a32c406280470662271a023c00501561d9c062804704d209240ea85390e220e6c24d839704060d3464d94190a0e09bc967927706824cfc01c8d870642012400d83b9071d09be3888325099e09bc47c8961146e26fc4bd89f684df285c4ae88f5189a26ec4f9810f07a509a602380c501560f1c2ec8523117e283c137902904d1148e05580470ba617642ed80c50ece09249d5861f09d6080c68e94571d120b7c2a88838808f011c05582f3893e0e6a0c9c34f27661baa023c0ab0ece001428084af03aa011c17181a10a4d011e0558767000a12bc0ea80470a4603144bb89a0818b18340c98d35018a142c1e38b910b622f042e6855b05e603140c98d3501560e6c24f850b0e22142c1e38b910b622f042e685e7243615bc64a8d15232917368478e7507c241b20c9c0050c1a064c47c45278ece0e6c24d80471651031629180ab0ece119400284af03aa25dc062452381561d9c31185f9236e0e6c1cb849b1a6600544f24269917e0d445078767078e176c2e9826f1d12347425282690dba0b8c275951e87e311cc36643d3868e04fc6bf420393ce0bbc51a416b9ac23702055c20302d602ac3b083d282d705ac10189e102d6080c05587612a6e00141a682490a46170430f85eb11d61e7c3f086b70cf619f4af68cd9011a025426e85cd13b9025621781c70a4e21ec43f88370bd20fc404a9355073a024c3e847e1869a1eea3cfc9eb05d2275a2e6c2e913e1148e124836101561d840028623236e148c2fc85fb0b36005427d953d164a33c45a045238ec2188c8db912287a74d849fb86810236045c35b94e9062a145c2fe912282d7080c0b592cf015605ac3b08c5c82d7080c055800507a611942f585cd02d602ac1cd8465078e1e7c30682490a162e4464a8d3524ee33dc5d882f30f7a2e542918cf88f3f1d843538bc88b9b02ac23285eb0ec22e2450a44618dee1cf21e9c46101561d8400284af04920f4c67b8dc088c300140558761095e28541b0824901561d848db8b52873311942f54203840602ac9b087610d02504a101c4650f3e101c3cf80ab000a1d84a9b824906620ccc192836111e2170410195db0d6e19ec33e95ed0c8224b433d85c1072e142400587e1070e104c23083991d3a3a8471b837d1cad0e661cc8903085e29121ccc5cd073210bc72d8e3b058627aa3f0d0ed002a51ca101c39b066200145cc86610e7a16bc61f94cd070a080c47c808912c1080e19289bf13ee080c3f0479f91e202ac3b0860d2a6e00145cc89570f3e1adc33d867d2bda576c35d85eb049e08b44a4894b018a2bac69e8b91132a4de40578ca128f64874024856f0cce05b23cfc2810d1e198415c879f049e1cf41168b17078e3b147ac8f231b163d9a4abc0ab0ec20cc4199839b11e2255c35b867b0cfa57b4284894a92af2e643308baf0e7a2c5c1e38964863f0c7c56e494b8a160312478c0ab11df2e645f648eba50623b2403c3250f5d1596044897912ea0bbc4c2421180f60f0a0c9c565163d0316002860d163e159447a40ab818a064c9678193015603141cb88f10422064e0c980ab000a183440388f3049e32bc046842f045a23aa403c19301560e6c124899f073654dc002833116c2) (ReplayFast.packedGroup 6 0x3fcc6068f57043e398218bc24f1cc230347ab8cbb043e30f47f9831706320d841b18ada987f23fc15f4c3d981a3d5c112821f20b64c1c7f94c358d022f4a606cc0d208230d46ea8c3d02563bb261acc35236530f62fa8c35a0b230d482d8e6104463fcc82382171f7e15f4829861517250c7605d831c986b303482094b90a5604ac6ea4c0d85564b3c82c905b1cc233f49d08dd50ab2411c47f91d1045a204c89e822328ce3fcc5b88fbe85d715f4414915b0efe1f1c44781f103b60baca784c0b8ed20c2a5ffc02f005638425fbc1b30e7a4ce48cd4bef913a22646634be386162f8a5f5c32d06152f8e5078bcf9c9212843b84b758a9e152c99c8b74954f2a9c6614bc9a56a05fa5e2c7610cf52f0e1928156974f087c8004b299ae61a8434e8faa915303f401c414983460524594438791520e1a5acc54d0a922d620d5c70b03552e868ce93b326c92e6689982e48cfb29641cd42f78382125433982f7289519ee35b86230cf619f4af6461d85ee18725c7c5b126452e2e5c587531d7d2e2e520874d14852abe24b81c3155e04da5c4c4b507f646f40d9466795ee3d620bac0e102ea199a57bd3fd1cc50fbe06680cb10c2336c5b5833f01c2083c1f74a67a6ce299a178ca0105e22732524caf7141d226e002860f19f1180e5c086030565205e6fe8e0f044237ea343caf90d0d1fb60e181350f4621f429493ed0ea629223f5cbad102e3072327cf231ed63d6c7ac942d0ace44d22e7c03524421ec22a3c5610fd61fb43f3889b0a8e22ac2e7858d0c9d2e0e1af8efe93e3105c20e81a913e12dde0d982cd0e712dce146914296e308c410b933496df11e402d4b65809a02c25b0c62d03612d7611a831e96af018490f945c96ab3f846fa958f1f2d2d4e24d838e96971c1c37d85d5187916062c0958a82433e6488582251d41016e02d8120863b18545c742cb85960c740d84b47aaaa128223ac4751aa50c7e252831f036516fe2be81f085e70bcc2df4b4188fa161431d868c967f49d42cb4b3d844a3f8259dc335049d2cb6ac581b29653425c1224b25844a3d7a585c0712bc512fe25f872a961328c4abc8a0495f7391c8ec4ae399ca27dc09f896095971cac1274ac58ade178a305c7070df6320c11c860a863b01f418e94930a892aa6660848c95272e8454990d70ac24352549c5590ab64362542cafb268d29761499402940f159ca7b414d86720c5c0a6815106262cfc987497b8e5e1c947a44925848e0cfa485c6a1238123fe1af824e8fc31f847d485611f551f862af855b0ab23eb23eeca2525ba29023edc0cf0146093a0c4cdcf203e06246e74787838206fc492473b8442394239ac585071d1b560c780c08d0b40340378e828c8b0fe45de446b8aba0da20dac1b502fe26021adcac518862aa214ace211d420a54703435192f62cea191c46526390bfe23287050fc103c607882ff06be0c0412c91e5049d03c60aa82ff06be0c04078839b27ba1aac24f848f05ce096412787410c3e0cec18a83190daa1cd43c3873a860729a4571890a85ff03c417f825901e20bfc011830301e20e6c35584650c3e320a181c0f105fe096407882fb05fe008c1cd849f091e119430f8c7d049e2cac3958a8522c905d60b880fe81e3044430f862108ca03c42b681750ba21c2c37a8a93187a0e4c1cb8cb9004505d607884650c4206aa078c61f02ea03c4232835f23aa0c0a137c465187908a62328e1f0c2105d630f846501e205d48ea830882eb0ccc078c0f102ab0d7c01140f1a29e0554078934d06be0e6c247839709420e2411485d902ea57b48e4839b072e128423883090d161914360838904de0e0c24782e70b8223fc1ad422985ce4d3439d40f1855a05541af83090736123c1cb837305ce1704a5f8297067e0d4468989150ece14e45858197033219c439786890d0a0c8caf6820101e2110449682290fb61f7442d880b08d6516c50340f1807203c452e8ac3801628521a8c35f067e0c241cd839705ce170416888990bfe0d443b391a70d732c2447c4351891e52120bac309094224541c4826d2bd905561af830906a20e6c1cb94bf055a0a5c69e803902aa05d419580491586126c27c8c6b2832093c35c838f05a20b92561c30906a20e6c1cb84a1122a0e246198899191a3fc20aad4bf00720e6c69e830906a20e5c19f8ac30ece126c0aa85070ba617641fa8d1d100644e408d88411a66329a0aac49b0ece0cfc1a894ab02aa16cc0248d33234e49849244ac3964a14221adcac303820a6c1ad8b3295872b2c1388ac5275a2b0a584cb0912c12c9618485d90ba6347448a84a10a0616246ba95ec8d73188430f874123ee1ae254acb33152a2ce487a8b0c961328d451b8b09145d2c7e36285f68a37146c49e4b198e0a182a26fc4e109be24d2072d14b2b3203920ffc2b503fd28fe3408a3e926f0b540d84421884210bc49b44dd89ba2b9211ec23d189d2c5eacc8c5e96170c24ab7891495eb127c9d84ae9870a392a56fc3971132011a56ecb0b128a10ac59a4aad98b62bd435686a70e09137626884dd16591e5e3a387968c0f181c79f474985f639da31fc5af0c7d16e628e874884270d342dc40a7814e084a120c5b70481130e03f84c288f7005423d4045805e01123d3c6470f4d07ae14681ea94eb1b5c6434219995a08623cbc42b0f2d0c860aa83208bdf)))) (q (q (ReplayFast.packedGroup 6 0x161c2a7860b29c9050e11880cd048e09cc0dd806500c61a3c6e193cb0002032c00280b303fa0b042bb8143003618b4034847b03620f3408f8d5308c2152c6e085e505660f1c5ee840b02b21ef480286ef1ca6194473544618aaa16c46e0427380c6370c9e58001000a15442a9854d25aa2eac11883e7096237020f4cf691c323d6c7ae8615185506ee0f48231019a0a040dd80631b864f2c065806508c23c7c13987590aa2325c0fe4461800a000414081e9046246cc9e5872f0e4a2f747a48dc084e73c7c3ac862d19320f3407541e98502093c0ddc0631b864f2c0f482470eca4b5498d897719461524230866c80030004053c0051465000617380a7000201940318d37048e033406581bb066a0cc4193861904e61e7a30cc8110d0215dc62d42738ea6019403180011a6e0b9c05387650d7a06ec0d6833123660c9c19a868f048e0d3406680cb02ea324c13983910c32166c20e839f099e1a4c4ee89c90cc226d2349c2e7113518663dd8ab913be06246db857b085a2612139c6bb0f7621ba0ddc00100ca018c69b8a3105ce000405387650d7a01940318d37048e033406581bb066606b413984cf12c213544e88a2f05d21b3c5b489e7247e494a2a2c69312c109ce17381c30ea61d9435e805f0a5221f43d182731022530c09a952b0d260ba44aa42738ea6070c294887d0f4646cc194834d00be195c37b870d0e1e15149298c93298636dc09a842d080245e20ddca37000201940318d37125e17240e1875305ce000405387650d7a091c02f8005037609cc4b18953021e124c330819d0fda2564149832512a909ce1738001014e1d9435e805f000a44c413986930c32123c2498c210d52274a30cc1c3033a1fb43238811298509ce03680a6837717241738001014e1d9435e806500c634dc123805f000a1864139821f03760c940d68ae2837709cc053834d019a032c032800503761a4c6678e0f1c16109c2f283f51c0a1c04701469381ee274230cc1c312c6298c0878493064a1fb40ce829312a909ce1738001014e1d9435e806500c634dc8d48273064a06b49a189f684e70004053868f048e0d3406680cb00ca00148d981bb13a203dc7638ec929ca4b5475e898f1d6900060538001138e01b619289f68003029c51a82f500da0004199833512a900060368a3505ea029c123800511421b143a28619148e26d42e485f311ae1b2400082728c331d1436280a7048e001430c896912a617243a785f30d921434139c69304e52286525833112d91d3e0538247000a1d3c9d584cf066225a433089528e9f0cc44b3406d946a029c4e38333118639240028a3505ce029c4e3833311860c34123834d019a032c031806512f228dc3a788a10d16047c9cc88cf00d91d3e177800513da1d3c4f54979946e1b1409f89791482270c8d5919725f125e63a785c9138228ec2f985110ce609ca461c0a7048e00149d584cf146628dc4df874d0cc11bb665f86ec91430064527811716224e6439389568ddb006c4bc83b110822f1a35ac325154919862f985c90321186619880a68c0f09b44678a1e8ae7233caae43bb866e283a139c6c50e9a4f1c45088c30c321a6c3764151801656a2053ccb105ce0334065806300ca101c05385770035029e053824f00c611940668dc30776101c0fa8681000a54740328d3705ce032c1398151079a020c12586d90e4a2f749058f490cc2123c1c88cd318a6181c9bc84cf24764f421ddc2e70eb2050c78f8c2913c109ce00c80a7049e119417380cd00c6101c0fa827307221aec19d865907760e3c591811f119e4562139c4070d6a093c9bc8019014e01940318d37019a06b413986070ae6133c4979423073d181e52c80052a3a2d846db427380ca018c69b84070d6a06b412793790d020014053951d05ce03345ee86b70e8609cc255862d26f60e7c2678b090ae700149e8923b1482291484981c1264d09ce173833b000a54740668dc3049e1194065805f0c5a102c0d883cd02160afc079817d04e6170454c820e84e710040b78db6814f093c232806500c60b9c06680cb080e15dc9b08fb9113a050c2b980a704da09ca2b9c24f00c60e441da86bb05920a8ca7440a785ce11941278407028622740328063019a032c7dc85770d0234dc0029379014e2f742cd86b708ba06b448e82c90e8602049c7835d1cfa0fec0b793d686bb080403280050b82179453d84cf041e070491d857306b9083e5068a0b1406070c93940a7849e019403180cd0196101c7dc8607014e4de4173936108ca29642b686610a8a083c002806500c634dc3078db6814f155490a80a682871a045e9928b0cae19741c8814298bb1c740d64c5b988253a4a8b4c5384a210041784a9b8e162a6a5b0d3cb019a032c002870d056653942d8922925aa21041238b6098a30014627c08d11d93136677820292ef482c8a88f1e8b5b1c2c5e08c9b283216b4a0588d18ada18bc39e47b7a4fe141a365c977295918be2d786ca8c57038c47b8177227d0b2600c8011041e22c214cc3fb1439099614c82c918110986000826504c2150c315862f068e04fc2ca87b70c2e2342606c1d1049d0c5e82383171f7e30347ab9053189a37546218e60989b30347ab905320b20c5c7df857d0abe39841f0907b182220543ba815524320bd48204c4387c202eca734c3d8086506a18bc3170462) (q (ReplayFast.packedGroup 6 0x13c41a14087844a0014032806301960334000806900fa11940c288d30f6200ac1b688150eea204c059808714b23d9c7af8f431e4610e42be851d0b221a3c0f48081003603440c641e980023d7c7b387b1000a02cc1fd81e915fe0e447b1418d803203a445686311ec1021e002806500c6032c066800100d201f4232818511a61ec4015836d10261f9c02f80b304060fec040921d00360c3406880e101d2021c1338d8d0c624262043c02b06da206444f8813109a410481a8edf206e10e49768fa7111a063433b81c3010e2a3c6a24203800a28720c2c7b120d640bc8348fc115ee15642be8f5923662964255828105323bbc06b906d0c52020490e801b061a03a46c690630fce0ac445580838b8a194a03ec001019a032c031806500fa020c18f80ea822f4184835861520d103fe7388e2f1cc61f7c1ab40eb894e3702041c00100fa0fec3d88a1480fb03fc075839100d2018c03284650196033463c801b2972001408b808300fa080c5c08b510d76091c8b2823507de120c64185e50676096c4b8833e8107032c0668c790036045c00280830636091c12f94e507ce17940c286ed113a0e3a12fd4a70e22191208bca550622020a07fc2c9297203ac1c8806900020334065806300ca00142d8831f0fd631e400d807f0362097c1fa92c50a6a120c15986bb022e0c541b4891d076a118c7c2835d03da0cbc07f860f21090d76002835c86d30014123832906c653945964117800a31e418d811717760d766cd85e0863731e4002891d076a227440f82770a9a316212fc001059203ac1c885b1000a17945c785e319b61aec12f42c98002060600283c72bf2142a075c001019a032c031806501d60c7c5c880eb00d2000406680cb00c60194059818106360b24734431b8636429c253940c8637032c066831f2a9e02cc18d9077211a3f3c84084a7009601c42d2840503d220a4411915b142600a43c787c7001a2114447859907fa02448ca80f5086e53c42678aae86370c6c2538b248637032c066831f0166129c18d431fa7f202047c6431b844a07a2164ce711cca2eb47398e2f0c2a31e44c3801b0102399a139cf671eb63c8c7ae855d1719096e127876d16b9060650a8393091e03ac0328063019603342328c7900360204aa78203000a0fe4139825b093a48fc62682d9059218e42b6818127b50b26032806300360204034881117a62f742cd86b7049e3f6c3a182c906b9096e075800108ca019403180cb019a31e400d80812a9e0e4c13994b900d2128412d84631ebe3f1c697907084e7019403180cb019a31e400d808107f2080c2d9800525e614bc275849b0bc2313416c831f046a551a12dc0cd01d611940328063019631e400d80812a9e0014307414385663f42075c06500c6000403480eb028652e480d80cd01961fac63c801b028a31e400d81bb029a0b0412584630caa295403f89ad29da2c52125c1bb04963d9c7ad8f230aba2a22125cd25043e20f20ddcf59043e3fd20a6c14d1ece3d6c791855d26ba50e483d414d9a4a087c4098faf230e3fda0a2ce191cca390c7178e63284e3494733881300fe05120a1c00100d203aca5c80cd0196018c0328005078e050c70c8e65175a38bc63c801b0a162e4473185b100fe352473a88d9028b456c89e918d26ba118c16086548287000407594b920360f843de40eb894e03aa08bc005048e0d8c7d840eb80023702034c14327960004065800500d246cc0758117028a091c1b192d5056a15242a88ae9081648f46e0414580ca032c06693cb0cbe018c6e18005049e54740fa814503420b5442082db176a0e7c384833b1a121b645f1886109f20e4418d4145836205140a641178002251c03491b3000a4f2c03181f70e56045a075d3cb00d246cc0318dc30002001468680eb231e251c08bc46103f903ae9e580cd0196018c0328c790036045c0fe855101d5045e066811f0ae63e02034c14327960334065806300ca06ec1278069065a0cdc08081170496096c63c801b04e6047c3038f8084e707f42a8881e84b70afc8c786f71ef9092e14f918f24a1045e03280cb019a4f2c03483370202018c0a181bb042e370c000805f022e078c2e78e3125e62f3a08bd3cb022e128449d875d0e121bf4ac282d7054d045e66d872c80d3050c10b8001000a01a452c943d1b8101a606680cb279601940318143037618b40d8824f042e0a04000805f016601a4a5c81e3053e12ac92887b10a92155c2a6918f0582210408b8d531c62239c2008b232a4e343c28e8855184e37b41b48813103220543f3889f1086217481a9037207a3fa481f843f0cee163412d4069819a032c9e5806500c6050c0dd862d0362093c10b82811b86000412581fd05820f3489b811f057e01a4080817d02b213042858005016637043de83e71aa609cc7af8b5f1c3109ce0188d25102620743f3878f0122222a125c21700020014a728dc083774f2c06680cb048e0d8c199832506624f2496a895702021524749886303c624dc61f414380c6370c9e5800101960194002827302864f2496a86810a922ba40f1824f152e11820a1c2730376019403180cd2796000406580b3048e08c40a18a532972077c14f84ab24a21aec5ee91150e921ec45828a3f08ea092c034833f02b2305c3778dec828708c413993cb0002032c00281430a922ba4230cdc10817) (ReplayFast.packedGroup 6 0x3c477f820707223c54784857b0412165ca14860d04a64de459782f51821082678a8f1b03d23b2c2af8895103641ec708420783d23b2c103889510363602103cf1b0002081478e80f11dfe1aec78c86a10a7a183412c91dd09ea3c52102c1e904073b2c1128e1083d33c6c01a92211e3a07a430a8f1483d33c1478d803524423c742ac81e717fe07941b68edd102a2dc43ba8a391da1079e1ef8f1483cb088c70841bb9da23c547828c431c2106961418316830b02ec9b741818b423e620bacd4f1f4905363418d74828b1b0c26985f6813345748ad8043080a02641bf41438bb23124af641398ed209244ab411ba4ae0b7a08bc4b1008d03fe08d82dc81eb204ca4e881481d31c9c397873717ed034634794f08197096412785ff0489026e23281e6810f00bc0f240838106291426b8a1a81071344572407d882e090420c40698342069464840659f26514c85f4063800a4f5c02d9579195e1f7202dc005041d00b6150862a801b159c329400182aa00b40068083297201f4000800500b639a4845903520e23d7c83083910052026c843806901ea423a02dc00d010652e42e0807d000203340658065000a02cc0318ce91a6a39c481e8f6720ea41a46928bb10722204c84e87e7043e40045c08ca1215206c4314828b07a21e9c34b86df0bca021c4c483f900e2133c5af913104ce098c2d480d10582425423f805a810f16cc1fa80810a6a08644004063805a003404194b900fa000406680cb00ca00140318e531cca38647318391006239b407a8e7500d2021c60840698ada18cc54d8b9080c700b40068083297201f4000800500c60f1c64a83e11722142c014902f01fe16c46a480f50b99018e016857d001a020ca5c807d00020334065806300ca02cc04d8c1d1eb63d0c7ac8391005615741b68f631026206444f80e91e6201bc5af815900d23dac594862918da47bc75d8281109501a6000807d010652e47a1800d1eb6307403480cb00c60194002856d0566180c2ce854f0aa616c4127888711b61abc1b18631071e4d047b086bd168103a6a5c80cd019600145c08f590aba3d0c60e80051ed62ca43148c6d23de193475d82810dbe038442585e5003605f4963409b805a15f4006808300fa00040028029043e026c818902f1fd20e4481c904b0d322e0418b409b805a00340418001013603fc6928c11102a0a2c3ba94f10d1e03a483c8391214103fe832839120b9026e01680830002001404d8ff501ea2e0483640f5851625aa04dc02d0afa020c00080cd0196019404d8c1120960a04144868f08ca03a432f8efe81d30a040028b5a805b003404194b900fa01a400080051c5e3f347918fc71f763f0c1c88fc91f8200b41f085b30286026e314828b0d320f42016d5b51e4500360008069001a020ca5c8f231c5e56d40008069001a020ca5c8f2300fa3eec7e38a4d06e60334065806300ca00140748fc517023f4414586f31f8100361b980832972000406680cb00c601940068e69175a386401680e91cce16948ad881317223494731402d80ca000403e80832972003470c8e53019a032c0168087975a0a04144865f1c0100b600080832972003403e8e191c86394c738804b06e6021c700802d01ae46543df913d0ede0814a164087819a00045d680cb01c201a404194b91cd2018c032801b020205f42858144801b0dcc04194b900fa000406680cb00c6019402f8087207a3d0c0068c9f01d2087c7f4400d805240d402580b320660f3c03889870b4a101430b88291046456c3c787c7001a2114417888f0122465407a8437074e53c424b84d50271021e1b98083297201f40348001019a032c0318065010e11940748373000a2e4407f809b16362e0435f409b8052012c08b8d2520d2417c03885a510521dfc3e3809b0019045e0148813103a456c89e87c7231a1694231907f232a4d741408289058205d477940ff9ebe3d64015827281d316cc0408cf7243a397c00d937907ea03a4a474087810e000404194b90f9203fc043800100d2020ca5c8f25284e15fc1b98005043e3d742d882b31ed6156c31481bb005641ec3278813040e221a07fc0010302020a043c08306e600040028ffb010e0f1c1f285e50e223ffa043c001010652e47fd846500d20334065806300ca3cc43de814d04963044160846305020a240ba8ed48107000403487b1010601f47298e691cc639c473986151c5e0eac70c91b314b20a0407f8e75072218a4732808709563802043c55d2302493c40c85c52321020e00087b100fa01a40438dc11bda46cc52c84ab11a600ac1408c2706da204c40c87e7113e020c801903f1f9e3bf40378b73041207aa041c22320023ebc7f4857d0c52020c443408780021ec403e80650402021c08b88d300560db4409881d10321f9c3e3889f030a08942e4818d2366296414081e90c2a40f4ad390a883d340d4ad3908e831b49c47b3418591a6119406680cb207e06140ec8b950502197c67f41859ed2089c8d98a5909561f5c14090ab1dfa1fdc3148b7310b24c2c3294087800211943d8807d00d20334065806300ca00140c2802b010e429c6bb8fce810f0014032806301960334000806900fa11940c288d30f6200ac1b688150eea02cc1128087050246cc7b38f5f1e4610e4976857d0a3a100c2c8868f03d202042de8cf722de0f1412384012afa))) (q (ReplayFast.packedGroup 6 0x11944f8463388ca2dda165c465059518ae2328b188c171194305461988ca2aaa309c465135918462328bda8a37119428d460788ca4752239c46508e5180e232894a810b119404245f788ca1b32113c465044d02ae23280aa8413119410445cf88ca2b6a2e6c46512791716232922a8b7b119449145b588ca32922d4c46518f1169e2328ff08b4311944bd459f88ca354a2cec4651f61166623285b48b2f1194375457788ca3c7a2b9c4651c79156e2328c828aaf119432a454188ca1c2229ac465251114be2328fa28a5711948f4405988ca016228cc4650f75142e232884a813b119404e404988ca012227ac4650f351376232877a89af119438a44d588ca1d02269c4650e791296232873889071194382448188ca184223fc4650a8111ee232851888eb1194603446788ca1292230c465119d0e56232839486f311941bc40e188ca03820d9c465036506c623281b088bb08ccaa0443f847256ca21dc4651aad10662328f348817300c4b243f1850a0c5a1f7c29102610f9611c824e87b3070465943d1800a05ba041c4dd010628f20e2c72f03890f1623294a111a2317a1dac65b0cc615521d7c945166a10cc5984369875e26621a9c2ab25550bc69bc824e80fb4de467b807c85a30f7c30a83aa858f017c1cd4273a8ca09ca12ec465046248f4127836106c601a456d413d837204f43d587ad0f4617a436a813483e30004ab441eb96523e7c7b1419588ca1c2c55641638f86227c33b415b808200942ae857d167d03562ae907a81a70144000924681731d84958409181224e846f740919d06024486a801f011202e447f8fd7045a477a05cce830122056412e82ab24f2119c47f8c091e0608e416881650e12434a048c09124f23c0a048d3a101224114741802721aa0aac6f780b903c2077c2a5854d21720044009821b051a0c340968b73219a1fbc3ce882722fe431c1a9845c817337bc3428091208a035c741802721aa0aaca5e90b911fe0a34314822d01723f5c60482c123cd02e6020857d1371024674180271a36345c86a82ab274207840ef8def0a9615343f88b590022004c80686851fae09ec13e80410afa0b0418681f10f9e1f343c688750faa23fc1af822d135e08342d392170b561de41e083c501a6036406a83c70946431c04884b3017602d405c90d3032a058c273880d255a280a093c47106d1021e093812323e901ae017862901ae0fb417888c5010e1b943708813103206dc0ad87e7113e21745b993e5021a4c2c33a87fb0ffe1fe43f98195119a0b1c035859f03d50c7e017831e873f12cca3743699256006421d435d827e4f144659131119222d401e819486a7118c23893d5215d0d3e1c9834d806a014c190c00100cd0c7e5038c848637010c5ab42f18ac2194c93188c485db24bc47042e5aa5a083a164ca3713ee26fc46b8a328567001413b953f11ca039c60342b18c721c3ca2642998f6a0622034c1a300d109ce2ae942884130664104426980020e6a02ac0550d49098e0e18786847b015411e426180022f2a12fc5b324c1016e002805a84b70d3c4d3424b93ca0f62120c55913c5089e1f8922a843309a41a1420f869a2a5a039c5d900e502a600780a8829b15440a64209835212020e4cd311139033627b8e3480b700041cd820f0146016c0e9821880b7083c123805b019a08d424785c1094234340b7806280b7016c2ee92f3019a083c11a85b30392330425041c986a6320a066c05b170216cc11380cd0bba3a2a066c22700b6083c11882470412123c5c085c128222ef461a80cd03920b9427688f1065a27820e4cc350eb245bc00095db091e127c1cb81c9071e005c19041c98e960722066cb8100b6089c61a87592bb62f4c1078353243a102400a8c4d019a3ba41cb422780b6083c11a83530d56320a02dc209041e091c11389810bca123c2e0824100b648ec5184245ab9228ea02dc05b1422282c0a292c314110906104892f044f083c0008ac0841f0004606820e8393016c518829b276e072417642098412072c05182198002033a107c5b324c2033a104c001039616cc92f80ce818b16cc9f780c4840f0bc4ad491151b5d08163a3866084072e9c7b341e986622f0a0f2c1e51f2a15747b841e58abe15ac860413182623c7410181e503d20e6a0f2cf0502623c742478f1507be3c6c70881e5044a3b7476582051b6a06ec5b88ed083cf00041cb41bb808200942b18c8b0afa204c6bb91d30efa44f430981bf2536517a0aed42d28724742098ce111e3605742b78131297a3bfa098c1bb1e0a05740f48db5191620543ba881d0f12204c3f3855d1e2a02ec95291d3187a3b440038009007e00f40988f0916be44cc96782c10502098429541bb82ba15bc78281e7078e0f542f185b11e1505761028f051e2a3b2c6da81bb1dfe081c6088283062e3844621821f1da2057476e42079e0a0f8470841bb9b6a0b9c70881bb03ce087c76e8b832a39079e0f38edd1c22081c1118f1c83cf081c78e82031e0a08146da8f1b040e3c74012860d16e23b440f38d76840f384478d860d1e2a081c768857d17263c12103c2051b6a3c5405d8f1b040e3b2c30692cf1e0a0e5c140855d20f62e4c1f091d32266204c2a180090582510c29542079e3608146da860d03763c5405d8f551e12087c4128edc840b3c140008f1b03d23b2c2af82051e3a) (q (ReplayFast.packedGroup 6 0x14036813d0b824de420e8093091e017ca5480c1091e23e4497892d012a28c209ece5f0ece575c13783bc80db05ec00280c903820e4472f848f036a133c02f94191936170426a8211093e126c34685071ada23e44968961146e28d40dc813d0e8a1514465806c842305ec28440c1943624b44ae8a2111ea0f4c060417b8c3e03240e0839102f6111c635817d0b622f84267800501e2179c2b7941919360e5424785b1024e170400284f50932387c00e947326f2107412781fb03520cc4193827d05ba08444e689d711da314404a4211800a183467c8c4717660a24609857b25061e7c2178b9c838306d42d88be1000a032407885e70ade049c35d8393038205f40bd853b0932387c26a947308260e0c2d385571c920b6416d8ac7053a0afc6278a64838316c4002812701e2179c2b7861f0a1247741a189c5049e2dac42b87931ac906d606485b10c3e1c9425c8ced042210741c887b709fd032600280f10b62179c2b794191936049c30f83970736011c02e86210ffa064c06484cf17c206d426a86c1097247dc18a850702fa0cac507828914c229e40e09280836b011c23b8d070d1a104c16981b10b4e14c4284419397ba15da064c0050b620e5c07880470c3e326c2f387fd0c420e6c2b78127043203249a6849b06860cfc15f8857062a1732064c39b168e00142d8839701e2011c02e85e70ade086401c80c90c3e18843fe81b50736123c250838308ee13540c986c106760a041ad806507c648ec369435b86b610845998ae7160e4c7c4a14421aaf2108468f4219800a03c41cb804719361ff41cd93cd043211249a68177094230cc1c1807b036111262d8833f2766252210cc5b1225220cc95a821884df4eac635853309362c4c19f41478c3e051c2eb85b10ab6566437d826f0e22112427395d70941139e2eb85b10df609bc38883c112ea00642e24449828e0e4a223c6452959051e00285b10df6181c89984dd028e26541e188ff002200540338046828f1c4437d85d7000a16c42ad959904de181c28d84c9032e4c246348975276612fc0a391330e1a23fc023805310c60e440198e49125a0a72093c56d0bbd044e1248ade820f14bc02340038226000c083958717e9000e0898bf51a02041c28785110a5a000c6b4870d057652c40938c311aaa3494409884d088e1894a2741278c6e0aec56c40039a02357c296811317ea2efc083850f0a1a231440c887309ce05640014113977e3404015850f0a1a13bc6b483ed0226357c2f89446822734042778d690ac6041c2248d550c6e2efc289850f1ac6049c69381131a7e339ca0383832389049e5df8d010056049a277cd63089235546808bbf0a1e14342ae84ef0a5a357c0b285c71a8113be680855d020e2efc27781131a7d13be1fa85b118ee00646734449977e3404083844910a245344178871103223146b4858f09de19cc1ea8d3f0b622f02339d6051ac513be224885110e22efc287850d0a5a13ba2c7c50f0a1a0f1c5e88d3f07ea13beafa8d5e89671684234d50f09a650f2226c4770365105638584d3089d0f3e277814b039e05fa083cbbf1ad6041c6b483cf1abe1ba42c78d00879f35ac0838d69079e355428785110a1a11a42598b1d188a10521e7cd0100560fb45ec4127889a0f3a083cd01020e2efc0938d6a820f041c69f45f1903205945774469977e34fc68081278ace044a083cd6b177e34046b181070dbe163c3888d5e820f16c42348d5f07ea179c2b78c310056041c69381270f862064a1088c119aa05545bf41278a2214348a688651b323554093947f1ab111a6015850f0a1a55cc1f5881d10321f1c43984e702b205945fa94b1186250842348cd48b1f143c286957307d656c22a1c567190a47bc40a8543112114b65df8d5f07d63402226c82b173d0f3e2b1943685a70b6c1698046868b0b9cad494351b5d0bde7ac83ed1ed1026603883cf013109863508dc0826f08b4010c6e5137e008451881c1000a28cc3aa92b7101a220409b8a15085a38542968c5d144504de0028a331462070495b880d110200043aa81370c1e54dc2964137814609844b08a310e3a4b0c0d68bf3145d008637281c1000a28cc3aa834506aa2c0451a8cb113222024402880b0f46216c45b88a30042564c51686e10daa17c43ae87852ae900865808cb1146a001451980b30b1a163c37e8a2d05ee2bc4288810f29464e7c339862725a604dc02180d90042018436c87810be2213444388890d8e113237ec00109360e6a379c2ab06011bbe0e580010fb51bb600080388dd7172479b46e5940a091c4df46e1945a301451146d9a8c6010c4cb46d589364e8a17bca2d05ee2812366c9010e251b2674483508acb159448b429d9cda38247538eab1c720a7472c428b902e088c1128eb6851345c4145813105120c5a145c28b2bc91abe76a86ab843e3802354cc370d521aac34d8f5f20360894188840921191aae0908f99043e520c80e46a98cde3e5410f948320311a96019922f0ad2019a34bc70d15751a4e34983e107da3f82349ce3f07be38da342c1a109e91a0e996866888cb17dc25042b388ca0aca074c46501d1040623281008ceb1194626456988ca15a2331c465154d19862328bf6835711940d545ad88ca16b232fc4651711196e23288d08cab11944bb465388ca20d2328c46514cd193e2328b4a8c8b) (ReplayFast.packedGroup 6 0x1ed4632453789623d8a299c2c70002378218ec01f0ab20c720b8c17102ee06c2145c28b102e3b2410f8eda8a0f03ec0bf44218842283a277cf0f211204ac6f944d783660c5423f445795d6470c20d4377945627d410289bc86332854134cee11461096e04b81b483833cac18541a585220692060c0c113fd06ee0dd871123ba07042f2853b039e0cfc036819b087a187c3b394190726549c283864908fa469a0e0c1bb0e2209a48ee950107ea0cfc1c981c10bb214ec3b3861f0ba6066c12d843d24ae4f8c26e8319019507061349454837709a429b8ab082bf38b439940999c920dda01fc3fb10ee257201ecef51dde00f4306803f1dfa13bc6d88efb0aba057c22b91d11032227c0dd92cf053e04c476f862903823bcc04c8ed5181e016c8b1825883830a042b785b10bc21b7c00640999c0201bc01e8efb007e3bf42778db10aba057c22b81bb02624b3c14f8edf0c524884007839b23a2204c8ae85ab01320ea44438ef10806109c2ba858d16a60e3c24e8a4282bf3aec700803f1dfa00f430683e1043e304476a8b8109ad00fe01e86151df500f67008efb007a13bc2998efc807b2fa46d8855d017610e406a88150eea20743c4853d2836001c01e803f092e2abc0e18b5f02be0702299c3e104463b5429988af044a3b345b88eba8a67088c76a825d1dde18542ae8ecd0afa0b4475d80351c0241ec40c8815113e1dd42c880010446294c0f181df1daa04c42a582810d323bdc3f892b51dbe18a427a88d506c234f477c452d806a1e84033451b8e0e1bec29781fb05ae08e42ad45178dfe06ca289c5db0a31144614085188a1f016c24c947689df143c76a94b909dd143e12e8ecd29723bbc77d8ebb1dea00c42be84571a4a2e74608904b102618348ad913d0a1e3bdc1c88ef10b4a50b4779822d19ee1aba287c68f05021a645ad81308a1b0ae45ad43df86220a220ddc64700be3bbc2868ed504ba0e6c7668047091e2e0477e83df037514365d784ef8d563aea273c61f0c421a5a1efc3df1de9137e310814689af137c26b8efc89bf089470044d783b20a241408e01043e3b54188840904de006423f827d0e0e18841f344c5805600940188d9e88e318a41469588889357b492d806c888f06cc25c91f68237463c1c785850235108661a89e087770eec173829d186a0cd419b89e087770cd41dd43c5801e005454f92e6870b0e0c05786090bed041e21085fd0ec23004997824f107645941c285b1078a2e1439786810722041a210c00501e2300220fd23f113a46721fbce1f093a50921f7c1c724e50f964aa88ed13b227743fa89d4810b1c74129404f809a013c04243d3939a172c4ec437183661b5c2da433b8676071464c435d89be231c4a6432f851e0fba154c2db0361090e23884c48433159c1b8413d84de11fc00c83bd0b51032620f82528163032431c82a3263209a412180b1294e0d8400984f4816303241348259049e1c3c06495f101620a8c31c82190cd617fc09e868b17c5090e064839a81630a8c38787030e1a08645ba80c90dee4fac197832905464fac188839b0c7209ec00b8019174246748f1866b0ae200040588619090e0e0c93e85330e2e0fdc3a583f3220902c600080b11b86032a10cc65d01920a8c31c826904864fac19482190c720a8c38180c904d2090c13d870d27d6005c194870f174204f41c990ed236e10045cc82548487197406487030dee18e428b86790d65032606480010e061c3c94e800506ba18e4151931904860aa413e95cd002e0f4c1cb83390e1e1c0c38684a116ea1a2c85a813c8673091c19c43d38e061bdc28b95df2245090e0648329000255a4381835d0dee090c28b86b107ca4fda121c2a30e1e0cbc194810306221c342008251048632f4185885484870a8c197870f0e1a10041289178847707ec02340e785ae090a064c0c905464cda064c35d07a6108438782a30e1a08ec19c863904fa039c128840126321c0c37b82e717fa1a049fb836101911086151870d04760f4c31c827d00321c0c37b84210436152c2db866088430ce4209c35f1b810f4e1e983290e1a1c3c128840106ba0a8c38186f70c7232f432e82190a2d0f4e188870d07a61ac46e043d386520c445f58dc086bb0a8c9f5832927c218e413d801314a61c341888dc105464fac19489e0859b18e4151866a83f70ad40fd42799e2604ac6fa423b866a0cbc1548639066e1c3c4c9819b22d609f400c823b1b4a487413c813d05ae032a11dc639066e0cbc13e8279002e006438186f7066a0d7442982cd0c66194406580b1847602c44f943bd846608521aec70f07fe0cbc31c83370e1e09f40098a530e060cd414e863904fa00645ba821b07ae32f46e040b18bfa02c21adc2d70b0e07f400b8480853b1c3432b865d053a04f4280835b066a0e6c000825886b71bdc32b865d09a60a7690a8b3a84df08d4a964219a42a493412a4087968e211a001c003010d0846001835c80d7000c03541c180064d5a0dac003264105ee00187b8827b1c0c37b81b2824f469466540f58afa03d2064c2430b9d025602c81fc80db16c4002812701e201b404a86bb2be2392462a8a14812b01b400280c90c3e0e443658095029604f41dc841d0336387c26b413d8b6200141e08499019103066ad945316f5025606485b1000a025424c83c0812b187c06483910b62))))) (q (q (q (ReplayFast.packedGroup 6 0x204444e94fd04cf486c1f240c9819228d427286a884170d8c19a8331064e11fc13e861f0a9a543a0d1c19d01ba52e415f8139034627440d281fb850e0a4c75c41ab8b362f120d1c0dd29720afc14489d0827304e40cec0010d4905fea9283f5276605fc1a0413981ba04c40008e1f093252e42608391091e07ec30687690492187c9b681ab0416470c20e81a3033606a409c821d02860674aeb94c507ea01b210ec46704f6135c3448448833b170447689d7037e401421789cd178a176c1fa83ad149605fc4b7819c827316c4997861f0ed20afc199832500da12042ec83ad027229b2105c0dd29720e44260813103f618340d5861f04921da40008e1f09322d941058aeb178a08741338302843b0d8410e4267857e0c941b084650901082e000849916ca0374a5c8391098204c430681ab0ed2387c0ea8539298a087410541aba212423c7cc90e30af606aa105c76913a20afc19883250416119c1138480841751cc496820b28a63a12113c5d30bb213ac36e8e88843b0a040a18467263209ec26b82d9036107ee0008e1f297203741c8825326f207ec272876b03aa05d429c94c52bf213e427583f5041608741408143065e09f41889004843b12641f283250812514c7428213843e403a105cf8723963e3a0fdccf91f32514c86241f7857e0c0c90d8142838f09241b1805103f607dc96a87fd0b5e462c2a4941923f212f455440cd80a207ec0fb92d523160334a0c4175977a4cb41f3414382620c5c142828881bb037407cc49f0e1a50f422787670c3e11ea06ec56d01ba1c3425940dd81f2001406e856d072216b42c586a70e1a15b432385c10bce315c2d889f90016115c0e340f981ba15b42ed85d30c42187c1c8847b028657b4acc8e9281bb1c3406e856d02ea001407c83f718ad05d61f385e529ca266a07cc0f901ba0144190801128ee007421f80d30566188410981750d1a01b42ba851305022aec347931704163a8c06c821d18223a0210ec21f204a0dac805420b9db2087c70641aba7e62d9a0bac0dd087e06aa07cc0dd087e06ac0ba80dd00a20c8400e8013087e034c159856d0b62179c60c85e1078e135430686210c6a1a34289857505460a045ce8e1b1eea3af47a2816501ae03e43cc87e7109a089c7b9863128a2099c251830d0db905d606e843f01a60acc2b68e2702ea3e947bb8ec707d606ac2d885e70bc2144c151828104163d4a0d5c3f90cb503760288321002251dc00e843f056615b438585ad0a320f1c1fa8281082a001431085d3035619641c8868f07ee15d422a821d1c4e3e0c79e8f771f163e6c03785ab056203747a9421d85660144190801d002251dc38585ad078e0fd428c8281087e105430686210356174c1c8868f0cb215d422a821d1c363ccc7b88f6d1ede01bc2d584050b7e0ea222ad3171822115220ac70b07ce168420a4213887e000424c80f10ada0f1c00585b128e60f0c5c785e71832084c331465b8ada50642f3865b287d1a3623d81868d0f1d6c0a387128cf30d7c2f1d5e7034a178c7154673811224c42e489348cd7022448344e1811e0eaa1cac395064106f60de84e10b921bac38d91f28c330b9c30c462f92ba040c317418d831a3da2331c75b049e20ec1c8840b008d198624f81ba8cbb36ac6e0812b0515163e7c991030b1e526486e462fa2ea00f22c5c61f09aa162c3174349893606ea0e3c8f5143628840418a19038e1b0c1a4453b8aba14ea32bc035073519267e9935d21591916756821f204d18de98183c2880f32c458284068c674b040814619ab5236bc3408af48be315242a781f5123d178e1438e1681cb197407245df9a1e0fea055c72f23160b8415080aa8b9f1dac0ea92770a7117360d286be8b8f171c01880291cf5171e41c8f708b7f263441644c5898a34546de801f1c3516de1fc83fb0e22140a2c7cf9300523a6a013c68715f2386c0138ebc89bf16c42f384df0bc5163635386ad0645143609b824e80ff4eec03f81b0863f12741c742118bfe17f4a6c41618ade1684286870d2a1e134a091c62900560a3445280d7063e21ac42c8471102605843a281230fce08445b9437b809e0c82004c7e7227a0b0c1bd80090b7d0fce01b83f28aaf0a4434d949887e70aac52b42d18d36150a117c939118105ee0bd87e5045d0ace000923680f700041af870d0e22091c3af839b00f617542ee8c3b056634ac6fc42b38bba193c65c407b86be0ccc9678329066a53140e8824705a21d7c93d855b07361c4496580cf2ad201ec95083f30566040c2ab8039275d155e081934b0cc50fce44e86e685a31d7c168824703a21bec15a85cf25aa4b2a168c75f04a608e42c6805105a217542ee84190aae46fa168c58d04a652e411b823904621d7ca08922906be0b4419987110ab60d8416d81b1184a14e41f9800b17fa406a2c6c35f072e0174899851b0235027623d809c8aaf161c2a7860a8a2f1bd428b453b9a0a4d3c9084537894204dc85a453380020e0c1cb43ab91ba2572168c5e50d0215cc61a42c7858e37843b89087213a41941d5909f0a663f2416885368a670eac84f82c71bc21dc4258853b1ec50eae73682c71bc252e47b18557075614cc843877104b2094c8ee84e5135e4594442832924390eae736906522f60b1c6f0877109623d8c84e860d07563f242abc50f2ac514ee1108ffd104a) (q (ReplayFast.packedGroup 6 0x641fa930103a601ec27986db124a133c1cd848f13fa0ddc37c8313084e149203dd1f70b6e0c9c377401983e21cbc392873100020e6c1878063253a2d1c423807b00320fe203dc00100c6001406381f1072e0b5c1cd830f0e4a4a74250838b168e1cc43978847021250f4a72805b0b821b6c0a983f9098601ec055833f048e183c16440ab8002145407d812706a101ee000839707361c9494e84a108f22d1c398872f108e0f1c376807b01fa02ac1a8407b80020e6c250848f000a040c140833f048e01ec17c892f13fa23845878377084e25fa0f8c00107360c3c00280c729ca07c41218001072e4b2c0e98b470991090e0f8800100c60e5c1cd80c7000a0c3ca7283f903a612841c18019aa4a006428641f18002018c12183970ade0b5c1cd80c7000a0c3ca1e94e500b60fd40f892cb03a612845a38477099a140c0e586ef048e184419882e306a317ac3d79004848700041cd830f000a031c1f394e50bc216c41a88001072e0d6c121814e86b7018c00084eb25962d1c38f43518002018c1cb8005018e17842d8839b061e53941fc81d30942140c23b86ef06c60c8a0e9c0010692074c225430f818e0004002839b061e15b42c6433786ee109c189c9fb148a08144e0430f80020e5c1cd849d000a031ca72830f03a2112a187c001072e0b5c2cd80c700b600143778343067e07c4992830e818f0b5c06380630baa17743868e8a818f00041cd87111276128403180c70e2224ec03185d50002001429b839680c7018c00283e880f70744123861080c700041cd82d7000a17940318759186a576c2cd941100020e5c000805b00f6476c0e88aca80f7016c4cf807b049d018e00285e50e2224ec2508533091e00140b785c100f6018a187d13312390c0e3b9912285b30cd437742d786be143216ac35f0079022e271808a85630da472542a785de22ea144c3ab09c219aa134c3c70bca09420fdc6bf0b9a4c4a0cbc1130725052e1b0825482870a240a1829103f5044e03983968033006400881d1000223da084c56f064503767428dad1d6239d4720936923a1019e033824903aa030c1928331000a1dac08994b9006a12c470f84992bde13d42a5853913ca055c25d86a280cf477408981d504920014306876b00e657bc24c94d300ce0e4431180270bf254f44f283cb10ee284c50b8ab90312277c1ba8b9c818746cc34a8046811b04240cb83350212065c31e8a3109a228bc31e8a310a1a23e42178c6f02961b3c502875704b2093c3ad85ff011a06cc19b80dd2af24ab4970848f101a024c3ca81b1018605dc0e0920e832f0a9c0848269032e133c9a68258854f319c1344197878e0c6426793ab0a190426084896109c628da084c2a71462258426c84cf145e13b4367875d078e30e4247849b093e28b451a810f0562288c9d588210a7228141db819703361d4423681090c0a274422083b5273e1a1c42f8a33101e4aea158cc39093e23e4af08425012e28d450287510f210a9e1e38b4c84eb0d9c011426d8002074c3ed4267917e0c24163422793d23f8a10ec9bb146908460d285e311d20a1caec420b94e2191411082251c99082660592b083ef4e4c2f782c683eb17fc45841c9878a4e620e3c75715a9071634d8f9881cb1d640724009850e002204ec6ff013901ee002807a83471c9c1ad417f83321a120bac72503890546118865280f301e41de4069832e01a2054c017015105362a6814c8273001410840dd8c760822066c2e71491031e2ee864e818311cc21d4073833a01ca033c0010066019c027934d245d01ce03980c100020374a5c813900be008c30f86210722093c41d84991c3e031c06581a90336054451a80cd069228b46e38a0482a320ec34786bd093e2f7433d83990b8a0c3c575831928d233e42c740c7891e16cc10d80c7093e0e6459540c782da28d450783df139e23b44e580970ea2031c7718303084a25549608a14819b123c0a8407382720374a5c80c10c42187c1278391004601440c9823700e603320a8c8f9140a28c451187510dc5033609c80dd2972030430f802300a218840c9850f0722093c41d80010932387c06694732551033680d824f1076188430f82750ba6176420c80cd094207dc0e48467144d01ce50788bf057e07d4303885704da0b542d3807308920542066c6210c3e09d42e985d9258210641a180cd067d04e600080c104b1033618a82be8183055406080cd06c64f24153922904924aba066c19d01ba52e406682bf01820d841b18139000220448c784a10a7253140ba82490bca4b04275826682eb1284a6280010b824b54a0c92c104390336060843f00a20d840008363033a387c1c894b901ba146c23380c9064a52d41ad881105aa120c0d986dd02ea128429c84eb019a09242f24175887e0d841b180010bee071c11b825281930d4416b84d6818306740008e1f072203740d1817f0182032413b827d102222740ba84a08193000424c8e1f04160d841b194b90b820ccc1f385e5296a20440648539043b13ac35c40c1834605fc0008e1f04160d841b194b901ba187c233847f0902529c1408811113a128429c8227125a030451a417f83460d840008363033a04e470f8499072203741928313062a05fc124861f043a13541a8841705b22d940d8417f864a107c18a83130652082c1b0825307ce17949bc827b02fe) (ReplayFast.packedGroup 6 0x2f7437a85a10c6a15b43068cf30b8e15d42c988970f8e14440ed413581e21cdc3bb861f0b3615cc040856d07f21c2ca8740e5a18200b47b880f120c20244804825f0b66016c072940126da33dc0d985c7002a1f44acc90ed0ada42b42ab90c481cb024480485b301e204d4862856d01ca134c175413581e241840168f710522024480482311fa61a3c8609185012240241188fd3045a00b40f291552181048e18890428123024486180f120c2058c09a81230d7601cc0c741638246024486180f1026a058c0bf87070349058e85d81230122430c0788135044241840168f7121821a3c862829103ca058ca104221805a171a0d2c0f10d7605fc3b083e7093a488a0bfc59b2bb6180a09ac09121861c3409a82bb0a3104d67808091218603c483090c1005a3dc45b387c10eea1c342b681230d1e04d42d0950f09a624cc85e41358c1a14f2091ca350122430c0789061005a3dc4091856d059a410c141870d2182315c85d943b1e022d9c3df87e705de2f52091c091218603c407ac9b71469024601682211ee100b607a802d2086048c8308baf218a02447e982c310ba1fa48a0812b1bd60d3432440918246418407982b3031d00b604884a7005a3c046f5812302564182016c0370059024604880f589563c02048c12320c203cc0c7809104b20d841298e7b297212c48d980352186152c192817f1c3e49540d8909701e9048e15581df002239ec9d080f1218602441af88ff0446044405190092ad210d49b387770381024673d812301e2430c111900906be0242091cbaf0246187c3109221297226dc0078047032628d2091c12310ee0fec86190611cf60014111900916e2011c296850118be04d2091d0c320c239ec00281230492088c804921d01022dc402391b3006a140462f832b03921592091d0c31cf633dc07ac22320110246127822d0556077c00881e10a9603c499b91d724f20dd45b887f104360c34113828d01ea06946b3812301210a367808f1113d23b3a0d2c05f01ea0a341bb40f581e2410c8278fbd034a03d48c04227a212089c862437781ae36343f787e91036450418983ed23050dd607882e706ea4e8415592791bd62df46fa933703c236cc2b182231bee37343f88dd300d70a34035437581e2008c1b5cdbf044a37d210ec6bb04390da62d0856d08d10d9eaac8f6886b70a3c1418eea86a71c3428c42fd857e0c945ef42f98d7626ec0fd89da85d716cc5c28884859332d45c28782837f040c17c41b5802a004419041ad929e242441b80f705ea00f20c7cdeb02563c020c5d50b1b7d04d612495a8821b096405ac0b5026a26fa05acc7f037e04344d280b51466063c599818b027e1b141a9418f866602d20c5c325153904d663f81bf021a2b244d280b511f20bac519833316661fd42e48b27026a1e5c0b3d2c3160d04d61c685090bca3ab2086c1bf12c223e451991ed016a06fc63f8333125d02d60df896118fe06fc17588f9021a28c42a28a33035a10ccac0887d10f621fc3d187a90bd202d40449354816b062c0c78135016a059a086cc7f146228cc63f81bf11f20bac0868329036a24bc8f641b5935624bc95c410d8206258408682fd093a351a086c9f7146604344f380f705d22d0c01e410d827e0d1c2198a5b021a022460a81b5137e025c38e8a68837f23e463f835b146610cc0df8331064e0cd451b83670592172495c8d9301e217943c184cf145e2f7496192cd14460e7430d4367946610cc51b82c90b924ae46c984cf063228bc9618a230c360e741ff435b98fe28c21a9c7e31285039e073889c859f3a9c71182cf1c710d467508cc91c410c4e8608fd328ce37aa187c57d20950be62f5854502610bae79d81c327090b1608188e300790a7638e824e84e7459412742438eee188a0f8c25d10dd07be394833e83a70bd416341a59cae33f48284185853a146209cc4a504ee04e430940f1803203c20a9c3e1030903f6917839a818f00cc190856922c1013e0199146809b23a4112873a8097012c026804e815726bca93404f8002094c25893a10d764774159834d009e392488b404f845a1aec8ee804f146a1a847f290cf21ca50b413987cf0b96206c235404f9fa241e4255906d02623534409915b231a118c5e7404d95260e44000803504a608b49bc82b3064200ec0268bcd009e442464e8fe3218a3a840f7802b2269013e000890c809b000424c82b30722094c9bc822d0962152c54983c701b62794917813109ca3f8c87190c5285a50e48c0404b81563eb401a81df01563eb402582ab009e42aa025c131009a43641c890eb2216447c0558fad05663f9c01a80010932078c9d0854b2156012c2be8d4d1026456c1bf85a5080643e41e083c7058a0bbc4c2404da23e02ac7d682b31fce446486c8131005e0d34875857f006a0c84026803b242214ec40990ab22b60d4c011838117f615341b284630b3e4432055d11f02aa42ac86c80ab22e604c2055d0d90062055485580d31fce02ac87583910a764462055c0d31fce442c0aa90ab21b200c40ec8afb00960bac8a480ab0f8a1f0440d877506da108c51c40ab82aa42ac86c80330f960a04a6b81a480f71aec51a404f81a63f9c019911f0642013c759911d011a442c2be90d908022e4c306800108364eac30c4063a7f64dea00cc0c7000a539403180010b8207c439893fb072e))) (q (ReplayFast.packedGroup 6 0x3a72027c1351cd204cc6d3812f009e381a09ac17b026a388409692791c0d04d60788e7b0c8e0764a298281052a0d4409a8db682f705546d3400d82aa39a2004cea1001a12ac004400d8c4a18a472b8311176d00267108ea1031639a4148802d172a1f0c44f87c510361efc3f385c701e600340bd82a11cae0024a7683c710ee0e7c3da8e970de238da004c2a11cae16cc74e817f001238da006c219001a0f1c12886df033301b42f2418b805a171c0798ea101e20ab409a8e9f02f6395c1a88a7d1d3505ee93b8e0682e715b4386817b02e6534472b417381e239a414181731c4105ee38686691d3605d4386856d0ec619b4418894082eb1c340368b3682e701b42b794a4828f01b42f040ef869605ea036c06d032d03b61408cf903f6038c064409983163d7a036c0ed02e603c404c806d28320e44023805d16a6123c00287fd165501b604c807301e2011c07687fd00da09ca076c0f10bae1d6c2e880ed0bfa03bc023805d18061062077c073013103b604c80f101da01cc02340ed8132175c6838c0309a902660a3806d01de03c41cd8249028e05cca0c8c9b0332014ca5c800502ea02641c78b21138a387ca5a409982e603bc0ba8331064a051c0dd80f103321aec2e08383013203b4320417581de03c4124814702e650640dd81990d7607941c1817501322ff20f2c6bb0736014c1c78b210f5e4aa2077c14702e65064077819901e20e6c0298273071e22740dd80f10d76099c45f8b9121e503be310861f01e20e6c02981470b1248a40368fb3015a200c0f2811b08fa03bc26b406d82e601b20f2c58901e20e6c9148fb3100605cc23e94cf09aa18fc561419981e20e6c029814709ce52845c2867f21da174c2d881bb04e60b242e08325066214240058ec10c81051e3ad87110bb6051c5614175972203b416341738c42187c2ed85d9032e05d40b988250ffa16248998bf1067505ce0ba86210c3e065c078817308ce57b42c28047000a387c26b4173832e03c402383910376174c2ec800502ea0794310861f0bb614d40f0891f138a1ebc0a18173058d05d60cb86210c3e176400280f102ea011c1c884b10332119c23d89c5057d066600285d90ba6187c310817501e2011c0cb8391170a066425885db2bda137422789c5057e0c541144199832e0e440dd80f11a3a29b416f81a908ce0ac41668233043905d60cb86210c3e174c2ed85d901e21ff42c4805d12ca44cc2aa805502ea2fc408d9295087a06840cc83f50762141c19f420984123762119ca31144610a447c422b847218aa10fcda31b96087c6dd422792e6243a110cc9d262d08262028dda83cb03c41cc8519162d02fe7a98f450aba03c40f280bf0e223d442ee85d50dbe3d0c70b87070e1a1bec18b869b2ae6206440a889f0eea19343128555056a27bc79040bf841208847a88f4b044e385c00c80f11e860c5c34d80bf02fa12a205fc1e51e960fd400c80bf0cc202d412b84e4844f006418b80bf01e23d0c75c82bf028629743308bd68443082418b80f11e8602fc34d8f4b099e006408694d5075d08261048eb9017e0aec3c1420981e23d0c104812b1b71082603980f11e8604bc7a741e5942a02fc7a583c71e8a17941ee81e4817f3d2c10480050c1a03c47a185c104423d447a283dd044e01cc6dc8c8b11ea205456f80bb017e1dd4124853d14021a7c1154227841208847a88f4507ba3d3caf8851f15cd08867a2822107c2385a110c20901e23d0c11080731e9e1a840398f4f01e228d40dd95a11d810886104860d01e23d0c6dc8c8b102a0e6c3ba85ad0a7a1a6c18b42099c2e3d2c310861f01e23d0c7a2855d01aa20543ba860d0a7a165434d8575062e11ecaf641e58e223d420edc8b32af9073e9b09560838315042d38502834b148419983d2830b158c2ae910682e323148e88da282bf1a6c51a41578e46055a083c6750ca1037e194832d038103762cb8599078233bc23040af8e66057c7094057872202bc0e587db015e0694123889903b6015c05283310bea00641af8391066a37c406f84a10cd217ac44e8bcd01ba1ebc8368f6b1bd23f44621908e81bf1d94876831f18821ada057c391015e0964083824f01be05c411b8046815f041c1c880af0ffa011a057c1db00ae041c19a81a504a608dc0578ce3046625f42fa84e5203636dc3d794e5063d041e1af824f04b20ab407880b90615037e1c8956904b211e406f8b6f049e0694169804724ae041c4738037115212842c180b9030a1ada083c3912ad209640d28107039d076e1af81cd01c2076c19884ab0722033c0d28327066a05f40b88b6f10221a0465a8c5b030a041410d82490802106c6db41db834a05c40e7c479094106965fc81cf02fa09b49848258831f0dac6d3417fa2d24914195872282c70dd46d3413586be038c548831102ee01e41658276824715647cb40f581720822072c12d1d8502463b48242805b0244861802d1ee2089473d4091a18203c483080e50d4242f403980f101ca26dc04890090b6603d49228047170103d607a80f120c202448048123026a1efc89e8163045a08c4189416380b603c49b6824f04a600543b4823a81cb039451a4135805a3dc40f285c703b5048e0489009005a3dc4141812281eb039407880f50e621c9439780e50a2e2aea072d0c1005a3dc4078809120120794347813501ca) (q (ReplayFast.packedGroup 6 0x2f94075800500a646cc036849903b63702075c133000a098c04d80eb25a220243d181c700a646cc0368501009e123c02f83b304320f6409d810b1b82148c1718231049d03ae04d81c7026600141318053009e123c075811507661d44a248219101a22040918afd15c2548449a40eb8136071c029804f026600140a48be501ea071c0a48053236601b400286690922050ca6f80ea81eb062c540409b809e04cc00283e3013605240cf409b8266013c00283e3038e123c029805f0dbe03d49ad81c9191e026c10e41c98dbe04cc02f8005091e071c07a935b009e0f8c1318053013607942148a5f03922a0a0f2c9051226072632582a6838f1d84090419f957e24a42148ad0831729bc2148910829313f4110409b80da0e4409985df0801014e0298331038e079444e81c9117d014e02981c703ca22741988133000a01b402f82c70722013c9da85010432026c01a84b10a9615341278e1f093204842ff871d03ea3e243a181492afa397c22f83e309960d64267880905361e8c1ec8a8a8137014c163804f072207241988133000a017c0c580f301360bc40cf409b80da001404d8400833f04540cf83e2831704cc198800503ca014c1638263038e01b4280804f072222740e4805f0316191c11482f1022a0f8c3a882a70a4508a6036832b22da3702110c06d0801087613180f5054e2a1a0c5c331000a0afc1958bdf091a042c0d491f10f4a09c2029c00503ca123c0368499031600cc0299246831700140f2848f0932387c0e3889d0662072445f806d043a0c84029c11d00a6062a10ec03d0502056401a8df10cce37041958fa70436035c2a9827f207e394c1128f42843301b43d841e5839204cc2508e4903ca01b45bc41e5839204cc2508e4903ca0e4c1a6806d10de0fec195921c83cb0b1c1988344839301b447741c7838e0acc00280510662491c0138217026601b43068391009e23bc6e088f3195e277c0c48ab9085e2ee20e3c1c70566085c099806d1f41071e02887610ca9062e280848a81eb249c56780f5157905fe036850082f70c4409e417980da2fb20b9c06d031201b430689df1aee02ba09ac06d156d04ce3b380670241049e03691b68053277c0c4886f0a7602ba00fc029003e36fa091c75b0243001403684ae81eb071c37140b98abe048a027c0f50172013c0368db719ee46ea07ac06d0172183400480f50cde097408b857d189600b208bcb3d1e5103d605c806d1b6d02e60278005001202e407a8117005a0fb4111852d1ff6296425384ab203a3fb470e8ed6822f02e40278ade81eb02e4027806d211a030c4778adf14b235ec51a40b991fe013e036804f01720aac07a40b9824201b4027802d0bfe54cc55980b90492002408b83ed0f62049c3508d7b16f2481452888be822f0484027806d001202e408b8b710266088c7fd8baf02be4072099c04f00da42340938baf1af5049e03680b91469045e027806d005a0614004802b02420db440a8775022e15c4093910b211a27bc7f04127809e01b402391b3022e15c40168185001200ac090836d102a1dd405c85010492088c09395a907f604cc80e89ef1f6904ce8d980350102072445f412799a2423c14f82b7206a01ac01e4121809e00240369107005a2314409913d044640645b88fdf00da02e41168a35285a437c090839b0cfa4e844dd412196e201b495880b90722011c1558c0a809f092402780230241013e036800901a604840368127001236dc3378231146a1a84027806d0c1a0e4473e8c9d005a171c5ce412180da04846db8231008d04862ff806d2a662acc0938249146a19bc099869917520482099c2e711d5049e03680b881a72c94846404f970e43fa006c06d15650026027800924f20032004c009001a013c15e8c36801b381c02780090d1e39ec0068da7025639a415583070582034c0938e5704ca38dc1178e9c824f39ec75080090d1e369c0958e69009e0aac18382c1005e307c42e40d3809e00346d3812b074639a2006c00d009e002452c94b2810700cc1bd404f9cf60024710856b0b8e013c73482f52521013e004868f169e002434791531c42049c73d400980120554027800914b239a473d80091c4245cc70380330642171c7108e9d002e0144029822105020a3c99d8e06809f00240aa8e9d1cf63a84004804f1d3239a40418e21056638dc4f7837d112a395c40d886b1c0e038c152933a810739ec75082911b120e4474340099cf6369c01280831c420024734812b1c0e3a740699587109e3a840fd854281a739ec01280d31d420aec081817304a2100450a40d38522150a004c083009e3a647108e7b0012034c093c29528a5034e3588a34801300245d18ea08013191c07880091b6d020e73d8da7004a034c750808301e23a7c74e81271c0e0fcc74b862702f21ba42228e9a824f39ec4358471102a395c3ba886d04ca38da041c04f1d32034c6d38e690256381c7508e691d3a04cc71b8037072e162402e9133146a30d4340849d093e0c7c093880307720ec427f80831d3504ce01b837d19c2395a069cda7074639a409582bd1c0d013e0278ea101a639a40aa8da7025a381c1d08e7b1d3a05546d3802501e236dc12e95871c6e094418740d3809e3a840978e07057a04cc6d3812f1c0e034c73d404f9cf604d4734812f0266381c6d3804f01a7171c0698e370a76) (ReplayFast.packedGroup 6 0x1284036850117a5018612488ff01860cd41b0806d06521d6c00295db17de1ebc0fc8047093202446e04031849200c4194875b000a0d8447f839b0186387c030806382862742030c06d236e11fc09c85fb087e2274a9340418f5e3702018c33304922cec081402580da54ca00fce0b1cde04ac6d44007804a00040c7802500620744379803103a2007c0008025003202cc12789e1045a001c9a9401f80620744012801f003200140f6832d049e12fc48e921d185a0fec50a40318002033c051824f0002033c012801f0032002c199833506be07840ed854b1b2220fc66c862e804b007c000850d048e0ccc0f081df11fe1a54ab4854d00264e32003c007001600047318dd71f820c74834401f8a1a00640008baf048e0e6c1b1802505020c9402081d12ad24b2c030801f00020744067809f01420d7c1cd91db000a1ec454981e716a6153c4f281a5006241aa030cc230c221a245a44041800207448ed82470082100402dc4cf0016001419b8a32808300040e891db07a2002a012c00103a2033c04f80a123b6091c005800503c215240128b53072d00960b7865f00860e5a00fc50d000255a400f81d123b6033c0508025175e00041b181d1019e027c05091db05ce0e6c0058019072e0104021805b0712137425a89a101ba20fa02dc001073607448ed80cf01420e5c0218019013e091c005800516a6197c0b7404388ee1cd2020d0ed0d6d0096173800105c622743449234803f000496595690a1a074412386110a5606bc34a4007803e00049658005016600942b794b1007a010c020812d058e05846c7936f1f9a001c7174041878e137c5c840078aba52c401e856f00b6002c00280b307c203540a991d3103a3ebc003878f16be01d40ac80411f95010e00f94b1007a15bc02d80012596002c00280b31bca368c6e5855d00de2d7c0ac81651bc601063888062804b002c00088d30f6200c40b888150eea00946f28dc50c2a28e2012c0010f62234c0188171102a1dd4005800501660094aa2936f000e3f347178b5f0c2a10e45f382410a7a147424b8403272a4f42018c0010166379c9b78fce803f0aac22981df266e003c00087db03960c0434080f106861d6436683030a81002e005835f00021f6c0e58001014e002400f92cb006236fc021868f001603c4059824f1f2a02e418d8f7f00823ca4118913323920bec5da4041806200040538dbf008208b4004801f016601843c0913d28ce3e52053c04300160004155956903be003c1af824f0fb6028c0e5843506721b4418180de8087002c1af8a0506aa00c400580f1014e00042298a3506120c2c6df8f9705820a042e585c90b860abc8a982971f323b0c7a5850501ca21742a3861c8063000400481d9001603c41b58db704ba045c020866f0abe08941af801f016604ec0a4941b05020b043c48305112e0342005c0310002002c00c8397104a36da018c0cd02b63f7c01681370ad600c402180010736067c05380050166539c020958f078e018414082e90b961e04081913d0776015c9ae85e521c1056e01681370ad600c40218001073602cc0c2831b02b63f6402b802d026e15ac02180010016040c0048281044a006409d4185805a04dc2b580010736067c00280b305ea1a6cac78c111fc60f1c0468fdd032a1a4a09bc00b005a067c00080b31b7e00947ca8137030a3ca209bc1e7026e2262021c043078e00042868247001600b40cf80b3003203346f8812b26de212476740438a1a002c0cf80050032071c290833303920f4a005c19f000a010c25581e503ea12ac021819f000a081c10181c7158a1c442d8800a8407067c0fa8043040e172c05341f589560004021819f000a074412381f506660ca43af81df266e4b3c00991db038e167477281a483eb12ac021819f000a07962f28521038d06160a482ef02b5010e00c81e5078e00b40cf800101660614066812b23a2204c3e984ab038e474c9b7800700863b3c7838b710b12226476b8055045a091c2d18bcb27d208320f2c19f03b62ebc210829f033e0004ab4840683b700040e883330ebe2ebc0ef92cf03c200448ed83fb272e54220e4cb6301622a120e3c00104f1067e0008ddd014e02cc00c908d033e3d7c2e5873f04ba3f1ca73802c833f0064846908b0ab200046ee80b3033e00b49b18fc6833f2dc400c9474831f44cc1cb418b849a134a0b1ce710406016c56b40cd819a000401680a7003237d40cf8ddd02c627842e5818e82c700040b18dbf048e00646fa802d014e172c0c793350315058e000801902c5067e1af80cd000200646fa802d014e0c0414082ab1b7e172c60840cd8002033401680a7031e172c00c8df4831f0a046088dbf05560ae415b829f1bba37dc6d98e1d1ba5058e0ec818e819b00040cf8019049e028c0c580cd1796536a066c0052a3a03340b18ddc833f07441b1835f0032062cab4817b04ba0b720c5cdf51b9a088c004414995e6517a09dc0b316a903d64c1908c81d718541ab409b8286134c8e340538136014c07580f5141e01b4280809b069e03ac09980050ed212643288fa081eb026c1a7806d000a03d412483270932085420940f5800a026c029834f01d601b44e8824f0bfe12446e095330cd2537c0a140eb80da56ea04dc06d009e04cc002809b0ed22a8c31184990bf255f4575409b87220bc402981c70136)))) (q (q (ReplayFast.packedGroup 6 0x1dd44f78f94819b0d840bb80cc819f01b407881e52a1a4eac29c80ed033628a40674099810e010c22192cf01e217740f2863d001206540818cf8810f010c22192cf01e200b40898099168a06641e38c111f32021c2a18f9481334b3c04c8113005a010c2a6844301e24a140cc83c702b620444ed81399822021a089c0990086110c07892cf19f215343c58311250a010c22192cf01e201b406a8811146a021c074d01b0522060204cc04308864b3c03680f10bc206642d8809919f24e0c081409980da010c1f3815b06c60c8c98c85e10b6253940cc8099250a4e0c3458a75030902669678199015603c40168073078e304404c40bf8472032204ed3ab02b5010e02180ab013a126c92b811301550276021809d0156123c03680f10b824b3c0fd8109146502760ba806d0b4215b4055817101d21bfc115809c808702ac021870d02e1010e05580f100864ccc0fd80bf078e07940cc849f0c7a276c0ca8c36817f00b407881fb1636304405f8f991e520df47ca4109939e02e41f789d6808702ac036839706e604e42b79331001e0044021814d0212539418f8b5325910536021806d0e221bec383855b05fe5434aa9814d082104e6078806d0b8207ec06a89cf146602e420687470ea62774a6289d681570e6ca5c8353015603c417c81bb00da04e2102c06d07cd02ae055820504f609dc03683e7065203520dfc06d01e217041638a33159a183c1c381be840b04dc1cd40ab80da056c06880f1040e22740558551040a1824a9340ab873604dc13e832900da53940788207113a0d841b1817b0155081e1cd8137087e0d8c064420580da0f9c3af8466824b0494068420385fa03520fcc765064507d60f283f527fd07b621991af2b0107960f2819883cf26c4485911b0d3a443a0f2c06d03ca04b400441e580da03540edc33502d1071619a815a835f01b4afc83f51006065a0b8c06d06d1056e03680d4824f4b3c0a140fb8242035205dc35f035d02a61c89378810f3e540e28f5e80ab01b4011804f00a6011c1cb8c330b1201542d384010281008e01180a900da2a8c28085fd2a66021c600839b07260d3405d8027058e014c036860d10de09745b5834305460a0416f8171059d02ee03695ef18023922011c0a900da2a8c011839a815301b455195ef18020a7425040878bfa02a40438321010e17f405481270eb61da431681db0e4a0e6c1cb804704ba015c550408783b6049c0368c010bfa02a401b803300221da43ad87670e4e17f4201806d017603ec9258509071a094487980870c0102ee019801d009e01b4306834302fa1004128866902b6573c8368e75215637a405d92ec83b7049c3b4806d18023a520ecc1d7066a02d433441d782aa014a0e8cf2f0446385a048c6a110dd000600080908397000411341c9800208ca0e3c0010a5906fe0008d28835b00040d640b5800202d2042c00101090436000810c835f000416241a58002583a07ec00101f9052e000814a833f0004339419580020a220c8c00111bd063e000835c830b00041f24171800215920b7c00108b905b6000858282d3000449640cb8002032a0b2c0010d71058e0008adc82c3000411e415b80020eca0a9c0010a4d05260009212822b000408a414180022baa09dc001121904e60008a6a826f000470f412d8002106a095c00107c504460008f3a81e7000447140e580022cba06fc0012951036e00080da81bb000408840d580020962068c00104a5033e0008254819b00040eb40c3800223d205cc00111d902ce000891a814f000447c40a580022512051c00112410286000893e813f000447e405b8002240a00cc00112a1002e0008926800f000448c4005800224d2001c8fb00030b5c0018a31000e002c0028003000255a496581d108ea05bc0d8809f0142091c00c839b072e0fec25a80430b020d8c0d94007800600041cd800700320014519800b085a093c3078753091e1c7450a9165073a4de41b981c325861004267923b0a5209144ad8a0910fa21e4087885b10ce11bc38c8882800f00040e580cf00020e6c0038057072d001e00180a505b200040e587db01461454193805a8007001c0014093a4ae0e245a9407580ea0622010c89d0b3e48fc2a9854d123d000e053850d000a28cc00c80030166172c50a400380022e5c04f8093000a28cc1238f390df24eac267876b25e64bec1d288b907f627944b08a2f004228dc2cc81b702821b0c1a58dab0e8e1724338800302d102ce0028a33160228d40108cb10e9a0bd42f993ab13a2133c1998325146e06444fb40a7814e03cc010822d000a28cc005824f27562fe42e784cf12c20ccc1928163036e28dc4fb86150c2e559a053c0a7004208b40028a330016000412793ab13163ce42678a371446081421189f7142a0c945808682814f008411680051466002c000839b049e4eac79c8b971446108c50a849f00324bcc27c8dc1037e05b403c4091a5be10c4479406f99fe0d6c1b3404180da4ed2018c031175e0924018835f00da0014199832901621bdc020925317de024424c821500de0d7c03384a08123092401880b106be0104199832917de1bdc929806711250106036850106be1d6c12480310dee0ca4199806d06f206cc17285fb1b0a010203ac69b009b23a402695f280df104c437806197360622018c333049200c447f806700c2) (q (ReplayFast.packedGroup 6 0xac03385f90bf6006c01183c7036a04dc12593810052007425081ab09f6009c0b9401d836a00340bf83c71f12007401a817280530924006806d07f633dc3b48109081e0e4c1a680288057011c00680410ed2042401580670bf205fc011806d036a092c0278a59006a0d340d58f890679013e124800d00da05aa023c0410492017c56f4041826a02da00dc00d00da100427983fb0046006c3b08179023e00540da9122803700340eb839b00a6011c03683fb0046100427994eb151a30cc00d93bb00fe0d94065401b801a01b420081d707362a340298041008e13cc1fd932b00463184047876908a60c24027891504d6006a029c04700a6103c13a810880a700340bf806d080213cc995802307360e5c92b8899239a11e411b81c0808f0034995802300a6011c1cb805524ad013e18587611d5e0c2a006c023009e02f402788ff001a050205ec133028102de0278023039102760b08059055207fa00dc39711520e2c00d4029804e00a2040c11b226501de0288231036a51c2038c07301c5009601580250cce01cc0324025805652e46f6802d006a398ca5c906b038e12c48d98a53046a152c834906d004a035403880810666036c1fd8087007d00963d8813302fe014c0bc80230492009403b81150256257434c81530112063c91d407787f6342c0408f89179d01c66f68325043501ae112800880770f6c585402b9bae00ac6dd8ddd00d6379c04e8711021a37a42b3800b0a3a01b40328199019e14c41e383f509d608146928ddb1b461164409881500e2377c8ae88430c4e28cc2f6803b080645949f883a7086e26fc6e584ad017a02dc077810b018900ee0358de7013a1c440cc83c7005636eca768042805737740358de7013a1c440868de90ace002c2b780fd0e42372c6ed85ab00ee0f2409184eb1b4600ac067907b296208140738813007a11648ae8ddf0752036420182090ede00ec1c7412380d6379c04e8711033104366f2855d00d6379c2b681231bc61c443908ddb1b460f546a8881322ba043407e8dcb27e2100c15c8042821b048c6f1806b1bce15b4388810d043d048e267809d80d6379c04e800a80d701ac255812480d704940358baf1bd101ae092803d1bae2db46d18123040201ac6e8829f0fe20782092c5c1282d048e6d182231b9502ce0598333024503ee092875901f5049601880b4823f01b426d411d838a348a049c06d0829017602e80928233013c06a41138e6e068a086c06d11090426036862281fb01b460740e780da5392071d1dd0015033e1a4800a819b2a5402d40ab8016492a035c56100d5023e03687d8810f023c0cf408580ce0342032c1bb001500660158e9e801700640368085010e039c071801902e201b424e848f021202ac14081e5078e17040168065099e140c0428009019a03f40a481c30016033a066c06d297215bc06683972a1e4fec1b1844c80cb039c071810901560a04497806481fb03c409c406581e2065c1c884ef29620192073c0e300da0f9c00c80e7023e04640d480ab01fa047408688850bc204941cd410d8cae01b4078856d073600cca5a80d481fb038c03683e70032039c08f8119021202ac078872301fa15b42b792e31f0a52d424288bf037d03f60d481a100da221494685e081db3a141098f7a81cf042407e801901c601b41f38109015603c4073917d1d521224a1e872f073652e466f81f501d9039e1cd8019021a11f4071806d07ce02ac0f280f12972056c068813708be12dc25e811305fa0afc1b1836101cd044e03683e70ada07e4332410d81c601b400c8109015603c429f848718e650f41cd94b92bfa080a084c06d01560cc406a4019803202aa074c1b503d20e5200cc0e300da0f9c0ad806d003202d4250401981d203c40ad80e3003201b4198850301db28cc35d892f03ce26a459c80a525ca2cc2074c0e300da539400c815b03ca061c198850307f1038e03680d501c6079438385dd0baa1c4403683292b8a03449bc840b135d038e021806d01670ccc06a401983ca01b406880d500324b0c1998042803301b406881e5003202ca067c99d24e626ca00cc019019e15bc07140cf80da0f9c9fd80cf0bc1038e03681e50032034496180d506620a041e3860f05d9033e2d8814e819b01b4607856f03de21a42f040b3a586010a00cc1e509e201b4a7280cf01a24b0ca93400b819a276c088806d0b7214a491d887b0f52002c036808923da4a8c35a8ad2801748ec06689db022217040058019163e0c9405940cd85020332055c0ab008601b40c88383019f1284036810c819b02ac03680432aa20642060c0c1271502661b180be8087010c03680990cc2183a04cc0ab013201b4a7280f10086033c08181ad07ce0d0c1b080cd2632065c024c04916a50336036809907ce513c07880cf0206049c06640cf80da010c06789a30c1d033e04c806d019a179402180ab091e033c03685c10c1e058c02d92fb185e028a067c0cd013201b42f280430156123c30781631466126c97d842b16062ad445e8b0c819b01b40218a770171026604c94c502b50266021808780da183a021c08700da069404380430e2202740368009039602ac24785c10211010e0218443010e03c49678cf9005a038c04c87110df61c1c03680cf0baa1b2439b860b0c6603340bd800901e203a47af8f991f263ca42b38d41102a) (ReplayFast.packedGroup 6 0x2ebc01484ab01ea0074011839b10ee0d8c1b0848f003e3b944e8833306620c9401f81530112019c0029343000d00c6118807d247a01a4127806d00620d8c04e820e806f0afc031401f846e0a7c2d480be803700740148363003e00ec0118239003a00841cd801b266e30240ef881100260324528401b803e0074198801b006e10041b08325007a016425d85bc807b007c00e8333053e0cc4010839b003600dc200803b004608e428180ab0972020429785771a1d00ee00e876b00364b0400f803700361004013801d18fe006c275808f0f0a059201bc00b004e16c42b78146803f006c01b87b5003e0114173865d0f6a011400f828b000204bc437401f8076002c00d803d0036007c01d801d02060ccc055403d82fa100201dc7b50076011400e8c7f27564774a2080010b9e01344ef84c503120a04168403b806e006a00fc01b003e00de00b801c803f00743da8db703922e948ee925700020e5a00dc01b175e00dc00f803d0f6a0114000803b28765104013820b011a286c1dd8b4c80772ebc00e835f007a197201bc01f003600f43da867d03e20184022401f803a05b400f835f0736014432a401f803e007463f801b01f6008c11c803d0f6a062c1058c7f01f60c6200fcbaf003700ec011823704720074023801b03be078c2a4854b06c20d8c1998325003e2f840d8809505b6111a00fc03d02d2013c50a808d1d59006e0078023047200741af8363032600ec00e836300420d7c0118239008e0d84008800f046e00f43da801f004e00dc14f81dd003601242f8918f06e20bcc91a4049804600440078237226607f42a785511c960f0200dc013002207a42da81b10b0e006a01bc0130022008c00e87b503c202641a0854b0c6d007e010839b006e12840248333071a14240b4801e809330241c29390808f00ec010839b003a073401184ab06620d8c0f08c0903be4e442a5881100220e141e183cf094100ee00e87b5007600f41b18361009a01140c4869b05ce008c11c823701c2011c1408331066628d4408925d007a06248999229157236ac2bd8169009e069c7144047808a0b9c4e880c9042100ee3da803d008a0b9c015803d0f6a01341458045052600ea022c413003900f60058027033100ee6ce87b50532013416889de806b02d4250402f88621d1c271808b114e2324959402d85821a3c08187af060e151401e4027805a009c07d8a150c7a00bc0b48008805f023c24780b30c7a10c405c80a509361d3407980a10d220bd405d80a2805b4cb400e402b8042000401581eb00f500ae012800100560cbc016869d0d42514c86b402d865e00b434d9453219d00b61979453219500ae000807a804b00b4015819d00020084032802f00be514c012402f850201bc00e836306c205ec6e0402d805a00ac1128e70805b023c30a806b0057008470c802100be00940ce803d000201947b4802f0ac60dbc16381b5026e00ac0168f6704463cc414088150eea007403b81d91e4615f48ee818d0b22125c02a402d9b82050c14083df292900ae00080650042017c01282f7033a00f40178f690ac60dbc40c8873058e00d47b5802b1eca2bb437480bd0af100ae02f8025026e0b1c01e8563005e0dbc409884d1032227c7b5803b1ec2457440e802d008a3334015845e808b3d847b58c1b007a190c22882bf1e860114539402d805a3d8201dc677092a223201ac00100ca008402f802505ee04dc0ce803d005e3da42b1836f102621348ae87e7058e3d9c01a803b1ec2011c7a18c7117aa125416087931ebe03ac79140478252088c798403b99ce00ac8ac4035807a3da42b18f650446352c79880d702523d0a016c45b125600ae251803b1eb9008652c93a10002008400e91dd004600d48d9806503ee1aec02f82b3069a0c849bc8333053e03fc04785c90199008600093a100f500666e0828f0515005e00583f52755000601580730002005c8d98401050201cc010811914b2012c01a802d02aa0004247805f0092011c029910700320b42029c4cf011e017c2e48a3100a6029a023c0470001014e04787530f660224371895f023a28aa024c08f211a17240538a23146e025c0f684f71461005e010807302aa4f9c010811900e6055400083c71b6e01dc1fd83a5002e4874a4881cf0d1e201a023c1d509d604dc0744021805607240da849f146a01cc0aa800108020e944f284f70a9650fc25880751b8100060aa807300420104047849f008e1ec4072800101520212023c021008e00ae05480228043055408c800903b60e44247802326f2008403f80b52756017c0298a1b01861b8c509402181060e440119379036a01cc004802102d20f3c1df86a28043008c9bc81b500e60024284946b039a0cc41ca802b1b6e0124069816f1cbe09749b38cd9004251a2024cdb7078e397c43b4017805a00242e3866f061e045a00acb530092005400b81e8817b125c27440b7819e06ba006d165004500060068000816b003405a408f801a28ca043c00d034901fe006826880db00340a5404b801a012a033c00d010d01560068a7e80a700345c5404f801a1482023c00d02750106006812c8063003411f402b801a036a014c00d01b9009e8ee801c80470034068401d801a035200dc2db27710036006875b00620482006c04106be01041248adf00820924006806d07f633dc3b48109081e))) (q (ReplayFast.packedGroup 5 0x29140878329003627ec0e48a25068e04fc12d400d8b92008c04f8089005e1fd43cb8a1b02ce28f2003c023036e001c04785c9014e022401787f50f2e288c51792c31429001e0138a36800300044b040058002258424d849d0002001c0118005146a023c00c81bd13ce28dc199802c800b00141af889c800f126c518400186620c9c000915704de0d8c0e6813d13a20d7c043800d0b76026c0008327243a001c0be83d707fa2852006c327066200048ab8363039a0d7c10d8105027a274400281431792480424e86a726c2041a000c33113a20c9c1af8007003e008c00d8001006212ac0f081df0a92152c2a6800f0022004c13e800d002e0e5cabe8b53028100c60118001045a007c19889d1000e001420980af009a36ac149829105161f8402b817d1572082c4ef808d02b90036003800d02620a1c6ff8ed304463baa00fc023064e0d7c19880070036000499b801f007a07246db401f800e197200dc0052b21006638e81c8802f001ca3a4015800e09840c4400d85260fc2003c00b004e039c0cc8065000200740ea93ab09d6001c0218015072d001e00580270332007400b800c800b0074002803f03aa00643238027000e039c102801f0036008c11b916500860cc401881fd012a003c0808cde8063001401f80070036009c0cc802322ca010c19883250032191c032805d00e208dc11c81d50ed60974102801f018200c407082a1244600dc39782db03624c440ab4037804e0b840d981a126be13ac263403183e600dc08983cd03664d7c01c8862800f097400f80450032001400e8c7f000d0066002803b003a31fc01f80190062011c00f8189008a28d400080908077007c01f80190062011c01d865c808f011c03280f90009011e00d8023000a009c0cc916500860a041e3803f003200c400f8e2b182203b2018c01f000a009c1188031049e31fc10b89d10cd219e201fc01f05ce03c40118231008900f615d802718fe19a200cc01900770014013801b04ba00ec01e81988077007c002804d057600ec063839a8033007c00c8031007e013431c82a32632001400e802303aa08e411b83cd030500fe00280270332006c01ec0b707f100c60028027042e0c440a894de8033001400f8037004e00c41408519003100ee013849f0cd10066018801f04ba00641458285008900c600f803713a200741988169003a006c018807107f500c6011823900360e6c018809307f500c600d83f8803f007c0028021003602b402e8396803300640e8806e803f00841cd4005800a006c00583fa800f057c0c44005800e209400d8004800f006c0188005800a02b40a040058016006c6db80090042) (q (ReplayFast.packedGroup 3 0xe00480030016001c02d400380160034007809f01be023c0de85c90046072438e92c30142000c2498144801f002c003400d80160104003808f037a027a005c01d00024772004c0b3003a0cd407d85450206271c16a40078012001c0dc808f001a2912004c0090866023a004c0890011001e00e800701120564005835f00560ccc4e88021006644fc33c400b80020e6a003c0010cfa00a400e800107360094044800b016203ec194833306c2001c03c89d102b2142c07b8cd7050637fa003c00110de005451a400586620d7c0e989d080030074000851d000a00d2000c08f0002001c0118005013e28ec088800d0112) (ReplayFast.packedGroup 0 0x2c518800312c200740008005016a28d2002c4970009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39591 : (runProg 6 (evenMask 217) (s39591,get4 s39591 0) p39591).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 39] [30] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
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
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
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
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h42 h70 h76 h84 h86 h88 h94 h98 h104 h106 h116
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4225 u20 20) u42 42) u84 84) u106 106)
  have u81 := (R (R (R (R Z4226 u20 20) u42 42) u84 84) u106 106)
  have u33 := (R (R (R (R Z4227 u20 20) u42 42) u84 84) u106 106)
  have u97 := (R (R (R (R Z4228 u20 20) u42 42) u84 84) u106 106)
  have u12 := (R (R (R (R (R Z4930 u20 20) u42 42) u76 76) u84 84) u106 106)
  have u22 := (R (R (R (R (R Z5201 u20 20) u42 42) u84 84) u86 86) u106 106)
  have u100 := (R (R (R (R (R Z5270 u20 20) u36 36) u42 42) u84 84) u106 106)
  have good : Claims4 f s39591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,(R Z7431 u116 116),(R u1 Z3 1)⟩,⟨Z1023,(R (R Z5259 u20 20) u84 84),Z1023,Z1023⟩,⟨(R (R (R Z1976 u70 70) u98 98) u104 104),Z6155,(R (R (R Z1976 u70 70) u98 98) u104 104),(R (R (R Z1976 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6889 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3762,Z7665,(R u65 Z239 65)⟩,⟨Z1288,Z5583,Z1288,Z1288⟩,⟨Z2231,(R Z6311 u98 98),Z2231,Z2231⟩,⟨(R u127 Z3051 127),(R (R (R Z6998 u70 70) u98 98) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4782 u20 20) u84 84),(R Z7826 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5816,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2396 u106 106),(R (R Z6543 u98 98) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3215,(R (R Z7130 u98 98) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z726 15),Z5144,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1789 u33 33) u36 36),Z6008,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u113 Z2632 113),Z6683,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3351,Z7261,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7479,(R u1 Z37 1)⟩,⟨(R u22 Z1083 22),(R (R Z5284 u20 20) u84 84),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2032,(R Z6194 u98 98),Z2032,Z2032⟩,⟨(R u88 Z2900 88),(R (R Z6910 u70 70) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,Z7681,(R u79 Z331 79)⟩,⟨(R u94 Z1320 94),Z5702,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6404,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3091,(R (R Z7021 u70 70) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4852 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1493,(R (R Z5840 u42 42) u106 106),Z1493,Z1493⟩,⟨Z2468,(R Z6568 u98 98),Z2468,Z2468⟩,⟨(R u63 Z3244 63),Z7175,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5172 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1885,(R Z6039 u70 70),Z1885,Z1885⟩,⟨(R u49 Z2706 49),(R Z6716 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3432,Z7285,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,Z7577,(R u1 Z91 1)⟩,⟨Z1171,(R (R Z5307 u20 20) u84 84),Z1171,Z1171⟩,⟨Z2083,Z6220,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6931 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3868,(R (R (R Z7751 u98 98) u104 104) u116 116),(R Z374 u24 24)⟩,⟨Z1341,(R (R Z5732 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2340,(R Z6455 u98 98),Z2340,Z2340⟩,⟨Z3124,Z7045,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4884 u42 42) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z5865,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2514 49),(R Z6604 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z7201,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z5218 u20 20) u84 84),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1920 u97 97),(R (R Z6076 u70 70) u104 104),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2753,Z6762,Z2753,Z2753⟩,⟨Z3489,(R Z7333 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3726,(R (R Z7645 u98 98) u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1256 u17 17),(R (R Z5535 u42 42) u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2135 u97 97),Z6260,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3006,(R Z6970 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z437 65),Z4760,(R Z7780 u104 104),(R u65 Z437 65)⟩,⟨Z1390,Z5795,Z1390,Z1390⟩,⟨Z2364,Z6475,Z2364,Z2364⟩,⟨Z3182,(R Z7097 u98 98),Z3182,Z3182⟩⟩,⟨⟨Z682,(R (R (R (R Z5066 u20 20) u42 42) u84 84) u106 106),Z682,Z682⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5956 u70 70),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2546 49),(R Z6640 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3295 127),Z7232,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R (R Z5236 u20 20) u84 84),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,⟨Z1937,Z6108,Z1937,Z1937⟩,⟨(R Z2801 u86 86),Z6824,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3536,(R Z7381 u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R (R Z7446 u98 98) u104 104),(R u1 Z9 1)⟩,⟨(R u22 Z1032 22),(R (R Z5263 u20 20) u84 84),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1989,Z6164,Z1989,Z1989⟩,⟨(R u127 Z2852 127),(R Z6896 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u22 Z261 22),Z3771,(R Z7669 u104 104),(R u22 Z261 22)⟩,⟨Z1296,Z5617,Z1296,Z1296⟩,⟨Z2238,(R Z6324 u104 104),Z2238,Z2238⟩,⟨(R u127 Z3062 127),(R (R Z7006 u70 70) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4818,(R (R Z7831 u104 104) u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5820 u42 42) u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2400 u106 106),(R Z6551 u98 98),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u94 Z3219 94),Z7144,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5158 u42 42) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1799 100),Z6016,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2636 113),(R Z6692 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3359,(R Z7265 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R Z7486 u116 116),(R u1 Z41 1)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R Z5290 u20 20) u84 84),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨Z2039,Z6200,Z2039,Z2039⟩,⟨(R u49 Z2921 49),(R Z6915 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3832,(R Z7686 u116 116),(R u79 Z341 79)⟩,⟨Z1324,(R (R Z5718 u42 42) u106 106),Z1324,Z1324⟩,⟨Z2303,Z6416,Z2303,Z2303⟩,⟨Z3101,(R Z7029 u70 70),Z3101,Z3101⟩⟩,⟨⟨(R u12 Z577 12),Z4858,(R u12 Z577 12),(R u12 Z577 12)⟩,⟨(R u94 Z1530 94),(R (R Z5844 u42 42) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2477,(R Z6576 u104 104),Z2477,Z2477⟩,⟨(R u127 Z3250 127),(R Z7181 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5176 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u33 33),(R Z6050 u70 70),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2717 49),(R Z6727 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3452,(R Z7290 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3694,Z7597,(R u1 Z103 1)⟩,⟨(R u88 Z1217 88),(R (R Z5311 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R (R Z2105 u33 33) u42 42),Z6225,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨Z2976,(R (R Z6939 u70 70) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R Z379 u24 24),Z3878,(R Z7759 u98 98),(R Z379 u24 24)⟩,⟨Z1369,(R (R Z5736 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2344,Z6460,Z2344,Z2344⟩,⟨(R u63 Z3140 63),Z7051,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4898,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5871,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6616,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z7219,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z5223 u20 20) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1925,(R Z6084 u70 70),Z1925,Z1925⟩,⟨(R u22 Z2768 22),Z6778,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3498,Z7338,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z194,Z3735,(R (R Z7649 u98 98) u116 116),Z194⟩,⟨Z1262,(R (R Z5559 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2204,Z6276,Z2204,Z2204⟩,⟨(R Z3014 u106 106),(R (R Z6975 u70 70) u104 104),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4767,(R Z7794 u116 116),(R u65 Z447 65)⟩,⟨(R u12 Z1397 12),(R (R Z5799 u42 42) u106 106),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R Z2374 u42 42),(R Z6482 u116 116),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3194,(R Z7104 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5070 u20 20) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u42 42),Z5972,(R (R (R Z1733 u33 33) u36 36) u42 42),(R (R (R Z1733 u33 33) u36 36) u42 42)⟩,⟨(R u49 Z2550 49),(R Z6647 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3299 127),Z7236,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z917,(R (R Z5241 u20 20) u84 84),Z917,Z917⟩,⟨Z1941,Z6121,Z1941,Z1941⟩,⟨(R Z2805 u86 86),Z6828,(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3555,Z7411,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,(R Z7454 u104 104),(R u65 Z20 65)⟩,⟨Z1064,(R (R Z5267 u20 20) u84 84),Z1064,Z1064⟩,⟨Z2015,Z6170,Z2015,Z2015⟩,⟨Z2865,(R Z6900 u70 70),Z2865,Z2865⟩⟩,⟨⟨Z269,Z3794,Z7673,Z269⟩,⟨Z1303,(R (R Z5632 u42 42) u106 106),Z1303,Z1303⟩,⟨Z2248,Z6336,Z2248,Z2248⟩,⟨Z3073,(R Z7012 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z524 15),Z4825,Z7844,(R u15 Z524 15)⟩,⟨(R u94 Z1478 94),Z5824,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6558 u98 98) u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3223 94),(R (R Z7155 u104 104) u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z738 15),Z5163,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1853 100),Z6027,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2668 u36 36),(R Z6703 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3392,(R Z7273 u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,Z7569,(R u1 Z45 1)⟩,⟨(R u88 Z1156 88),(R (R (R (R Z5294 u20 20) u42 42) u84 84) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2046,(R Z6207 u104 104),Z2046,Z2046⟩,⟨(R u49 Z2932 49),(R (R Z6922 u70 70) u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3848,(R (R Z7741 u98 98) u104 104),Z349⟩,⟨Z1328,Z5723,Z1328,Z1328⟩,⟨Z2319,Z6432,Z2319,Z2319⟩,⟨Z3113,(R (R Z7035 u70 70) u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u12 Z582 12),Z4873,(R u12 Z582 12),(R u12 Z582 12)⟩,⟨(R u94 Z1538 94),(R (R Z5848 u42 42) u106 106),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2493,Z6588,Z2493,Z2493⟩,⟨(R u127 Z3254 127),Z7190,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),Z5188,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1901,(R (R Z6062 u70 70) u98 98),Z1901,Z1901⟩,⟨(R u113 Z2732 113),Z6736,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3458,(R Z7297 u98 98),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3701,(R Z7616 u104 104),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5457 u42 42) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2121,Z6234,Z2121,Z2121⟩,⟨(R Z2989 u42 42),(R Z6945 u70 70),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z406,Z3882,(R (R Z7763 u98 98) u116 116),Z406⟩,⟨Z1376,Z5749,Z1376,Z1376⟩,⟨Z2350,(R Z6465 u104 104),Z2350,Z2350⟩,⟨(R u127 Z3154 127),Z7067,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4903,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5886,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z6624,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),Z7223,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R (R Z5228 u20 20) u42 42) u84 84) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1929,(R (R Z6091 u70 70) u116 116),Z1929,Z1929⟩,⟨Z2781,Z6806,Z2781,Z2781⟩,⟨Z3506,Z7342,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3745,(R Z7653 u104 104),(R u1 Z201 1)⟩,⟨Z1273,(R (R Z5566 u42 42) u106 106),Z1273,Z1273⟩,⟨Z2217,Z6286,Z2217,Z2217⟩,⟨Z3018,(R (R Z6979 u70 70) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z455,(R (R Z4772 u20 20) u84 84),(R Z7801 u104 104),Z455⟩,⟨(R u12 Z1406 12),Z5803,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2382,Z6490,Z2382,Z2382⟩,⟨(R Z3201 u30 30),Z7109,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z703 94),Z5111,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1737 u33 33) u42 42),Z5984,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u113 Z2576 113),Z6660,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3318,(R (R Z7250 u98 98) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R (R Z5246 u20 20) u84 84),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1948,Z6136,Z1948,Z1948⟩,⟨(R u63 Z2814 63),(R Z6847 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3561,Z7421,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R (R Z7471 u104 104) u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5280 u20 20) u84 84),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2025 u104 104),Z6184,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6905 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z315 15),Z3811,Z7677,(R u15 Z315 15)⟩,⟨Z1316,Z5660,Z1316,Z1316⟩,⟨(R (R Z2263 u36 36) u42 42),Z6344,(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨Z3085,(R (R Z7017 u70 70) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z551 79),Z4840,Z7848,(R u79 Z551 79)⟩,⟨(R u94 Z1482 94),Z5834,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6562 u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z7166,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z743 79),Z5168,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6034 u70 70),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6711,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3412,(R Z7277 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3677,Z7573,(R (R Z87 u70 70) u98 98)⟩,⟨(R u88 Z1162 88),(R (R Z5298 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2053 u36 36),Z6215,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u113 Z2947 113),(R Z6927 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z364,Z3861,(R Z7746 u98 98),Z364⟩,⟨(R u94 Z1332 94),Z5728,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2329,Z6444,Z2329,Z2329⟩,⟨Z3120,Z7040,Z3120,Z3120⟩⟩,⟨⟨(R u12 Z589 12),Z4879,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R (R Z5852 u42 42) u106 106),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R Z2504 u104 104),Z6596,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),Z7197,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5210 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R Z6068 u70 70),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z6751,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3464,Z7305,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3716,(R Z7631 u116 116),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5510,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z6248,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨Z2995,(R Z6966 u70 70),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z415 1),Z3886,(R Z7768 u98 98),(R u1 Z415 1)⟩,⟨Z1383,Z5791,Z1383,Z1383⟩,⟨Z2357,Z6470,Z2357,Z2357⟩,⟨(R u127 Z3165 127),(R Z7079 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,(R (R Z5061 u20 20) u84 84),Z671,Z671⟩,⟨(R (R Z1628 u24 24) u30 30),Z5922,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2542 49),(R Z6635 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),(R Z7228 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z864,(R (R Z5232 u20 20) u84 84),Z864,Z864⟩,⟨Z1933,(R Z6099 u70 70),Z1933,Z1933⟩,⟨Z2791,Z6820,Z2791,Z2791⟩,⟨Z3528,(R Z7363 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3758,Z7659,(R u65 Z232 65)⟩,⟨(R Z1283 u81 81),(R (R Z5571 u42 42) u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2224,Z6300,Z2224,Z2224⟩,⟨(R u63 Z3037 63),(R (R Z6993 u70 70) u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z484 u42 42),(R (R (R (R Z4777 u20 20) u42 42) u84 84) u106 106),Z7817,(R Z484 u42 42)⟩,⟨Z1421,Z5811,Z1421,Z1421⟩,⟨Z2389,(R Z6536 u98 98),Z2389,Z2389⟩,⟨Z3211,Z7114,Z3211,Z3211⟩⟩,⟨⟨Z710,Z5125,Z710,Z710⟩,⟨Z1785,Z5999,Z1785,Z1785⟩,⟨(R u49 Z2596 49),Z6668,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R Z7255 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R Z5253 u20 20) u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z6147,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6882 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3591,Z7426,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z7432,(R u1 Z4 1)⟩,⟨(R u22 Z1025 22),(R (R Z5260 u20 20) u84 84),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1977,Z6156,Z1977,Z1977⟩,⟨(R u127 Z2847 127),(R (R Z6891 u70 70) u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z244 u70 70),Z3763,Z7666,(R Z244 u70 70)⟩,⟨Z1290,Z5600,Z1290,Z1290⟩,⟨Z2235,(R Z6312 u98 98),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R (R Z6999 u70 70) u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4783 u20 20) u84 84),(R (R Z7827 u104 104) u116 116),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1442 u84 84),(R (R Z5817 u42 42) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2397 u106 106),(R (R Z6544 u98 98) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3216 94),(R Z7135 u98 98),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z727 15),Z5145,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u100 Z1796 100),Z6011,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2633 113),Z6684,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3352,(R Z7262 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7481,(R u1 Z38 1)⟩,⟨(R u22 Z1086 22),(R (R (R (R Z5285 u20 20) u42 42) u84 84) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2033,(R Z6195 u98 98),Z2033,Z2033⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6912 u70 70),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3829,(R Z7682 u116 116),(R u79 Z334 79)⟩,⟨(R u94 Z1321 94),Z5704,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2295,(R Z6410 u98 98),Z2295,Z2295⟩,⟨Z3094,(R (R Z7024 u70 70) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R u12 Z567 12),Z4854,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1499,(R (R Z5841 u42 42) u106 106),Z1499,Z1499⟩,⟨Z2469,Z6571,Z2469,Z2469⟩,⟨(R u63 Z3247 63),Z7176,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5173 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1886,(R Z6040 u70 70),Z1886,Z1886⟩,⟨(R u49 Z2707 49),(R Z6719 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3434,Z7286,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R (R Z7590 u98 98) u104 104),(R u1 Z92 1)⟩,⟨Z1174,(R (R Z5308 u20 20) u84 84),Z1174,Z1174⟩,⟨Z2095,(R Z6222 u116 116),Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6934 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3873,(R (R Z7752 u98 98) u104 104),(R Z376 u24 24)⟩,⟨Z1343,(R (R Z5733 u42 42) u106 106),Z1343,Z1343⟩,⟨Z2341,(R Z6456 u98 98),Z2341,Z2341⟩,⟨(R u63 Z3127 63),(R Z7046 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4885 u42 42) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z5868,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u49 Z2515 49),Z6608,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7215,Z3264,Z3264⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z5219 u20 20) u84 84),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1922 u97 97),(R Z6079 u70 70),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u22 Z2757 22),Z6763,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3493,Z7334,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3727,(R Z7646 u98 98),(R u100 Z174 100)⟩,⟨(R Z1257 u17 17),Z5538,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2189,Z6264,Z2189,Z2189⟩,⟨Z3009,(R (R Z6972 u70 70) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4761 u42 42) u106 106),(R Z7781 u104 104),(R u65 Z440 65)⟩,⟨Z1392,(R (R Z5796 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2368,Z6476,Z2368,Z2368⟩,⟨Z3183,Z7098,Z3183,Z3183⟩⟩,⟨⟨Z686,(R (R Z5067 u20 20) u84 84),Z686,Z686⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5960,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2547 49),(R (R Z6643 u104 104) u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3296 127),Z7233,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R (R Z5238 u20 20) u84 84),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,⟨Z1938,Z6111,Z1938,Z1938⟩,⟨(R Z2802 u86 86),Z6825,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3538,(R Z7382 u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3617,(R (R Z7450 u98 98) u116 116),(R u1 Z12 1)⟩,⟨Z1039,(R (R Z5264 u20 20) u84 84),Z1039,Z1039⟩,⟨Z2001,Z6166,Z2001,Z2001⟩,⟨Z2855,(R Z6897 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z262,Z3773,(R (R Z7670 u104 104) u116 116),Z262⟩,⟨Z1297,Z5621,Z1297,Z1297⟩,⟨Z2240,Z6328,Z2240,Z2240⟩,⟨(R u127 Z3063 127),(R Z7007 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R (R Z4819 u42 42) u106 106),(R Z7832 u104 104),Z512⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5821 u42 42) u106 106),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2401,(R Z6552 u98 98),Z2401,Z2401⟩,⟨Z3220,Z7151,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),Z5159,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1800 100),(R Z6019 u116 116),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2645 u116 116),Z6695,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3375,(R Z7269 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R Z7487 u116 116),(R u1 Z42 1)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R Z5291 u20 20) u84 84),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨Z2040,Z6203,Z2040,Z2040⟩,⟨(R u49 Z2927 49),(R Z6916 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7687,(R u79 Z343 79)⟩,⟨(R u94 Z1325 94),Z5720,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2304,Z6420,Z2304,Z2304⟩,⟨Z3107,(R Z7030 u70 70),Z3107,Z3107⟩⟩,⟨⟨(R u12 Z579 12),Z4868,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u94 Z1532 94),(R (R Z5845 u42 42) u106 106),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2478,Z6580,Z2478,Z2478⟩,⟨(R u127 Z3251 127),Z7186,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5177 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1896 u33 33),(R Z6052 u70 70),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2719 49),(R Z6729 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3454,(R Z7291 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3696,Z7604,(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R (R Z5312 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R (R Z2107 u33 33) u42 42),Z6228,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z2978,(R Z6941 u70 70),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z385 88),Z3879,(R (R Z7760 u98 98) u116 116),(R u88 Z385 88)⟩,⟨Z1370,(R (R Z5737 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2345,Z6462,Z2345,Z2345⟩,⟨(R u127 Z3151 127),Z7052,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4899,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5872,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6619 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z7220 u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5224 u20 20) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1926,(R Z6087 u70 70),Z1926,Z1926⟩,⟨(R u22 Z2769 22),Z6781,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3500,Z7339,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3737,(R Z7650 u98 98),(R u1 Z195 1)⟩,⟨Z1264,Z5562,Z1264,Z1264⟩,⟨Z2210,Z6280,Z2210,Z2210⟩,⟨(R Z3015 u106 106),(R Z6976 u70 70),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4769 u20 20) u84 84),Z7796,(R u65 Z449 65)⟩,⟨Z1398,(R (R Z5800 u42 42) u106 106),Z1398,Z1398⟩,⟨Z2376,(R Z6484 u116 116),Z2376,Z2376⟩,⟨Z3198,Z7105,Z3198,Z3198⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z5071 u20 20) u84 84),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u42 42),Z5980,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z1734 u33 33) u36 36) u42 42)⟩,⟨(R u49 Z2551 49),(R Z6651 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3300 127),Z7237,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z937,(R (R Z5243 u20 20) u84 84),Z937,Z937⟩,⟨Z1942,Z6124,Z1942,Z1942⟩,⟨Z2806,(R (R Z6841 u98 98) u104 104),Z2806,Z2806⟩,⟨Z3557,(R Z7413 u98 98),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7458 u116 116),(R u65 Z21 65)⟩,⟨Z1065,(R (R Z5277 u20 20) u84 84),Z1065,Z1065⟩,⟨Z2016,Z6172,Z2016,Z2016⟩,⟨Z2870,(R Z6901 u70 70),Z2870,Z2870⟩⟩,⟨⟨Z300,Z3795,Z7674,Z300⟩,⟨Z1304,(R (R Z5634 u42 42) u106 106),Z1304,Z1304⟩,⟨(R u12 Z2249 12),(R Z6338 u116 116),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3080,(R (R Z7013 u70 70) u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z525 15),Z4827,Z7845,(R u15 Z525 15)⟩,⟨(R u94 Z1479 94),Z5828,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6559 u98 98) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3224,(R Z7156 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z739 15),Z5164,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),Z6028,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,⟨(R Z2669 u20 20),(R Z6704 u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3395,(R Z7274 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3668,Z7570,(R u65 Z63 65)⟩,⟨(R u88 Z1158 88),(R (R (R (R Z5295 u20 20) u42 42) u84 84) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2050,(R Z6208 u104 104),Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R Z6923 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3849,(R Z7743 u98 98),Z353⟩,⟨Z1329,Z5724,Z1329,Z1329⟩,⟨Z2326,Z6436,Z2326,Z2326⟩,⟨Z3116,(R Z7036 u70 70),Z3116,Z3116⟩⟩,⟨⟨(R u12 Z585 12),Z4874,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u94 Z1539 94),(R (R Z5849 u42 42) u106 106),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R Z2501 u104 104),(R Z6591 u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3255 127),(R Z7192 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),Z5190,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1905,(R (R Z6063 u70 70) u98 98),Z1905,Z1905⟩,⟨(R u113 Z2733 113),(R Z6741 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,Z7298,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3703,(R Z7617 u104 104),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5462,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2122,Z6242,Z2122,Z2122⟩,⟨(R Z2990 u42 42),(R Z6959 u70 70),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R Z7764 u98 98),(R u1 Z408 1)⟩,⟨Z1377,Z5750,Z1377,Z1377⟩,⟨Z2351,(R Z6466 u104 104),Z2351,Z2351⟩,⟨(R u127 Z3162 127),Z7069,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5058 u20 20) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5914 u98 98),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6628,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3272 63),(R Z7224 u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5229 u20 20) u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,(R (R Z6092 u70 70) u116 116),Z1930,Z1930⟩,⟨Z2782,(R Z6811 u104 104),Z2782,Z2782⟩,⟨Z3517,(R (R Z7355 u98 98) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3746,Z7655,(R u1 Z206 1)⟩,⟨Z1274,(R (R Z5567 u42 42) u106 106),Z1274,Z1274⟩,⟨Z2218,Z6288,Z2218,Z2218⟩,⟨(R u63 Z3024 63),(R Z6980 u70 70),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z459,(R (R Z4773 u20 20) u84 84),Z7810,Z459⟩,⟨Z1407,Z5805,Z1407,Z1407⟩,⟨Z2383,Z6491,Z2383,Z2383⟩,⟨(R Z3203 u30 30),Z7110,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z704,Z5112,Z704,Z704⟩,⟨Z1765,(R Z5991 u98 98),Z1765,Z1765⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6663 u116 116),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3319,(R Z7251 u98 98),Z3319,Z3319⟩⟩,⟨⟨Z960,(R (R Z5249 u20 20) u84 84),Z960,Z960⟩,⟨Z1949,Z6140,Z1949,Z1949⟩,⟨(R u63 Z2815 63),(R Z6865 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3575,Z7422,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3639,(R Z7472 u104 104),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5281 u20 20) u84 84),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R Z2027 u104 104),Z6185,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2883 u24 24),(R (R Z6907 u70 70) u98 98),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,Z7678,(R u15 Z318 15)⟩,⟨Z1317,Z5661,Z1317,Z1317⟩,⟨(R u100 Z2273 100),Z6346,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3086,(R (R Z7018 u70 70) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z555 79),Z4847,(R Z7850 u116 116),(R u79 Z555 79)⟩,⟨(R u94 Z1483 94),Z5835,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6563 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7171 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z744 79),Z5169,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R Z6035 u70 70),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6712,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3417,(R Z7280 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z7574,Z88⟩,⟨(R u88 Z1165 88),(R (R Z5299 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2054,Z6216,Z2054,Z2054⟩,⟨(R u113 Z2952 113),(R Z6928 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z366,Z3863,(R (R Z7748 u98 98) u104 104),Z366⟩,⟨(R u94 Z1333 94),Z5729,(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2330,Z6446,Z2330,Z2330⟩,⟨(R Z3121 u116 116),Z7041,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u12 Z590 12),Z4880,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u94 (R Z1548 u86 86) 94),Z5853,(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2505 u104 104),Z6599,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3259 127),Z7198,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5213 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,(R Z6071 u70 70),Z1913,Z1913⟩,⟨(R u113 Z2744 113),Z6752,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,Z7320,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,Z7632,(R u65 Z129 65)⟩,⟨Z1235,(R (R Z5514 u42 42) u106 106),Z1235,Z1235⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6254 u98 98),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2998,(R Z6967 u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4751 u20 20) u84 84),Z7774,(R u1 Z424 1)⟩,⟨Z1387,Z5792,Z1387,Z1387⟩,⟨Z2358,Z6471,Z2358,Z2358⟩,⟨(R u127 Z3166 127),Z7080,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,(R (R Z5062 u20 20) u84 84),Z676,Z676⟩,⟨(R Z1629 u30 30),Z5930,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2543 49),(R Z6636 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z7229,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z888 u17 17) u20 20),(R (R Z5233 u20 20) u84 84),(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨Z1934,(R Z6100 u70 70),Z1934,Z1934⟩,⟨Z2793,Z6821,Z2793,Z2793⟩,⟨Z3530,Z7368,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R Z7660 u104 104),(R u65 Z233 65)⟩,⟨(R Z1285 u81 81),Z5573,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2225,Z6302,Z2225,Z2225⟩,⟨(R u127 Z3045 127),(R (R (R Z6994 u70 70) u98 98) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z491,(R (R Z4779 u20 20) u84 84),(R Z7823 u104 104),Z491⟩,⟨Z1424,Z5812,Z1424,Z1424⟩,⟨Z2390,(R Z6538 u98 98),Z2390,Z2390⟩,⟨(R u94 Z3212 94),(R Z7115 u116 116),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u94 Z713 94),Z5139,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R (R Z1786 u33 33) u36 36),Z6000,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2597 49),Z6672,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R Z7256 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R Z5254 u20 20) u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R (R (R Z1973 u70 70) u98 98) u104 104),Z6148,(R (R (R Z1973 u70 70) u98 98) u104 104),(R (R (R Z1973 u70 70) u98 98) u104 104)⟩,⟨(R u127 Z2837 127),(R Z6884 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3593,(R Z7427 u104 104),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7433,(R u1 Z5 1)⟩,⟨(R u22 Z1026 22),(R (R (R (R Z5261 u20 20) u42 42) u84 84) u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1978,(R Z6159 u116 116),Z1978,Z1978⟩,⟨(R u127 Z2849 127),(R Z6893 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u22 Z250 22),Z3764,(R Z7667 u104 104),(R u22 Z250 22)⟩,⟨Z1291,(R (R Z5601 u42 42) u106 106),Z1291,Z1291⟩,⟨Z2236,Z6316,Z2236,Z2236⟩,⟨(R u127 Z3057 127),(R (R Z7000 u70 70) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4815,(R Z7828 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1443 u76 76),(R (R Z5818 u42 42) u106 106),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2398,(R Z6547 u98 98),Z2398,Z2398⟩,⟨Z3217,(R Z7136 u98 98),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),Z5146,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1797 100),Z6012,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2634 113),Z6688,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3353,Z7263,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R Z7483 u116 116),(R u1 Z39 1)⟩,⟨(R u22 Z1095 22),(R (R Z5288 u20 20) u84 84),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2034,(R Z6196 u98 98),Z2034,Z2034⟩,⟨Z2912,(R Z6913 u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z3830,Z7684,(R u79 Z335 79)⟩,⟨Z1322,Z5705,Z1322,Z1322⟩,⟨Z2300,(R Z6411 u98 98),Z2300,Z2300⟩,⟨Z3096,(R Z7027 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u12 Z568 12),Z4855,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u94 Z1527 94),(R (R Z5842 u42 42) u106 106),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2475,Z6572,Z2475,Z2475⟩,⟨(R u127 Z3248 127),(R Z7178 u98 98),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5174 u42 42) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1892 u33 33),(R Z6043 u70 70),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2712 49),(R (R Z6721 u70 70) u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3437,(R Z7287 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3691,(R Z7595 u98 98),(R u1 Z100 1)⟩,⟨Z1181,(R (R Z5309 u20 20) u84 84),Z1181,Z1181⟩,⟨Z2096,(R Z6223 u116 116),Z2096,Z2096⟩,⟨Z2961,(R (R Z6936 u70 70) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R Z377 u24 24),Z3874,(R (R Z7753 u98 98) u104 104),(R Z377 u24 24)⟩,⟨Z1364,(R (R Z5734 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2342,Z6458,Z2342,Z2342⟩,⟨(R u63 Z3128 63),Z7048,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4887 u42 42) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5869,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6611,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7217 u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5221 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1923 u97 97),(R Z6080 u70 70),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u22 Z2762 22),Z6767,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3495,Z7335,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3729,(R Z7647 u98 98),(R u100 Z180 100)⟩,⟨(R Z1259 u17 17),(R (R Z5552 u42 42) u106 106),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2191,(R Z6268 u104 104),Z2191,Z2191⟩,⟨(R Z3012 u106 106),(R Z6973 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z441 65),Z4764,Z7790,(R u65 Z441 65)⟩,⟨Z1393,(R (R Z5797 u42 42) u106 106),Z1393,Z1393⟩,⟨(R Z2369 u42 42),Z6478,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3188,(R Z7100 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z689,(R (R Z5068 u20 20) u84 84),Z689,Z689⟩,⟨(R u88 Z1649 88),Z5964,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2548 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3297 127),Z7234,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z914 u81 81) u84 84),(R (R Z5239 u20 20) u84 84),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,⟨Z1939,Z6112,Z1939,Z1939⟩,⟨(R Z2803 u86 86),(R Z6826 u116 116),(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3540,Z7391,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3618,(R Z7451 u98 98),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1049 u17 17),(R (R Z5265 u20 20) u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2002,Z6167,Z2002,Z2002⟩,⟨Z2859,(R (R Z6898 u70 70) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u22 Z263 22),Z3774,(R Z7671 u104 104),(R u22 Z263 22)⟩,⟨Z1298,Z5622,Z1298,Z1298⟩,⟨Z2241,Z6332,Z2241,Z2241⟩,⟨Z3068,(R (R Z7009 u70 70) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4822,Z7842,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1447,(R (R Z5822 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6555 u98 98),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3221 94),(R Z7153 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z734 15),Z5160,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1808,(R Z6020 u116 116),Z1808,Z1808⟩,⟨Z2652,Z6696,Z2652,Z2652⟩,⟨Z3378,Z7270,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z7488,(R u1 Z43 1)⟩,⟨Z1129,(R (R (R (R Z5292 u20 20) u42 42) u84 84) u106 106),Z1129,Z1129⟩,⟨Z2044,Z6204,Z2044,Z2044⟩,⟨(R u49 Z2929 49),(R Z6917 u70 70),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3843,(R (R Z7734 u98 98) u104 104),(R u79 Z344 79)⟩,⟨(R u94 Z1326 94),Z5721,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2313,(R Z6424 u104 104),Z2313,Z2313⟩,⟨Z3109,(R Z7032 u70 70),Z3109,Z3109⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4869 u42 42) u106 106),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u94 Z1533 94),(R (R Z5846 u42 42) u106 106),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2479,Z6584,Z2479,Z2479⟩,⟨(R u127 Z3252 127),Z7187,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),Z5186,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1899,(R Z6054 u70 70),Z1899,Z1899⟩,⟨(R u113 Z2727 113),(R Z6730 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3455,Z7292,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3697,(R Z7613 u104 104),(R u65 Z115 65)⟩,⟨(R u88 Z1228 88),Z5418,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R (R Z2108 u33 33) u42 42),Z6231,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨(R Z2986 u42 42),(R Z6942 u70 70),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u88 Z396 88),Z3880,(R Z7761 u98 98),(R u88 Z396 88)⟩,⟨Z1371,Z5747,Z1371,Z1371⟩,⟨Z2347,Z6463,Z2347,Z2347⟩,⟨(R u127 Z3152 127),Z7056,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4900,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5879 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6620 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z7221,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5226 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1927,(R Z6088 u70 70),Z1927,Z1927⟩,⟨(R u22 Z2773 22),(R Z6786 u104 104),(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3501,(R Z7340 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3739,(R Z7651 u98 98),(R u1 Z199 1)⟩,⟨Z1265,Z5563,Z1265,Z1265⟩,⟨Z2212,(R Z6282 u116 116),Z2212,Z2212⟩,⟨(R Z3016 u106 106),(R Z6977 u70 70),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4770 u20 20) u84 84),(R Z7798 u104 104),(R u65 Z450 65)⟩,⟨(R u12 Z1400 12),(R (R Z5801 u42 42) u106 106),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2377,Z6487,Z2377,Z2377⟩,⟨(R Z3199 u30 30),Z7106,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z5072 u20 20) u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R (R Z1735 u33 33) u36 36),Z5981,(R (R Z1735 u33 33) u36 36),(R (R Z1735 u33 33) u36 36)⟩,⟨(R u113 Z2572 113),(R Z6652 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3316,(R Z7248 u98 98),Z3316,Z3316⟩⟩,⟨⟨(R (R Z939 u17 17) u20 20),(R (R Z5244 u20 20) u84 84),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1943,(R Z6131 u98 98),Z1943,Z1943⟩,⟨(R u63 Z2808 63),(R (R Z6845 u98 98) u116 116),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3559,(R Z7416 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7459,(R u65 Z24 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R (R Z5278 u20 20) u42 42) u84 84) u106 106),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2019,Z6175,Z2019,Z2019⟩,⟨Z2871,(R Z6902 u70 70),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z308 15),Z3799,(R Z7675 u116 116),(R u15 Z308 15)⟩,⟨Z1308,(R (R Z5637 u42 42) u106 106),Z1308,Z1308⟩,⟨(R u12 Z2252 12),(R Z6339 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3082,(R Z7014 u70 70),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z531 15),Z4829,(R Z7846 u116 116),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),Z5832,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6560 u98 98) u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7157 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5165 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),(R Z6030 u70 70),(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6707 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3397,(R (R Z7275 u104 104) u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R Z7571 u104 104),(R u65 Z64 65)⟩,⟨(R u88 Z1159 88),(R (R (R (R Z5296 u20 20) u42 42) u84 84) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2051 u36 36),Z6211,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u113 Z2943 113),(R Z6924 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z354,Z3854,(R Z7744 u98 98),Z354⟩,⟨Z1330,(R (R Z5725 u42 42) u106 106),Z1330,Z1330⟩,⟨Z2327,(R Z6439 u116 116),Z2327,Z2327⟩,⟨(R Z3118 u116 116),Z7037,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u12 Z587 12),Z4875,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u94 Z1542 94),(R (R Z5850 u42 42) u106 106),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R Z2502 u104 104),(R Z6592 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3256 127),Z7193,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z758,(R (R Z5208 u20 20) u84 84),Z758,Z758⟩,⟨Z1906,(R (R Z6064 u70 70) u98 98),Z1906,Z1906⟩,⟨(R u113 Z2738 113),Z6747,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,(R Z7300 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3704,Z7623,(R u65 Z126 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5490 u42 42) u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2125,Z6244,Z2125,Z2125⟩,⟨(R Z2991 u42 42),(R (R Z6961 u70 70) u98 98),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3884,(R (R Z7766 u98 98) u116 116),(R u1 Z411 1)⟩,⟨Z1381,Z5752,Z1381,Z1381⟩,⟨Z2352,(R Z6467 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3163 127),Z7070,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5059 u20 20) u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z5915 u98 98),Z1606,Z1606⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z6631 u104 104),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u63 Z3273 63),Z7225,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5230 u20 20) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1931,(R Z6095 u70 70),Z1931,Z1931⟩,⟨Z2787,Z6817,Z2787,Z2787⟩,⟨Z3521,(R (R Z7359 u98 98) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3747,(R Z7657 u116 116),(R u1 Z207 1)⟩,⟨Z1280,(R (R Z5568 u42 42) u106 106),Z1280,Z1280⟩,⟨Z2219,Z6290,Z2219,Z2219⟩,⟨(R u63 Z3025 63),(R Z6981 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z465,(R (R Z4775 u20 20) u84 84),Z7813,Z465⟩,⟨(R u12 Z1410 12),Z5807,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2384,Z6492,Z2384,Z2384⟩,⟨Z3208,(R Z7111 u104 104),Z3208,Z3208⟩⟩,⟨⟨(R u94 Z707 94),Z5116,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1782,(R Z5992 u98 98),Z1782,Z1782⟩,⟨Z2594,(R Z6664 u116 116),Z2594,Z2594⟩,⟨Z3320,(R Z7253 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z961,(R (R Z5250 u20 20) u84 84),Z961,Z961⟩,⟨Z1958,(R Z6143 u104 104),Z1958,Z1958⟩,⟨(R u63 Z2820 63),(R Z6867 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3578,(R Z7424 u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,(R Z7473 u104 104),Z35⟩,⟨(R Z1075 u81 81),(R (R Z5282 u20 20) u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2028 u104 104),Z6186,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2884 u24 24),(R Z6908 u70 70),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z3816,(R Z7679 u116 116),(R u15 Z320 15)⟩,⟨Z1318,(R (R Z5689 u42 42) u106 106),Z1318,Z1318⟩,⟨(R u100 Z2276 100),Z6348,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3087,(R (R (R Z7019 u70 70) u104 104) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z556 79),Z4850,Z7851,(R u79 Z556 79)⟩,⟨Z1490,(R (R Z5838 u42 42) u106 106),Z1490,Z1490⟩,⟨Z2454,(R Z6564 u98 98),Z2454,Z2454⟩,⟨(R u63 Z3241 63),Z7172,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),Z5170,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z6036 u70 70),Z1871,Z1871⟩,⟨Z2700,(R Z6713 u70 70),Z2700,Z2700⟩,⟨Z3418,Z7283,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R Z7575 u116 116),(R u1 Z89 1)⟩,⟨Z1167,(R (R Z5303 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z2055 u36 36),Z6218,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u113 Z2953 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z368,Z3864,(R (R Z7749 u98 98) u104 104),Z368⟩,⟨Z1334,Z5730,Z1334,Z1334⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨(R Z3122 u116 116),(R Z7043 u98 98),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u12 Z591 12),Z4881,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R u94 Z1549 94),Z5863,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z7199 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5214 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u97 97),(R Z6072 u70 70),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2745 113),(R Z6754 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,(R Z7325 u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3722,(R Z7643 u98 98),(R u65 Z130 65)⟩,⟨Z1236,Z5533,Z1236,Z1236⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z6255 u98 98),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z3002,(R (R Z6968 u70 70) u116 116),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z4754,(R Z7778 u104 104),(R u1 Z426 1)⟩,⟨Z1388,Z5793,Z1388,Z1388⟩,⟨Z2362,Z6472,Z2362,Z2362⟩,⟨Z3175,Z7081,Z3175,Z3175⟩⟩,⟨⟨Z678,(R (R Z5064 u20 20) u84 84),Z678,Z678⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5942 u116 116),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2544 49),(R Z6638 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),Z7230,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z910,(R (R Z5234 u20 20) u84 84),Z910,Z910⟩,⟨Z1935,Z6104,Z1935,Z1935⟩,⟨Z2796,(R Z6822 u104 104),Z2796,Z2796⟩,⟨Z3531,(R Z7379 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3760,Z7662,(R u65 Z237 65)⟩,⟨(R Z1286 u81 81),Z5577,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2229,Z6304,Z2229,Z2229⟩,⟨(R u127 Z3049 127),(R (R Z6996 u70 70) u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z502,(R (R Z4780 u20 20) u84 84),(R (R Z7824 u104 104) u116 116),Z502⟩,⟨Z1427,Z5813,Z1427,Z1427⟩,⟨Z2394,(R Z6539 u98 98),Z2394,Z2394⟩,⟨(R u94 Z3213 94),Z7116,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z716 94),Z5140,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6001 u104 104),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u49 Z2598 49),Z6675,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z7257,Z3327,Z3327⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z5255 u20 20) u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1974 u70 70) u104 104),Z6151,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u127 Z2840 127),(R Z6886 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3594,Z7429,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,(R Z7444 u98 98),(R u1 Z8 1)⟩,⟨(R u22 Z1027 22),(R (R Z5262 u20 20) u84 84),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1983,(R Z6160 u116 116),Z1983,Z1983⟩,⟨(R u127 Z2850 127),(R (R Z6894 u70 70) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u22 Z255 22),Z3765,(R Z7668 u104 104),(R u22 Z255 22)⟩,⟨Z1292,Z5604,Z1292,Z1292⟩,⟨Z2237,(R Z6322 u104 104),Z2237,Z2237⟩,⟨(R u127 Z3061 127),(R (R Z7002 u70 70) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4817,(R (R Z7830 u104 104) u116 116),(R Z510 u106 106)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5819 u42 42) u106 106),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2399 u106 106),(R Z6548 u98 98),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u94 Z3218 94),(R Z7138 u104 104),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z730 15),Z5157,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1798 100),Z6015,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2635 113),(R Z6691 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3357,Z7264,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7484,(R u1 Z40 1)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R Z5289 u20 20) u84 84),(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨Z2038,Z6199,Z2038,Z2038⟩,⟨(R u49 Z2920 49),(R (R Z6914 u70 70) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3831,(R Z7685 u116 116),(R u79 Z340 79)⟩,⟨Z1323,Z5717,Z1323,Z1323⟩,⟨Z2302,(R Z6412 u98 98),Z2302,Z2302⟩,⟨Z3100,(R (R Z7028 u70 70) u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u12 Z576 12),Z4857,(R u12 Z576 12),(R u12 Z576 12)⟩,⟨(R u94 Z1529 94),(R (R Z5843 u42 42) u106 106),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2476,(R Z6575 u104 104),Z2476,Z2476⟩,⟨(R u127 Z3249 127),Z7179,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5175 u42 42) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1893 u33 33),(R Z6044 u70 70),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2713 49),(R (R Z6724 u70 70) u104 104),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3439,Z7288,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3692,(R Z7596 u98 98),(R u1 Z101 1)⟩,⟨(R u88 Z1216 88),(R (R Z5310 u20 20) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z6224 u116 116),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,⟨Z2965,(R Z6937 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R Z378 u24 24),Z3875,(R Z7757 u98 98),(R Z378 u24 24)⟩,⟨Z1366,(R (R Z5735 u42 42) u106 106),Z1366,Z1366⟩,⟨Z2343,Z6459,Z2343,Z2343⟩,⟨(R u63 Z3138 63),(R Z7050 u116 116),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4897,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5870,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6615,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3266 63),Z7218,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5222 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1924,(R Z6083 u70 70),Z1924,Z1924⟩,⟨Z2767,(R Z6769 u98 98),Z2767,Z2767⟩,⟨Z3496,(R Z7336 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3733,(R Z7648 u98 98),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1260 u17 17),Z5555,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2203,Z6272,Z2203,Z2203⟩,⟨Z3013,(R Z6974 u70 70),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z446 65),Z4765,Z7792,(R u65 Z446 65)⟩,⟨Z1394,(R (R Z5798 u42 42) u106 106),Z1394,Z1394⟩,⟨(R Z2370 u42 42),Z6480,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3189,Z7102,Z3189,Z3189⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5069 u20 20) u84 84),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u88 Z1650 88),Z5968,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2549 49),(R Z6645 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3298 127),(R Z7235 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z915 u81 81) u86 86),(R (R (R (R Z5240 u20 20) u42 42) u84 84) u106 106),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,⟨Z1940,Z6120,Z1940,Z1940⟩,⟨(R Z2804 u86 86),Z6827,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3553,Z7397,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7452 u98 98),(R u65 Z19 65)⟩,⟨Z1063,(R (R Z5266 u20 20) u84 84),Z1063,Z1063⟩,⟨Z2003,Z6168,Z2003,Z2003⟩,⟨Z2860,(R Z6899 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u22 Z267 22),Z3793,(R Z7672 u104 104),(R u22 Z267 22)⟩,⟨Z1302,(R (R Z5625 u42 42) u106 106),Z1302,Z1302⟩,⟨Z2242,Z6334,Z2242,Z2242⟩,⟨Z3071,(R Z7011 u70 70),Z3071,Z3071⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4823,(R Z7843 u116 116),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1471 u30 30),Z5823,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6556 u98 98),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3222 94),(R Z7154 u104 104),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z735 15),Z5161,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1817 u97 97),Z6024,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2658,Z6700,Z2658,Z2658⟩,⟨Z3380,Z7271,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R Z7568 u98 98),(R u1 Z44 1)⟩,⟨(R Z1153 u24 24),(R (R (R (R Z5293 u20 20) u42 42) u84 84) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2045,(R Z6206 u104 104),Z2045,Z2045⟩,⟨(R u49 Z2930 49),(R Z6920 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3847,(R Z7739 u98 98),(R u79 Z346 79)⟩,⟨(R u94 Z1327 94),Z5722,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2318,Z6428,Z2318,Z2318⟩,⟨Z3110,(R (R Z7034 u70 70) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u12 Z581 12),Z4872,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u94 Z1536 94),(R (R Z5847 u42 42) u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2492,Z6587,Z2492,Z2492⟩,⟨(R u127 Z3253 127),Z7189,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),Z5187,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1900,(R Z6056 u70 70),Z1900,Z1900⟩,⟨(R u113 Z2731 113),Z6731,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3456,Z7295,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3699,(R (R Z7615 u104 104) u116 116),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5447 u42 42) u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2109 u33 33),Z6232,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2987,(R (R Z6943 u70 70) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3881,(R Z7762 u98 98),(R (R Z401 u70 70) u104 104)⟩,⟨Z1375,Z5748,Z1375,Z1375⟩,⟨Z2348,Z6464,Z2348,Z2348⟩,⟨(R u127 Z3153 127),(R Z7061 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4901,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5882,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z6623,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z7222,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z5227 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1928,(R (R Z6090 u70 70) u116 116),Z1928,Z1928⟩,⟨Z2774,Z6791,Z2774,Z2774⟩,⟨Z3505,Z7341,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3741,Z7652,(R u1 Z200 1)⟩,⟨Z1271,Z5565,Z1271,Z1271⟩,⟨Z2214,(R Z6284 u116 116),Z2214,Z2214⟩,⟨(R Z3017 u106 106),(R Z6978 u70 70),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4771 u20 20) u84 84),(R Z7799 u104 104),(R u65 Z452 65)⟩,⟨(R u12 Z1404 12),Z5802,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2378,Z6488,Z2378,Z2378⟩,⟨(R Z3200 u30 30),(R Z7108 u98 98),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R Z697 u30 30),Z5110,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),Z5982,(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,⟨(R u113 Z2574 113),Z6659,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3317,(R Z7249 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R (R Z5245 u20 20) u84 84),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1944,(R Z6132 u98 98),Z1944,Z1944⟩,⟨(R u63 Z2811 63),(R Z6846 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3560,(R Z7420 u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7470 u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5279 u20 20) u84 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2024 u104 104),Z6176,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2876,(R Z6904 u70 70),Z2876,Z2876⟩⟩,⟨⟨(R u15 Z309 15),Z3800,Z7676,(R u15 Z309 15)⟩,⟨(R u94 Z1315 94),(R (R Z5656 u42 42) u106 106),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u12 Z2261 12),(R Z6340 u116 116),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3083,(R (R Z7016 u70 70) u104 104),Z3083,Z3083⟩⟩,⟨⟨(R u79 Z550 79),Z4836,(R Z7847 u116 116),(R u79 Z550 79)⟩,⟨(R u94 Z1481 94),Z5833,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6561 u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),Z7163,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z742 79),Z5166,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R Z6032 u70 70),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6708 u116 116),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3399,(R Z7276 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,Z7572,(R u65 Z69 65)⟩,⟨(R u88 Z1161 88),(R (R (R (R Z5297 u20 20) u42 42) u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2052 u36 36),Z6212,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u113 Z2946 113),(R (R Z6925 u70 70) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z357,Z3860,(R (R Z7745 u98 98) u116 116),Z357⟩,⟨(R u94 Z1331 94),Z5727,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2328,(R Z6440 u116 116),Z2328,Z2328⟩,⟨(R Z3119 u116 116),Z7038,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z4876 u42 42) u106 106),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨(R u94 Z1545 94),(R (R Z5851 u42 42) u106 106),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2503,Z6595,Z2503,Z2503⟩,⟨(R u127 Z3257 127),(R Z7195 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5209 u20 20) u84 84),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1911,(R Z6067 u70 70),Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6749,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3463,(R Z7304 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3706,Z7626,(R u65 Z127 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5509,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2128,Z6246,Z2128,Z2128⟩,⟨Z2992,(R (R Z6964 u70 70) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z414 1),Z3885,(R (R Z7767 u98 98) u116 116),(R u1 Z414 1)⟩,⟨Z1382,(R (R Z5789 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2356,(R Z6468 u104 104),Z2356,Z2356⟩,⟨(R u127 Z3164 127),(R Z7075 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,(R (R Z5060 u20 20) u84 84),Z669,Z669⟩,⟨(R (R Z1627 u24 24) u30 30),Z5918,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2541,(R Z6632 u104 104),Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z7226,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5231 u20 20) u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1932,(R Z6096 u70 70),Z1932,Z1932⟩,⟨Z2790,(R Z6819 u98 98),Z2790,Z2790⟩,⟨Z3527,(R Z7360 u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3756,Z7658,(R u1 Z213 1)⟩,⟨(R Z1282 u81 81),(R (R Z5569 u42 42) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2223,Z6292,Z2223,Z2223⟩,⟨(R u63 Z3035 63),(R (R Z6992 u70 70) u98 98),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4776 u20 20) u84 84),(R Z7815 u116 116),(R u12 Z471 12)⟩,⟨(R u12 Z1413 12),Z5810,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2388,(R Z6535 u98 98),Z2388,Z2388⟩,⟨(R u94 Z3210 94),Z7113,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z709 94),(R (R Z5120 u42 42) u106 106),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1783,Z5996,Z1783,Z1783⟩,⟨(R u49 Z2595 49),Z6667,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R (R Z7254 u98 98) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R (R (R Z5251 u20 20) u42 42) u84 84) u106 106),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6144 u104 104),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u63 Z2826 63),(R Z6868 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3589,Z7425,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7476 u116 116),(R u1 Z36 1)⟩,⟨(R u22 Z1082 22),(R (R Z5283 u20 20) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2029,Z6188,Z2029,Z2029⟩,⟨(R u88 Z2889 88),(R Z6909 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,Z7680,(R u79 Z328 79)⟩,⟨(R u94 Z1319 94),Z5698,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u100 Z2285 100),Z6402,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3089,(R (R Z7020 u70 70) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R u79 Z557 79),Z4851,(R Z7852 u116 116),(R u79 Z557 79)⟩,⟨Z1491,(R (R Z5839 u42 42) u106 106),Z1491,Z1491⟩,⟨Z2465,(R Z6567 u98 98),Z2465,Z2465⟩,⟨(R u63 Z3242 63),Z7173,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z746 79),Z5171,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1873,(R Z6038 u70 70),Z1873,Z1873⟩,⟨(R u49 Z2701 49),(R Z6714 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3420,(R Z7284 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3688,Z7576,(R u1 Z90 1)⟩,⟨Z1168,(R (R Z5305 u20 20) u84 84),Z1168,Z1168⟩,⟨(R Z2056 u36 36),Z6219,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u113 Z2955 113),(R Z6930 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z371,Z3866,(R (R Z7750 u98 98) u104 104),Z371⟩,⟨Z1338,Z5731,Z1338,Z1338⟩,⟨Z2339,(R Z6454 u98 98),Z2339,Z2339⟩,⟨(R Z3123 u116 116),Z7044,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4883 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5864,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2511 49),(R Z6603 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),Z7200,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R (R (R Z5215 u20 20) u42 42) u84 84) u106 106),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1919 u97 97),(R (R Z6075 u70 70) u104 104),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2750,(R Z6757 u104 104),Z2750,Z2750⟩,⟨Z3488,Z7331,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3724,(R Z7644 u98 98),Z141⟩,⟨Z1238,Z5534,Z1238,Z1238⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z6256 u98 98),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨Z3004,(R Z6969 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z434 65),Z4757,(R (R Z7779 u104 104) u116 116),(R u65 Z434 65)⟩,⟨Z1389,Z5794,Z1389,Z1389⟩,⟨Z2363,Z6474,Z2363,Z2363⟩,⟨Z3177,Z7095,Z3177,Z3177⟩⟩,⟨⟨Z680,(R (R Z5065 u20 20) u84 84),Z680,Z680⟩,⟨(R u94 (R u88 Z1643 88) 94),(R Z5943 u116 116),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2545 49),(R Z6639 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),(R Z7231 u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R (R Z5235 u20 20) u84 84),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,⟨Z1936,Z6106,Z1936,Z1936⟩,⟨Z2800,Z6823,Z2800,Z2800⟩,⟨Z3533,(R (R Z7380 u104 104) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3761,(R Z7664 u116 116),(R u65 Z238 65)⟩,⟨(R Z1287 u81 81),Z5581,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2230,(R Z6310 u98 98),Z2230,Z2230⟩,⟨(R u127 Z3050 127),(R (R Z6997 u70 70) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4781 u20 20) u84 84),(R Z7825 u104 104),(R Z506 u76 76)⟩,⟨Z1433,Z5814,Z1433,Z1433⟩,⟨(R Z2395 u106 106),(R Z6540 u98 98),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3214,Z7117,Z3214,Z3214⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5141 u42 42) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6003 u104 104),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u49 Z2610 49),(R Z6680 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,(R Z7258 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z969 u81 81),(R (R Z5256 u20 20) u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R Z1975 u70 70) u98 98),Z6152,(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨(R u127 Z2841 127),(R Z6888 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3595,Z7430,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39591 ok39591)
