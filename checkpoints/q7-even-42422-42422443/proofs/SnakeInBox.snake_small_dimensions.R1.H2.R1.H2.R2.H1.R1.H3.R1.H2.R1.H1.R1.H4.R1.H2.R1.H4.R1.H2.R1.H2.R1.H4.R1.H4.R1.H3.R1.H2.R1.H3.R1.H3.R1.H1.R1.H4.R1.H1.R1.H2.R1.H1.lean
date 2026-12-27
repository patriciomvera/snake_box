import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s38550 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260753) (lf 882786895388770324) (lf 57349)) (node (lf 1315106069726666786) (lf 864786790262095896) (lf 8707755023276515573828) (lf 1315106069726666786)) (node (lf 15906414733) (lf 981894675970031688) (lf 15906414733) (lf 15906414733)) (node (lf 16577880275) (lf 990895278490615868) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624254603) (lf 3473791) (lf 103358119854116) (lf 13624254603)) (node (lf 100617462112403) (lf 1080962877085319196) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 122608834625544) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 990910671653404760) (lf 16980599019) (lf 16980599019))) (node (node (lf 46730922074131) (lf 11678277678) (lf 1099008059235991588) (lf 46730922074131)) (node (lf 9224227824150620029082) (lf 109956800512044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294557) (lf 891794096455729172) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 1098971775351734280) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 1135043456478969976) (lf 8117513241818613563434) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 16644472952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742795) (lf 120959097602086) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 909804095509135372) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204363) (lf 3490139) (lf 7231889370199221420052) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 864793387331960856) (lf 7969939304621831503942) (lf 90068884532266470469812234)) (node (lf 131405532717199) (lf 138552290541646) (lf 131405532717199) (lf 131405532717199)) (node (lf 13724936101522781798484) (lf 972885278027612228) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731940491) (lf 107212048072720) (lf 1062942977795899428) (lf 9731940491)) (node (lf 134702322573461) (lf 9298023790048298139676) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 134153237331976) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 76968229961736) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 927848738104918074) (lf 891816085010481190) (lf 3691192343)) (node (lf 106115557187765) (lf 16912449580) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827023) (lf 1098983322371915796) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 882808885621522440) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414157133615939724) (lf 9664036880) (lf 9003074055346641010738) (lf 8117414157133615939724)) (node (lf 127008023060679) (lf 9150485880549023481910) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129722662957) (lf 972882534281707562) (lf 62129722662957) (lf 62129722662957)) (node (lf 3506479) (lf 7231889365801174908940) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630814725) (lf 3375473) (lf 1098959680723943444) (lf 4630814725)) (node (lf 33538124849165) (lf 113255335444504) (lf 9003002015344788996178) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 138553095848026) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 990900776048754758) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 1597464) (lf 120952453529636) (lf 13892722831)) (node (lf 93696104730989123407757334) (lf 819750793317302316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426865689) (lf 882782499154460684) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304224653533) (lf 891794094777597960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48932092846089) (lf 1135012670153392192) (lf 6936777505910978658346) (lf 48932092846089)) (node (lf 1564735) (lf 117659421818926) (lf 1564735) (lf 1564735)) (node (lf 1990851) (lf 107758515421220) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 972886377069330440) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 900799095949033488) (lf 1062958370958917688) (lf 1319055)) (node (lf 5973286981) (lf 9298023806540972556346) (lf 5973286981) (lf 5973286981)) (node (lf 7584211023) (lf 1004423675128807474) (lf 7584211023) (lf 7584211023)) (node (lf 3522875) (lf 990868890009927692) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852209157) (lf 3473785) (lf 9002902902068126203924) (lf 40133852209157)) (node (lf 1581231) (lf 1117024657037197336) (lf 1581231) (lf 1581231)) (node (lf 64327403610195) (lf 81370235961352) (lf 64327403610195) (lf 64327403610195)) (node (lf 13872528070710259286072) (lf 1098989367538040895) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3422724115) (lf 1135014318951071772) (lf 1062957271447273508) (lf 3422724115)) (node (lf 32439015923739) (lf 963870381587218476) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 81370236092436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 120952453365768) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 981902379597906006) (lf 7969840210036866383914) (lf 14698111123)) (node (lf 12953559201) (lf 105565196550208) (lf 12953559201) (lf 12953559201)) (node (lf 16040911047) (lf 129757338239012) (lf 16040911047) (lf 16040911047)) (node (lf 3293461) (lf 666609713080860684) (lf 3293461) (lf 3293461))) (node (node (lf 4362346525) (lf 85767544340504) (lf 7969876248729490063420) (lf 4362346525)) (node (lf 15772278987) (lf 113262583201856) (lf 15772278987) (lf 15772278987)) (node (lf 1657395039200723052) (lf 122610311200824) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3162439) (lf 9002920912068589207564) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 155655) (lf 3277139) (lf 972858889278357524) (lf 155655)) (node (lf 30239724199943) (lf 102266661453848) (lf 9002920942854914785348) (lf 30239724199943)) (node (lf 129755929673868) (lf 119860189937736) (lf 129755929673868) (lf 129755929673868)) (node (lf 16309182643) (lf 1098983325056270396) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624369291) (lf 89620667195420) (lf 118753161691172) (lf 13624369291)) (node (lf 133602810945683) (lf 100066027552796) (lf 133602810945683) (lf 133602810945683)) (node (lf 65426915254355) (lf 115461539381256) (lf 65426915254355) (lf 65426915254355)) (node (lf 16846315707) (lf 1062972122102333528) (lf 16846315707) (lf 16846315707))) (node (node (lf 10182981044251920580612) (lf 1474723) (lf 882798990016725030) (lf 10182981044251920580612)) (node (lf 35738222026797) (lf 1117002666804314156) (lf 35738222026797) (lf 35738222026797)) (node (lf 1567320846287667228) (lf 1004413777510744084) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1958111) (lf 972875381952888840) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 900799095143333904) (lf 8707854088174666743850) (lf 88521223348365)) (node (lf 1630279) (lf 102266795671606) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 134148203995174) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 1062926485121433612) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597587) (lf 3318163) (lf 8707628896098669903892) (lf 1597587)) (node (lf 129205167022219) (lf 1135009369000722456) (lf 8707854103567829532742) (lf 129205167022219)) (node (lf 1071978770998050958) (lf 1080983764853276756) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 1004423676336767044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537279629) (lf 1116982327450206224) (lf 882803388063301668) (lf 10537279629)) (node (lf 134152566751380) (lf 9298059818845317169180) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798002144061571222) (lf 666609717040283660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 882782497342062600) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642899) (lf 13087752250) (lf 972885277557686310) (lf 14429642899)) (node (lf 139100906021045) (lf 7084369475098456277038) (lf 139100906021045) (lf 139100906021045)) (node (lf 827459) (lf 14965588004) (lf 827459) (lf 827459)) (node (lf 1157563659344281792) (lf 972880879511109640) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 270351) (lf 900818891184865296) (lf 972880879511109688) (lf 270351)) (node (lf 8486466157489772093634) (lf 1116992771199762486) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429734148749317144620) (lf 1004423674591936554) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277107) (lf 7969759128750899150860) (lf 3277107) (lf 3277107)))) (node (node (node (lf 107762072780933) (lf 3482023) (lf 7748479269057321205780) (lf 107762072780933)) (node (lf 11068532865973856059428) (lf 117653516222488) (lf 9003074076237361938520) (lf 11068532865973856059428)) (node (lf 102158438020456222074355730) (lf 122605479125012) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880247) (lf 1062972120894373958) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 98966986522652) (lf 891816085010481188) (lf 13892706439)) (node (lf 1107989974220161174) (lf 11677319212) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354006221000) (lf 1004413776973873164) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664527037) (lf 990873288056143880) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 84628054252200188107210760) (lf 13423370312) (lf 9002812842170206535722) (lf 84628054252200188107210760)) (node (lf 516143) (lf 138550143057966) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 111063492804644) (lf 7315693637) (lf 7315693637)) (node (lf 3293449) (lf 1062960569982205960) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 9664364560) (lf 972892974139195448) (lf 1269903)) (node (lf 119310502125765) (lf 981886979388637242) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 122608163455032) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 7969840193544191967244) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143286557491204) (lf 3219847) (lf 8117513229723985657876) (lf 9740205143286557491204)) (node (lf 1581201) (lf 819740897712635932) (lf 1581201) (lf 1581201)) (node (lf 51132995624981) (lf 14965571592) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130777) (lf 972892974609006674) (lf 16712130777) (lf 16712130777))) (node (node (lf 5570453523) (lf 100060054863916) (lf 972888576092618788) (lf 5570453523)) (node (lf 94902964506261946789871642) (lf 864793387331960876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733439131) (lf 765693306889125908) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 107756703236104) (lf 974959) (lf 974959))) (node (node (lf 8043618171440365453450) (lf 14631067738) (lf 7453367404769078444074) (lf 8043618171440365453450)) (node (lf 565315) (lf 1135012671294242880) (lf 565315) (lf 565315)) (node (lf 1974503) (lf 105014769303590) (lf 1974503) (lf 1974503)) (node (lf 3424537) (lf 7231790286609372577804) (lf 3424537) (lf 3424537))) (node (node (lf 10805813393) (lf 12079955992) (lf 7969885255928744820796) (lf 10805813393)) (node (lf 15772246155) (lf 1116998268757901376) (lf 15772246155) (lf 15772246155)) (node (lf 1974509) (lf 134148203995192) (lf 1974509) (lf 1974509)) (node (lf 3342663) (lf 9002956940865608237068) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 81367618863124) (lf 1106053)) (node (lf 10846928735012479320070) (lf 131953475846168) (lf 9002956971651933814852) (lf 10846928735012479320070)) (node (lf 1695823) (lf 981897974504915022) (lf 1695823) (lf 1695823)) (node (lf 68727597867109) (lf 1004411581708681284) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 93462246801444) (lf 24740957921293)) (node (lf 133603213598867) (lf 837755298235498524) (lf 133603213598867) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 118760074313736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298289549712696230074) (lf 1062970471157170268) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 99516339626117) (lf 837769597188259894) (lf 1062942977795899430) (lf 99516339626117)) (node (lf 68723570860077) (lf 117653516222508) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353181) (lf 972882532805312532) (lf 16980353181) (lf 16980353181)) (node (lf 8658067577) (lf 107756703383560) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719763613) (lf 1116971880478343184) (lf 1098976173398360114) (lf 121508719763613)) (node (lf 98531217821735768226848834) (lf 7379562420672666271798) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 93464864161834) (lf 16040943787) (lf 16040943787)) (node (lf 3162411) (lf 846753699786440716) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409359877) (lf 3260771) (lf 846758097833099284) (lf 1409359877)) (node (lf 1053944578863022218) (lf 12885426200) (lf 9002956974950468698186) (lf 1053944578863022218)) (node (lf 5302198289) (lf 1117024657037197396) (lf 5302198289) (lf 5302198289)) (node (lf 136355885498548) (lf 1098986074036666436) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 3154255887) (lf 13086588952) (lf 990889780730806308) (lf 3154255887)) (node (lf 31339772796967) (lf 9150548916650155622428) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603593) (lf 122604942049292) (lf 48934106603593) (lf 48934106603593)) (node (lf 139105067245789) (lf 1062926485121237000) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870385950048390) (lf 927847087293972544) (lf 1062958370958917670) (lf 963870385950048390)) (node (lf 139101174472861) (lf 102266258800686) (lf 139101174472861) (lf 139101174472861)) (node (lf 106994141370981130044981282) (lf 105015306240036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 891820483057057800) (lf 3219847) (lf 3219847))) (node (node (lf 778267) (lf 100065222246416) (lf 891820483057057848) (lf 778267)) (node (lf 8486466157489704943750) (lf 131953610063926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 105015306289202) (lf 139104396091627) (lf 139104396091627)) (node (lf 3424567) (lf 7231925394598193938444) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 9002857866071852417044) (lf 2617368583)) (node (lf 61026049810471) (lf 138546787287064) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361344659) (lf 107764958093380) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 1004418179181199434) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1140973577) (lf 981874339434151964) (lf 990895278289027108) (lf 1140973577)) (node (lf 66524279136281) (lf 109963242962988) (lf 66524279136281) (lf 66524279136281)) (node (lf 136354006221000) (lf 972882532268441612) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445872513900345131196) (lf 93461307228168) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 3959644179) (lf 13825761358) (lf 909820588183715882) (lf 3959644179)) (node (lf 1564847) (lf 100067638411318) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 118760074313764) (lf 6778560549) (lf 6778560549)) (node (lf 3244301) (lf 1062964968028782600) (lf 3244301) (lf 3244301))) (node (node (lf 1564823) (lf 119856431841296) (lf 990910671452045368) (lf 1564823)) (node (lf 118760746303684) (lf 119859250413626) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943791) (lf 111063492804664) (lf 16040943791) (lf 16040943791)) (node (lf 3522881) (lf 7305793435686459179020) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1006739467) (lf 3441021) (lf 8707836061681529323540) (lf 1006739467)) (node (lf 131954281660560) (lf 10469343260) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076869) (lf 14965735432) (lf 51133264076869) (lf 51133264076869)) (node (lf 17249018073) (lf 1004423677276291154) (lf 17249018073) (lf 17249018073))) (node (node (lf 14161191059) (lf 13086916652) (lf 990907372917112868) (lf 14161191059)) (node (lf 103916399648923) (lf 1116994970222805036) (lf 103916399648923) (lf 103916399648923)) (node (lf 120410684874907) (lf 81370236256276) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 846770192460890120) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569877) (lf 1135026965952036954) (lf 9002893906963499352106) (lf 51131384569877)) (node (lf 1614019) (lf 113261777944654) (lf 1614019) (lf 1614019)) (node (lf 16712081609) (lf 14965735462) (lf 16712081609) (lf 16712081609)) (node (lf 3490077) (lf 9002677717688710758412) (lf 3490077) (lf 3490077))) (node (node (lf 1335331) (lf 109955994976280) (lf 8117540273311982485564) (lf 1335331)) (node (lf 14832722117) (lf 136352327729216) (lf 14832722117) (lf 14832722117)) (node (lf 7852679219) (lf 1004410481660166204) (lf 7852679219) (lf 7852679219)) (node (lf 3260747) (lf 8707854071681992327180) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1062930883167961108) (lf 1597573)) (node (lf 32438747504683) (lf 927841584031383576) (lf 8707854102468317904964) (lf 32438747504683)) (node (lf 61028197556295) (lf 9298122896727891165262) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389332) (lf 945863686705791044) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9887652997286160605194) (lf 819744752043212816) (lf 909820588183601188) (lf 9887652997286160605194)) (node (lf 8929061900174174208146) (lf 7379562406379015110684) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 135804250415303) (lf 122610311200776) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889492573) (lf 1099000919389798492) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 98966046916740) (lf 13087719478) (lf 118753161838630) (lf 98966046916740)) (node (lf 68723839311901) (lf 14362001452) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 990873288258060308) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 118753161838600) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730829) (lf 837748699420786704) (lf 9002920932959310135346) (lf 121508719730829)) (node (lf 98531217821735768159698950) (lf 8855301946572114755638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 882798991828877354) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457325) (lf 1062926485121449996) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 945837291111645204) (lf 2483134469)) (node (lf 59926403964965) (lf 109956800512024) (lf 9003002010946742485066) (lf 59926403964965)) (node (lf 1513271052682723344) (lf 138552827412566) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 8121147479) (lf 1004418178912763974) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 109962102112280) (lf 108856349229092) (lf 5301985295)) (node (lf 65424767508503) (lf 138548935098396) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106505241) (lf 105012756152332) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067049149) (lf 801722100888010760) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 31337759285257) (lf 13087801408) (lf 1098997064119549990) (lf 31337759285257)) (node (lf 9298023808194401697948) (lf 109962840309806) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892515) (lf 105015977410596) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 990899676335603720) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 9297996761853464100880) (lf 990899676335603768) (lf 778255)) (node (lf 40136939708425) (lf 7379562422871689527354) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554573168874) (lf 1004410480989077554) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359035) (lf 846753699786588172) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3375481) (lf 8117450179329202356244) (lf 13355901063)) (node (lf 11745452175) (lf 14630469656) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 105012755791880) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 13872528070710259515480) (lf 990902975072010314) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 9731956877) (lf 13087506460) (lf 909834881834975268) (lf 9731956877)) (node (lf 1405189058262908952) (lf 837769590141796396) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 67626206978123) (lf 1062954524816015372) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445872510601273245884) (lf 107756703219720) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10537361547) (lf 1335380) (lf 1098971775351849002) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 102266661666874) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 120952655151140) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 1098997064119549960) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627507527822) (lf 9298275985030361579536) (lf 1098999263142838328) (lf 8191210140627507527822)) (node (lf 12175328513094792527882) (lf 9298276008120105762874) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 118760074313784) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3227973) (lf 8707745985290935238668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033517067) (lf 3359103) (lf 9003074038853966594068) (lf 5033517067)) (node (lf 11289920815357227327522) (lf 819754098697355292) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 48933972254741) (lf 107758515421192) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389615675) (lf 1098993770618060882) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 1597484) (lf 1062968266563715108) (lf 14161240211)) (node (lf 102816351084699) (lf 12885426220) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 882810540257738772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 945849385739436040) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 16644595832) (lf 7748542331546732412970) (lf 85837127663781805736280084)) (node (lf 1613893) (lf 138550545711188) (lf 1613893) (lf 1613893)) (node (lf 136355549855944) (lf 108864469516326) (lf 136355549855944) (lf 136355549855944)) (node (lf 3440927) (lf 76969572335628) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 360472) (lf 9003002003250161090620) (lf 417827)) (node (lf 14832722061) (lf 927851480038883400) (lf 14832722061) (lf 14832722061)) (node (lf 16577896691) (lf 945859282216828988) (lf 16577896691) (lf 16577896691)) (node (lf 3457359) (lf 765693303332306964) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90117) (lf 3342673) (lf 891794094777729044) (lf 90117)) (node (lf 10773348923200854310916) (lf 11677319192) (lf 9002902928456405270596) (lf 10773348923200854310916)) (node (lf 15906611341) (lf 13422461000) (lf 15906611341) (lf 15906611341)) (node (lf 16577880243) (lf 1004423675799896124) (lf 16577880243) (lf 16577880243))) (node (node (lf 11476787339) (lf 3506559) (lf 107756703236132) (lf 11476787339)) (node (lf 133602945179827) (lf 1135006072613863452) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 111063492804616) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 1004423677678944344) (lf 16980599003) (lf 16980599003))) (node (node (lf 46731190542357) (lf 13087653934) (lf 801734195516096550) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 963880277192015916) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 1004411578487455764) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 97860293378056) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 79167790186512) (lf 8707809052178392956970) (lf 121506572230805)) (node (lf 11953940565910645915652) (lf 16912908412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 122610311200806) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 945832893064970252) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335435) (lf 3244381) (lf 7453250299084138692628) (lf 1335435)) (node (lf 102816082649227) (lf 102260219002904) (lf 9002956972751445442630) (lf 102816082649227)) (node (lf 131405532684431) (lf 9298276019115222040654) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250566740) (lf 1004421477313478724) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10537246859) (lf 963859940119330832) (lf 1098971775351734308) (lf 10537246859)) (node (lf 134702859460757) (lf 900805693018800156) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 134148203995144) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 765688905285599240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 981886984287633466) (lf 972880879511109670) (lf 5838675991)) (node (lf 106115557187741) (lf 1117024657037197356) (lf 106115557187741) (lf 106115557187741)) (node (lf 843877) (lf 1098959680724262932) (lf 843877) (lf 843877)) (node (lf 17249018097) (lf 891816085010481160) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414155484147122316) (lf 1116971880478507024) (lf 882808885621522488) (lf 8117414155484147122316)) (node (lf 118210990497927) (lf 113261912113206) (lf 118210990497927) (lf 118210990497927)) (node (lf 68727060930605) (lf 972870984376451114) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522863) (lf 7305676342096147333132) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10000375941) (lf 3408241) (lf 7231970434992514236436) (lf 10000375941)) (node (lf 59927477723173) (lf 13825064984) (lf 9003074072938827055186) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 136355548954736) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130775) (lf 1004423676470984774) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 136350381572120) (lf 129749620293668) (lf 11745222795)) (node (lf 135801968418967) (lf 864786790262095916) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426767385) (lf 1004410478438940684) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304224653501) (lf 909808493555515400) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 84626873552489231146975240) (lf 109956800512035) (lf 7231925411090868355114) (lf 84626873552489231146975240)) (node (lf 532543) (lf 119858445107246) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 122608700391460) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1062958370958917640) (lf 3211529) (lf 3211529))) (node (node (lf 1564833) (lf 109960827043856) (lf 1098987168514752568) (lf 1564833)) (node (lf 4899512329) (lf 109963645616186) (lf 4899512329) (lf 4899512329)) (node (lf 7584210991) (lf 1062954527366152242) (lf 7584210991) (lf 7584210991)) (node (lf 3277117) (lf 1062926485121597452) (lf 3277117) (lf 3277117)))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 7748542319452104507412) (lf 40133852274697)) (node (lf 1433745) (lf 1135039055815114776) (lf 1433745) (lf 1433745)) (node (lf 48933972369429) (lf 122605478772744) (lf 48933972369429) (lf 48933972369429)) (node (lf 13872528070710125068344) (lf 1098989367538212938) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 5570207763) (lf 12080930860) (lf 1098986069003108388) (lf 5570207763)) (node (lf 67623924949035) (lf 12214255660) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 122605478903828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 129749620129800) (lf 1007735) (lf 1007735))) (node (node (lf 12550627467) (lf 14362632278) (lf 8117414162626811232298) (lf 12550627467)) (node (lf 17248559293) (lf 12886376512) (lf 17248559293) (lf 17248559293)) (node (lf 16577781959) (lf 134153237332004) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 6272559594774731063308) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 10469212184) (lf 8117450201319434911804) (lf 2214797329)) (node (lf 13893197963) (lf 9150512907644345892928) (lf 13893197963) (lf 13893197963)) (node (lf 16175194349) (lf 129755190755384) (lf 16175194349) (lf 16175194349)) (node (lf 3211591) (lf 7969939272735994298380) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548871) (lf 3293523) (lf 990873288056274964) (lf 548871)) (node (lf 56628540203047) (lf 105565196386328) (lf 7969939303522319876164) (lf 56628540203047)) (node (lf 129757137682572) (lf 131954818023496) (lf 129757137682572) (lf 129757137682572)) (node (lf 9224480056519836713138) (lf 1099000917242314812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13624500363) (lf 10939293740) (lf 129749620146212) (lf 13624500363)) (node (lf 102816619585683) (lf 8855256896282189807644) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426780905495) (lf 115455096930312) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846250203) (lf 1098997069152944216) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 1597620) (lf 891806189405683750) (lf 10182981046450943836164)) (node (lf 35738222026781) (lf 1135017065582231596) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353243) (lf 945860935041040404) (lf 16980353243) (lf 16980353243)) (node (lf 1958079) (lf 990889780730806280) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638229) (lf 927820693310210064) (lf 9003001993354556440618) (lf 103914654638229)) (node (lf 56630687899719) (lf 8855274924974350483510) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906726091) (lf 860285396771553322) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1098955282677268492) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 9002776801278559600660) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 900825483422728216) (lf 9003002008747719229510) (lf 837765199679471754)) (node (lf 1071978770998018190) (lf 16107044948) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028021) (lf 1062957277017636932) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537246853) (lf 1134996725959720976) (lf 891810587452260388) (lf 10537246853)) (node (lf 1098981675319574676) (lf 113260167282716) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9076798002144061472918) (lf 105012755988492) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852565098911132447113276) (lf 945832893064773640) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159239) (lf 1116994973108994106) (lf 1062957271447273510) (lf 12282159239)) (node (lf 139100906021021) (lf 100067235512366) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 105014769303588) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 990895278289027080) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 98965710864400) (lf 990895278289027128) (lf 778273)) (node (lf 7896134315035445444742) (lf 1135007169977679926) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13429788193594314407980) (lf 1062954526829281322) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309875) (lf 8117333081340843999244) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1105927) (lf 3539313) (lf 7969840197942238478356) (lf 1105927)) (node (lf 11068532865973856059404) (lf 688152) (lf 9003074078436385194076) (lf 11068532865973856059404)) (node (lf 133605361377491) (lf 12818571302) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 1098987168514752575) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 909830483788398628) (lf 13892968591)) (node (lf 135252682399894) (lf 100067638165548) (lf 135252682399894) (lf 135252682399894)) (node (lf 14564376776) (lf 945860934504169484) (lf 14564376776) (lf 14564376776)) (node (lf 139104664395965) (lf 1062930883167813640) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269787) (lf 113255335444515) (lf 846770192461004842) (lf 1269787)) (node (lf 1581247) (lf 837769598329110582) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 122609103093796) (lf 7315693605) (lf 7315693605)) (node (lf 3326217) (lf 1098989367538040840) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 1134986279256752144) (lf 990907372917112888) (lf 1564827)) (node (lf 13490512069) (lf 12482936890) (lf 13490512069) (lf 13490512069)) (node (lf 16175194343) (lf 107764957872184) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 8117414146134136815628) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143287027277830) (lf 3375485) (lf 8707809040083765051412) (lf 9740205143287027277830)) (node (lf 1974465) (lf 837755296490553372) (lf 1974465) (lf 1974465)) (node (lf 64327135158341) (lf 12818104328) (lf 64327135158341) (lf 64327135158341)) (node (lf 17249018101) (lf 1004421478253002834) (lf 17249018101) (lf 17249018101))) (node (node (lf 10134659219) (lf 102265520603180) (lf 1062960569982205988) (lf 10134659219)) (node (lf 94905178124558541550665754) (lf 900822184887795756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139083) (lf 860285395295158292) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 118753161691144) (lf 974943) (lf 974943))) (node (node (lf 1286173) (lf 14631329882) (lf 7969876238833885413418) (lf 1286173)) (node (lf 581699) (lf 109963243061320) (lf 581699) (lf 581699)) (node (lf 16711999689) (lf 93464864047142) (lf 16711999689) (lf 16711999689)) (node (lf 3490073) (lf 7748299120674179547148) (lf 3490073) (lf 3490073))) (node (node (lf 12953329821) (lf 100059182366744) (lf 7969939299124273365052) (lf 12953329821)) (node (lf 129207314800843) (lf 117660629778496) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105585) (lf 134155384815672) (lf 2105585) (lf 2105585)) (node (lf 3162443) (lf 8117540246923703418892) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 846758097832951828) (lf 1138821)) (node (lf 10847144907794593103878) (lf 136351522422808) (lf 8117540277710028996676) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 13825114190) (lf 5302214727) (lf 5302214727)) (node (lf 68727597867093) (lf 909834889686761540) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 24740957888517) (lf 702640711203520528) (lf 846770192460890148) (lf 24740957888517)) (node (lf 6863008549520194945170) (lf 102265050841116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 118753631862792) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 1062972122370768988) (lf 2072701) (lf 2072701))) (node (node (lf 810733704834072708) (lf 864791194952532022) (lf 1098976173398310950) (lf 810733704834072708)) (node (lf 68723570860061) (lf 119852807913516) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944732) (lf 972858889748545556) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067569) (lf 108856349229064) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914386137229) (lf 1134986279256260624) (lf 8707746006181656166450) (lf 103914386137229)) (node (lf 98530627489893313900199942) (lf 7600923349557583544374) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 860290894329774122) (lf 16846250187) (lf 16846250187)) (node (lf 3244331) (lf 882782497342275596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 882786895388934164) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 1080969471201902616) (lf 8117540281008563880010) (lf 8633913991695749628042)) (node (lf 7583948817) (lf 119861129461846) (lf 7583948817) (lf 7583948817)) (node (lf 138554908754100) (lf 1098986069003329604) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 5301739535) (lf 100066497314840) (lf 1098976173398310948) (lf 5301739535)) (node (lf 31339772796951) (lf 119857237147676) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526426882133) (lf 765688908842614796) (lf 66526426882133) (lf 66526426882133)) (node (lf 139105067245757) (lf 1098955282677071880) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 13745439023113) (lf 927848738507571264) (lf 972892974139195430) (lf 13745439023113)) (node (lf 139100905971869) (lf 105564793733166) (lf 139100905971869) (lf 139100905971869)) (node (lf 1925351) (lf 122607492284452) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 909834881834975240) (lf 3227907) (lf 3227907))) (node (node (lf 188431) (lf 9150404794865009737744) (lf 909834881834975288) (lf 188431)) (node (lf 1646665) (lf 136351656640566) (lf 1646665) (lf 1646665)) (node (lf 16175177963) (lf 122607492333618) (lf 16175177963) (lf 16175177963)) (node (lf 3178809) (lf 7748434228663000907788) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617434119) (lf 3309941) (lf 7305793440084505690132) (lf 2617434119)) (node (lf 11142328850567594852390) (lf 14362001432) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970954113218) (lf 115461539487826) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 972888583004946506) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 981891931620196380) (lf 1062952873400696868) (lf 1140957193)) (node (lf 66524816023577) (lf 12080283692) (lf 66524816023577) (lf 66524816023577)) (node (lf 16644776136) (lf 972854491702034444) (lf 16644776136) (lf 16644776136)) (node (lf 9445872513900345000124) (lf 97859890610184) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3959644171) (lf 13826023502) (lf 972870983906426922) (lf 3959644171)) (node (lf 1581121) (lf 12215287862) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 118753631862820) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 1098993765584617480) (lf 3260685) (lf 3260685))) (node (node (lf 1826967) (lf 131951059927056) (lf 1062968266563715128) (lf 1826967)) (node (lf 1663051) (lf 131953878499386) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 122609103093816) (lf 16040911055) (lf 16040911055)) (node (lf 3547567) (lf 7748515293456293724172) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1812045835) (lf 3473789) (lf 9002983966861419020308) (lf 1812045835)) (node (lf 1466419) (lf 1116978477548273692) (lf 1466419) (lf 1466419)) (node (lf 64327672078421) (lf 105015977410568) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153058410315284696) (lf 1062964973599031378) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 117658683621420) (lf 1062964968028782628) (lf 12013723795)) (node (lf 138001394393267) (lf 1135009369000722476) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 122605479067668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 882798990016725000) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569869) (lf 16107462768) (lf 7453376411968333201450) (lf 51131384569869)) (node (lf 1630403) (lf 13825900622) (lf 1630403) (lf 1630403)) (node (lf 2040049) (lf 105015977410598) (lf 2040049) (lf 2040049)) (node (lf 3522845) (lf 76968364376076) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 113254932512792) (lf 8707836083671761879100) (lf 303139)) (node (lf 15906463941) (lf 138551351017536) (lf 15906463941) (lf 15906463941)) (node (lf 7986896947) (lf 909832140706365500) (lf 7986896947) (lf 7986896947)) (node (lf 3293515) (lf 9003001976861882023948) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1098959680723795988) (lf 1138823)) (node (lf 32438747488267) (lf 100061195714584) (lf 9003002007648207601732) (lf 32438747488267)) (node (lf 100949364644899552838074382) (lf 119860592590926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13724936103172250681444) (lf 945863680263340100) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9887652997285959254020) (lf 837759150552727568) (lf 945849385739436068) (lf 9887652997285959254020)) (node (lf 8929061901273685835922) (lf 864776895999770652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 119311441649815) (lf 129755190755336) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 1099008059235991647) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 810733704834072708) (lf 1116992774085738550) (lf 120952453529638) (lf 810733704834072708)) (node (lf 68723570745373) (lf 14630469676) (lf 68723570745373) (lf 68723570745373)) (node (lf 778319) (lf 1004423673115541524) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 120952453529608) (lf 8657969217) (lf 8657969217))) (node (node (lf 6936696433977169445004) (lf 864770297587662864) (lf 8707836078174203740210) (lf 6936696433977169445004)) (node (lf 118211393167559) (lf 9150449851752004452406) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 1004410480452206634) (lf 1941613) (lf 1941613)) (node (lf 3359023) (lf 6567806579146423091212) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630618117) (lf 3309933) (lf 972858889278521364) (lf 4630618117)) (node (lf 33538124898317) (lf 963880277192015896) (lf 8117540285406610391122) (lf 33538124898317)) (node (lf 184725470298128) (lf 9298239994716249522262) (lf 184725470298128) (lf 184725470298128)) (node (lf 8121147447) (lf 972886383981690950) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 10939432984) (lf 111055640920100) (lf 9731956875)) (node (lf 30239992635415) (lf 9150666010240467468316) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882073) (lf 122604942196748) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304224719085) (lf 81367618715656) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48929945329673) (lf 1080969474624847936) (lf 1062970465587003430) (lf 48929945329673)) (node (lf 1135012671898730652) (lf 113261375242286) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 103360468844580) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 1062957271447273480) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 105562780467216) (lf 1062957271447273528) (lf 86441664369572614215221262)) (node (lf 5973286983) (lf 864793388674187322) (lf 5973286983) (lf 5973286983)) (node (lf 1957999) (lf 972882534818578482) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 882782497342423052) (lf 3391803) (lf 3391803)))) (node (node (node (lf 108861718642823) (lf 3408249) (lf 8707745989688981749780) (lf 108861718642823)) (node (lf 16040452267) (lf 16107044888) (lf 16040452267) (lf 16040452267)) (node (lf 8929206034056095482002) (lf 76972189384712) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515448) (lf 1004423676739420234) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10805715085) (lf 1080953531236483100) (lf 945863679390810148) (lf 10805715085)) (node (lf 1405189058732695576) (lf 864791188308672556) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 67626072694859) (lf 1062972117002059788) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056891) (lf 108856349065224) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1597524) (lf 7231970447087142141994) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 12483723322) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1958119) (lf 122610311200804) (lf 1958119) (lf 1958119)) (node (lf 3178773) (lf 1062970465587003400) (lf 3178773) (lf 3178773))) (node (node (lf 1318945) (lf 819740897712504856) (lf 1099008059235991608) (lf 1318945)) (node (lf 12175328519691862294538) (lf 109964048269376) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 122610042732600) (lf 1974385) (lf 1974385)) (node (lf 3260741) (lf 9002893890470824935436) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9597722763) (lf 3383707) (lf 93461307244580) (lf 9597722763)) (node (lf 11289920813158002606098) (lf 864790094971142172) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327403610133) (lf 122608700391432) (lf 64327403610133) (lf 64327403610133)) (node (lf 8255332443) (lf 1098993765584724050) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 136350381572140) (lf 1098997064119549988) (lf 14161436819)) (node (lf 138001260109995) (lf 1080969471201902636) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 882786897200971796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 972870983906312200) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 16912769148) (lf 7969903260431649685546) (lf 85837127663781805736280076)) (node (lf 11953940565910847266882) (lf 14362771542) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 111063492804646) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 846753699786424332) (lf 3490079) (lf 3490079))) (node (node (lf 1400995) (lf 136347495268376) (lf 9003074060844199149628) (lf 1400995)) (node (lf 15906463885) (lf 113263120072776) (lf 15906463885) (lf 15906463885)) (node (lf 16846332147) (lf 1004418178241675324) (lf 16846332147) (lf 16846332147)) (node (lf 3178833) (lf 801722100888141844) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 909808493555646484) (lf 155653)) (node (lf 1315106069256880132) (lf 1116988373152940056) (lf 8117477227315245695044) (lf 1315106069256880132)) (node (lf 129757137682628) (lf 1135017065582329928) (lf 129757137682628) (lf 129757137682628)) (node (lf 16846315731) (lf 1062954528037240892) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624270987) (lf 3539327) (lf 108856349081636) (lf 13624270987)) (node (lf 102816485367955) (lf 6863008536317934354460) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 111057050353672) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 1062968272133914712) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182728842672787832836) (lf 105565196410944) (lf 93462246801446) (lf 10182728842672787832836)) (node (lf 9224227823600260169882) (lf 981894675969933356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718556701) (lf 909832138022010900) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 882803388063301640) (lf 2023647) (lf 2023647))) (node (node (lf 103914386186381) (lf 819734300642705424) (lf 8117540263416377835562) (lf 103914386186381)) (node (lf 13490495621) (lf 7084387493895012302902) (lf 13490495621) (lf 13490495621)) (node (lf 7181262891) (lf 129755190755366) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 972854491231846412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1597579) (lf 3293533) (lf 7969759133148945661972) (lf 1597579)) (node (lf 129205167055019) (lf 12482723864) (lf 8117540278809540624454) (lf 129205167055019)) (node (lf 1071978770998051014) (lf 14362001492) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 990899682979577924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 10939924496) (lf 97860293378084) (lf 86321394720901)) (node (lf 103366241173652) (lf 8043681221830785957916) (lf 103366241173652) (lf 103366241173652)) (node (lf 9076798002144061571270) (lf 134155384815624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 76969572139016) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 1062952873400696870) (lf 5838921751)) (node (lf 139101174472891) (lf 864790096179101742) (lf 139101174472891) (lf 139101174472891)) (node (lf 876645) (lf 1099000914557960212) (lf 876645) (lf 876645)) (node (lf 17249018049) (lf 909830483788398600) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117414157133615890572) (lf 1134986279256424464) (lf 891816085010481208) (lf 8117414157133615890572)) (node (lf 127008023109831) (lf 9150512902146787754038) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792429613) (lf 990896932791222314) (lf 68726792429613) (lf 68726792429613)) (node (lf 3162419) (lf 7453250294686092181516) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 7305757411287486660628) (lf 13221601413)) (node (lf 59926403915789) (lf 1117005965339246616) (lf 8707854113463434182744) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 138554572243056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130743) (lf 1062958376529264710) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 138549404860440) (lf 134148203675684) (lf 13892706443)) (node (lf 104465887019158) (lf 900815587817930796) (lf 104465887019158) (lf 104465887019158)) (node (lf 12691760790363645214744) (lf 891817738975625228) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 141304224522429) (lf 945837291111350280) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 84628054144109948558278664) (lf 981894680869027912) (lf 7453286339975785627690) (lf 84628054144109948558278664)) (node (lf 516155) (lf 131953073193006) (lf 516155) (lf 516155)) (node (lf 1089999768120737954) (lf 108864469516324) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3227913) (lf 1098987168514752520) (lf 3227913) (lf 3227913))) (node (node (lf 1826977) (lf 113259361976336) (lf 972888576092618808) (lf 1826977)) (node (lf 48933166948361) (lf 9298059835337991585850) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960495) (lf 1098983324385181746) (lf 7449960495) (lf 7449960495)) (node (lf 3350935) (lf 1098955282677432332) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3539321) (lf 9002920916466635718676) (lf 9739988966106397196292)) (node (lf 1974447) (lf 1135043453861691416) (lf 1974447) (lf 1974447)) (node (lf 51132995625029) (lf 12818087944) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130805) (lf 1099000918181838922) (lf 16712130805) (lf 16712130805))) (node (node (lf 3422740499) (lf 12080144428) (lf 972886377069330468) (lf 3422740499)) (node (lf 67623924949019) (lf 1080963973643681836) (lf 67623924949019) (lf 67623924949019)) (node (lf 121510733439179) (lf 105013292875796) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 134148203511816) (lf 1007727) (lf 1007727))) (node (node (lf 14698111115) (lf 14362894422) (lf 8707709972986590625834) (lf 14698111115)) (node (lf 17248559265) (lf 1080969475765698624) (lf 17248559265) (lf 17248559265)) (node (lf 16712081639) (lf 134148203995172) (lf 16712081639) (lf 16712081639)) (node (lf 3375385) (lf 666609714423037964) (lf 3375385) (lf 3375385))) (node (node (lf 4362346521) (lf 1116978477548142616) (lf 8707746011679214305340) (lf 4362346521)) (node (lf 15772377291) (lf 9298086860234290741312) (lf 15772377291) (lf 15772377291)) (node (lf 1974511) (lf 129757338239032) (lf 1974511) (lf 1974511)) (node (lf 3227975) (lf 8117513225325939146764) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 155659) (lf 3342675) (lf 1062930883167944724) (lf 155659)) (node (lf 56628003266567) (lf 109963242962968) (lf 8117513256112264724548) (lf 56628003266567)) (node (lf 1062970471896088716) (lf 136352864600136) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2007157) (lf 891820491177246788) (lf 2007157) (lf 2007157))) (node (node (lf 7453250302387237781643) (lf 1335363) (lf 134148203528228) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 9150404801462079504412) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151174) (lf 122609640030216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250171) (lf 1098997064119607384) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046451145187332) (lf 131953476264048) (lf 909820588183601190) (lf 10182981046451145187332)) (node (lf 68723839311931) (lf 113255335444524) (lf 68723839311931) (lf 68723839311931)) (node (lf 14832853149) (lf 945837291984273428) (lf 14832853149) (lf 14832853149)) (node (lf 1827007) (lf 1098976173398310920) (lf 1827007) (lf 1827007))) (node (node (lf 121506840682645) (lf 79170474541072) (lf 9003074050948594499626) (lf 121506840682645)) (node (lf 56629748359175) (lf 9150422830154240180278) (lf 56629748359175) (lf 56629748359175)) (node (lf 15906726059) (lf 801734198536060970) (lf 15906726059) (lf 15906726059)) (node (lf 3309863) (lf 765688905285812236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1089541) (lf 3162467) (lf 801722101290909716) (lf 1089541)) (node (lf 1053944579064422562) (lf 927847081589604376) (lf 9003074066341757288518) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 16643981396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110105330) (lf 1062957271447494724) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 702640716170477700) (lf 89620666875928) (lf 909824986230177828) (lf 702640716170477700)) (node (lf 134153036538004) (lf 10469670940) (lf 134153036538004) (lf 134153036538004)) (node (lf 9076798001593970114710) (lf 122604942032908) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792886373586534460) (lf 972854491231649800) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 1098986069003108390) (lf 14429642887)) (node (lf 106115557138589) (lf 8855256906177794457646) (lf 106115557138589) (lf 106115557138589)) (node (lf 942183) (lf 93464864047140) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 1062952873400696840) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 12080775184) (lf 1062952873400696888) (lf 221207)) (node (lf 8486430125394151096454) (lf 117659958689846) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590572) (lf 1062972119015325738) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3326259) (lf 8707628891700623392780) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3178869) (lf 8117414150532183326740) (lf 2617319431)) (node (lf 1433647) (lf 131948912214040) (lf 1433647) (lf 1433647)) (node (lf 120410953375891) (lf 105015306608690) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 1098987168514957382) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 945859281344233508) (lf 7600842263877932630150)) (node (lf 35737953558553) (lf 102266661453868) (lf 35737953558553) (lf 35737953558553)) (node (lf 16644776150) (lf 945832893937762316) (lf 16644776150) (lf 16644776150)) (node (lf 139104127525053) (lf 1098959680723648520) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959660571) (lf 113262784577614) (lf 882798990016839722) (lf 3959660571)) (node (lf 1564859) (lf 864791196093382710) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 115461539381284) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 972892974139195400) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 117657408552976) (lf 1062964968028782648) (lf 1826971)) (node (lf 14564270279) (lf 1116994970223018042) (lf 14564270279) (lf 14564270279)) (node (lf 16175194319) (lf 122608700391480) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 8707709956493916209164) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9740205143287027277828) (lf 3391869) (lf 9002956945263654748180) (lf 9740205143287027277828)) (node (lf 1974417) (lf 85767544471580) (lf 1974417) (lf 1974417)) (node (lf 46734814781461) (lf 105014769303560) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956283609) (lf 990907379560972370) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10403094675) (lf 105564055535660) (lf 1098989367538040868) (lf 10403094675)) (node (lf 94905178124558541550600218) (lf 102260219002924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510733373595) (lf 81368088772628) (lf 121510733373595) (lf 121510733373595)) (node (lf 909407) (lf 129749620146184) (lf 909407) (lf 909407))) (node (node (lf 33537050976269) (lf 1080983768276009050) (lf 8117450191423830261802) (lf 33537050976269)) (node (lf 614467) (lf 13423247432) (lf 614467) (lf 614467)) (node (lf 2040039) (lf 105015306240038) (lf 2040039) (lf 2040039)) (node (lf 3375389) (lf 7969660049559096819724) (lf 3375389) (lf 3375389))) (node (node (lf 12953329809) (lf 102258474057752) (lf 8707809062073997606972) (lf 12953329809)) (node (lf 129206509461643) (lf 119859653066816) (lf 129206509461643) (lf 129206509461643)) (node (lf 1990771) (lf 882810542942093372) (lf 1990771) (lf 1990771)) (node (lf 3195211) (lf 8707836057283482812428) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 882786895388786708) (lf 1204357)) (node (lf 10847144912192639614982) (lf 837769590141796376) (lf 8707836088069808390212) (lf 10847144912192639614982)) (node (lf 7449731147) (lf 1135020364117213262) (lf 7449731147) (lf 7449731147)) (node (lf 66528306045013) (lf 909834883244310596) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9887580933094851559428) (lf 89619861700624) (lf 882798990016725028) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 9150422815860589019164) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 135804250415315) (lf 122610042732552) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084845) (lf 1098999268176199772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85771907383428) (lf 107214598209590) (lf 103358120001574) (lf 85771907383428)) (node (lf 35738221912093) (lf 688172) (lf 35738221912093) (lf 35738221912093)) (node (lf 1826911) (lf 1004421474092253204) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 111055640920072) (lf 8658067521) (lf 8658067521))) (node (node (lf 121506572181645) (lf 85771570872336) (lf 9002893911361545863218) (lf 121506572181645)) (node (lf 98531217785703672605851654) (lf 864791189650931766) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 846770194809847850) (lf 16846250155) (lf 16846250155)) (node (lf 3375405) (lf 891789696731234316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 891794094777892884) (lf 4630585349)) (node (lf 33538124898341) (lf 1135012667535654936) (lf 8707836091368343273546) (lf 33538124898341)) (node (lf 7583899665) (lf 131955757547606) (lf 7583899665) (lf 7583899665)) (node (lf 138555110105268) (lf 1099000917779185732) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 3154239499) (lf 102265520603160) (lf 103358120001572) (lf 3154239499)) (node (lf 65424767508531) (lf 131951865233436) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106603545) (lf 1004396184787566604) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067180253) (lf 81366276538376) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759301641) (lf 981890282822516800) (lf 990910671452045350) (lf 31337759301641)) (node (lf 864795044787683484) (lf 9150449847353957941294) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990887) (lf 12818251812) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 945863679390810120) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 7084387473004291375120) (lf 945863679390810168) (lf 778263)) (node (lf 4899528773) (lf 138550679928886) (lf 4899528773) (lf 4899528773)) (node (lf 16980484331) (lf 860290894866645042) (lf 16980484331) (lf 16980484331)) (node (lf 3211577) (lf 7969795157547918180364) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 7748515297854340235284) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 1080981565829988376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 118760074371160) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393785) (lf 972888576562495562) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 2214731785) (lf 10940022812) (lf 1098981670956531748) (lf 2214731785)) (node (lf 1405158271937331224) (lf 1474604) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1794139) (lf 1004421473555382284) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 3758391304) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6107389979) (lf 1135020368882270286) (lf 990885382684344362) (lf 6107389979)) (node (lf 70922862534689) (lf 1116992775226589238) (lf 70922862534689) (lf 70922862534689)) (node (lf 7449927719) (lf 122610042732580) (lf 7449927719) (lf 7449927719)) (node (lf 3293453) (lf 990910671452045320) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 136349106503696) (lf 1098997064119550008) (lf 1564815)) (node (lf 12175328519692063694914) (lf 136351925076026) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 115461539381304) (lf 16040911023) (lf 16040911023)) (node (lf 3178821) (lf 7969876222341210996748) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 3506557) (lf 8707854076080038838292) (lf 2885787659)) (node (lf 32439284424723) (lf 810743600907665436) (lf 32439284424723) (lf 32439284424723)) (node (lf 51133264076821) (lf 107756703440904) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056315) (lf 1062964968028889170) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 119857706909740) (lf 1098993765584617508) (lf 14161207443)) (node (lf 103916399583387) (lf 900825483422728236) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 860290892853379092) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 891806189405683720) (lf 2105583) (lf 2105583))) (node (node (lf 85835946946058649289785356) (lf 16107724912) (lf 8707755008982864412714) (lf 85835946946058649289785356)) (node (lf 1663171) (lf 1474644) (lf 1663171) (lf 1663171)) (node (lf 1974473) (lf 107764957872166) (lf 1974473) (lf 1974473)) (node (lf 3359007) (lf 765688905285795852) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 5637505048) (lf 9002983988851651575868) (lf 319523)) (node (lf 13624713357) (lf 9150666030031676768320) (lf 13624713357) (lf 13624713357)) (node (lf 8255332403) (lf 1004413780195098684) (lf 8255332403) (lf 8255332403)) (node (lf 3342667) (lf 9003074034455920082956) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 765693304271880212) (lf 1204359)) (node (lf 58827831894059) (lf 12214255640) (lf 9003074065242245660740) (lf 58827831894059)) (node (lf 131405532717255) (lf 131955220676686) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936103172250681428) (lf 1004418178778546244) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 9887652997286160605188) (lf 864780748316999696) (lf 972870983906312228) (lf 9887652997286160605188)) (node (lf 103915996995733) (lf 105563585773596) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804250415255) (lf 129749620613128) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329366077) (lf 1099008066416705644) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 98966516703364) (lf 1135007172595253302) (lf 129749620293670) (lf 98966516703364)) (node (lf 11658900734477227884572) (lf 16107044908) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1827035) (lf 1062954525352886292) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 129749620293640) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117288054694580748428) (lf 900799095143497744) (lf 9002983983354093436978) (lf 8117288054694580748428)) (node (lf 127007486189767) (lf 9298023804341949300790) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129722712109) (lf 945860936517435434) (lf 62129722712109) (lf 62129722712109)) (node (lf 3408175) (lf 765688906225369100) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483200005) (lf 3342701) (lf 990873288056438804) (lf 2483200005)) (node (lf 59927477723179) (lf 13422362648) (lf 8707836095766389784658) (lf 59927477723179)) (node (lf 1728595) (lf 131956025983066) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 972886377539240006) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 13086916632) (lf 115454224302116) (lf 9731956871)) (node (lf 65424633258023) (lf 9298275991627431346204) (lf 65424633258023) (lf 65424633258023)) (node (lf 66526426865737) (lf 860290892316508172) (lf 66526426865737) (lf 66526426865737)) (node (lf 141304224719069) (lf 846758097832804360) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 48932092846101) (lf 1080971125838446656) (lf 1099008059235991590) (lf 48932092846101)) (node (lf 1135011022429913244) (lf 981880382318870574) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1925315) (lf 122608163455012) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 1098986069003108360) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 9150449830861283524624) (lf 1098986069003108408) (lf 1319067)) (node (lf 4899528713) (lf 105565599039546) (lf 4899528713) (lf 4899528713)) (node (lf 7584211051) (lf 972875382422962226) (lf 7584211051) (lf 7584211051)) (node (lf 3473723) (lf 891789696731381772) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13745036271623) (lf 3424633) (lf 9002893894868871446548) (lf 13745036271623)) (node (lf 131403384971407) (lf 16643981336) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076883) (lf 122604941836296) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950812216) (lf 1062960575552520266) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87970662170764) (lf 1116982328255512604) (lf 972885277557686308) (lf 87970662170764)) (node (lf 1531963) (lf 900819985864507436) (lf 1531963) (lf 1531963)) (node (lf 67626072694811) (lf 1098955282677751820) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056887) (lf 111055640756232) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 131954482479188) (lf 7453331375972059414570) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 1135009372759359546) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2023655) (lf 129755190755364) (lf 2023655) (lf 2023655)) (node (lf 3195157) (lf 1098999263142838280) (lf 3195157) (lf 3195157))) (node (node (lf 2214830105) (lf 864776894657298456) (lf 7305793462074738245692) (lf 2214830105)) (node (lf 99740291233317385788735498) (lf 9150485886046581620800) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211053) (lf 120959097602104) (lf 7584211053) (lf 7584211053)) (node (lf 3293509) (lf 8707754992490189996044) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10403029131) (lf 3408255) (lf 97859890626596) (lf 10403029131)) (node (lf 11289920815357025861650) (lf 900818891990171676) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 64327672045637) (lf 108864469516296) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 1099000918718709842) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 138549404860460) (lf 1062970465587003428) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 1116998268757737516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810525) (lf 1004410478975811604) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 990885382684229640) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 16913031292) (lf 8707773023381373927466) (lf 85837127663780156267462668)) (node (lf 11953868501719538221060) (lf 14631207002) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7449976939) (lf 115461539381286) (lf 7449976939) (lf 7449976939)) (node (lf 3522847) (lf 882782497342259212) (lf 3522847) (lf 3522847))) (node (node (lf 1466531) (lf 98967723819032) (lf 7969885260326791331908) (lf 1466531)) (node (lf 15906611397) (lf 9150512912042392404040) (lf 15906611397) (lf 15906611397)) (node (lf 16443662547) (lf 972882535489667132) (lf 16443662547) (lf 16443662547)) (node (lf 3211601) (lf 81367618846740) (lf 3211601) (lf 3211601)))))) (node (node (node (node (node (lf 90119) (lf 3227987) (lf 945837291111481364) (lf 90119)) (node (lf 10773348923200854310916) (lf 100067638165528) (lf 8707773037675025088580) (lf 10773348923200854310916)) (node (lf 120959836651660) (lf 117661166649416) (lf 120959836651660) (lf 120959836651660)) (node (lf 16846315699) (lf 1062972120223285308) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476885643) (lf 89619861889040) (lf 111055640772644) (lf 11476885643)) (node (lf 133603213615283) (lf 7084369465202851627036) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 122609103093768) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 1062968266563772504) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187346) (lf 119858848358490) (lf 846770192460890150) (lf 10182981046451145187346)) (node (lf 1548349) (lf 13422362668) (lf 1548349) (lf 1548349)) (node (lf 1567303803656110108) (lf 909808494965243924) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 2023615) (lf 909824986230177800) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730843) (lf 864770297587499024) (lf 8707836073776157229098) (lf 121508719730843)) (node (lf 109964384813188) (lf 837769591886659638) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040960235) (lf 134153237332006) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 990868890009763852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335443) (lf 3342685) (lf 8117333085738890510356) (lf 1335443)) (node (lf 129204361715851) (lf 1116994970222805016) (lf 8707836089169320017990) (lf 129204361715851)) (node (lf 999912930287337614) (lf 14630469716) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 990899676537126980) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731940485) (lf 13087408144) (lf 846774590507466788) (lf 9731940485)) (node (lf 134153036538034) (lf 109961632350236) (lf 134153036538034) (lf 134153036538034)) (node (lf 8191327264458147414166) (lf 860268902083624972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 846753699786227720) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159251) (lf 12483584058) (lf 891820483057057830) (lf 12282159251)) (node (lf 103916399665309) (lf 12081020974) (lf 103916399665309) (lf 103916399665309)) (node (lf 942181) (lf 12818104356) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 945859281344233480) (lf 17248952513) (lf 17248952513))) (node (node (lf 270363) (lf 95667175669776) (lf 945859281344233528) (lf 270363)) (node (lf 118211393151111) (lf 12214501430) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630956) (lf 990885382885965866) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3227955) (lf 7748398199865981878284) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 7453331363877431509012) (lf 13221666949)) (node (lf 59927477723149) (lf 1135020364117164056) (lf 9003002018643323879512) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 9298276037806919712880) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577880279) (lf 1062958370959122502) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 89620667007004) (lf 882808885621522468) (lf 11745222791)) (node (lf 135252682399922) (lf 95663149137964) (lf 135252682399922) (lf 135252682399922)) (node (lf 136903762043081) (lf 891789698409218060) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664527069) (lf 972858889278226440) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 84628054252200188107210772) (lf 13423108168) (lf 8707664936990316838954) (lf 84628054252200188107210772)) (node (lf 516151) (lf 136351119769646) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 122608834625572) (lf 7852630117) (lf 7852630117)) (node (lf 3260681) (lf 972888576092618760) (lf 3260681) (lf 3260681))) (node (node (lf 1269911) (lf 981863889644453904) (lf 1062960569982206008) (lf 1269911)) (node (lf 5973286921) (lf 113262180548666) (lf 5973286921) (lf 5973286921)) (node (lf 7449731119) (lf 105015977410616) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 7231970430594467725324) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205138888510980100) (lf 3187075) (lf 7969939277134040809492) (lf 9740205138888510980100)) (node (lf 16174669969) (lf 98966515843100) (lf 16174669969) (lf 16174669969)) (node (lf 64327672045651) (lf 6375637000) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905775554777) (lf 972892981051457618) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422773267) (lf 100066497314860) (lf 1062958370958917668) (lf 3422773267)) (node (lf 67623924883483) (lf 1116992771199516716) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139091) (lf 860280997248581652) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007711) (lf 3758407688) (lf 1007711) (lf 1007711))) (node (node (lf 14698373275) (lf 1135024766928781398) (lf 9002857878166480322602) (lf 14698373275)) (node (lf 1153027620231151776) (lf 1116998272784728128) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175128777) (lf 134155384815652) (lf 16175128777) (lf 16175128777)) (node (lf 3408153) (lf 6936642381429482881036) (lf 3408153) (lf 3408153))) (node (node (lf 4362346513) (lf 1134992876326060056) (lf 9002893916859104002108) (lf 4362346513)) (node (lf 14698504331) (lf 12885590080) (lf 14698504331) (lf 14698504331)) (node (lf 17248952557) (lf 134153237332024) (lf 17248952557) (lf 17248952557)) (node (lf 3293511) (lf 8707809035685718540300) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 1098959680723779604) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 1474584) (lf 8707809066472044118084) (lf 56628540137479)) (node (lf 129757137633420) (lf 138551887888456) (lf 129757137633420) (lf 129757137633420)) (node (lf 68727597867123) (lf 891820484734795844) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1155085) (lf 89619861536784) (lf 801734195516096548) (lf 1155085)) (node (lf 133602945163411) (lf 7084387479601361141788) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215151126) (lf 118753161895944) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 1099000919121363032) (lf 16846119099) (lf 16846119099))) (node (node (lf 99516339626131) (lf 138550546030716) (lf 972870983906312230) (lf 99516339626131)) (node (lf 33539064438813) (lf 13825065004) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103053766813) (lf 1004418175557320724) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 103358120001544) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 103914654638221) (lf 9663873040) (lf 846774590507515954) (lf 103914654638221)) (node (lf 56630687883271) (lf 9297996782744185028662) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 105014769418282) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 76969572352012) (lf 3326247) (lf 3326247)))) (node (node (node (lf 872488965) (lf 3228003) (lf 9002812830075578630164) (lf 872488965)) (node (lf 1053937981793255562) (lf 105558753935384) (lf 8117513259410799607882) (lf 1053937981793255562)) (node (lf 7583948873) (lf 16912449620) (lf 7583948873) (lf 7583948873)) (node (lf 1135043461982863540) (lf 1062972120760156228) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1140973579) (lf 10939105304) (lf 972875381952888868) (lf 1140973579)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 105012756004876) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 990868890009567240) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 972886377069330470) (lf 14429905047)) (node (lf 139101174472885) (lf 9150404811357684154414) (lf 139101174472885) (lf 139101174472885)) (node (lf 942187) (lf 122606955348004) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 1098981670956531720) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 7084369458605781860368) (lf 1098981670956531768) (lf 221199)) (node (lf 8486466154191170060422) (lf 119858981978166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429788193594314358828) (lf 1098983323848310826) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3359031) (lf 9002776796880513089548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3228021) (lf 8707709960891962720276) (lf 4764803079)) (node (lf 25841409253391) (lf 136347495596056) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092909203) (lf 12818571320) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 1099000917913403462) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 927831143905607708) (lf 972880879511109668) (lf 1187857)) (node (lf 66524816023607) (lf 105565196386348) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354006221000) (lf 1004418175020449804) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445872513900345131228) (lf 2550431752) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107144219) (lf 981897981551394894) (lf 891806189405798442) (lf 6107144219)) (node (lf 1564855) (lf 900819993112412214) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 122609640030244) (lf 7852564517) (lf 7852564517)) (node (lf 3195149) (lf 990907372917112840) (lf 3195149) (lf 3195149))) (node (node (lf 1237135) (lf 9298122862643030704144) (lf 1098993765584617528) (lf 1237135)) (node (lf 14564270277) (lf 117660227125306) (lf 14564270277) (lf 14564270277)) (node (lf 16040943823) (lf 122608834625592) (lf 16040943823) (lf 16040943823)) (node (lf 3506497) (lf 9002857861673805905932) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3416479) (lf 8117540251321749930004) (lf 1138699)) (node (lf 16174817425) (lf 981870486713892892) (lf 16174817425) (lf 16174817425)) (node (lf 64327135158293) (lf 12818251784) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712114393) (lf 990907373118521426) (lf 16712114393) (lf 16712114393))) (node (node (lf 12013707411) (lf 10939433004) (lf 972892974139195428) (lf 12013707411)) (node (lf 103916399648939) (lf 12482723884) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855819) (lf 105013293023252) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 93462246801416) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 1135026963804553306) (lf 8707746001783609655338) (lf 51129237020685)) (node (lf 680003) (lf 1135017069340753992) (lf 680003) (lf 680003)) (node (lf 1892553) (lf 12818251814) (lf 1892553) (lf 1892553)) (node (lf 3391773) (lf 8707529812508821061644) (lf 3391773) (lf 3391773))) (node (node (lf 105563922071696) (lf 105557411594264) (lf 9002956967253887303740) (lf 105563922071696)) (node (lf 8634058124478159274122) (lf 131954281152576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 882808887433527356) (lf 7852679251) (lf 7852679251)) (node (lf 3244363) (lf 9002983962463372509196) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 972858889278373908) (lf 1335429)) (node (lf 1400875) (lf 900819985864507416) (lf 9002983993249698086980) (lf 1400875)) (node (lf 7449731143) (lf 117661569302606) (lf 7449731143) (lf 7449731143)) (node (lf 68727329300565) (lf 1004413780731969604) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 9887652990688889487364) (lf 98966986424336) (lf 891806189405683748) (lf 9887652990688889487364)) (node (lf 8929043885775664726162) (lf 9297996768450533867548) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441748119) (lf 120952655151112) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889558125) (lf 1098999263142862940) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 98966516703378) (lf 12215148598) (lf 107756703383590) (lf 98966516703378)) (node (lf 68723839311917) (lf 136347495596076) (lf 68723839311917) (lf 68723839311917)) (node (lf 778331) (lf 990896931314827284) (lf 778331) (lf 778331)) (node (lf 8658034801) (lf 115454224302088) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730837) (lf 98965710536720) (lf 9002902918560800620594) (lf 121508719730837)) (node (lf 98531217821732469624815622) (lf 105565330604086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 882810541734133802) (lf 15772246187) (lf 15772246187)) (node (lf 3391789) (lf 972854491231862796) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 909808493555810324) (lf 1409392645)) (node (lf 24741897609229) (lf 927851479636181016) (lf 9002983996548232970314) (lf 24741897609229)) (node (lf 184723188547600) (lf 136353804124246) (lf 184723188547600) (lf 184723188547600)) (node (lf 2023543) (lf 909835989198389318) (lf 2023543) (lf 2023543))) (node (node (lf 3154239495) (lf 105564055535640) (lf 107756703383588) (lf 3154239495)) (node (lf 31339772698647) (lf 136349911810076) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 860285394758287372) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067180221) (lf 765693303332175880) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31338296188949) (lf 12886237248) (lf 1062968266563715110) (lf 31338296188949)) (node (lf 1135012671898730676) (lf 7600959373956556062766) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892547) (lf 14965735460) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 972885277557686280) (lf 3285391) (lf 3285391))) (node (node (lf 516111) (lf 102264245534736) (lf 972885277557686328) (lf 516111)) (node (lf 48933166964805) (lf 9150666024534118629430) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980517101) (lf 882810542271004722) (lf 16980517101) (lf 16980517101)) (node (lf 3277113) (lf 9002812825677532119052) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 7969876226739257507860) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 1135024762163740696) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 120959097626716) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 1004421477716131914) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 10469531676) (lf 891820483057057828) (lf 10035172900632860393480)) (node (lf 1405189058732695606) (lf 138550545711148) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 51133398278219) (lf 1004423672578670604) (lf 51133398278219) (lf 51133398278219)) (node (lf 9335178535360133824700) (lf 103358119837704) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10537361555) (lf 117660831105108) (lf 1062942977796014122) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 864793395116638266) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798631) (lf 120959097602084) (lf 7986798631) (lf 7986798631)) (node (lf 3326221) (lf 1062968266563715080) (lf 3326221) (lf 3326221))) (node (node (lf 1826959) (lf 138548129792016) (lf 1062970465587003448) (lf 1826959)) (node (lf 12175256455500754599946) (lf 138550948364346) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 122609640030264) (lf 16040714415) (lf 16040714415)) (node (lf 3195205) (lf 8117450174931155845132) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 3539325) (lf 9003001981259928535060) (lf 5033271307)) (node (lf 11289668611578869858322) (lf 95667980976156) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327403610181) (lf 107764957872136) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615707) (lf 1062972121699680338) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 1335340) (lf 990910671452045348) (lf 12013756563)) (node (lf 138001394393259) (lf 105558753935404) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 846758100181942292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 909820588183601160) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 16644333688) (lf 9002902914162754109482) (lf 85837127537679366701088780)) (node (lf 1728707) (lf 131953475846228) (lf 1728707) (lf 1728707)) (node (lf 2040009) (lf 122608700391462) (lf 2040009) (lf 2040009)) (node (lf 3408159) (lf 801717702841630732) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 117653515894808) (lf 8707854098070271393852) (lf 352291)) (node (lf 15906611403) (lf 9298239982621621616704) (lf 15906611403) (lf 15906611403)) (node (lf 7718199347) (lf 945860937725395004) (lf 7718199347) (lf 7718199347)) (node (lf 3359055) (lf 81366410887188) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 6936741465019331723284) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 1080963973643681816) (lf 9002920943954426413126) (lf 90068884478223274941366282)) (node (lf 113813078204559) (lf 136353267253326) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724918087124272316500) (lf 972885284470063172) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 86321394720907) (lf 878307490117713936) (lf 990885382684229668) (lf 86321394720907)) (node (lf 134702859460787) (lf 9150449837458353291292) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804116164807) (lf 129757338238984) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 666609712007053320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237015) (lf 864793393975787578) (lf 134148203675686) (lf 1237015)) (node (lf 11658900736126696652828) (lf 16643981356) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 1827031) (lf 1062972117538930708) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 134148203675656) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615939732) (lf 927820693310373904) (lf 9003001997752602951730) (lf 8117414157133615939732)) (node (lf 113812943986823) (lf 109963377180726) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792478765) (lf 1004418177033715754) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457327) (lf 6936741460621285212172) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 1062930883168108564) (lf 4630683653)) (node (lf 59926403964941) (lf 1117002666804314136) (lf 9002984000946279481426) (lf 59926403964941)) (node (lf 50033618231379) (lf 136354072559706) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 1004421477447696454) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 1335320) (lf 118753161838628) (lf 11745239183)) (node (lf 93696104730989123407855638) (lf 98967723819052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972287513) (lf 882810539720867852) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719037) (lf 882786895388639240) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31338296188937) (lf 1116998271643877440) (lf 801734195918815274) (lf 31338296188937)) (node (lf 1135012671898681500) (lf 11677630510) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1925283) (lf 107764957872164) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 945864778902454280) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 9298023783451228373008) (lf 972886377069330488) (lf 1319063)) (node (lf 48933166964745) (lf 9150449853951027707962) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211047) (lf 990896933328093234) (lf 7584211047) (lf 7584211047)) (node (lf 3506491) (lf 972854491232010252) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852209159) (lf 3449251) (lf 7969885233938512265236) (lf 40133852209159)) (node (lf 1071961176664260750) (lf 16912449560) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 105013292728328) (lf 48933972369477) (lf 48933972369477)) (node (lf 13872496543863466033208) (lf 1062972121162809418) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1204243) (lf 1134996726765027356) (lf 990899676335603748) (lf 1204243)) (node (lf 33539064487979) (lf 100061195714604) (lf 33539064487979) (lf 33539064487979)) (node (lf 104575551798932480008470554) (lf 105013292859412) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 118753161674760) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 136350381572180) (lf 7748479281151949111338) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 900825490670551104) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892551) (lf 129749620613156) (lf 1892551) (lf 1892551)) (node (lf 3277077) (lf 1099008059235991560) (lf 3277077) (lf 3277077))) (node (node (lf 2214830097) (lf 900805692213133336) (lf 7748515319844572790844) (lf 2214830097)) (node (lf 14698537163) (lf 9298059838636526469184) (lf 14698537163) (lf 14698537163)) (node (lf 8657969261) (lf 120952655151160) (lf 8657969261) (lf 8657969261)) (node (lf 3342661) (lf 9002902897670079692812) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11476770955) (lf 3441023) (lf 3758407716) (lf 11476770955)) (node (lf 102816619602099) (lf 12080873500) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995510293) (lf 108858027065352) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 990910678095855704) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 107214061338670) (lf 1098999263142838308) (lf 1220629)) (node (lf 9224227824150620029098) (lf 1135012667535654956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605909) (lf 891817739512496148) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 1062942977795899400) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 1135039058432458864) (lf 9002920928561263624234) (lf 85837127663781805736230924)) (node (lf 11953940559313576148996) (lf 16107602032) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 8255283307) (lf 118760074313766) (lf 8255283307) (lf 8255283307)) (node (lf 3178789) (lf 891789696731217932) (lf 3178789) (lf 3178789))) (node (node (lf 1315075282931302404) (lf 819750793317302296) (lf 8117459212916736180292) (lf 1315075282931302404)) (node (lf 14832672909) (lf 963880277192114248) (lf 14832672909) (lf 14832672909)) (node (lf 16443662515) (lf 990896933999181884) (lf 16443662515) (lf 16443662515)) (node (lf 3244369) (lf 846758097832935444) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p38550 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13ce28e84f287df0dd41f744278a42109a212c521084910ae290842a858f0d3c16342cb869e0b2a229c37708a50c161a6830485ff0d3417f42fd869a0bf2118c1fb04610a4e0fe8292852f07f414b445b86ee116a22ac37708a90ebe1b983ae895b147c25644ab8a3e12aa254c51f09510b161a782c485930d3c164429b83fa0a6a14ac1fd05290a660fe8298846707ec11943b186e60ec21d6c37307590ea61b983a887570dcc1d5445986ee1162252c51f0949129e28f84a686cf0d2c1b353618b9a498227dc51d09f513de28e84f689eb147427a44f98a3a13e2997c377265d4c660fd9318a52f147c94b41a583fa06923f5c34f0fd54ba613d92e902154d7e0cb81168ed3217c3b4512da16e120c86247778eee06ea80bd017203644e423c912ca5f74bec1c04811905620423d8c85f0f614d7630f935b87021f74429535981c22bc29abc259010608ba9aac76110a54d4e06380c300550e061b48380a6a34d44230847b08ee41529a8d35108de11ac82b5351a0ce120c905534f8d06143c369445786ee115a80bd34f2252120c80b534f88f611dc80a534d83c20c2c0a68178a69711bc90647738fa61dca9a4c1550cfa10fc27053478d0a0bfa992d32521b6400423490de8b9713042598a528b93172c2e4854490bb217c42e4eafa68e3abc0b881731d3d3abe764816d1d5d4d1e75e8ea702de3caa9a2d05d242e118c9085343a0ee486c2369240a6831bcc37d86ce95e30da401f810925f60e0222bc60908ad29ce5788a9f152a0c24539533f8a3e192c1d084aaa67b41448f7846d23cd115e07d8456a677140461f44df829e10fc26f532b86ea165c2a24af1a6562bf41858af0a673010c9424301869a0c0299bc0f108b14cce9998d5aa66b147c26653339a9e11746aa53318dea161c36a532f8a3a147c229427b83f209ea996c46308da3cda995c30f062a2efa994c37701e2115a993c68506013d3e9938f4f08c63d52993c47508d23d32992d325200e1194805532588fe11b487852c78e3e4b1a991c72106cd4c861bb84568e9320a43a45203a406104c90442bd8aae17cc15e8531042a1cfc41a531f83d20cac288931a86070d34181531d869a1a14181531b82b6068298cc597011608c298bc5d50ba215121bec36906f94c560fb807504414c4e2618c06a62312ec25c8c0ca61f4c3c0a0813b1ec94c3e7df81391ed92d9e2c181f700ea4bb411087910e992d56777901d0276454a509ca1316ce2d341698b5496cf0b341688b669427284c50382cf14154c3601d9306a6170d342fd85ff05fd4c260fb807904414c1e2a483828fbb20a43ee530581c600f4237929926074a4c084476190521d82980c5eb0bca1c3a97fc6c90c5d4bf63658634a5f71f7c3b1c7c50ec54be697c848108d23d4a97ccf4f08de3d7297bc7010dfa097a97ac7210da94bce2e1834901620952421c86d10de210a978c71506b54bbe1b4854906fd4bb603a92b6a5d7151c34e85aca5d31e943ad52e7a5a61c7438752e586e6148428f83b0a5c7050409d90328f4b219c3d252e18182037296fd2df0a9e152c90e52dfa1c2151c87152dd81f6116a15fc347057d4b6e3a187d6a5b300d41bf52d786e6015c06583b0851f00ac932828f05911e6e43d879aa5ab070c0ea80dc8edf21bc3b752d38d0219fc2a252d18b1e1762967c14f09c510a629080cb08514b3602186d900554b2e33e815505d54b261a6868d258f172438752c58a3a0d34347870e834b182407d82968347068c0de81a4872f156402a8396a587080c960c067257f1e043a1c8690e854af638f86ce8b57080c2d592bb90721e0a95cc69b0b594ade01792b581a6025a959c6cd06754ac634d84810c41081e0f98039048a081a957c1f3046a081a956c0ad030206240ec52ab86fe16b4954c7d91073215c41c52a78d3a188239dc7dd0e764a963c382028e6f1cdc42886208fd7193c09782c88e5b1fac39692a38efe080a950c7eb10ce1f521c3c02500260e1a94fc19502294a762a6803f09060e0a2f3c5e70bc61c3a94dc46f01c6042a94cc54f040d4a5e327812f09514a5608592938f0a1d7e41f875ea5231fac433874ca51f1994335870ea51b0524945c66125131dac415886285830d1c090863b05821984943c7af10f6216208ec68309ed045e08e8015022d4a1603f80ac8b5f19a4338870e8b5716bc29285aaa50716042d6528186e20f3c1c3527f8d1a0bfa93ec5450bb217ec38741138226008436c80db01591b6607680eb03b110a62eb84288daf1b5c37886d8a4b707f4150925a8f1f1484214473f8e7e1e3a93dc78d0fcf20a43f3527990ce1faa3f0c72d0fc149de2c1858121311e46433879090131cc43f647e38e6e20223d4c7370f511cc639887e2a4eb1fbc42b8806a4e70dc41c352718b5a49be3f58867106d49b6077811a8fe71cec3f9478b90ce1e2a3d3c7a70f27215c3c9526b81e2046a934c1e9014a0672933c129025a00aa932c12b024e00aa931c68302ba13da930c51d07be10a20dbc1b7035e19e417686a924bf1ee443d886a86bb0d0c1ae525d8122035a92dc0ef0bfe0a5a92cc1bf038e068292bc1c103920682101c1f30405495637c86f102b60c02929c0430235494622f847120d1493e1b4847906f94936926924f005e00cc7b0524fa49a3ad401c8e9ea49b00c401b803d1d41) (ReplayFast.packedGroup 6 0x4994015828105914b3603f81fb25994c4e2818501185d4c4625d84c1184912de9888a5d147a12dc5295311a6224c4c61b5441963e2c1c26189f8a87f05c40b98f6ca87b04bc256543b81f203d40ec5439869a056c0ec543782b60c0aa1ac15d07ca13e20a4c063029150ce1f08544a8630b3452e542f83d64c8a9ecc22f0b9e4f62a16cc4313aa10cc60f542b8bae032c21553ff824a4ffa9c6c30904324e32a14c4290196175c98c825ea84f011c08c542585da0d74a11c7bb0f91508603f93c2a83f09c4a0ec1eb06624c8a9e1c58d045d1e6619593c28dbf0864184824b0f2a1e643cd87cd04aa1b7c1ae541b82b64c9aa0cc5ff0c61505e3e3835ea82b4ff40b393910605504e33e93eea817502c0b08292a823013410a540b834a502c14a540f8b2a08c2a06c6770d514fc69f88178a817181c27b5409824e0b12a03c0ef0525501609784aa836f08640db540386ee0dd427a53ef84324bcc9f782eca803086497953ff8c7a0afa9fec3e727f7059427c53f987be1bc437a93f789f24fd60e4878ea7e71dcc0bd53f18ee21efa9f7c7bb0f394e3e0a68679271e05ea3bac7690ee94fb63b986a6a7d7010c05644e1829e13829f4c1c909f14f9e04b93e58eae1f7a9f1c7ef0e654f860f492e0a7bf1c0436a53dda4ae03729edc7690f960d7a9ecc5970f1d4f5e2b183aea6fb1a0c9be53d5873e109a9e9c53b0c614e46117822b0b2e4e429e8c68104614f3e0818176a79b0d740bd93cb8ee21f3a9e4d39907014eb60a693aca78f055c0ac802aa75b0c4c9d64149824205229e2c15d03414f0e0ad931ca7831bcc37d86d4a77f16b43ab883ca77b191c38746038c061c3a9ddc5c704a94ee60f5931aa76f1a3418153b586363f329d9c14d061605ea9c4c31927114ec610b92f2a75f05349d6c67905d94eae2c6822ca7531c549d3c35d0d5221443e453a584320bb29d1d3650f9a4e8642385e0a73f05749be539d83d202a4970539b840a4e663c487dea72f499416553958d1e13ea9c9c103028d0a46344815f05220c129c8c16709f14e3e35487738ee621da9c6c1550cfa0bb29c5cfa9048a461a9c4c71506b94e1e2af8424a68b4d140a2538582ba13e29c1c1c901b94e060a7850326ff19dc271537d87be13e29bdc54b26f309141039377a57616b29bac3df08514c16420879b0f724c1412a41b78cf21aa40db886b0f3609529b9c3df26e3059c34784f8a6df0e6c213536d820605e29b5c39b08564da638184aaa6cf07849b2c71b06b94d8e00d8230a6bb1a0c27c53578db60d729a4c7d110954d163b78766a60f1dac3e75305835e0bb2978c7e30fb54bb633b84e0a5b3214443c52cf881e10241ef8512a58f1ce43bd52c3837620d295cc5cd08554ac62a6935ca55f0f2c25552ad873612aa955c0fb0c120a62089c04302254a6602192ac851f0d3c147525d86d24aaa15ec1f50579493e01992c296cf4d449a244df8a2e137a160c2d1058122162a392b09107153c95348818a8e4ae243fc1df24b921ee28b934890df08fc5b3486d8d024b1a434c34325e1219e0f9930490bf0da4983485786d24b62424c23f25d920ae28b92ce905300f494c48218a9e4aba13bc1f904ed07fe0f981fe86bf0d0c1af425586920952110c1f70441087e0fb821e87bb0db41ee439186d60e4210ac1f50429084e0fa8212842307d410842578692095a1ecc36d07b1094e1a48252840b07cc102420183e6080213ec1f904f909e60fc827886b70d0c1ad435986860d621abc34306ad0dfe1b4837e8fa700fc927437b86d20dea1c1c369070511161b7844487270dac1c9439586d60e521ccc36b073111061b7844088930dbc224444386de110a271c51709c51de63e987788fa31f4c3e847c18fa61f023d1c7d30f4506ee41581ba8ee320ac3b847c5905620823acc82b0eb11dae415876a801f1f1400747898f8a1e223abc7c50ead1d2e3e2874a8f5b1f143d6473990521ce2412c82910491d564148754901720a440548479092211a3fcc8490ff11e7e424879e8f3321243cc480f90be203a428c86f10d9206e437881a8f7721bc3dd479790de1e5a418c87b10611cf643d873c903321ec40c47f790f61fda3dcc87b0f711ebe43d87ae907f20fc4284817907e205a3e1c83f0f851ede41f87b69047215c41147ff90ae1ffa3f7c8570fdd1d4642b8750902b21a440a47fd90d21ff23dac8690f6920b6433882c8e57219c395480590ce2012377c8810ddd21f644286ee90f321f4377483591061bba419c87f0ddd20c643c86ee8a6320c4298482f905e14c2416c82d0a611df641a85308ef720cc29841bb8ef606ea3bcc77d03751dd63bc81ba8e7b1dd40dd400f8e7a003a39cc739001d1cd639a800e8e671ccc007472f8e5e003a395c72b001d0ba61a282e885d70d1417542ed868a0bb2270c51709c1123628c848c891f146424744918a32124220dc51b08350f5e1b683d687b70db41ed43d586da0f52223c36f088d494623c9250a68f07ec9ab5337869a4d1a08ec51d02394c8e1a59322a6631bf4998532b83f64caa993c34d264d4c7e054931ea6130ddc99b52f78b0a4c22063c0c725ed4b7630492dca53b0da494e42078a96081a965c34525950e5e1b58396a4ff0d3493f52638a1e498a12fc35104bd10b6290842c845707ec115422f83f608ba116c1fb0459)) (q (ReplayFast.packedGroup 6 0x501c2f6853b053a328465f8e191c62372c6f68d7d06de365c11a82010efe1e1c3c287830e9220fc41c8c77006653fc6f682351c620d441a582710bb617a42d38e2aa9ff017c026878b069a0d3c067806529fe540c16682d315b20c3430d550380be07d41a6834f06962b6c57495018416087441654ff80be0d441a58211059a2b0a2d3c69d0b06169aa7ed4bb10a953ee23594bca95752ac3c349ff859e0b4c4ff4d7d869a0d446be4ca180820d3c92d9497040a1e1c3ee837f194253e6020838299430f0c65054f7809a01a2650cc8908d63282a7ac46b1ba953ce1a683510b1a35f2a78c4d707b54aee95d85a8a9df16a4a76cd79107953ae65f82371b2d53a609e8108a9cf00cc10154e58eaa4ada404c80907b1538e0089272a9c34afca2d54df8bfa4c82a6ec14128a54e663508ce497bb08149cc837e97232e441688bdca9b719bc2bc54d981c60d341a79497053617fc73c54d781c2038c69894971a99535603a80771b2e35d470954d3806a0e0496d8066a9a30b441698adaa99f065c19d54cd855a0a9ca65c34d069e5326077829aa98f4a240a354c588da120c23f8d4d1ac6355ca61c5fd29831b1c31654b9907e187a9acc48326b152b60278068a8ff00f409c9450a8d714ec3174d878022007408c4d85a79208126c0c04f027201a26bfc34d069e38c4a418db69afb01fc1194d7b80ea025a6bcc789040535d61a683511ae7165c04582329adb204441a4d698ec2042a693c58507b132be3bf820498d71ebca0b4bf5a57e080a4c3c51b017206ea4c2c985059e261a482c7390f0d017e693890517ea35d402f8d8508020fcc6578d7b18d632bc6b481ff1a4d31ae6b480770f0e1d5404b80d318d535a6693946b046e35a202fcbf51aea349c6bc8caf07ea35ec02f8ce528d608e46b44ce58a96080c95d928280bf52b46c08d6d19ca017c34d8d729af351fc693854b295a36046b68ce500be09141038783107216b44408d738d4252e25facd2700821544a568d811ada339402f94c108e2119423e8d7f1afa361c15185fd1ae6312c5fa8d7904061e1c3ee837f077231aaa60cd27297f01042a894bda7360e0aa5dc789040952e66b982a31b0d52d62d4883d0f120802a56d4b51a4e52b46ba83fd07e20ffc6c28d7b195e152ca3f8039040e01dca57c77f0f0e1e0c93c875510720f6404b84330b5152b6a5a8d270aa2010410187870fba0dfc1e18c6aa93f194c269549b828201a26b7c7870eaa026a6b6d4ad1ada361c2418d750902526c6c04d6da95a35b4693803d0e02072c6b7949f1b0211fc6ba94af0f0e1d84082816f0a0232bc1fa84f914b1527ea5680ff00be526c6ba846d1afa525c15286cb293d52de03c858507b5526ea5b87870eaa52d4a4d549980ee4ada6b7d4991add52dea5a8d27007a080c2a894af1ae952d6693834d06962fd4a358d731ad208e411b8d85195e52ce36694b183320ceaa56cd6d1a4e00f463594ad1aea52bc3c38761021204e46b754af9a4e00f4a57945b1a4e152c6c2946b1ad208dc2008caea95f081469354ad9a4e00f42a894ad0f0e0812a56cd270aa200f4a55c7dd070552a60cc834d0696529e365833aa94b0c4c57454a38f0a528641f861a96530d3c1a8834b14032ca41688a00a8d7349ca47948928d5527e23c846d1afe35f4337949d8bfa18b2a4dc3ff07e232bc6bd8077256e31aa6b6c0e301c235f4a4b8d6ca93304e46355497869a0d3ca4ac0fb0c120a6aa49c047250151fe2c1947f1ad152460ff947da8fa025aa45c003000a08843d3827c97eb349c121823529152e665fa82d11731523e1a6835128ed523657e82cd15cd522e6c28d6929130d341a893aaa90f04249aa861ea90b064c19a54838bfe0a5202fc05f1a4d520603a809aa8ff0d341a8857b0b0208cc0458d7aa8fb1d443c1547b832a494aa3cc5fd0d8e18caa3bc07f045551d607194738a9e51c601e810928df4a4c102546986a20d2c1384c4b89264ca25b2c493079a2c962af83ae80bf35bc592805e969f03c408c4b25869e0d2c509866f1afe15dc59283c718d52c961a7834b140f2d3c50682cd16bd24160198c6a80bf0d3c1a58d6f14261be4383867300be00b402092811ae9017e6b78d87069e0d2c5098a070aee15cca348d6d0be2153c32982050efe1e1441f861b0d2635bca348d6d03e6312c1a6834f069631ac02f8b4b169a0c3419b8d7280bf0d341a0835106960ad41668b25120a2d5c5af8b6504ea19e402f85c30e261bbc395879f016a095a503c34f0696284c2b994691ada17c42a7865318960d341a083511416281c50489fd14220ad42e1871b18d600cc1028785107e186c33c830d28ca1bbc3e3879f06ba06a412b5469869a0d3c1a58295034a501c2ff8d7d19ca361c237803d0a9e08143c2883f28d2194c5098d6ea8db080c30f883f0f0951ae6c28245195d51a61a6834f052a17b42ff861f1b0d519e2fe9308a88f12eca235465868a19e4418546398162fec21989c2a8c314d41d6945f889e12b2301c6070c05517633c86a8a8b700f40ff545983821e3aa2bc1c709f50216042807b0811515605481e90341514e019854f28a301a495f8204a89f013401a806925b60df2a26c1670d1e13daa25c0bb017a00aaa24c14d0cf20baa9d7c31b04324ebaa23c1230c72123a9c7c313271d5116a1d802aa887) (q (ReplayFast.packedGroup 6 0xd3c1a58bab179211b4241847f1a620ac45a64d319a721544020834d069634c46f182430b02080c3c188390b5a2b346a6c30d159d34e6a798daf1b3a51e46d24d319b1e35d46e84bc9a91e339a5d5c34d046a2e6e16f8acc971f1f44432484f8a5234fc4278d3496a309f43d6877c967b197443287d106bd2bce38c835e94370c64579484f9956286c4274b2985460ce250dcb2914360d341a58b5119be11fc59e4b51869a0d2c0c9833a9653286c698805f05620d341a7834b1a72523c69582df170a2e3c18b8ad89437286c698805f05620d341a7834b165234e45d582a5054e2d443158d4d171a2e6c232830b1aae06545464bab80be0ac41a6834f06962d365a58b4d06122b2a5a8cd391a620d341a782a5054e18ac5c68bc905be53cc6954b29965235345a883331ac60a8c3158baa9ac70aa4677c043199703c408a4b51965235341a6834b16a2355c0cc833496a311fc66f804319952ca623584651ac61b2c6ab4a1b9a62017c1588a1b05a62ca41a7834b069a2e14a478adb043234aa50dc6531756010c5a88d3100be0ac450d8d6308d611f46a68d5701e24a7a542c34d06960cea50dcbc91a9a11946ab8195143618d41518d39150a0b7c6958d7d191314ec3164a85869a0d3c1a58b85171e0c645424a1b869a0d3c3658d39291e286c6954a79869a0d3c1a58b4b169a0c2c53c4bc98086357438086f9039603c42fe84591792355c27c8d751a56322436a82a31997064c9354c89869a0d3c31a82a31a721a8416f8b8e979317f407884590a1618b25d5ccdf08da120c23f8d4d1ac6355c2fe8bab0d960a943184bab869a0d2c31a94b105492d463298d3116a22eaca628cde975734c41a6834b00862eac6b1846b08fa35346ab819524d64acc1534bab80be0ac45d58d4d08ca32225d5d4f31a560d341a785fd0c5a1b2469c8a1b85be2852427cd3100be0ac4655884f0a4e15242a68d5d1436358a5c3c4d7088d2d46a798d2b00be0ac41a6834f06960b4c5948b8504322b6a50dd4f31a560d341a58a1b05be34e4364833706760a8c0b58cdf01c200fc9744a1b869a0d3c5c3484f9a62017c1588cab069a0d3c1a5884f19be286c5a88b95170e0b4c5d48bc9054618ac69c830d17552f26698834f00be0ac45a880431ac60a9c2f8861f0326213408a87a501be09ea50dc05f05620d3c50d484f9a62038401f884f02121d7c3ed8382909f04e4632470d8e7e1f7a2d3c52d04f514a61a6834f292e169c2948d3f19563534386884f1ac60a842ff829f19be0a6ca6c846d002a00845e480ad00be033ca838c6497932f240e181cb0806067a5e4ccdf1a72523c6958d5d0b0608f401f834d06960e0c3ef87d90ec620e408585ad06320c4c5dd484f8b4e34fc2948cab0e1a213ca658cdf007e0d341a7829b01be525c6a6846b0bde2f2430f929d0fbe1d8c08495111a692f266778852909f525c6a6846b0bde14ec6be8d2b109e35745e4840307f6355c6a480790b0a135c223927507b52f264278d5d292e353423585ef000a535c66f829d1a722f243ed883f0c421a7c644c4031aad2f266a6846b0705213e29d8d7d1a56160ca4b8d4d08d617bc5e48cdf053a34e434e823d0c42213c41c92ea9793525c6a6846b0bde33bc42986210d260d341a5869d0d3634e459ed4b11aad1c36a4b834d069e0d441a58293280e0a5406f80210a7617fc1198d2b19120cdc6a68d3f19be11b4380834d0e1a1be41a8834b066a06649318d570d9e0fec6a484d717922cf410c8b129913358c6a68d3f19be070c0e58d39199632246ae84031aae067c34f81711505332e38086f90da2100c3694c89890600fc1a6834b0d3a32845ae8b6910a60c2c6b44c5f8f16084a294c5a70a52153469f45298b4e525c1a6834f1a7e358c2ff829b052a0a8406f8d4d19be11b401f85490a52017c0fa834d069e17fc14a829f1a7232ac6ae8d3529e634ac62f875b07f6352403c872b009a319262fc109021604f40b88d512a1e355a2d3d49704e6169c2a8854f0a9632fc70c8d7f1c6238ac14f82a10bfe53cc6e58ded19f2365c01e94d9046a516c3c3876118be11a42318e252a1e387a62fc109027231da2d3d4970b4e540c0208c5f1912332c65380e308da32e410287870ec2042409c8c5899133224739804129f60104a4b8e79297953fe2c185a89cf311e42368e670cde39e2739c041292e544c236847f090639e473685ff0c5a1a4c36586c7040a37dc7398783048620e42d6857b0b0635f46ce54fb840a1e1c677c7dd253932266448cf5254e347412183510696523c1388ce70bb653fa644d497069a0d3c64485ff053e0a52644cd0b008253ec6904c5faa06169ca4b8c891a16542ca4b8d0b069a0d3c2ff8295053e33d4a8480cf00be117c2328d111a2e19bc31686c71a3a090c62f804d0786493a644c05f19de033ca818041292e08143c387492a0a544c2368c88aa270104a5e54d981be5362a88c34f0696375616882d3172933bea8185a7019e525c677805f1baa31bc2369506aa1f1b1ca86c66f0c59542e690846b2a13033c02f8c5f2a0f01341e194d2aa07169c65f8cf92a06033c01e805f1b9608143c3874918ee5416026813900c9540e9538e2b06a20d2ca4782711b2e176c11c94ff8b0652d2953c351069617a41384ca188de17bc95345a7a92e0d341a7925b2996) (ReplayFast.packedGroup 6 0x3bf42c6823105ba0bbc13e8f0a8a6311bc2f780e302de135c94d8441888e20143ad438f81c63b74770816f09ae111c40388230a0d0e361c5846f0bde038c1b7838d0aa611047718547071e11143f18805109a221477083f11dba160429881f51d9d0e3e23785ef01c60e140168011090a0e3c426885324f21d8494d816f1dc20fc42be438f890a151c1c2802d002222141c78ee10eb60fc493c857d9dba39b4208841307563b6a1c7c4850c3e042432984bb071d11062a9846f0bde038c1c2802d06de07cc2a784411bfe081c6f9877f0f0e1e14402882d0ec220fc22284470afa16042bf929b110a188430f851910561a5c25d86390f8a323c41a44418a9e07cc29980e3070a00b4009836f087a11043c2855b0abe20a47768f43046e015477f873500ee3d241f88618871b0e2c1c2802d071a3b8c2a784410f0a0812220c46f0bde038c41f875f0fc6187c08484450ca612ec24284cf1ead0e3e2678ede871b151c1c5846f0bde038c1c2802d00220dbc220883b071a16ac77083f11dba01dc3bd8e6d0fea1fc493c87ef0eae1f8c41b8097088a16a42428435075e250c76d800f071e20ba2d5c5ab11010e3641d802d0a8e0e2c65084411dae0e140098011047e3b4440583f11dba0e343f88e6d0ef7104420983ad1db50e3676e80770a8e328476b846f0bde038c1b787a90fc6111424283af1db6104c73687f50fe63004115842912962fe4007838d0ef5300616e82ef04fa3b4a405c385008a004c008843d0816165c405932a907700b42a3838b1942110476b8385002e004c0088371087a15ec2c185810a8a3b4476e83f1101708c411782f705de096c30586190c8e0eba2d5c69b02de11bc41d88250a1111062a3846f0bde038c1c2802d048a37fc2d582071be61a6c3bf8785100a20fc222861f0ca612ec2bc8f550bb60fc4a5a85811e8d0e2e1c28047005a00441b78eb51d9a07cc2a785ef07160ff41f88ecb1d860914220872d1cda104420983ad1d8111062c085530abe20bc76087ef082639b21c5c0471d9a17bc75a8385008a00b4009843d1d92119c1c58ecb048a1a6c20584410af6160c75b85ab0ab6157c30cd347046210aca2683ee8b57153c2d586530c3235e442a45ab8af2176c2d54441848a153ca7688808717011c76484670bde3ad42a781f3070a0114016801300220dbc21e83f31d8601dc26b8d6f10160f6c3f887f30fc61dec2208553090a0ebc760841307162fe460084250dfa13ca405c5ef0af6161475b823105ba0bbc75c80e904fa2f2440587aa9adf3af47578d6ea6ef0904101531585de08c26b7c54f048235bc101530382da4a6a974c68309e54ace3258544a53f05b494a8202a4eb36d413e527181a60272935c077012d3a562698e790e461c3a748c15d09f539e62698643099539ce17782989cdb01dc2c083d8994332840b688530ec24a6a712c583047e4c52702c6850da137fe2f780e303e60914414877f0f0a201441f84450c3e121432984ce9be74c0c1034ddd8c9e50f26e8c0770b0249c41ec4dc3807200cc7544d1781d209f468b82029b3b370c29382010efe1e443d28d9c9b8709e4a4587a90f0a07fa6dfc2a1283136d668b820486730a8c1a6834b032e0ce26d7c5fd1b4b13949844d9d84f209dc297800d0441364e2a880410409342e38c835b171e19725a6c34d069652ca573c84f0a520d341a58b4d15ce36dc65f8cf9007a03846858d7f1c62364c3bf82050a9638ac36492a701520cea6c9c05f0f161e9413d852d042a013463b4d7f8a9e17c4102827b1a2f1e943bf4d0b8a52339e6db805f196f0ac46e54ae7969a213c294805f008215445738cb7194e03846738cb899d71cf43e34ce7856208143bf878b0f4a09ec2968215009a3162573c34d069652fc5738ceb08fe120c6df8d7f1b892b9ea5f85510082339c573847f08fa11942388d211a1634442fe866f0c5a1a4c3648d1d1a0b08e467fc58326ee0812573d4bf19ce0c1c02f834d069e0d2c67f846d08f2120c6828e951cda39fc2fe866f0c6218b419986c91bba3a44158823915b22b6c5348ae705c2078438c93cc9a0b0664a54834d06960aa419a4cff9a2e52a469084771a2211ac68585510082017c1028d930efe14ac2a9855924f233fc1e6849307520ebc208801d08aa13542728d0500f20f726c9c55100820da402f81f50be208143bf882d0b0a0fe46824d8b83c24f32673d48f069a0d2c673847f090636946d78d7f8332529a6bed46f02152f260748bc89ad3154402082029ac708e467a43398d960ce267ac551197b0104a558202979317dc2234b4d909e14a45a68ded197a01042a882050f0e1f745e48e0510be33d4a478d9299eb33d45e48e05008215441028783107208e42c185ad0d260a942418e0908da37dc2fe8632979333d402085511b6a0384102877f0f0e1f7463994f31b260da402f81f5009a1cac03c8df317920f0c1c04bc988fe0fe46ff4b4d8a52070c0e58b4d196e066c152805f14f20ac465c4b4d909e14a45a682a51ac608d45e44d638a5236dc1a6948f1736365a69cc2b105b12f26a478d96975704ec0344b4d854a2d341a6834b16b32d645b0830915a52d365a68ceb0906371423c8dbb08fe36fc2a88041040a1e0c41c8bab046a2f2434986c71b8634c62c185ac979319bc31a4baba91e362a5a6c05f069a)))) (q (q (ReplayFast.packedGroup 6 0x56c6177833aab5f42dc1e18ed49ce70a7c739559980fa5662ad6c199080930c6ad18c30ab57142c36755a9ab520f1c1e08ed8ab533b7c1e190dca5b7568c621528ba5b601b20a4c63b25160522ad3c04d2b0556960f2883b90760d6aad1ca5b098230aaad0c05909360ebaacfc2f1053156763a080669d73004475c5593a16e564c76a559b89762c62accc18501591f9e3c687e7072d565e1dc9582ab2b2c241698af4ab270ee485c5591962e0b4c57b558f859e27aaac6c0311db1562e17a8230ab1303bc14b5587809e560aac2c0210159027631d8660813302740018098ab0700d40339581a5b6215aabfc15b06013d2e7a58660aafb2174422557b81e60a5aabcc1e9033555de2f880e104f955d6085800d013555ce070951aaae3021c117556f803a0a6a5fac03317e91cd60fc87348fc711bc3f14d178bee345a147c541051d49762a4925caab3191caac546f80ea51baa62c03f29891a5e01c8696a4e300bc938414983c60522a0ac68f2829556e23b955aaa8b156caa255298b9654a25c3c469170d55b601d8382a507152494149878692261a26fc50109bd55962a89564aabf08fcaaf556b82560b2aab4c31526cd370e0208dc2a8bf191ca2f544986265122a1ac50d2869559e196942ea71307849c4537d8a164df29cfc50d273d4c361b4930c905307cc41452638a3a498aab2c04106fd558e19b9561867e056c1824cbd8aa211fc65e555f80ea55762c1821eaab715341e28380aab3150c2a0926700560e8c255555783d24f72aaac3e3018a109aa02c64f2809554e2ad855d0e1d0afe31d82beaa9f553c6045463aa8e518aaa8c15d09ed553e4e88431183555263439548aa9b01641d551fdaa9a0f0c1de91fcaa9b3d041da8f36aa97071c0df819caa930574225850d09ed518600e812928c1551eaa38431086a3072aa3c9c5085e274aaa2c5870a89550e2868458aa8315841d6553f8e161c0c28f812d095654f602b81d8aa77303c61784bf14bd54e608c819caa6f07a405e81d897eb2fd403255358c060a62a99c52101820762a98c1e5028d54be28c8c36941729ec5b08103141554b621f850120d154ae1858a7eaa53297425a8c36aa4f173c2a255258dfa1e3aa91c5ff0c59548603f8230aa3f1bd437e86ceaa3b07ac1b353b383c24ecaa18c2cf2861546e2f8827a970f038c5c355198bfe18ba6bec03d1af9545e0c99338aa2b0a8ca5e55138b1a53ea97fd2ff0d92544629d85b8aa1f147c28e8455002a49caa85c48108ea3a3aa84c47508d239aa6c0c0311b01541e19586d2aa070f2495254b3a52652caa7dc6c90b7153ce0c993eaa9e300f410254ed876649caa74c0e308c653a230fc46f0c3d531623683828fe31e940fc882d04fa15ec3f854bd8326045aa5ac7430eb952ce01e810894a329444fa8311144552c63c587409b0b01046c254af80fe08baa28c74b0fd13a76019804d28a1250e4a18a0e999301149394cb5996a3bb46644e0b9d3a3a643508e0aa953051c983835aa94f397c26b8e76a91709b42dc54798042004c08a546f847605cc04d543d8a06309a9e6c43f18254eee026924ea74f1f7c3ab8d7a9b5b091411b8daca707104c6b753558f4a09e2997d2791cd94c0e2438dcea5f317dc158827a9d83065c28e8ec0a5cb163411852a58a3e132a39ac36d254a03a439a52dd8b1a16e2963c03904054a9626b8bc8a53f17fc07782a105314a5632c8f4b90ba20ca6b7c0550ab20e523f1c5ef1ade4a6a39ac7e30e693d2628f851d08aa4cbc00e853525c93c2e2c088070fc61fbc3ed83db0006217a783c7410e8a1f8441c83950a4616b2780c7370fb53bf615186329ddb14742908ec98116165c1f74ec38bfe0a62760c6cb0a253ae600d80ac9317034c209898a9d5f0bbc19b4dff8a3e14744294df385de0cd26bcc0ef023135be9aa8620994302e49dd48158a3e294a3ebc4c5102a1f5a647c0e30bde4b1a600c7510e892fe638d835892972fd4036494389762dea442c51f0a3a219a440c5fd265d219e078845490a70ddc96e483b8f962174330482f8d1e059c181482b8e2a19dc9d3480b86524c9a3f9c1bd27051fc616e82308f530154109438f80ee53c21c6c2371dfd0e2e016843d07160e34772838f25f20ff41f88f5f1e961866122854b0b57080c220c0770b0252ba1c7c38d1dca0e2c071802d0026110429385f71e1a1a5c79786190b560e3c7a54619848a08dc7af8f010b1a4c522d5c077071a00b41c58ee50882149c29785ab02de3d741fe86191ebd1dee2af83ac8b5701dc016838b01c616aa34bc241253d16ae04d857d82161d7c3a94441871a15f47a58ee50716038c01685ab048a3d7c1fe8f5d02de135c220810a8b570e342be8f4b00ee0e2c071802d0d2e3d740b784d70b56026a34bcf4b00ee3b9401683fd1ebe152c2c08619a95e081a2d5c447100a1d322bec38d1dca0e2c071802d071f0fcc1f88f5f1eba05bc1c745318eaa4a92267c2ef26310e3e94a8206871b0e2c0718385005a004c2f7846f071a0fcc1fe838f03e6133c0b7853125361d6c3af87a50f0a20a412082371e4a3bdc2c6823105ba0bbc13e8f06899f153c23785ef01c616ac4068855088a187c267810910ce1d6c12082370f4a15f479544cf8ca6121425d84cf1ea916ae0f985ef01c61d8c3d68789260620a479582370afb) (q (ReplayFast.packedGroup 6 0x1b3415382ad03fa03fcaa28287045a287c5138ae50e362ec458e8bd314b6212c5a24b2d8432452a572c35d0f9e1f343b88847269a17845e94a27862a0c2c5774a1f95122a4c4f18a7114ee0c24425c219059a452a2e5d5fb04c609b4b1b859b0b761c0c38c8a8b143e172c183835d0f9a211c51345cb8e06161c131826d2c6e5acc5458a1f0dfa1bd42ad85d92d7612bc38c86530b3616ec38184030dba568c55d85e1255a212c2e593110fa255a44f04a8b859658bcb578aba943f1c64afd826d04c6166c2dd9693060e0ca41ae87c70f9a1ee442389af0bc22a2c5728b2d143e2e2c16995a5029a086437182ecad275accafd826304da58dc2c386fd0dea156c2ec80c12d265aee36986292a8a5ae600b802703fa5a7ab49c3b30a16100c1fe83f7084e0f34b5c96bb05a65a4ab5dcfbf236e42fc8d482410a9a1ceab5cc719167a28745d38a8915c656dc5d74b3d8e32194c31d943116795ade98885cb14955ad658a8bcb184e4e3459f56b38ca609b4b1156b1846a1ceab57c0a1014e4992298c2370a6158f60b481d8a7ff4cdcb1e9326964708dc87b4abb837e073c06e4a8dabf62a345d995dd14e64d946214ab1862a52344fd4a8d86ae0d7c38d8aba944f1784ad147b1862a0c2c4f6448d8c7212320bbca2715761c6c1af87cb0f9e1ec43b88a8d062a05dc4fd8103162d2a3654693ff15612aee55d831516455ab61b9837107a157ee0f281e113c54ece33c814d2bf61aa24f2ca8d059a27925e6d5cf0535289e0f281e113c905fe9d9817f144e040c5e64bb3a8622ecab55cc43183e10bc6064b8d944e0b345c656a9949e0b345d4465f971e197ab53d2ab1bb95a9602a8214a6db14149b65657acae4eb299fd33f0a895a8e1cd84acad430e8c256569f822a0a92b4ed5cf0055576e07d8458937b144c20249b384fe576c18049af8c760b3c41d4991932226164c282d305a226ba4c8c9bd13220b344d9569b874e016ab2dd65b0986130460156999dbe0ef4872569789762d0218ec6a106395a560df82caabff1bf438195fead270b3c50e49db93ba0b3c4ed4a1594420b3c50a5691a01200e47b6568f947a10bc52155cf8e161c2407995cead1b010401e9056ad1714e429f85d8ad131c641ad563786e658dab43cc4314b612ec61a56858bfe0a5ab1bc3752c6e5a0e0608426976f1c645f7483b8e3220ea05ec0bd00b528ce50f82cf14652e665db8b98ab4b1c64ad2568180664b040ff567f9dbe3d5c79b854b0e7544be027804d225d59f6ab59442acf705bc04c56798b2208cab3bcbe70a022fb2b3ad405096d59ce2b083a8803f007c00d801124ca016ab38ca3d05a63032b37d56b051d582eb08960aacdb28c40ee8a9cacd71524ac154458e161c24381805b095a0ddca2256378a6e58dab34c07d00f60762b33c0450159599607b82f10525598e02b83acacc31644117565f810e0762b2ec0270a861162b2dcc2d097e3032b2cc4c117cd593e168964eab6f0b4cadb5643ac861d92b2bd25f28b9595600d83ac92e30ddca268970aca71644116565190221f3aadbc31502061404adb54c7a98e1982b27c71103ba130408186132c7d4e4e0ee9392a5b319dc96c564d8c6a4922b25c327050e55fab24d60f0959591e00f83acac8b112c3055643829e1cf2b20c5350a761762adbc1dd06b61f2c3e787690ee256dab1fc1210c7657caab8c2ff2ae20c02b1ec163045d58ee3df82eaabfb1414afe46dd963e1b7458a5639838e0472b1bc53d0bb158d61cd84a4ac67161c2dc563182b60c9c13f8300ac5f07f4163562d8b2252baadbd5b7028d58ae37e86f506661b42b14d4650cf20c4c43586a69037206c43c56278a0a5896a248313029a4fc2b11c55b0af1549e2e99526ac430a1c180561f8e22184c32e506ba0d6117c82d505fa0ae417c1dc8ec6ac3b1c2c38486d9022952a616694a8a5134a24a98561ba60e21a2b0cc0430229585e14182c6ac2b12a4252812d0759584e57a82cd15b958461bb837309495236a68948cac1f07f41bb86090a8922c645788b10a8923e647b88f90a89583614182c895a72b4c4f4560ba4ce12aab04c2730c151b7626089f88cc717f4318465f8cc61b7432f5607861a19e4b02c6130d4d580e28584f8aa7312aca9c84a4ac03020c11755ff89f6071c2564a75820629d2afec6a72bf71dcc0bc55f9959e0b4c4f455f7863229c2afac5110da905f6081817c8a1f143c9c255f3a98e1972af8c2ef045957be010801d019957b6092848e95032a040818b7695a7299c0818ad2abd72c7caf4c2d115c5579ea288066abcb0c8414d82a8abc70c941978298abc31f9c3d44bb785a60b345db553383d254caa9cc12908b1056601081592a71577e13f880aabbb09fc40595db838e0b22aecc121057d1cbe3a1872eabaf13e427981612641124631c8490abab0aa4142833aaba710bc5f055d18c760b44330494b8066252a3bac775028d573e07b81d8ab9b10bc58755cb8d421a748ec55c99f261ea47e855c782ce057c22c55c588b212a2ae1c12f0595570619586d48e77010439d47a98ab21ea2acdd59b163d567e07b959eab7f078418c8868ab7b206c3e4543ba876116239dc73b2ac914c601c85311af5026601c8531013156ee0a793f3281956e617782a882fb05f40d3817eab6f06b40bc55b5890633d2ad9c4fb0a25) (ReplayFast.packedGroup 6 0x54a454687c70f725ad239ad12f1e823d1c77d8edf1dd63b1c7a68f091eaa01e402a8f4f007a1cd2897d12f2336422485790bf21d243947f39444a337152c7f04fe7a01204e485f4fe180664b04102495f92be596450f968692bf491487c8f57230e48d491e9071233611a4019912f00f21cd24a5c40507a21c2620e92d082ef58b4047870309fa142c1ff83f912be5904b4596230e1259f41d983d12c3a5b0c876804b074605dc4a586dd1fc25af4b3596ba9fc354a4b2c93dd2d51252e7f0894b2cd62f3682b8139236d05de5e6832907663f9c36e8177186343848b7823523c905de1d986fd0b7609cc5e690ed06520c0c1d191ed029630c4afd86dd2cb2287c0bb8315262227827f3d0f9242a3d5cae9913692bf109cb11839f21da3f9a4a5c94b0a96152486e48bb9176257a916c45f08ee3d4a4a5cfe1245a43748b58239129548b642b8035251547b622f90f3230647b42a896b0a2ef08d48f95131a262485490e8461241d44c6898845f08ee490a898d24908d648f2876c1fd2d393f9eb0e96c29fc33bec76f82392cfd3f7e027804d22611c2698495db2d850e6601f848325610e2e2a8958682ff027434986fd0dea098c136817f0ca618acb1586d10d9e15dc194850b2ca6156c06784cb090a1c241c594931fc251cc9848ccb0bda590401684111fbe3f9cb5f96c127c65b04103824526f21dfc3c387850a561f843aa883f012e186c003839922ed3f9e91695e7265e0ed48704fdf9fce5afc7ef861b10aa1e2417490ec9fbf3f7c75983bd267551ce3818abb09594f8e84b8ed1212a0ee499d532fa4ee3bfc8b7804f0aa2565a876cf7d1d425acc7be83b91efd3f9e7588fdd1fb20ee4b624fe18e5e4b44204438b8e060aa41c58abb095a374630495da87171c0cae180cf09260e2c939872f2c8255bcaa0472f883a10221c5d24d00220054024877b05360fc420885ed1fc20e2c3978dd1213241ec7fc909b06da01dc73681f501c61fbc399804d1da1374611f96c11af6151c3a6932f21d91cbe2a58207048a49dc3c28dd1294245fa1c5c72f07163d42397cfe721e6422c86190a1201a0dbc07181f5009a541403a872e9fcf49dc8149183231a3f9c2379474a4ef01d411b94909fcf455c09c90289fc349347f38fe124ee3e0c7c08f611ee63a847ba836f01c601e41ec81f5009a4f8a7f0c54b05d21dfc3c29279107e186c7f08faf0b0201e41ec4fe79fce3dbc7588fc31f123fd4071846f027251ca384c70b0e12028406c80db014e5874b1b82a903fa573c933963c977b00f475f42e98a9608120bfc26d04c6027434980cf0e06134c26683b3090a58dc0bf8abb0ab60f341e784ad081e1024288850b0b1e4b44b07841105d2594cb618ccb28ce00b4af396bf26762ef4b608ed11de6091439d4bbd9d523a8c5de8ea0a6775acc99d96c12212425412293baa6773e847c9933b1ef9579eaf38ee31dfe3cec75885510a61579eb62922d009e579c1c9522da2ea439c916854f0a615b167ee8f891fea3f64027854f2b055b0e15286cb05515b062c1823f00ea4efc04b54458562104c50c4f959f463dfc99d8f9482ff098c13684d32c6e133425780a101b2036c053817f2d16499c1e69444ad7f152496f533b84724eea5dec2390e752a2e5de8a9c82ff09a405495fb01b2023c131826d2c6e027437e86f50e06173c2e9839b084e0f7c1fc86d50d9e0c1c194860d0c522a2c2a28937151a1f3c3b8933b0cbe23740bf895ea67724dcafd89db27465aa40bfd33b02fd5af677782391da95aee8a68239216d5ace2a4803510ae59ac3ef804f009a1e241029084ad270c2c494566d8926132aafdd5fb2cd95236a4689ee977b2ef41878af8acef05346c54b9385a22e4aac7d48d2b1e27eab1fc32906052796168963e93b7276c4f2565997e259645184ab19f9a459411b90d291774c4445d465f8e32197c1af417782ee2ac44f249db85a6276aa18c1e901b92a36afd8a8d0e320d725d9d43117660b4c50e543b8e161c24a1d5595ab2a27c2b2dd06908d64162ae9c5512b4d5696b2d8a3d149612f452e557d8e360d7a9eed311149521062a8873a90032ec41668a5a887703bc08a409da7ba098c13696370e062a2c04e425397de574c5ed409d84c609b421d826904a615dc04e42e986524ffcabe81fd2a4d02762cd85bb17de2fc45188b970e2e0b442f0884510ba596404e42538dea1c0cb11862b0ce612bc2c3855b0bb258dc2cd85bb15f22fbc5188b33126e2e5c54e95452afa2ef410c830f029a07745f3810304a6178436d82ed0f7e1dc40ba8179011e2004b3b42538242211442087690f361ee40a3825305620ba2ad1d15b07863bc2abec329050e4ffa517d52917d2596451753cf83ba4f3aab4d57d0bc110ee21d93dd866607a4054851127b94e8e16982cf11652e2e2a1845312ee258c4ac88d512d212cc280843f2475289e5138a93061229c22e5c40301b910ee13682690b3616ec38185cb087615dc54687cd108e2e2a818c13b20612e2e6218ae58e361782425c62b0ce510ee2e595fb04c609b4b1b859b0d26033c37e86f50b761c0c54596230c56212c36983070652287c21d48018fe64df221dc587045a156c2ec841117622c745e98a5b168a25cc10c82cd2a8a42448ac85ed0876153c30d883f1001287e38d93a29097161c2cd85bb09fa))) (q (ReplayFast.packedGroup 6 0x2f741e183c71c66524c74656fd8bee09eab7dc46519e95be62c083daadef00bc033535587960fc4b414d9d856207fc6ce877f0a5e4d52b7ac43316e55bceb298d730f1d5bc63129526addf0d3c322870e8293130c0a456ed86661b5a2b2c5650a895bae0e0842aadd3192c255540f85ee503aa36c60305294fc62a7946ca75b05349f893acadcf184c5c056e58c0a180438756e38c8e1c3c30284aca4bf497c17656e18e2219e49d6925f0d4d5b7e2fd85f90e1d5b760ef831b012205eab6dc68506091a8e33b84ff0d455b660f3831706b9376e087811126a537666ed8dd903b11906320863f0a895b5e2c69520adab1c94b6556d3a392475423591b6ada318e425d8660ad9f49ac9488e6cad9b048c31c871906be1f2c3b4880f10ba54c4a23846f0cb9124609184bb092150a6a148270ad970cb4a8e5307a60e55f2b64c56b25a55b1e1cd942a89bb171c1a485170f961f3c3e3880f130e20c426e848ead8b152cb6056bf894201641d7406d8c8612aa035c06d000201aab5ac327286d5ab6299853b2d595ace255960b01464962b58c1110156068ab56c459003a0eb2b54c58b07dd5a762b1870ead17554c2bc4b378b82170c59b567fa4e6101a1d5c057075559de0f3835cac9713fc21f9240a52700f410292930209591e29c8578ac7f32242dc563d86ea0dc429e85b9080958de6a68424ac5b17f4229562b8a6a15e2b0ec5392c8d2dbe5688b5f062e2dbab0bc5330b7135361d780570f1d2b365668d4d15ad56ee0ef831b012256eaa12c5890b71159e2b392d296ef15949694b718612086438d85c30f3a09540d481af28491e763ce879b0f761f1c17681a726c904362b492d2820f0434002810693572ddc4d5843316e158360f9804d120b24140ff55e781524a62aedc55b29b551ce1b99472abb330f462285031569573e6078bdb06322a9aa82c0312a0933be0ca8ceeab37166cb5f55978d0a58fa5dbc717176d561e324960caadf1924b0b555b8c8a570aaa0c2d12bb151863239460aa5300d4aad54a18d12592a287c6830a1d517e32795c2a86b04a4a2f541b8d1650d25a8c32b28351cb62a5872c83f307e45a85491854a1b241545475ab3627e2a39c5610a8951161229090a74f4e9c1bf5277807249da9eed52927ba30b2558d3e3156150eea1d8245047e4252a1dcfa104723df29f1d3e3048e08f41218f74a7c74a2c7bd82391f3d4a2e122928a85f3021c17c80f702d14f262ad85d8a137079491a4fa796ce4d4423c845f20d9208e98c84068fb3208c3ec4f83811213c40b44aed95da3e9c84d823b1f0611ac7c54fa7848208d47d3846b1f5d2f762a8804117b94b062378fd295db2bb411a82411f41252e960894b201d4b062358483200d49169609244a6774cec9885235a46a55f29c5c5810b06454299dd091047e3de2997cb0113ea12e45885311a1863f0c11b9156a51708fc12390929e9f4a2c7a752c19e12427411f8f84a51708fc1228ed0a48b461c7f6823721f1490e0269680951704541544a27944e2a2a91ad34915c947b623e83829a4f01e4693495f92be3fda897c46308ea4902887c47b08e611848344a6b85be29aa576d09504763df2536caf714da0c2c57650f59f92433c11b91609d4708d4751509ba1464254235909aa1d307b4872c32f2645421611d8ed0a00b01d40b780949f2b4afc0ff4d699ad2154402093c89f03117c87a4f55809a013c8424f53a066410423590389e830ffc3674af181c611b45784f0b855a10ec1534f0788d64ac25fac46d1af92f2601a92b0951b128427d4a7394e6120c23691ce94e746f423791b49493447411c91049447288c75f8ec508d63b32511ca23090611b47a94a239e7a11bc79a495fa70640124a5c46d21e922ee7858bc8916317bc3104735a1b6400423790e28e5f01345fa459d980e12d451e417f861659da0bbc32902d102760bb809d02fe1cd434986fd0dea098c136859d0daa1b3c19482a30c52594c06787030ab6588c1d996ad12962aec20583cb0b1e12ac2a2872f1e82257c2a58f851dbe42747f3823f11611cbea9488ba8b3b3c1c04e817f02ee098c1368a8d0e5e0fc455d83b30a1609a439a8693019e1c0c511855b07960b2cb4184ab0dba596496d96410bb254a42ce85a108a616445399379047e3b4484d9091212e121c0a08a4894e729cc7a7cea304723a82539ca731f2a3de47c0841302825aa450cc2cf143129ce77582391f19288e783809d02fe05dc131826d151a1cbc1f887f31576144413487350dfa16ec381855b07965a0c25595fb0dba59642ec95292d0e164450f963f14e60c249888a22871b3ac41c68ee29e8f01347f04f07813a05fc0bb826304da2a3439783f107661a4c067855b07965a0c2ec857b0b223d044af854b1f0a422476f90e5213a43a4017804d082608fc78380669e833fb487c8f57230e00bc93b472f87a21cbc2044f0984724e2a546c26d02fe1cd4b11495f9e122a347c2895f21392a367758a8c9e133ab44af8efa9dd701348cd4a8da21e14c47cb495f8a625b040178ede8e5f158439792d082ef05fc0bb87358dea1c0c4254177819e02740bf80a90142029c134826304da036406d96372c5a1bf437a85bb0e06156c0bb86d50d9e0c1c19486292c460a8c14f83b3058e57ec4a583f507965a0cb45960b2bae50ec4af87352cb2) (q (ReplayFast.packedGroup 6 0x12046308c511c3613be277844b25d51ff60a283df07ca01741ba84af071e146c4a88d65293e0f3c6098a430ffa159c16895c317451ff624184811c4d159e37581ab036a1b84a634437890211bc3fe8e40828b145c6138517028a30fc4b4805d06ea12bc1c7861318822df421b8a591a0216dc38f85670d9d340628b8969187a331c5f68721065e1b4c2b792d2998f1bac0d586e105a619845c7957c886f145c1c78145187e184c620851b183601741ba8c09086e30f4b118579086a157c4e88cc1818210aa21bc51712d216dc38f810d0d9d051621b8517098e05145f685730a2e302461e843504d227420a2c05d086e131c28b8c271812296432181451bbe0b34b814145871e11f4233848118c2386c24981451c1d3186a498c611a1a0ef42498d009007011c93947ff981210d42b98c3c80bb145c28c805d1866146c28c83df182d10de28b851918650f5e2af83a880bb017428d851907e20fe466083d707660f347078c7901a6013c21b87ff07250f5e1f8805d07f231446fc8e9706ea146c28b8515100625a460d8c3d1812359421a89d107ae07a463c84d3077a383c289841d074a4b9a401c05d07e20fe46fc8cc10a2e09b440189d08ed7588c2bc87678abe10aa1ebc517187a302421a92e113a1051628b83d7181101766fc92f10ece0fe41c7854d0a36145c28c8a59028a0f0c42b87f318121f544e88d890fc201741c98cc6828b145c6fc8a5925e21d9c0e384af071e06ac0da86e12dfe124c07c8c2708b2120c0a2876b10c65c042638c3f2ba22df4ac38baeae03145c60483b518fd5bfe6fc8e9725e21d9c04483ef0392071c1ba838f2dfe10ac24c8d89074a5c02946d28d04d60b4c5f657018a2e25a40e58515184e5c04241846b03063432978cdf906ea0e3c28d85170a2a06fc0e081c312d2306c97896ff085612646c483a5184e120c2358d0d031a5c02b81d5c3175d4a3637581ab036a1b8494657018a264b9c26956ff8e06107425652f19bf2146c28b8c1b0382124c215838f07ee4bc426396ff18114bc637e86f50a2e309c61f861318822df428886d1013a0cbc0f747679bf24bc46e8849309fa12bc1c78517035606d461384832dfe30242638a59187e184c6208b7d0a22202c5598bd10ece051c9a6c2d10fd62eba3b3c517036206ac3b3876f02f24d34183932317d9331e66380d318fd5bfe1da83c318fd4bc66fc8e9706ea0e3c28d85170a2a0fe473a846b18a633344b48c1b1aca4bc42568abb1916034c4e856cf8b9a588a978c49b083e076273ac517184d37e61c78e9725e213ac27283750a3614541fb850b07be25446098c21090611ac3098e7518a6343460f8b731aca1a743388df92aa60a743058544a5e313ac2728e9706ea0e3c28d851507e20fdc28583df18a2386c716895118263084237869d1aca184c67d8def183e2dcc14e86710c164baeaa98544a567005c0138114a543034c7f04e9787ca3a5a74dc3c319393a5e28d851707c2306a746cc9308f6318273dcd1908f63a02731c4730902344a726c58b0a891ffe3ff87e49c6700ec3fd92a106fd37a628d851700f216141ee4d898a36145c28c8c330736306a6b2c6472565348e1d48c930926322a3fece6f09263a023f6c7fd0fd9337600e81149947145c2868c0897ff065c14e8116902f090c975480381a631e23fdc51b0a2e5b3a398c19527d514962f8827888870ac4a8d43d7877a31e21c7cca31bd2110c719838f0e62348c28d851700620f5c21b80d319ba359440b87f50ff61d0c3c094f105d2149474d83d507e6398a3fdc139006201a40268d8887af200c3a587fb24f237a43988d23027200c42218e33071e146c28b806b00d2034c0038cdd07ae0fd473148178f1200c417484011d351f5e03d80810f1d1f4e28d85170b020f52262c0670e96200a221cde90e62348c1c784c508863a32262c51908f21f4c09e87d68887110c1c7851b0a320f347268ca3009e0e4c3f087d52aca3592221c4c508863a32262c38f0e62348c28c84790fa61f6c40b84c5027a37a2221c7311a460e3c2218e7b007e4bc474b847f06fa1f543f085192dfe39342498bfea5e31cc4691838f088639ec28c92f10faa1f84b7f8e4d0926301ab7fc519072e3622b67c07707ad4bc63988d23071e00fc28d851725de0dfc74d852507ee100c7318cdd07aa1fb43fe843701a6328a221c03f08da0df49788442871f0e3c71983c319450e3e1d987311a46146c65183bd078e00c47268e8d0abe49cc0088045075e33746b2849301a639ec1c7844308d23a5c1fe83f11d36398ca76c2452d9d0e3e3988d2324e635940228cdd101a201c3c487ef040e3a6ca7883fd07e6149474b838f1cc5110e28b851901c6110a398d6ff1c66011ca7696ff1c665c0c73197090ff6146c21b87311d365bfc71984011946034c66e4731adfe38ccb818e63008e146c28b85190b020f543f687312e165c04939570badfe5c1471957098a36145c93c83d507ae160403b8e9b08023372b82c04729d95c0eb7f8e3307e23a5cb7f8e33008e0dc428d85192e060f9c1f283df12a2304c60b92672e0a3a3422e8e7b089649cc99fc371267d5c1e16995f2ae0b5bfca498e32ae073a5cb7f8e330a36145c28c8c331836309c1f19493008e3a3422e8e7b01e24c24aac9272ae030f2c6518e4d009e0e4ab7fcd651946) (ReplayFast.packedGroup 6 0x30cc28d8c1b1a320e94683896912d61e3c70a84a90c8e50ca70ac51712d625a428c8c330a36306c1d292d31b1214540e884a325ce1c3c38f85789a33129c25281cf0e0610aa683c51700c201741c78d071881343628b851b2d9e306a0a4c2d10291341e28b85191866309c3098c3f0c86129452c8d89181212fc734846b08de38844018d1296870e742e9842a833312fc649406180ba0e3c28d85170a3230cc60d80611812341c1d383a5093e34645a181d50182031420f89d1086a30f46868199002a116428b85151c2a5b943918c3e8333145c4b4851918660ddc28a802b089e03ec0788545184e398c2d9886d1cf61024289819905562df2686c517181249cc28b8047184e3a340318a589687146c28b8c1b1a321e3c28c8c331a0e0e941d38061181225a41bb805d071e0f841f1960f0a8a1814227802b1686343470ac517184e145430984bd1882315438f96e49687145c6048c3d086a274405382631685346628b85191866341c24f80610a36306c02e86f50b9a19ccb114b438a2e2d0c28d8c1b0dce1fcc06e8b1b27b207b41828bed16e22f42683c51700c2302402e8a59184e12fc663ce3d077a324a030c05d0a2e146c60d8d890a3230cc4b483772aaa0184933838507a10186b7492ad0e06191ca19842480bb0e3c28d85170a3212bc02e90ed00c230cc60d8d0709261094b4184270dea17344e881c1187a10d460484c714b230fc3098cc718822df49758bec9a0f017428d851700c2306c28c8c3312ee36246048d070f1e03044e884351a3230f2686c573187d31866308e1b09063432630c46b18c134662b984d29a0f018428b805d0a3230cc28d8c1b12ee362460485cd187a10d44e88d07273a2aca683c51700c2017428c8c330a36306c4bb8d891812173461e843513a243b41c7816b1a0e02745be4d078a2e2acc62085130a0a34624bbc425084e1c0c21bc1cf0959018602e843700c225dc1e68cfb884a109c37e81c909f525de21b805d19f6109402e843719f613bc285897699f70f34030497780c210dc876838f0a3225dc61c8613195315dca97497786ee112c263952712ee184c4bd4061886e017428c806119520ddc67d8d07187225ec70a4d07886e0174683850b09dd341eb368ca899f714643c784250392124c9be8c389953018421b805d0c2e377c1b98ca90f1e37e40e4897b0d0613ea654c43700ba01842748ca90a16303a654c05d0dfa13ec21b80610c2e377c1d384e9195210d428589d712f6341a654c05d086e173403084e90a163112630c46f19f5185e27485190acb142c61c40618996017430b90e521da10dc2b284af1bbe0dcc6308df9002e251c4939273117e018428688d498c3017421b86171bbe12641b990e521da06ac37e8e9118c2251c5538bc32a4e182c51e82730206589a630d0ed086e01742b284fd0c2e43946ef837309321bf47488c6109f60e9c25784351952341c00b892711aa49cc03088be9a0f05840b281bd06e6531c0154c618b9a1bf40d5897317a62ad4a938c6114b532a637e81ab114a26544db9527131e318630581031cdd185e02e843706ee132c249844b084a5a0c2e69527128e229421a89728acf1094b4185cd139a10d461a456589d259b4277c425084e1bf49f444e989e613d437e93f4886f43b402e838f0a36146460b895112a6159c6108613183e190c274843709e613d468081c70abe12b221bc38f0a32146c60b90ed0ace30843098c1f098e13a45218bfb00ba12bc21e844b0aca318424084ef086d159628d9371178e2fec4a9895100c22aac9c2868b0aca518c054840680c3141403044e98a36146460b838f21da159c6108613183e290c2638bfb0c86254c4a8805d095e14540d886e109fa185c274844b09ce32a42868aab00c22f1c1a68d0728c619c4aa992c50a8a55142c8826908120c0c5f0808f060e362a683c5c91d29018608180609953185c21e851b0a32305c1c790ed0ace30843098c1f1486131c5fd850d1556040c630461789fa146c28c8c17071e43b42b38c210c26307c52184c717f6185c02e84af03561b842868aab020643945e38313276601849d683ff24e6011c654802d1a0e338411f85aaa1cb059c9ca4061836206ac0da86e106264ecc0bc80612689159e876805d0a16146c2878aab0d0613cc27c81bd0396146428d8c17095e290c08192f1098e307c2b38b7305a643945f052f18a32146c60b844b092a1a0c4a989510a2a134c33886cf2a8a1c3a876c51721da309a946c5170a36306c06089d1086a018c9468c3ca50f57449439540a1db146c609805d0fa643b4212837312b237e2876c5cd0dfa1c0c02e87d325e22564601895b1856549c21a844b139257fc27d860b01820e9c0de816521da531e05392e0a5e3146c28b8c1312b2309c4ad839b1bf257fc70ac44b2a4d1f4e28c8c2480c30f0c0308e150fa61fd46a0878905d14bae19783669d2f1794b114e6f84e658926fcc4250f1e124c1d281c91a0213ea6efd5ff08493406343868b0a89315e2e6878e828b153c233869f116101760a283df0a32017428d8c168ffb585c2bc44ef877a325a02ec7fd028a0f7c1f2805d071e146c28a8951183e19c46098d0118ae13bc68cce6f08d611bc71394931a3113be1ba84ee9a03146c0a283df0ffa307c60984c717f619c44a883e506ea0e3c28a847d08ce))))) (q (q (q (ReplayFast.packedGroup 6 0x15941c981c926fa075428a805d2dbe18b42b283df084a0e941cd83730726075428a805d2dbe190c387868b0fca19bc1c785448acb0e4c0e7805d0e06108c255866f0e060e4c0e78423095a01742fe81c926fa18b21c9c56507260e6c1ef8426901b19bc269480790022fba3fdc32d04e11eb62a1862c8e5b14149f6936c8acb1594396878f0f5a109a3f2d273002e15123d6c5cf0a2e25a4a39472d8aca145c1ba8393073625a4a93842a8cbb174c1d2842a87270e4c30ac4d30cde01722b2c39300ba18343758517035606d437085fd0aca19bc02e85150c2a5b3cb6f46158bfa17fc2f685170a32017c6298c4d01d211244068c4f0f5a4be22b2c4af098e0e6c52c8c3f2572377461e8baf05a257cc32e810310ca2df455987d12afa1146b658bec8727017428b8519072611442e785d70aca17b42ff85fd1a320e6c20e8c0914b212fc72a8e691b7a03a422488070fde37a43fd8da3295e334a2b2c7032c22173ca9c839b0aca49cc00b94728acb1594a9344518726017428a878f08560f541cd83a508a2145c70a8c088acb145c70a894488a30dd49398017286510f61ba8e4c87270e4c93043d5adbe17f42fc81d109510e4e02e83d50bfa1c0cb0885cf0ba60e4c2a243d58e06343468c43938dfa0e4c0e383df151a109a1c9c0170e064ab4939838f9c2a251a030c5350a720e94603405d80c201741c786e70362146421e839307aa114463384290aca0ddc3f2839b073a258c5a08d010c2a1e3c37a85cd186a15dc61b861318722dec04e872d0a164dcc3698bcf060e4fbc58c46158726146421e87e50736294c65489cd0726031428c843d0fca0e6c4b1856506ee0e7c078802b00860e3c02e806107aa114463383b30c2a13047108e551c66334a4e6c43d072615943f2839b08ae14641548b7a8fcb01741ea83d1087915961c7805d00c20f542288c67072633ec1c7805d00c20f542288c67072613a427e8c6101fe10f428c837307360e744b18d0102923a4455789cd0ac911461c9843d0a3211443f249cd8a32258c0d590e50f1e2f3c38195272c1258923f2c9cd0726017428c87e4939b0e4c030805d0a320ddc62d8393087a146422843d5872610f4030805d0a320f544e6845106e2146462dcc250896256460349cd8a3201741c9843d07aa0f2c3f2cd19184911461cd8c2487ab0f5402e806107260f7c21e83cb084a109c38181cf018a0324956839306e210f4030851912c6549c228838500551cb628c88a5139a0e6c2258c0687ab0e3c02e806107260f7c21e851909d20ffc1ea87e508c21cb464547e5872610f402e851919261cb61e5935501a634644e643d5999a11846694393887a15bc396843d0796146c02e80610a32305c4a8895318f20ecc28b8d01190a112c2a2857b07aa38f464983931ca90f5628d8061071e10f4609847307aa316c64b43d58a360174030843d0a32305c4a889530e5a31e4609838f08e63404642844b0a8a15ec1e583b30a2e327472c8e410727013c1c987e50fde0f5264ec061071e10f462dc51b0a16316c6104c8589f6071c1e584a698ff05840154c798a36254c4a88519182e10f40308c79089615bc1f2854498f3018421e872d0796146c4a989510a32305c02e84a507ca3592396c51b00c201741c78c130e5a319e633847708e6118471384e51c35319e710846b08fa39a42728e808e5b146c1c7843d18261cb46334c5b8a36316c609472d8a32146c60b80610e5a25444a9843d00ba0f442af844b0ace1512396c51b071e0174030843d07a2157c28c8c17182625444a98d0109e613ec0e384a90c86307c309872d1841319e6108c5b8c2621b62bb8c1e8e5b142c030456787ca142c2da8404887b017428d856717f610f430bccc707760f1c63f443d8abe146c2b38bfb0a32305c02e838f075a004421e96150c86307c28d8bfb182649cc25e8e6908d6388221ec3ad0022017421e927318f2348c1e18e208acf018402e838f0dda14540d586e10c2e0ddc2b3844b0e5a251c6019527180e127c1d28d010a8a0fac214878f167207240ea80c109f21c3c4e1886d1816328c9be8c0f0c2630343928bdb2b9e287cb3b859b0f8e16643cd93b090db14544368723181e184c6064c07aa4e109421583eb039e5ba42a2472d8c2e01842b3844b06ee01743968c0724e60f7c00b95270849301e6038e21076a38f2603c3bb0782383a396c06107be159c1d2861700c2112c1bb805d0a36145c6039273002e00b402295271a0215143c7857b039213e41fe8c5b078e39546698d530e5a3a1a62dc51b0a2e321462d8c67193a1cb61ea82450e59301e63c805d1a0d159e02e8519180e385428c8c0700c20f7c73185190acd398e2af94e3075d185e03083df0c2d385663c8d079c420f0c6494c79878e0f0463c46178a32341c030805d071e185c70a84fb03921e3c38186f5184a184c339952e9c2b018428c8d0712c6259437e93871a0136260e381cf2a4a13ea683c06100ba346468387031a1b1bf420e94570951341e0308d07039e4982683c05d1a320e9425480610df6052432193610af105260e4841f09f5018602e851b0a2e1b8428c80611866306c94b8baf1a0e34646c48c091a1a385473184a90182190c4e88c3f02922962686c51700ba018428c8c330a36306c68c8d890e061bd43398d0c9cc7145c02e80610a32) (q (ReplayFast.packedGroup 6 0x6e4175851b0a32305c609940517462aac30686eb035606d43708a4307ce06c460f844d82061304af943e78a36146460b94051746290c0d88aab00da04a4609810319e20e3e023811485d7146428d8c170c1a1bac0d581b50dc212bc2638c130c5a18c460f8a43020657cc16882d317462f8432787eb2bba0cbc6df8bc719ee0c3c58741b980c2146c0638aab0a32305c02e860d0dd606ac0da86e107a212bc2638c13183e290c08195f305a2517c5d141b185a221b2063c0610a36145c60d850d00ba018428d85171836146460b895112a6031c0d88bad28361514325815d0dd614540d581b50dc2304c0dc8bfb24e6011c934819d138a518c0e185c90aca290c38784bf00c61a0ca868c92837325444a981b1175a506c2a2864b070a0e840dc960b09565acc1f3954b05d6102a0dcc951175a254c52181b10c1a12bc263862d183e18c4341850f06660fcc0d192f501fe5c1c5f041b1a8362eb41fa80450146143c93392730c5a131c99f40c7818e0174030851b0a2e306c5d6895312a2146460b8515081e06c45e381b903461b245a041b98d1e0d345d6941b0a8a192c0ae82eb06020a8431986bb0e1e4c5ca0a41b18a32146c0308c1712a2017428b8c1b175a254ca0d85450c96166c0ae86e70a2a06c40d586e103720bac0d081c303d62f841c78c210d761a0c2db870f183a2c3c98b8b7116750e3e02e860d0dce06ac370830d06b71cb435242eb975a1b2477e41b98b3618340ce81a32a9607ac18386c914862f8461086a510d621dc3dc87d105d60d6c13982cd05922e8a063c05d00c2146c28b816b0dce06c40d581b9011e02a458789c5018e166c202838f0a9608e4121844d178e4c641768da71b3236543df81930eb233a406b847f0786215c3ec8506889b146428d8c1712a6254405180ab24ce145c60d941b175a1454347944d089a304c4a2896306562d06193863292c738046f7847f19ed0e3e28c851b182e254428b8c1b12a6506c05180ab24ce14541c7868f289a113460989451ab2350423f8ce0928b0d3405580a32bce064c9a99601286d0e3e28d8b0f02d6145c98c8d591a8234b411e8d3b0326338423f803f0a0e1f6442f40c780c20e3c28d8b0f0156028c28b8c1b283605744a989510a32305c6af83fb270a13d49b8844d178e08c40158d2d018e086459d43919a0210f427c438f811e0174030851b0a2e306c5d6815d12a6254428c8c17035606e4a0d80a301561514587838f07f6143c9c284f526e211345e382310c5a18cc01596d5018e2f8436f8b3a871f01847168e9b0aa6146428d8c1717f655941d087d51c8e1f841c84199a7e61a9a030c061071e066437c86f50de2017428a93f90d7a4a3c3164861956a10d44ca485b947a1f4e52d86ed886a263a2b2c7230e3e18b21f5c4d3099a0e6c1f5438f8a2e1464619838f0aca2ebc274c7eb086f374494b438f80c20e3c21b84e9293d159628b8061071e10dc329819900ba0b3c5f687210c5913a628b851918661bd4379839b07d629646e8934c886f0e3c030851709d23104390843717d913a62b2838f0fa621943e888590f5e01843788517035606d43768bed09d25a22376c0610a2e1c9c61e85a3163515961c787d310c2211c030805d0c1a1bb43738517036a1b842b285e11879159638f8727188215945f647d380ba183437586e10cb51596378885910b61ebc42886a509d30c1c18c830d16fa2acc5e892552c6209cc15f8bae886f017430686eb03561b844a2438f80c21be437a86f100ba145c28a928f187d066621b805d0bfa018437a86f30a2e146461983eb073630241c784a9039e29643c784e90a2e066461344e98a2e018c70a89d107ea2aea1c7c4370a2e018437986f500ba17f428c8c33071e0faa21bc05d0bfa018437a86f107be10940a4878e871f19b41c743eb886e10aa1c7c39b09a5018602e838f09d201842fd85fd0bf20fac4bb839b1cea36240a484a90f1e1734aed43eb871e145c1ef8c2680c313a41c787d307d601844ac952707be37e2030c4e90fa60fac1c7851512b201821f5c37706ea0dcc6ef4061aa4e01846038d010a8a0fac3c781d50aca1c3a3e9c38f1ce913a61c787d287270e6c68c438f8726194c1c7805d12c62d042744bad8bf617f4aa844e98a32145c61983df293a13a23ffc16721ca115c3ff4b4189fa0e4c329805d12c60e3c28c8c390a2e30cc306862d0bfa0f7c9ba850d21ca2d045578bcf06265b8410c8b1892c7145c28c838f1866017428585170a3230cc34183df2bae17f4274486982ce1ffe347830087270e3c28c839314a51cb643b87d106b90e4e1c7952f0a3201745bd851907262abc4b189650a2e30cc30686e7036206ac370862b0c4e5b5461c952717d61cb43ff92c5179e30dc43588770f721f44175886904e60b341638bac986f258c4b286a70d4a13f42cd83df273e1094202840b1a022736022839d24e51ffe37d939e8e5b146461c831716310e4e28c860d0dce06c40d586e116f618ac61c872d06362c621c7c393039e03041c789cd0a2e274461f87ff0c86131c95649cd871e145c4e684c114b1273628b838f139a30241cd805d0c1a1bac28b81ab036a1b8452c8a8d175e0b44af98b7d02062cf42288ab2951b37746e887ea939b0e3c1c984bd0a2e4a3452c494586be1f965c7865a8acb1bec24f8148871f) (ReplayFast.packedGroup 6 0x8ac041965e8b57152c2d54ac194e63d4a55fcdd11bb929a67f29181046e43c24f6c1e527b527ae07496fc938b15b42a2499f9f1208d47d64963a7ca02524a2c4072d52103a482c2d1172a184c5ce48e9848e3de2472cdd128ce0a9a3f8c7f129191e7622f84771fd11df68db91c908da40ea2d5c039048a16aa30dc5330af116a60fd825e8aaf0a04162436f8e32048c94496d086ab50ec8b790e1046e3f6215ec03903fe1dfc3c8955f049e160c2a5878310721e943c5878903ea14c4a7f81df0e260af410a800b00a625143be42bd8a5a155c13d883501ca06ea10ec7150e220b5a0a8cd3f12c608740a882bd29aa00e41b78cf906aa2ba46db435580be0d3c1aa436f9a7e0af401c94d5043a05444b1805f069a0d3ca038db706ab0d5456581f504ea0824472890486ab0d4455f42bd843a05444b1834d069632fc2948ae7291e36dc6cb82df290a37b210ec963069e0d444cf8cbf291e27146cb8219165505464b18d3f18a2017c1a0834f06a20d2c1b78db70c362b0456d8151197e2b9ca4780ff1b2e0b7c170824f1bda0a8c0c98e3114d2153c2f881e1040205d43bf876d0f4a1cf4072827a82a334fc01c81ff29aa0d2c1a7861b15b60d44560836f1b6e258c69f834d0efe1e0c3c59279107227b4004815101ca03840748cf9043a365c98c9489045a384c715857b0a9639b49bc96f90b52328418686770f39087670c834b069e186c56d88e906a22b041b78db712c634fc628805f06820b7c1718251049e08746f682a31b9638c42a78215057a156470689eb095e124c570848f1026203c3bc8355106527ae63b8dcb069e387c0a089ea93db34fc01c94d5069e186c47489ed00bd186e673836f92c634fc02f81f5069a0d3c1a8834b292a14a470c803906de2ba467c829d29960a846e58ded0bda14ec718822d0a9e07fc6cb877f0f0a20fc5a0861b2a022b0a30dc30d059e186a5a0c34f06962b6c186861b29a227aa574c34f069a525470c836f1a7e017c294803929aa038c4f6d60d18ed258e4b1834d138a0d2c5748dcb059a27b24e2c05f133e14a465b8db692c70d341a78ad9133e14a457389631b6d267e69f808f048a53aca448e2a92c7267c1a7834d15b2258c6f68d3f138a0a8c7188d7f006631da4e2c34f069a2d2a4cfc34f069a2b644b18ded138a267c6db49c581be0d341a7949505260a7470c80e319f1267e69f8005069a0d3c0708cf916960a8c718854f1b6a14924b1cd3f048608d471594891b2d25162f992c29163152c95d820690ef1e2c10847f186a6563a39dc73b20e24854236923c8e7741ac23c8463241d1b860f281e7131d13860fb80750e55132633784c88237356c3708e29089a046c721444d8a3e14841e583d68237046c3708e2907ea396c20984e10a422c3a08dcc9919ae046c74c854f089a396c7768da90dd7034c2984617a7ce215a226c11b1d32153c66b80770072138410187870eaa4ad208dc6eb19ae1bfc0e6873b1cb63bb46d480750c2e38a44408e7106de1fc406f844d01d2046c68d473b99ae13841b680770c2e38a43f8844d0e75046e6e08047253e17fc150811b06060cac31947f1807213840f987330ea24ad239dccd703ae07142908d1b008e49cc1e580dd1c86034c209899e8c2f13842a886170e751bae0268d8289c313843708e288c2f0ecc28f852107720f5c72144e18dd60ecc2708cc919ad13862708245046e090430b8e928dd71bac749824519ae01143f88e43079649ca3f8c4e10dd63a4c1218e03048a335c2a587f12a2a346a436c2a3022d1fc664c804f28fe3782375c4e10802335c11b82410c2f36a4701858d0bd253ea270c6171b5208e411b8e9319ae360c6d483fb1cb616141b68e9909c2153c0f986e11c52326401982050efe20b42a9886c8dc32f741e18c988c2f3a647768e5b0dc2185c66b8077007a11342a781f3195e3bb472d836d0e56360c0268c988c2f3a64370844d0c2e3bb472d836d09c2153c03f86eb10ee370445887f10aa621b46c148b1807a153c657487780fe00f47768e5b06da13842a781f305de08c42bd85331b0621b44168cae90db147c29085591c860f2c1d446eb80fe3a64370803d0c2e153c71484830dd6370417792e510d91bae3708e99090600f422684e10a9e1bac436ce932736217a375c03d0a9e4b9416e92748dc33a6430b8d1b0dc21634776854f0dd6101c4428e7129263a0c2308cd70072141c34987d98a9e53f445846eb80fe064c20093eb1b0638a464c80cf0dcf01341e195828dc33a6468d8eed09c2153c7498c991bc21014019888529260ba47388e830f0a118432b94b88c2f1bfc37b8e030da6090c74986158b1a141e2f485b8889b038c070844c89c317c42f7844d9b8237fc73841b981c611bc2f78446836b1a9437285e0836313fc43d41ab8a0213820a3c6430949031eb21814680c30d442ea870e80bb018402e851b018e06e428383cd1486146c55585770a36304c60f8519182e183437581ab036a1b84081844d098206c46898ba31b7e1faa2b2c50b27f905960b28c7e8a0f146c0308bfb0a0e185470a450780c206e41f3d27305d700443bd41b98a3601840dc8bfb0c2e18540dcc0610a36031c5558519182e017430686eb035606d437081b90bfa17e46ee84a518262e8c52184c7183e0b4422641b980c2146c0638aab00ba))) (q (ReplayFast.packedGroup 6 0x12a233dd5230549113e1b983a1025212a422785448be743ec86782a320110fb61f6878e8b8f15446c245ada5561faa2aac0c118ad1496288840e87b7210c2f04369a5f6041a1a0c4e51ba10ce61cd8cc0863b1a3418242e3828252b2170c04d29350af60458597045d09deb72845884a347e424191e284435a9c3f5421d8e420cc4afa420f84560314b79420d8a7618ca028c051041e3a120b8c045026d01466a8805104422b52029cb5d16d20c2456b405180a636eca4b8e6700a239fc1068dfd02e234441508d511d1605142a788550f12087410041719aa2014c6dd94971cce014473f8469041a37f40b880e3007a042c3af8785043a516a106c1cb00a636eca4b870100a213dc73f81c30df2399c0e881d5069e1c1c1a5829f053a35447458d111bb219cc2a7803d08ce038c3ec94711afa1a4c281820d187d0146028815107fe33446a883fd07e23a142d58e5280a735441a6835100a63684a448d73291e1554742405380a637f410e805f03a20d340ea81c303960d3c16f8c6115b10876121823505c23a12029c1d103aa070c0e58d5100a60a8c6ec82511d0a0874122823919a2523c6d042519aa2070c0e581d103aa014c6ec82a3043a0886a448da100a2054411b840119a1087638386f90ce60d3c1a587f080a701440a8820f1d0a014c1b683f31ca5014e0298cd11aa2083c74294891b4208dc03a8d1101c200f402f960d1921083e0298cd11aa20d341a88245043a36841158013041d08766a8805319a2324410387870eaa2122029c05102a20114029820f80a205440e881d50386072c1a7834b1bb21fc409bc57724e5014ea478da11aa201440a8823908023a12028c379043a014c0288cd115ce0a8c107405180a23a1402994891b42354411b821d0d9201042a882030f0e1d541108e7f197a5204688816b026d08866a880511d0a52246d082370aa2010410187870fba1d543bf9279057a349c6bd843106fd014e10e8d5100a636ec020855100a23a146fe827704a20b8412082030efe1e943c8807505be088468b92f70a5e399c729827d0bfa139406f845884ef35440298dbb1bfa0144742804100be07440ea81c303960d4466894211b420b7c11a8d9d1bb1094673f8d51043a01042a887010396090410196fb197a1e1c7338d110eaa519ca3784f91aea368210ecd511d16087413b8dfd00a23a1412882e1a9123682128c55100822fec3c387dd04a239fc3bf87910482014c6dd80511d0a0b7c97b82bd87ee394a13bce8b008215440288e85069a0d2ca448da1046e080c3c387dd04a239fc36682770906533c688427780a23a14a448da1046e33d2128c47d2ad908766a880410aa201447428cd1043a37f45a68e7f1b2611f4a55421d80a23a141a894211b42014c6dd8041046a208416f877f0f224bdc1fd8e52841f0d341a5948480a7014c1bc852900a23a140e881d50df2070c0e5834f0e0e0d2ca448da11bb219cc11b87f0841b0b4c4824053a92e399c1bc85290aa20d341a7860d253e17fc688829529b211b414f86971bf901461bc834d0a4a3a2c0288dbb292e14a494f8d511cce3444122846d19e901466a880530f221dfc0288da10a92010411c820280a73544029808f00a236842a48379008208e457382030f0a1f0c106816b032606546fe8e7f05be0c72106c0511b4208e42a4804104061e0c41c8053011e0de457385251d1634c411c8693026e37f416f86a11a2e4bdc73f8e671b5e394a09bc34d06962ca2029c0511b4233446a88075047e00ec2c1854918aa017c0e881d50682070c0e592a30f223894aaf82e105c6094410393790f0e1d5404d8dd905620af2028c0510076523c668405180a237f41a8834d1ae6394c2928e8b0a92014ca478cd11aa201dc1238581040e4de43bf878724f21d541ed809b09aa0c4ca338d171ccd014e0288dfd06a20d346b98e531a220384a47836900be07d4668824700ee05b404d874d0e560134648405186a20d346b985251d16166c1bc948f00a22a14365840c80a30d441a68d731ca6017ca478cd1067234441068c5503a207541a081c3039605ac6ec82b10b5a01441228d5080a30ac40708077007616042a4836903ea026c3a687530eae1e9493c882d0e561d7c3db883d04ee0f6c736867b0be6014c0288105250605542e38137043a4b0a106c351069a35cc19c8d1101c2523c668805f0ab238ec45d820f041a16b245dc351069a35cc7298077007616042a4836900be07d400787df0fea53141bf83db1cda399c1d984d508225ab411645ad869e0d4459543399ca61494745870103960ce427c8e7f28ce399c26b8465117514961a683511aa214946d08d73291e155672985ab19a114966a8804118a6120c688847d1cfe11ac73394971b7617c42a4836900be07d462a83410b0608e4101877f0f0e1e0c3d2882d0eaa20e42aa8c672a36149407382e319de3344a4082bd0b59319e02f81d103aa070c0e58c6185623762629cc531b42523c668930d0fbe1e241038d5098b714ec22c4c539ac63542628c51f2779313e301829a989b17bc0719486986f128c1d84c1d8db20462603c2f105352fee2a7937697d703049b5839b15760f445e7c3f52d052eb65cc8a608ef30d1c0908778973b071c1804b958e2a053c2818d8a96971a24b104b418d0a4bd2574c7252a392b8628896ec9587) (q (ReplayFast.packedGroup 6 0x24a44ad8979127a150429e8537263e23641b887192b6e23e21b8c019035624a449c8721064a099e0f68366835b00d467d40c78206031a014c43f091e06b4976401992b6006426d88348033136c40d85410c5a00a41b8801906ee206443d846504cd21ee014801906ee490423f811520d92066014801906ee11f42358483022a41a226dc87b12fa228464588190a8218b44bc837106e60dd41bb8d7512d6101427f964b0b3649044b284db11a521ee4bc887b10321504316893d06e60dd41bb88bd247e488c20984cd11a725dc4a948bd8a1a206c40c85410c5a25e423688d306e20dcc1ba84131c9641840ca84090b3625ac26dc41509b625f402e87110d4621ac65f88309037206c45e850d12f221ec2a0862d06e20ddc908837506e6480c469c96b087e254c1b9837506ee25dc4b248bd903620642a0862d06e20dcc1ba83771916228490d92032422135c4a78cd12c79206e40c85410c5a25e41b8837306ea0ddc41a88bd11e2234c30988e112e2140490691ff087e104c40d896691a70dc41bb921b2422135c469850512e123c62a0862d035625e41b8892f124a184c27f921a917b150431681ab12f20dc41b9837506ee4394277892f1242184c901483583560dd41bb851321ca24a240cc5410c5a25e41b88375103221ec90448198a8218b41ba8377106a22849188465103214342a0862d06ea228441a83772462119440c846d20ca06541b9921f1cc224f491b83710812166c02e897906e60dd41bb84cd12ee25f43888cbf12d6254c20b92d90d4522864bc887b8c2625f241ac02900320dd41bb883508d6120c08a9062906b1504316802900320dd41bb923108da0454832481986e20dd41bb9205245e11ac91c47278df61b4a137c6f12a39099e08a9342835706ac13388d88363069c92f41ab84de06c4645895b12d613fc0d544198326101a0d8c95b09fa14340d5c26f12f206ac33c8345197e25ac48c851702aa242c0d8937f083225d46688953082a1c4433c8345106221acb038726883332fc388893d1ac620cc42e961f05a223020d8c6130e2219e42a0853d0a6e206443586a7062223e20d5c95b06e60ddc6ee896112f209bc38886790a8206ac316834506ea184c4b28cbf12d606c421f87c52462488c41a84191ac6254c668897484df06ac4be4267835625f40b58c9d10f622f443d826f062625e43888679029a0d14478890311fe326444f894d1b32348c28d87c7114220c405f8c8504ce2572481c95703ba05349d787bf0ee2261cb6e894d19c2228243dc31312f205ac2a081ab0c5a0b74014837100320ddc3098115267a0cec012853d06e200641ba826b0b7209a40568408903725dc4aa41ab994606aa3d7c639103621ea3b2c1e52af909be4bc837306ee1eba0d5c96b035625e42db815505ba0dc41ba8405081213f46ac8511011e09bc38c8d831b1509be1ba83710b6e10142888409004a006449c826f015906ae4ba896b195e0d144bc837306ee145c33e8cbf12b6358c41a86ef0f8a1e7c4818765123237744b2843f03551d9628b8caf1ac625e465f88310eca256c49e8ce711820b440909392835706ac673c8d912a6339c21988a6922b10fcaf649038a8214f429b8c9919c2240c45392f3043223e23d7c6390c76245215fc8a71abe145c6ba87af0e7a367415f815504e62d444944d9d91b235d4453814f1abe1cf2393c9390e4e5b2a65fc37306ee18e431d8cbe92c3146428b89609b330b4cadf4d5f816602c46af4d9784d616e26cac1bd06053626af193229b0b118c9064d5388ba415249ec93d1aa625926c1d69311b12416482847708be473a6bac3430692227c4814d638b82170c6afc9531932240a6add1ef08be479a6acc51111b1354e4ad84b5118135461208d68927b3544257893d12f1354646084c112b5350632286729a7f43148ac82371f8934ee33b87150d4d34b6a1194489a4702446c54d1b848a433a68bc83d1fa9344e1228fbe8f4f191416342df8f1633e213ec0e905be09f43d392f687bb056c17e400f801e1fd41ee4d11806634362a594ee973b09fc16382c50df62e72683c193015933eeac0806890971c744254cf98ab25a9267bd07308da48fa678c6fb0da133a6117879899cf328c01283710a2202a44a24ca38a16328a670c37306ea5a0a66bc4af1f4d334e18881b699a30dcc1ba85cc999b132c73c84ac913f098c44f4cc786e60ddc0908123197f24646ee8964997b168ca2e4cb7837a0d9a657c9790e2e25d244fc261113d32a67538ea31d41328e1ba837725d1327646c850512b524f63219610926709fc153489f84ca227c64c8933086624f264cc5d706e60dd4065842c992f071c0df819e992748ec909846b248d3246337863099170574a014c8586e60dd42dd85c1085a25322e6c5cd084931fe405868505421b4a4abc37306ee04840918915922a37744ab4c7984ca08ba63bc157021e067a633d5b90559318636086b50e1d130e5b684c3141d315e186945c9503161c2c4870e94232a0450844e589ca144a62ac0fb252d314e285811c987f4374877846d20112d762fe845887db03141f64b298c4a151256cc12909512a163908e04920b46d423091bc9177417423990589087210c838847720f1210e23c8483249120f63ce8fe308d63fba410c03b06fd1d4e01d93e68c434d6c31046978c86) (ReplayFast.packedGroup 6 0x138e0aa941287bb515405487f2836307f40fd800f266e23dc0d88309124d06c649b826903610bb6060878e8363086c1ee82ed0612138c28b815503ce2404058834903fa238c0d888af11f61c64169835f0f9e06ec090812311ce1fac47944e384360bb418483dd03ce003c104871f0286150c0fe802711ea4d3c931860d11c606c447d93210dba2cf44b042ed85da24da1eec2ed04362274184889485db09ac104421b83fa07ec0079337124d08260078143283a054a0d8c00f03fa18ac15341afa746086c48d41a7923e0534466417f83da4c8a0a9c901049a09c20a1c1fd004e005cb4f890881af16dc138400f920207f401181f103f6005c4ae81430fee0f74354817f01ae069c05693e3111624dc49384d50e2a146c10c896d0cf21f1c3e4914121263e7c3cd87b910a200e465093af05da1a9444488cf035e039c0a98d7f07be0954104915d0b8a003a0d3c6a902862404493821904da0f743fb81430a7e07ec2dc91650b4625ca06bc53f0a0e257449b8901028606c410c81fb07ba2ac405491650fee05fc34c859f011e07f48a0867912da1cf43e787c70eb21e6c3dc8ca1271a0bb40d781a701ce054c0fd909303e225a444688a512a2035c1ef8033009a003c8ae41b18d52249a0bfc6a9124e05fc1ee8143120214fc0fd821922c606c42839164836307ec1ee89010286086484981fd228205ac3fb8543004e4f8c2d28195203e03841ff954322b62fd48af417f8d520f743fb814312ba240401181fb002e05fc46688cb043219e45b888db036224649f141b18cf21c5462b81b1275105fe0bf86a907ba1fdc0a1895d1202155448f8219029a4ebc3df87bd0f721dc43cf886b2dba242c44e893b09c6237a2aac6a90fee050c48093890f8e1ee49d7892689c703049b0417f92ba050c3fb83dd0d5205fc48088cd11a2232c33b8219271a05545b887bf0f7a1ee446d87c50f3e1f1c2718ca10a360f4c2aa88ce82ff1aa41ee87f70286257448081fb118a24d449187150432595c0bf82452125231635483dd0fee050c4ae89010cee053c462891f04324ebc3df87bd0f721dc43e2879f10d65b74271890b113a0f4c49d855511bf328449848c5829e0f743fb814303f61c540f08d8b251620aa354c1fd03f60bf40ad82bf0fee1aa4445c8df11a91aa60fe81fb05fa056c445808f0d5223143fb871502960bfc33a82bf07ba362c475826d127123ae9d481e51159222e44586a9828623143fb871503fa07ec17e82ff0cea056c15f83dd0046005c056851b27c61f2442888d50d52237e2818968918b257449b488b87ba050c29f81fb29162ac21eec7f7028625740fe81fb062e0c6c49483dd11991fde0a1895d03fa07ec4a087f706120c5449683dd11bd1fde48781fd03f624040a187f7043224b417e815b12b51fde4ae894103fa07ec883914122960ac448e896f13020b4c4624769922225bc495473dacee229228dc7152cee4e24448421b859a0b3c461414392ba07f447688fd0e2a146c0a188c703c24e243e4885111c60a9415380ff0c1a245447a82bf11d619e40a695fd11dd050e471873d11d6257447e851b11da1c54445890103fa07ec15282a701fe22bc3d681e50f4e0d7447387cb059a04843b4918f216a44548a5814304ea086c019960c8e7b07f40fd83dc8a3723b40fe81fb0a360c6417e815b118d146e4a488ec8917146c3fb94650e7a122c20d43db8e260f6a4b7c1fd0f4d25b648081fb04320c44883495d83fa2424153895d0f5925ae3798967837e0d9a1edc3db281925960f593c492c31fac48b495dadaa5ae24add2b30549254e013801702312406480826512e6098c4a94957adb60cd24aac7152db1254e45289010b52253e2198950929b2b949a48bf8927b25a449e88d492930c3447549399272236c4bf8b9512d924e638d893911be25bc49ec14f1b1524e62d188c7172a23d2497c1e72af924a647689410622247a492c01724e524860e7825e8b53032c2eb85a8923309b405649158a0634ea485c71319790afe0b382be920707f40fd8329266d1ab62e8825e8d571ab436d86aa91ff08642e193050bc123c600c8b77260114b637d86f3064232dc1804279842a14b413c48e18aa20f0c7a348d98772153401a82b119f21e343ee837e91a70c0417e8595295d09be0ad826f060519b61a187190c7235b424646678cce19b438748c1981e2a9c2818c08917b11fc23691ca914f4d445b38cd719ed22868fe83c1078e0eec798489f806a497243dc47708c2483241ac47308e21174908481b8a021414620481983c2077c4dd42bf83fa07ec347830480330afc00c47b58fe6066a31ec1e5260e54c21b9c54d070100664a48019086a0dcc4534019803215cc4ba4541ad7a3c7229ec63d12290dd6117924486e70dcc1ba842f2d06254a29bcecf19f23b6a1c6cf4f0719136e3da878086ef1bf436943718e4a1c8c13842bf8aee00620d5c6450595031e39e876d02e90096191951c8033230400c81ab12f224f44ad89291aea331c651896b06e2229c0f18d5f057e24e43908325004a031c16883671232242c0de95de804b0afc44f81ab12520064012853d19d2236215fc371114e357c46081e30032328c4b581ab12521a1466389791aea256c49e871905a6242c06388d92c62246415f9416818f145c06343718032328c4b588c10356)))) (q (q (ReplayFast.packedGroup 6 0x1bdc36986758a3e14b213ec23504f91886442851f1cd614b633784cc8a330d5c22e84711c390d5e290833d9856272415dc43318250ade15d82b71dda36b46b0823f1a5d0adea538245056d0aee66d8cad199e08e426b8cb4856f352c26b8d4e84f7395c26b8e6a84eb1d244b0409381262e0a0f8c7030dea174c2e781330ce500a643a87c510e2203c01441b78a5a26cc16486f112cd069e7fa8237231905ee2d9854482a716d4320414b886630aa099c6270a89047e2608c1e81d304e462640e58aa20104235862081af153423e869b1e02217a05bc97d0252129a05ac43316fd024e53f850316f9009e2e18a1e802f003c183890102a6009c4558897065e240c199889d1136224444a81e1029a005c3df87cf26ae4e9200bc90101ca02d405b8027112e003c0a988ab06662244481889b029a225410c832f113a07840118017015a221c18381fd03e207ec3b88811023e035c049827501d222643f5896f1146223ca2388a881af009c0a988ab001e225c44a832f1202240c44d8219049a07f40fd908f04e209142db9146812707c401381531156003c44b8895066622440fd81fd060e221c0118017015a0cbc44e81e11202240c44d8219029a039405b80b5023e024c39c87ab0f1a1cac3bf813302960814293827b01ae4c44158911081af009c44b800f02a622ac1978901049a035a0a5c027112e003c0a988ab065e225448089031136086412681fb01ae4282099c1fb0b36091483d88cf0562169c10a411f9eea3e6c0ba80ff007a0384a48872b1f5a1dfc17440e5804e225c007815311560ccc4488903113605341978895067a240410c889d03c20d240fe81fb01ca226408f91031b1a44fc15b81ba823f24041a481fb023e06ec15d82b32209047e0fd8d6b05623642072c027112e003c0a988ab06662244481889b029a0cbc44a833d113a0784480834903fa1fac16288a3023e14640dd40279212054c48080b1129e003c1838023002e19d41978903066602b40d380e5118e232c10c80272cee1f1c3cd87b904aa4e3437288d1274a052c9be4027801e0ccc0fe8027002e1c6446e862b151503965fd8153001e19d419789030666008c00b80ad034e1a9c4a780e502f61f3c099814b029e4df4491417b801e0c1cb3b83570e321da416688b48267024448080b1001e0c1c1a487710eb205d443f805d037604cc45a40e58122054c0078675065e240c1998023002e02b40d386a7120202c4183834903fa07ec10c814d0dbe3dd47cd8cb3067a166c2a587710eb206ec0bd817510fe0394099947108ea11fc92292812875069e353890101620d240fe81fb036e069c466891f0122086419e8cb31f363e340dd82bb023e0b1448946a783ce077c466467582a625ea19ec9010432003c18387a10f7e0afe12a86e5274906de00788e311de23b20a9c8a5001e054c0db832d121106de135800f0cea0afc19081b70e2625ca0dbc8f712e6003c18389010b86168c0db8926857f1a4c007890d11c60cf446487130b460afc4ed89068ceb008c00b80ad0d26253c29f84fd11160f7c6cb840a82a71a4c4a7800f02a619d4353833b057e222a353c00f0d4e0c9c48446a7928e13f42a1853f0a7224dc38a88f903ce003c183835d0f8e1ee4353893d12d11a9e0f383b3120202c400b83df2cfe49cc04784050b361b7c49346758d26253c00788d5180e0afc28683df273e0cdc33a8937001e0c1c0fe81e70e2a0d749d487c90b36214420586a716ee2fe2603c93712d2079c38a800f060e0d743e387b912120c9c49ec90111ee4e3449348d591aa003c349833b17f624dc04882bf001e0c1c38a893c97f7150c29f853911f12fe630682a897eb1a0cad54bab8c8619ca5cac23f22012dde0078023002e341a4a8d06f24a241624a7c94f12e622944a88431128f15d44a34b679a6249bca5b494f929e229259ec5a3143d2ca658a89f9096a2c62572c0592a7915ae2b5854493b7140cadd49c5928206724c3c0c90055260636585fd12ff571c993497d894a5014323829680030004004810892f33d5c1e1921492eb51341fc90e492e3028406e496d808e2d3a3f3c7e719f125860188baa92bb1584b4e401980322ca24adc01913890e4600c8390929300646804943803235920b2c01902c9250600c93c6821b0064086493b80325b22320c0190c8124e600c8dda926b00649cb493180325bc2496c0192d5d007e00c801e92570064b3e49298032549a48ec0192a89246e00c944a92330064a21491780324b3248ac019262d172600c85c892230064973490f80324b4a485c01924f923f600c926491f70064933402b803200aa2a2c0190a8923d64a18b8091e717c49f848ef865e23f2475c239048a3e3246fcf73047e41ea46dd111046e3e62467c1fb267523160e386fb06092236524907e911313dc4a2487b80760df23fbc47310f50f5628f83d48413150c10441b18a8606c23dec563186d1cf607b8c068d531a0cb01469980722fea2e2c72525d5155e093855687db173c1f645a58032093448093528b3f0c4c9d945558b363c22147c35313b5086e0ee936c84131924b3741b18c920a3a0a1c47b225d003e0a1800f03f606c40fe8901043623dc10c9141220e082428885b72782452c16382b1122d082610481430152050c2aa9257286208222aac1430a22003a28dc5c31299) (q (ReplayFast.packedGroup 6 0x49405a86c9110203546fd80b30dfe1bdc0e281cd08fe11c46878e6b06ce289c180866f1b7d035609285b5016a1b24059810b0dfe0734234845d08ca052c0aa8015004203540778301046206a46f88e171a8636e46cd85f704f906a622692811cae104c71f415588d211940a580b302160554226838f1a12104c681415588d211940a58125016a1b2405984fd0dee07140e6851d1be2385c67e84d706ce350c0aa8cc324a631fc5134155848205cc537414b824a02d436480b30dfe073477683fb07e60c0c6cd8df119fa330c94f823b02e629ac6dc40b5824a13f437f86f70a3e147429086cf016a5aa41f9802108aa052c0aa8e7d08ca38d20aac4670d4d052e37b86ff09fa049436785b7016a14841fd81d7038a304c0a580dd139104960598155024a30ba0aac51d1036055427f8ab882ab147440d8ab2816b02cc28e8155016a06a4164881b0b6e30f2164c51d156506a627f8501157216dc55a410b8352140428e8521183502d60aa851d0a42042c2808c1b086610bc4e88c09016a104c164846708ba11947278e8f079238d205ace65016a11f42008e1682170554059851f0a3a06a42178aaf15662a9c21f82c908263994728888502150b26164847308fa042c4428e6b1c720f2470e42c99cfa3d2472741a98a422aaa085c4810215055637f86f709fa02cc0928c2f0da60c1c2db859b0a422dd41978aad182630ac5f385c103c2287a092c0b3155a1474a1e40b583ae071406e40b3816602d41648b74816b02d409284fd039a07140d4819d11020554234847f1ca20fd470e42c9824a12d4a8540b5816614740aa8519024a055405984fd039a07140d4819d01520d5c05a8b8306622d8a05ac521135a2dcc28e8b7d08621054209847508d2147c28a84d916f602d45b6866d0ae22e02092c12502ab02cc5ba412589fa07340e281a9033a02ac28f851d01aa343cb168d25021716cc24440d588ba119468a928119f902ce0d480d51102042c05995091a2a117468740b38a3a04940598c26824b0d5c1998c2e816703541ab81d3038a1c1414f82c9064e0cb427e81cd0352067405483070a3e145429089c917ce2f2c6098c25174e292c0f183430e2a59dc0aa80b3024a33aa085c67501ab147c1c184cb0352042c6248383096a0d5c193832d066613f40e681c5033a02a4183851f0a3a14841e68c631a0627245f38bcb1826309c6128c2f01a2035438a84172ced042e1c18621021600fc01883cf18f5042e310837d070612d40b5810b079e122a085c3b30a3e147494e854d0fbe0da43b1810b2536037c22a8dd702723232245c37d070612d41ab833309fa07340e281a9033a02a429089c9182630bc0a5869b0bd238ba20bc413082e055424587c68c434a941c1437d8706147c36f875f0fb61bbc26584b5076618841be8e348ddf00c465246df8dbe0e0c25a816b0a3e042c01f84cb0c4238d236fc51f0a3a037c07184551cf9188625a84fd039a07140d4819d0a420fd41e48e651c9e104c60944b5835216cc240846908fe39f425a8e348b673494233847d1a1e33f425ac3cf2a1d12262398d14870713f40e681c5035206740b586f70a3e1c1433993dd1d1e3454240851f0a3a0aa46aa88530a9e00f473587e3253617bc34d875b0ebe3a2440287db07f610045c383831c2d114633993dc8837004c0108118856f097c13841a9896a106c617851f184a03fc1ab830703a61c140d482b717ce2dd414e8a4b059207940918ba7059a586ca9842b7896a0adc1ab41a9896a0d5c0d48be7056f0cb45ba41a98a3a12d461383570326114444282b7083630bc33b851f184a148460983070e2a06a461585b30a0d06a61a182b70a2a17040d48ccf1a9e08dc283858d1b3d106e25a851d184e1484609888506ae064c22884fd0dfe1bdc195833117962f9c33e86210d9e16dc6158b7108662cfc13189c88353135c243848910621bbc3e387f906ba06a420d46218d920ada25ac4b5110a0d5c0c9845109fa1b7c22e846708ca1ce4a4986211c691ce666a8e8f0d923a2412293328dbf22141ab819308a2333c36f8e6b08e639f43648e77048a353a36fc88509fa524c70e847d1cfa1886364840e896b12d43108b828d4f11f470e4621896a147428cc4ff16f912d644280ff06ae0c1c0e9851f0e0a1474199832d053a0b2428c84ff18662fb452c8baf0e2a079425a81232951146628c8bf314be2ed41668dd688a30d5c58a845109fe2b541998b2088a3147458d435786ae13f40e281cd033e22140d094550dee18846fd84510d4e2c5436f8c2e88a31bdc28e8b1b18820c5c2288b7c8d4f148427f8c211642275c2188c0f0d4e39442098e390e72100470e8471079a09ea39cc4fd089a1012353ceed07f6367c11e8e768c43147c28e85210c42306c9e68c168c430d5c0e684fd28aa14640e281a10146067c28e8621184e272426b814b0862300c39c83fb0d4e1a6c34f8e068e732c5437b8df50dbf0c4418b8bcb004a2f9a310c5190a3a148427f845d08ce11944e8954f086630f4353862108261b7c2008e23079a384236fc4fd080a1134a498e3e8d4f13f428e852107f60fbc2b88c891c1518866fa8e170d42100472f45198a3e147461c8c41087e30ba1abc1cd09fa51540e2819f110a068437f86f70daa16dc20086d30a3218843538e2308ca0d5a353c4fd0dfe) (ReplayFast.packedGroup 6 0x164c1f74899929213e244bcbf502d12256955937110a52246121888f84823fb2445cf79218205bc7fe48879efe439c11f9096910b427c7c3823f21f9220611c90b890ff058c0af802a90eb13dc1f7486d89464f5a40ac2bd105d1fe648d80dc8fc7558417f47c5905e37420dbc27f064206da13ec50504f91aae30985050d551efe2a894f88f5724543d0c5a504bd049601a81248f1b517c22b4769830207623b1c7630ed241b423e90548ed31194233905c8ec7596c83b475b8d0a0c943694759810e076239cc1eb02b60c8c0cd470f8c6608342fc85fb08a216e2382c7050e1e050409d8ffc8e1f3b5409e8eb48e0b3f9c76f46ffac5618b2059c0b315c91bde059895c8ddf02cc47846678166199a36fc0b328d91b660598a8084ef02cc13b46a78166318233ac0b3183916be05985ae8cdb02cc56146218166313a030c0b300c1185e05996e28c0702cca9a45e781665a2a2d9c0b32cd1156605996e48a5702ccb6f452181665bba28fc0b32a6d147605995528a3302cc98045158166180a26cc0b3287113160598916896b02cc94c448981662442243c0b3251d114605985e6889b02cc96443998166242a1c7c0b30db1044e0598112860302cc38741d98166076213ec7112c0906660a68679033109ee08184c113c9075e3208672839b0ef40e641d388524f620e6c413009e131421c41c581662b941d64097801a001404b41a98062034c80241558a560f6208dc5ff1ce5042e1688cf881ab00e4a3e40b58ab220b2059c0b5021603540aa8c5d01662f7463d40b3816a0354059811b07fa327c2d583f1190d055605a80b3023605541ff8c7a82ab042c5ee80d482170ecc95280b504f6325205ac0b502161bdc38284b5266902d606a80b3023602d40aa8bdd1c460ffc1fe83f1038902d638286f7021602d209bc009252503962f780e48217042c06a80b3023606a409b83ff07fa0fc433a81c59d12395c2d58cd48353147c1d984cb02a904de06a8bdd021619d4711410b82160f1c06a81a90166046c44080330a3e2f7409b83ff089a0ff459481c505c20b8c65882451c9107160d480d500661d1c3a1875f0f020ba468f94e91ced04de70e813719fa1d1c3af94e8821712bc1e380d50352050401980b30236147c382851d1d824f74507884b0a2606545ee810b198604dc6f882411f2904de1708d76821712bc50780b302361474382851f27ba212c2898111026d03560d480b302361bfc28f81cd0e0a31a406a8d550282042c67181d3038a3b049ee8a0f1a7a212c150830114a2117c6a1844d1a8e121c40a41c581aa355437b851f0e0a1142085cc69006203546aa83c7035214646a794e90eba1d0c1708d2881ab31a40d480b30236075c0e28521266a09f409c80d52a060ffc1f88d47195a03744c58d4a81ab194c6a1810b0cde351c6b383b901aa0e6213ed3350ca631a467181d3021619bca498d471ace350c06a846b07722f220aac3b302aa09f471f427b876605541dd8c8083a7353c4428ce28353075c0e981c5039a31c40d483b3254a37641df81551b9d06a60e281d304f6075c28f81cd09124a946ec838f0352220451d8dd702aa4c0a244c1c503a609ec6388d3703ae147c0e6851d09b206a46ec83cf1b9a19d46f593350ca6122226cc03303ae074c0e281cd09b2373428a87470ebe0f3c6ec85191bae038c23181088a331bdc28f87051102114228ac4151ae113662a88af11bae22046ff8deb09b236ca13dcd3718e2075c0e9851f038a0734679827b1bb2133467988851bae00cc329866f0216524c6f58dcf1b9a17bc1dc8f0684f702cc08d88851bae34dc37b851f0e0a12bc9ee86731d82372428a8dcd08be09ec059811b1ad235441218cbb0806379228ac0b302360fc41fe83ff1ba637942d58cba89b315349ac438f83ae074c37b851f038a07343828673071d13262b78544896b19cc28f8577099512261cc85ed0bde114c6eb427b8766055413d84891c7d122e2bb93dc89130ecc0aa8c81078a38420a5d451029511761228840882f117c1e28d68882b00cca7b43b184c208aa1cbc021046102d633980b4871f12dc6ec4383856233e21bec2391a610da615889ea86af157c1d842c985be1dfa13dc27b192a0ee4711427d87760ef464a427b877e0edc63d41558a3e14841eb414b890e0e5a092c0d30c2d042e28f8521079a0f5a06ac5ef0be2353c6ff8d32816b147c9ee40b3816a049405981d703a607140e680d50c5619bc0aa811704f5035608580d50a3e052c9ee8e23297e35520a5c6750169042e0e9810b038a052c0aa81d7039a09ee13d8c951a2a04e46ec427b835233cc0a08c62835304ec09e8c7082ab0354525414b808e042c06a80b51102049405984fd0dfe1bdc28f851d0a42045c31582a327ba1b541f981a904f63042085c3cf2549035605a8125016613f437f86f70a3e035436a810b08d211740a58155079e13220aac86d1a29052e085846508d21bfc09286f709fa035436a80b5016621b467e410b8dfe049437b84fd01aa1b5405a88810166042c70e847f0295042e05a8881024a02cc08586ff0dee13f406a86d5029721b4687410b816a02cc08588812a1232340a58ccf07ea0114728927308260f2471c414b83ae0714047816f01a603744ca40d58166042c05a888101aa052c70e83f31ca2104c2268e388297))) (q (ReplayFast.packedGroup 6 0x25046b243bb87820eec8d84da7830a242a5ddc4ff16352a6e5dd830f1535368e79091a30272410a5d2c3a107462e926d0c2371de1367e7c3823b213d367612082351f552a0e8d490bf04823efa4b1cbdd21a921ee01d896310f529ee53d83171505366e22b88a69a6b371c6c782351a6936667dc90b5046e452a6cbd1631f9608dc8684d91a1ea36447d482351f09364611d8241213936363f98c869b0724b455d46178c2e5ba42a24b23a30a2c8c7f54163811a25040b1833a9aff45347dd8237216d35de11b916a9ab335647714ab183262ac419f4d2f9a5e422a69bcd370472090c8834d599ab23bfa6bad14b216a08e48d648db91b6422a182c33b067e09fc1824d71a7ba49126b6cd6d1da208f476b4d6d8472090c7784d6b871e586264ac18505e20cea558c29d1929267e558899f047609048504d679f0a22447e44d6590fe0cea6b1cf9d047a3ee26b0c5350c59357e1f784ed081d03a601880e89ab308d47964d29878634a26aacd5507860f1c8b54d559de60f0477d4d51a2ee461a6a7d0cb0b0a43226a3c8fb1a8d352e053802a9a8f23f45dc4d4381b6242c05987bc9a7b428484590e70b0a43aa404d11d2382471c2c2c585101134de83d823d2101202603c841310124e0a699d157046a46b2697d111046a4492694c04d2cd5349611c8ed899673b6c11c8ef497232e4491383c71e852e461dd8cb295435a641e383bb1db52a5e2ca822c951f2e4454b8a8f06222a82691c04f009a448268fc23f048a34aa3f6c595060110e62098e6d0fda10e2447d1f3111e43e268ac2451f1d344e7528ed5048a3c72687c2411f85342612182451f71341e12291ba9a07340c123823b22ad340e8d6823f2295340676f82451d592f7e9888bdf047e51125efcf7904723e725e2d1d31a2642fa5e0cc9914560d3437b8a2b05ea07125dcc55d0ca12a5e1848317152d2e4618a831b061e2f0251fc05b128128ae116822b0a66595250bca1717be0c445dc4a17862e0c245e242cf972228fc50b82cf1455181e30382a697430a2c19b4b9197220b341698ba099fb0f3c2034cfb83c6265267bc5b329e533ce09e81411d6d30de2c5878e97f730dc5fd46918b121a42675c0872b1533a6010822a99cf127c1804ce38b321512227d559089e50d2670ca032d2e2d1a49bc9370809198638b86608e231c446224a7594ea27f266dc54d0aa2566c8804cd78a5618c2624c6b30bcd1a261828689189133564538a4a99a32ebc83b4ccf8b1a4b74a8986410d8619ca663c5792c2e1b0c35b85e6998709fc19d4cbf8c86212a65ec7030dea19ca65dc64f12551a36344868d12b532de4b48f1c8be743742f9846b21dd315662a87ea98bb157cb74444d889a317265ac599128532ce1de8f5692f325e41e383c11e7532c63448304994b1bec6524af195e219b2657c58b011932b636c85b89933165464c4ca58b322eb2651d46b0b71327e2da8bac82bf057c0ec80f30609327629f85b896e3006c5b84c9985ee08b264ac305067532361f1878e8b5b16b494b4c8b81660eba643c1e90339301e35c8c06990b575c2294c81975a0c0263fc33b013a0cd263dc71d0a4131c62579674816f069405b4c6988fe1d8a631c76309064d0a630c0fd0055317e2c48c5d8d12151262bcc510c961512627ca0f17e30b445a94b9789063fba540cb9715022fc2624c68d0a89310614883050d1e114a61cc3510dee4b5a4b9c9731d9604f47ab4c37a61e3a7c09e8eac98672524b224c1d88da120c7f44c179ed23dc42358f6a980f1b141804bfba61e3a925fcd42b1d911396272840897db2fb423f848123792fb68dc848323b12f8e23e903c9793120c2409212975f11e423d847524352eb632686490a892e964a48b9982ca13e25c3c53b0535164e2c9830096ef04cc1544b73908648525b8c02102612cbe86e900908fe43da594c301060a14543284af185ea0762572c6b70d860c02561cac31e460ed47904ac3877a0f0c8ee4a8185a228c2537c31b146925a61e191ba92bb25a40a0895c94d73c3c8d183b9234929467528fbb07723ef251dc09d2c6521b602c886c946f3c3c8d183c5235128ce0f882ec940b1b642dc809d12e9279677783c3229926d659782cd140926ce087891a931726d418889be92fb408409c914c927f1a1449f48d380fe234c115497b80fa02b24bac9230b7125ce0a0813920e125a675e813d1e51259e8e9903f08ea475a4aec1392095253e78790312351251e77d8139204924fe315871d0da124f60e481c1033d24de03f8597263225d41f749178e82148c62f43d9a196245c03b83d8924f120c2e349238c82122248fc6bb0a55245e86584132191244eb20891c922314542a2490d81de00aa485c0db01b20762483c1c9039e03f2481c949113523e61a682850b6600aa47bd4b328b510c621889a091e30cfcad882a88987130c5c048ef813a12220d7c1af127e22dc168891291c70234015417b8ad205ea46ec0370ec21d54aba48d5973228cc5d648d197c60b345d248cf83560b2c2ae857888632c1c2188b0e919b153ca78410b8e7e042c51b48cb80720812464c54b0a9e41e2463c8fb094d22d62c695f0915700e493548a98e0e1be433948a5a656102a270cd7b09c21d32451c515052d22765b68b73085e2dfa443c887113a3f7411b9174913b08e41228fa29137) (q (ReplayFast.packedGroup 6 0xed47a246078c0e39c273bd45f099534362c18d0c97db0f0c7524be39d8e120c7ac4b97972e3db254fc0c92d352a1e5f6903317c641023f6d48f0fda5482147c091051e2a1c4ee82d1153d26e65fa8ec88faf26e42ba8e7704da005c2ed85e90fae099413585691502517c2688e85114256a44bc83a9075e004400d80c91bda4f642bd9245097634447564e85ab2a37e49224e8386aa0f0c1c647d78bca26e42ba826d04d615a4540945f09a22a043eb88a11cdf59c45ed47d7a8be005c1d483af0fae00447378dec937315d473b84d31e32268e8db83c31cbd260e4cd89a305a6260a4c5c98b062e26e2740cb8116c60b4c5074e7fab2227d24dcc9bf061226e273ec1df131d2f661878bd8952b0c6c1888a949cf7416c09c8f3a93d755cc4f590389cf300d40208ed49c975aec8dd4d75a172424483f85852175343e8dc8bdd218128d66878e4b1ae928a685a8bdd234528865148a350622288273bc5730aea569256cc29b292a2b62482c9052da52ece62e854512862eca73ac55908a539ce8fa91e108d647aa738c2a729920ab22cec59d180539be1d783d700ae0f843c74e6b8b0634426a6cd4d07ad39a65c084c1141d399e8db8841217d39968d18841216927ce066838e90db10cc4f944db85b6136c102442d90da10b2717c1fb1c8204cc7174e638746016a113c22704bd30e661c86ac9c8f391c819847b2379398628e85449cbf2f7485f4e5b975a0b2a1d4d45f075255342b182ca9cab175c72a4e5984722f748b54e35858e21b41624d519c6a3544121823922c1395e11c916a9c6b38d487c4e558196097a729c0431a66043c051802a9ca3200c2044e2d844a38b2514c317061228a24b5c4a512d6129a727c3010dee194266ec01119b93936417829a9c172eb41634b959f162e548514d958b1a1c941b38e0b1b2a1882725c23d04864242724c6650cd618ac6564e4788ee11e48204e438b462992720c5910b2a121a6b1c78d2929333e0fd8cce9a07340c6b18fc29a9f065ca3c4d33ac3251e407680eb12164faa687cd332185188e3118d4f1a1e430a684c1c904bd2e96631829a91ff2e9498448e9870a029c02446239a9e3424474461d8cf223fa258c4b11495149e31185270c39041ea5a81069c7f168c38989da822703640894e3daa2218ca71dc07f1c73096cb304e35a13a08f48674e3392520bb2717c66b0cca38ba718c50313a138be244852b0c65361678d869b1e39359e05f96009aa703dc1814d4f9f7242d412291ac9a3707b43928366902b205444a4baf925210924a8d25112a211d46a94951a4a236144a8489b975e22ea275c40f081213ac44d488f911e346c6b3494ba126353c840473592961cd2716c5a50d5938ae895916f240216149034c21988a275c2198c209c5329c40a68aee9c4f11bc91e4e23a1de402423790fa9c43131c0364d1b848e346a2fbd0ef0bee42ba4cfd3e3133d387e3f08d6e9c37386c8714daf964236bc57c4e1d88c23f4a70dd0dd08c2436a70cc47708c2477a6e9c39d07c215125e4c1c71791063e0c8818703b106160c7818503b132963818ca4957f2afc2664c69853259043014c6381e6374a43ac29b292a14ec43a476398c61d8c2408c689c2f58e42564e158db21abc2dc4e138032144a2c9d6410a55163e2c7859298b7316c1f74e11ad1e296a707cb7f2dea26b23a9c753104138362448ae5001d2da618d831516d1382e1a786450db1185e9b486169c0f1c743694c81869e3202702d53927b9380e7f5816d20dd380604e86a69bbb4c8445347eb899a1fac1a08ddc9bff04cc65e4cc3855a330c1544dfd885637ee38186fd0c1624a26fcc2bd08111196232923e9beb478442090ce9be3484c42090f6978f10cc5e3445b8a6a116a6f7c9290855167e0ee81030a0a167a6f6cbad1269192616386490c5937ae64f8c4d813a2b925e4c1bf033504961e1812484f7077413d42e3877e0b8a074c46f01d100a627f8028916307944584a3b88f62f224b8c26d147505ee626817a9227178c489437d8a960df205dc0bb12e10dbe169836e8e231c5c388475b8e421d6a3dec0590f7931361368016923311bc62648b189665b32137c32304dd12ee12288b086df12ec1b74903ac5e2462444c3f712062222668d185244a44d42c29232975f11c466848bb9bd62ebc45d4deba426485c24090569bcb37948198463236937a686c908321ae161484a423384da005c1194cd188ee33426f2c45f08f240e26afcd5f08111cf6154873d055936ee2ff8dba98d311a463492109bc30b1416581fd175924d6b178934976715642544a8197662a026efcb63141e0b345a94bb594be0b345da4ddb973e28f46ecc2cd17b5375e00c86729ba703dc0ec4dcf801e246a6e6cb631b9754ac5ad4dc98526518414a4ce391f612a2119c5c919c5021e043823298c74d0c631934b0ec53706afc8b8098af27e458f82d315f12b5e62b830094cf2b5c5338ace9b7b1c7c36a4dbb8bfa03f26d9cdb315f1027e04f80a5005536e68678cf523c12c4e5838b1313f136de58a89f9097e2c1a1afc1e106bd286e13f93fe86170c2c50d4a678632299a589c4b9163113760f2871906be048cb66863909ba2c4a6dac6fd0da936ceafb8b209b5f0c345774dad821e044401540dd83d202a406e4cb58df632d24abc957067d36a66c182ca9acb) (ReplayFast.packedGroup 6 0x3fa447a88e29b3b39a4471cd9115a9063604983fd1b3e0ab415380ef04e20d4420183b30b36005c1e8856f031a57ec47185b50d82151428a956f0b76096c61c965925b62a0491a4c399b223672471d5110e52141ca1292dd1872517c3568f751ce106361a8840307ee3bfc28881830222063496e88e29b3f0fdc8024d9d9502399a5c9d6b1125655ac0518fca966b0b4c5c949b5936a2cd21cfc39f1efd2c3e14184c894532c744d08433161d244618d823b1e1e44548d18fb90c22184c026809129a512d61c28f0a8127024c25a8a29055a0d2c6998017012612d4514826112220ab415380ef1b39244615682a701de0d2c2da87210c420fdc2668fe71221188699181bf0e420d2c3ad83770e4e18826ced5110a0e4b742c58e4d19f9188616586209b2f36746cf8d969c9b1334289945f1c9902360e381cf01192a461848a90945328a425a809314de58641564e1786ee58ca3d5c2870f5528a626682712d8e28a425a8093002e0ab41538f0b28be51e41c28945080e162c2b783cd0b72250c70b87c50b1a583a514c093054e133404984b504e25b1c12683fd090a0ecc00b945f150228a42b783cd20723e0c2da8545050e289a11dcfc5235e08ec8ac4adf94960b4456f4f07a10a3b5a25ac4cd096a024c749d6cb0de2559ca8892dd28be5ad473844b581263a4c2668f07002e5ac405188fb04e20ab41a88017127212d281cd1c32bc2447a783c093054e3a4c92c84cd19fa162c6a987270ade0f34b244e938a22544420183f7099a024c00b82ad054e5334138818d021e517c49c829b1d26088c783503186960ddc3ad87210c053f2e4a081a08127024c7e583c907e625b426689771c1d3f2e0498fcb022d408649082caa00b09c47f2c4291c1d3f2e7e5941d1fc93fae71c83009f97024c08b80931f96010c1fd84cd169e3faa7e5cfcb2a22024c1fb850d099a4c247f5ce0f073625da7e5c4071aa7162c2dc419fa8be1332049c09307fa0f241f9819f06ee1094707419f81260fcc1e480172a222ebc7074157852e354c14a40939fca3fac266809307f63fa2049c01702ae383c56a840707360f7c04983772dd64c8a0abc1a3283a02ac64b81eb2a3a54440cf86f302ae05744a084592d41024e53f89ad1706024c048831b1f953fae7f283f7099a3fa67078fe7a6de0e6c0e084250dea0d9a7f2c4cd04e25b1c7074f8188ee3e027f1c58d27fe4eaa251c4a303b13f7617d830081ef0a5c14a80f726393ef67dd85c71ef1097612e96009b3b36746cb4e699cd22dd251fd25724b228fc0d04fada22e45348d985852361317e62f83029f533c7c788846b1e2d3aae7548eab08d63aca072d0bf23aa46dc07291c8922315bc48989109f4f318c1494fa39eda3fbc2378fe287430e842524d099a124eda7bac1c9276d174e96b825e873b0e742e9842496db3dd45b64f9f930e3e76494878e9f37567c0ce4f95a0de491c237923a9f1b03c44634f878c86582a778c4811de1355e6ab816f19bd3e0e19e8c210c2650b27bfc98708553dd65bf843513593dae1a682929ea7059460e4ce3a8f2332c6714c8d8056261c6464f4fa9460802032c03300c931f60a883b5078631f208cc1190345308e623843318453d2662e806d0af13d162608ec09e87210474f4c81923a320279fc6af0d76179a784cf092252386c90b8f370a9e4eea784cf091e46238474f4f239eb211ac7a64f09a27211ac8994f07822223ec6734eff92723042083c10700d138664e489d709fe27426adce191ab5139e2ac84e6810f068498d80868233046407681a09d6b00d401f8eb49dfb339c66e4ef58b2618c2778c47d208530a6828847f23cd30460e481c10335271e60889c7086630a2776c4c114052f862198be09d83263c521843314b5261e062898686ef1bd41bb4ea398c61882393c6f30e4d3a5674a84a89d3f43bc23590fa99cf06340c181d889cf4c242738ce70fed198638b95690cc13a4e0c1811103b2023604688fa91c702cc471460581a63192238c4710c09324e48786d297cb10cc5f2483581a63dea3fbc55926511246b28849088cb1fdc41a846508fa3a4a232c83508ca485a238cc9308e211cc8f34c93a3ea11f48f0482f8de63a7a17fc82f1ba20bfa3fbcc930fee486c22f92408c0b47c48fc847723c50bfe17f82fd0c0a571a128c25120992ace55c84ff15651eae14287aa9d3f1bec3818ad69d3703e47c14e99a4f633e2555cab5132a10cc5554e958df61c0c3838ad69d27119c90547c58f8a52526d9d0d11ffe05bc7bd4397955a02444e442fb8b2a0bec1cb8620983b252427d4c17982e30749608fda805300a43514b699d2636ca53dcb6914f53a4e7498bf306362a72749c317062a2ae2748d41b2a921512747c90f0da13a2605981d9038a03140154e858a2a0a9a3acc0830eb1393e0a88bdd109d322e9298a6f802a56124eeca6f1d122772537c31514dd2e161688b8496170bc41624aeb875e2bac64544998932393a575c01b02d1285e50b8af515d60c345854be99d0a11ac1da8f3e935f079c4d74ba997520b345f44bed996e56bc1228bed1f753a3608692bc9d1700740668c628d3f572c8ed869f23ad0d6e38a835a976b2ed45f94e879d0e27e2744c31713cd3a1e57c82cd15c535b6b0989f09443018c5104d599ada356254fc12d153d1f5e2b987d69d0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d8289ccffd216e11b485e5135922a59e2747c00f0e3a15b474751338c4a256a678c6f319e1398635e86b10a563982897c7190cb522068a78881238144a634295c09f373e6c0d15121a21208e489551079a2e1b3a881c91504e128fe0078a3ea1eb08c411585330b220d442444d178d0219fc4ad442d839e10b23cec79d1a2d13e6a5f921284ef12ac25386f30df613e413b50f186c207ba4bec97d1de5436e99084649c07068c7018a709893436c23c8c48a1b7436c2319000923f1c7c35785b10bc6247c73050ef834a5134a0550ed8bae09c2173c2e725e543aeaab8116a1c708bc4cf4d07a16e341c7dd50dfac5e0b1c2ff8544a1470cb41564feba81e3faa850c27f04610fbe29f802307dd3dbe2048f63857a2f7a7b0c3b510813d3e7b18f6f04723d82696cd2d2711375e38e81530b6a375a403c26d100d2e7e2a78f4e9003153c2a891bc885f09b4129826d1c220b34400842f173d427eaf589f89cbf397c8db4db58dea36d2783c9230af11e363c687c48263126c0984da18a22068a41ec4770b8d041e018810681fb072407e479d8f3a20f47ed43ad99ba0eb2654cca91e0e09046d050938a221b5a842ca0f03ca2d8a836c0a91a6541ae117822b0b2a55fa834c595045d373e0f481a1021e04446e74e03a0d250fc7015069a0963f240b791f0a0c710041ff86d69e8310047a04c1380fe4f6208fc11f182541665ed8315154d415605487b49f03585c96e8c5e95ff0e8c57f4c058d3630123dac1e90f693a7e2b093709c4f1b0c35b85b515ad1c26b0b8c9d25ba1a222b0c5610e112f2671392488263016409844d9979219b45e484d8983f307c6508b469c3b1aa4b0b889895ff23ec05e4601a94a2bfa2b1c49f0ac618043284dcf832e373c6734e1b8dea1bf43684de59f023a7c70d46e38dc6196a6cdcd9b05511df66f2877c907b20f470e503d8c661ac42434f819f02386a81cc6f7075d401e2308f34a00b58ac3184fe9809a3c3a7f3c26d0c36098ca574fe5abca0ab266dccdb25bd3f761e78cc89f8b437c11c916c9f5f18ac77f4f9fa2aa430411c91d698bf003c62f4f7f8bb2383217ec95705f93dd613682630ada244c4ba4f6ba9ea379a7a2d1b9117a40f27a1c2471dad3c2614f86889dff003c4878e069d2b250c2564e938df24f7a73ecb251141399e79d82391de5299e53d8a66876f221c92283b706a9330e661833e9ca708b429995a09c9b0e341aa83b9110d385612f8e552ce537062a68f009b3f098c15e4d6580b635926a1c6fb0de238525c3c2ef170e57c24ddc54f249d10be2178ba28dc31b846a181e3137503f60e780fd130d36760ee8e7c97b30af44cf4abd84723eba40ac853102a4aaa54aca9517b22af26a1c6e1146132d611c915a97c329c4590831315dd02dea0280b6945b26ec5f08bee91473dac45144998b12126436c4a19943228b2646c46923693186610861306792f1e5e38bd29893117c803494192823182620c35707a119ee33d82ac949b1bf427c490784be241c3d04a418e920024034498d94822934219898c93e751e44f98114972710cc5d14b35808e3c2a597c3c907cd234659a88d0913712bc44d4951895e254207cc45701f122c616988b0965303249ea43a18c960e82113c3232771030e0618226950b0c94542425d8b220972486c1fd1219137616984dc82c7006c0b14a0584da2812559c34d16512ab63818cb494371afc62448f983fa23e2488c329143520b63838d428c430f0cb3540f981f231022decab315590a262de85bf105905260a48fce83072ebc2138289130d039671c8fdc8127060c1c286211e16060c07286210802005c4888092961f50b47a2833c9223559ca8889108127060c07280930c42385c1f9840124ae1e3c0d1810f24b20e1400b82710f42163496e8e5b0e4e143c47284a927ba28a45408a828c43060c20080e5012618841308d9d11134eac3ad92dc8c43060c1f9900483070394049801703060ab415380ef11120d2c3109511161e0fec699804303023932587c2ad054e03bc310840715bf162c28348898126060c156801704e20d444448d331ca606240c080b307a1222613880e503062b7c203858b04e20ab4153801728f215bc2648e172c1e0a1c972942904be07244444adf81ca101c2c582ad054e03bc00b96b108e22b7c30484c895bf03940498465067911c62eb839f873e32320c1c09301ca0ecc56f8261161e508423881171cd2060c5ba4471aa3a5074378943715aa2e0c5ba847106222d6a587c09301ca2b7c1308407057a367256fc27115be0fec7f24adf81260ecc5878e6915bd2c3e6e086dd1ccd2b7e7408a8292c720fc2934911ad9607ac9dc86f3172639c20c6d15b046e3f1a0c1cb2f17ba22ea0a4d167046e4352072c40307fa024c1d98017031a09846cf82ad054e052434985b50e425074285932328f237440df93c31d2a4f746c880e5161e2c7c56f8d171e123d0c0698f368293060c0c6951101260ff46cf82ad08060fdc1d9801707a22474a1292dd02923a4c36e942d18422aac18d89110cae258c8f34e939b2228a20a4cfe70f1e4ca40a4851283070634a88809307fa367c15682a701de0fdc00b8183022239360f5834b07a23a4c0598f9f06ad367e0c680930806005c6cf85b5264606fc72d8b811cd22b546278a829b3f024c20183f725ba) (ReplayFast.packedGroup 6 0x4194212938308261fa40858bfc9a833b3463e85790abe41841de804f08020fcc7b88d2920c934d6a76907896cf135c5b34d2980ee00bc06981552b3931f63eb8d291ee231f481585e920f2176c13282bd20ca160425d900e9a5315d46644c7d8bd241e42c18ecd0bb6403c11c8d1098e70f0c7664741a03631cc1e7874098e70ecc82e8c7320c231f43ea83b32aca403a63ec7e1270641941fd8f71201e0b847664c73879a1d06766907320820ecc0a0900f203610543a0874b0fc21f7c639956520b931ce1d983f3079641949c1906098db034c1e3924e9867034cad34bd58c8e30ca5c4c1c9038206725a6d45913890e560d18a7082ab49e43f0804f082605541ca43ab9caa0eac70a4a7991f63a524d2d2191eb60ee491448a98ae619c42b68c931891213e01580b311f654fc13b480993162692380c80922ad14a609582c4875b2f541688b888723065436b421f8b0601bc10f4151875a14a41c888a9169a336c047884f02a233bc6c987870fba1c04020870b069e0d2c1fc87bf06fe0bb47b583b3085d1c061d6819528f21cc237cc0f128f514a61d68195115205441c886f90e0211ac6778df7011e22a41c883ad032a14a41538a788e03023c294870094f30d341a58dcc8e033824080805f054e379c1588a788df3023c454884f115252fc0a843ad973651a4454808f0e1631b41d6819307f60bb472783b318fa33743bd43ad87222e6c454808f0e021c2c37c86d32c2e02a41fd8e4f05da0ecc1d68c7c98db033c04788a9109e05441c8805f0e021be43678c6d11c2326a636c8a902a2072ca47870106962ac40678c6d01522da2636c05f1a5231ca454c39118da524c4544c6d83a21c1ca49805110064abc9ee4b9b8aea200c3eb43d587824bba1c8c05f069e0d2c047948f0722524c3378151109e15441ea82a31736033c26983b31e8e31bc6368c73046a1fc25cdc39129262d3e3eb946887ab0e44337834f24b62e6a1c8c39100a20d3c92d81d10e0e010c5cd8b4f1b0e15dc25488031cfa16721c8c051291e017c04782a3072215dc4018151109e01046c987870e9236dc69a914718da08d463943918546003c0e8870b0df2072c3838d4107aa12a462e862d28ce33bc1c88e929a834f740284b9ba91e0d341a7834b1a82284c6d88dc71b1e34d45cd4d41a91e072c1a5819312ad1a7e34f91af23561a6c8d64bbb97762c8248fc91f1e7d3126b0b89630af12d5e38586f50e06178c6564acd816e115a029c0530d262b34188831716ad30fe6248c3e84bb109412e842695b756b420449638ce219a465648f7a41e4874237905a81f300849e180f89173096c9e4482fa776445a251c4a306011f1603f8d508f633fa488a47af83da255a0b6c29d02d91e4e04e8e848f071e0c12282431f211e0e89282411f311d7e01c82371af5047e08f8a428e8f07740f089ee86870d1c1a18ada8c3b168c38b83110c390b6e1a282da8cfb151448a80c28c3f2dc43ac45238e4a350228bc5ef0c3d0b6e33e85170f5d08ce68b8c7a842b152c11b80390f261e0c101417b905e12920b6c0ef03fa1fe40c5926c81c74a744b187da80cb42648868ef701c609b41d983c7077a45ec8b9855f0af219bc032917e81c73bdc019804d019e019c3a387b704da09a48a8806522fe038c329866f0aee45ec0a08e111a7222e417691450bfe24a2071c033009a033c03387410f163d1c470852322d2085415782b114260b3c8a283cf05420a7c8bd80e3204504160b68a7081c712bc8ae909901c645e40bd810522fd05ee3af87850e99038e09c80e308c651c447b854b1e19041684c80ff22ba003c01885fd1f4a1e1c3c287610e921edc1719173020a194c31882a50abe0f2c2bc8dd1129205ec119410585fe457409c803105b20b6c15787b10f8a041407091449f4b07fc1748f0d848245f42008fa48ebf45ec3af813908f6000484c83c728a537162498b2480cb4544067874d0f0e1d24886804d00ca05048bd95052046524c47091688e9b153c01982048e572224138410182021cac8cb42e181a62382080d1131e1a01348598033077a1d348ca810100ce1d043a187e10f024e0c8cc83f307ea46841038fb6820304043a691952926467478683bd216600cc88980d31f6e464417087410fc24e0c1fa91988e9b3c341de8bdd21651cae78690b30e5604041e5880282033c3485981010e5746541c0c3c317b90406859902f1b8a4664080919f07fe0ff47db91a101a609148a74101a05e37148cc836d222601348598381007a07cc23a919d1fba3edc069807702de02543a6874f0e561d0c08080649b8b456c8594381a05e0e048af8f0d22b246541e591990abe37146648fb69b8b42cc6e280d3229e091411b91a1229217a40fd858d25ba3c1c1c38e38a2bf3c3481790b322b246548adc3f507e60fc47db91a1233e034c2a582452cf54566889804d216640bc2a883c328fe46428a7c8ab0eaa1e1ca2d514b877a51fa1c0d197216640bc8898381232a46447868139077a105474e87410a961f848d0938307e646621c0d0b3205e00f42a883b507021f7c3c494f0a28f0f141704d31849a0af2645c04f07725bda410c3c3104130060898c8a9073034c4248c012ded1e4e03a87930ea220e4712809b062634c28a0cad7207144fe3378e610c5913a625784e927b92d865258b8105a6)) (q (ReplayFast.packedGroup 6 0x19bc48f86fe88730ecc75e851708720ef482245179d7a13861e3904a887301442f4855f0af2003c1fe88a887cf2f747ff435195a22d7c18a8a7c869f0d3c1a890d5048a47ea1a8c241048e44021a7cf8b1fea090c7e7434d80a2202a1a5c0470086103a175c6db0d4907560e38b0a839b0ac461e41cb8396375452541cb9752293a0e1c785107e145a0a8c9ed2a6101461a792d500a1017e2a7891080a30d3c0a881c306964a9c0288c5919360fc42d58c8280a30d2c0a883f105d60d3c0a880510e1607543c7805f07ce331202fc2eb069e072c65381c3039a152c02f804d229632e2175c1c3039a152c02f804d06960d3c0e5924d02a2014438581d5048a034c103924f08820fc41de92730f1e0bac71b41cda54e0d3c66c81c306960d3c0e5924d00a205441a6870b03aa0d4406983fd07e2347472e878f229e51a411b8dab1456176c0e68e44869751a40e1834f069a0d442ed85e9081635cc2b9834b1bc631bc5ef8e6b1b1d072e028880302a1070e0e192a71ab9070e0ea870b08721e3c1a8834d1ae60d3c0a8805100be070c0e58803195618146328d2b19be49341f88d1f009a535c0ce8d571126138221cc34f02a2014402f834d06a2518c2ed870724e632ac3028c65002201343bd8d45077a10e46a48d73107234aa383c05128c617a46ae434f82a20144664434b869e0d2c540448b91a2286452241d18a963a72028c151079605441e781d10e0e0144255848a95cf0134067862082a305445734b4f89260f5a573d2d5169d0546047815115cd0d7e38d835e847b01c412a4235847a090c11a9028847b403411e8ff896272c4c6184cb5930e109a5fcc3470c763d2a01bcf2b07e23c92018c03700610ee61dc8fc890cb3ca47ac869d1ead00c6018803f1d511de690a869d242d066e0f5819a88d31de443295d087733fbc34e8fec82870ee40a1848108d248fa0f0c1e115e528ee45d8a3b113611fc92343739b820dca434d319057a21a45fc436b8786215a05ac36b0169136660884d896272c4c1218cb49627425411e90c694133a847a18ee2885b0af43368a972ca610b418049fda882190c58949e9941227f410c89e88dc709a419a42578b86095a36dc6db0dc51ec678790b50f6226ec8d74a41809e34a2002c0050405244601e88cd28e229043c3444f8a76113a45cc96f122119f6011867c8b23164445c4d6f83f644d26b3c035228d057e1a6815e97ab150c5ea42fb8de20bea262c151098935368349390885b1c0c2164b41864a2d02061c5d10185021e13680868ed306240a88768980305446004d418b1236520b1c01302c534d62578e048f5707f43d5418383fa060a671d2b319c5113e2a1844e9a67003c7e54d218bd23d2267bd22d1e4533ae0a88cf697ab14d45ea4c818abe353217dc6fd05f531f60a88d3298e709b4043927f266e16e261ece991add306e7bc88411f752f661ef82ec92231914495480b8eb208ba3a0c74115a1185e2f3851d1bad021e30b897125ba202ca4480870b1a07ec0bf826328424eac15e8fe3050e2444342931f05da151455d8f750a3a317426486c1096e10bc8d48a8323a23efc0b98a70901716341348ceb0c2e2c34131822f275657c4009802110160c9c08a88f091135aac12982d31c21185e131942115762224043858d04d257c467592dd057a1aa436186cd2912333c1178021284207ec1628a13080e331c1e5861708aa4f748e291c923a2135c5be488984c616342dc858d045e0084a108d6717b2021c58681fb1fc60a5c60d81ed0b96222260dc5351bae284c7348a8315a92f660fd8d830b1a07ec72d408784c6021a411d6d71045021e2c685b927561a1415e858d2912021ca108b0d03f62f6438e8e0719fa16bc334851d1efe350412e4bd9810e0af4a108cfd09a5021e2c681fb0d9a1ad4360808727563f8c1468c80938b250c32084d0810f021c098cac70995021ea44858d045e00843668fe3057a021c586947907fa27143538e01052e0694b20968302621d640f68b751bbe2b024e2c6c10b1a07ec381864b1399021e13181e90b1a50844e280870b1a4d1c2e549c5a84207a42c681fb278652249d596010026006c19385cb0cea2712586d5130b1a07ec28394890d5e1aec28e85450bfe098c7f14ac78aee13324e6c90f15ad17662c385d893532f642044781ab9a2c7226ecb0d13ea2bdc5638b1709ba2c423a0c9a9012229f2386c15d07be101444c840b139a13ba27fc33d184213fc70c8c1b086630f21dcc1431f290b8e1dc87a90e1a215a085c10b20ba31cc5ee900e82173b3408583cb20c20f3c8399041201e00cc17187430f021d0417490788e831d040854bfd8066080c9dd877f0866387a464c3c71479042e766810b20e60f1c51e81412081042e7668c7d07ea3dc406983f120ee0fcc83c810b1a422ff48308b2f083a16bc1f1900f119209142988099205605cca07905098fb042c5fe9061165e104463e8ecd1a4241946648f71005e034c8078d7b205634d40fd855f165e19a433883fd0db216e47068d411dfd35ee69392910ebd35062118429116a074c6fd801b1b892ff6766804f077a2ff48328d2919923dc25fececd07ea3dc406983f320f20ef40278bfc821741047668c7d0af2588c2af90612036013c1de8d4120f2042c1fa8f7101a62ff6b7b87430f02081c807410ba0c2) (q (ReplayFast.packedGroup 6 0x31c64f8bb882330f44ad240c7818e1abc364800f023216c432084508233031c357862b0e3a365406386c9001e1b1c312862b0ae224c4a0f81e901523684a2a811902b205740238944818f031c31286ef0ae21c0c15b86cb0d661c7428c85150aee507c480840d10063632480d3e125a11ed66608d288ddf031c359871d0c56365215bc0c70d661894315871d056e15c46ca42b7818e1acc315871d1b2a031c19886250152005c15b4571849a240448a4159802605620cdc25b2ca5031e38e80c70f321a14315819b00fe38e46ca419b818e2d4431587990d0a066c92d841b1c7231ea15bc5c904e1066e063815b2af2066c38e862b0c4a44a4342800f0ddd031e00786250c56507406382b703461ac42b886ef8cca14548818c628ae3031c3da82b78cca031ca0e800f0c56106c87a85111b6a495c207880301ba15c415b40c7818e507400780a90c4a1c7433286ef04e244cc48a86810b1e1662063cb0b2a41017602e80c697f301745fc446980ba11a26e2c05d25851dd602e87749b83017494a4db180ba58a2419c05d10651dde02e8776837701740dd487d80ba21f243cc05d10f120c602e88309b571afc35983009b4f18a44944d95890e145a6c9c6852a0d329e38e9106985326845838435163928ee2da85b70abe329a45dc5b728c5226e04984d28723064c1c84251867e299c1288ef11851094619f8a6704a111fe44d88bb147611fc8374d8fabaa0cfa6bdcc0f154e14146014d738a3e15126a2c91d0af235142a24d6b8546003c9e0960a9abb0cbc97a4d578d7616d437b85448a7f53ec29f84450c35199eb1986672c7d3526253806d293a0ccc331414782f6051c6444d458b12121a6a1c19318f909e615882788b2b16542d7406580ea01dc0324d419e2234ae4208ed49a5350ac1384a9184c62cfa18ac35314da0c545484497892e07623f2c7831ee5078638c87e503c1347e364800f123d273681a8a41206d050e4e68143221e042a68ec7f1051f0a3c4c8423f9e9e08fc1228ff89a0341c47b68245201133fe673827099bf152c66f4ce78baa097a66fc547218927360a18f950216119c83340c7826a04e4063405180a2273230bc0510c2d10b6028842c974b01445d2479380a21e4a4b1c05112c5213e028884e99b30144a9944a380a2128a30fc0510c3d31260288c48923f014448f48a980a222a23acc0510eb1335e0288e60998f01448a0427780a209da662c051227d05ee028817a997301448364cad80a23faa655c0511c4d136602884d8822701440894ca780a23c1a64dc0511b9d320e028903898df01446b54c6d80a23bd2634c0511ee931960288f7e98c7014481e4c5980a23e9a628c0511bd51266028849893e701444f940e580a203923fbc0510fed31360288efc89cf01442734c3180a2339a613c0511d452ece0288bb2984b014473a4aeb80a22baa603c0511d110bee02882fa975301447244b5f80a23502586c0511c5d2c2e0288e40960b0144631418f80a2063a580c05119592bc60288d42830b01440c248ef80a223ba2c7c0510b1d2b960288e008b2701442c94ad780a22b92568c05118992a3e0288ad6949f01445784a4580a2369a515c051180d286e0288a1a94330144663492380a2248a4bac05112e928160288a0492170144485470f80a21c3a0e2c05103891bde02886f688a3014422846ef80a21bba333c0510ccd1b7e02886de8db3014436c46a780a21a9a33ac0510ce916be02885ae8cdb0144336460380a231422f3c0510c0516ce02885e68ab301442d9452b80a2156228fc0510a551476028851e8a33014428e451580a2146225fc0510a2912260288488890f0144243439980a20e621c7c051071d0c06028830083b301440ec44b9933e28a2258c59d096212fc25c8c24896312c4529493793822c040488aa2816701440c08dad031202ca488c05103f62444720866b12b614ac12d94ae9223014431685fb0bf2244428c86fe922318b431a8c89122224da4f6c1ed0e5124de0289521169652840de81c91ad619ea488c0510aea18b42fc85fb0c6a322403f9521045e096c19087290601206e12e8936882f468c8d490b51e1e105c8d345bd8b7a4c4c40d8c2689c348645ee90fc88ff11fc27048d180a259042ac489380a231a40108e8a9017152c67f460196022c0ca968b0486172a3c538830b0c011c2e2e88dfe819b01446c380cd0ce9113637d844c8e0f34047ab46db8c521512302cdd31f39112623b847902151116028866b0cca15b436c8019195910e6784833a84bb50ac15e825c87cf0f9c821844507ea404c1f390431d7a3ffc0198439209e152c823844907660f2c822938329761fa2224c3e720863324222cf671d7a3ffc21c904f040e10e48278fff048a152c3c3875501a64adc00384450766493a222c7870eaa10e48278849203e3ffc12292b7000e152c01c8441208e034c04b92710efe20141f3904318da493c82583bd208a157c99585ed29c60f9c8218b2516ca12148248445089214041f8904c8a2f014466b44e188fa042a21cc43920860f9e75e83c307cd10e62008f6709c20f2c82284391d7a0fcc520904689c317a42708ebd202601342008f6708723ffc01980d300ce1d143a8875f203e2c344e144e19ffe042c2a78ebd202601342008f67254210e675e85e908720ecc00784e100a2) (ReplayFast.packedGroup 6 0x40dc7fe854b048a099428782070dd6026480883b3078e0ef43bf8787203a1cbc81d90350f4a1d540ee855f256e4cac2f5857900e601c40858b2f0ce21dd420e84bf024214ac4f5902c8c331cac81f8ffd005e1862395c72b01a60e0481983f30ebe0f2c4e6475f9ffa404402696f70e8a1d443af901d010e270a395c38120663ff42f483c7077a40ec81a83fd0abe1554597810b0a9e1bac80e808707e610a4395438186f23ff41c08eba8aa301d42a882370249196e2af85ea8bdf1aec18045eb84ca536a1c0c38120651656194893e8af719942c78d7288bf00ec01a80411d411136226845f13bd15d63c08b068aab0f34a6d450f81a6152c963924f0f0e001ca7242298a76071c0e788fb174a08a418141e783ce078c4f744d7942a0b4c5c2415d971a2efa04fc09f157505660ac815d09ae005c2bb81530b6e15b4244941f0bae518a26bc15d0b6a056426b939d18d1135e0ac941d03fa003c3d383331bbd05762888159018e1c745fa815d01524e7426b83ef0815135e0ac8511018e329a0aec017194d056626b851102b202ac05180a9002e23f40ae850f27824d041db82c48a1f02ac051893482bb005c64f893482b3135c0ac815d193e07f42aa801682bb135c2bd81590a224d0438186f30a2d056626b857b0a22057416581bf02b1057626b815d15760b2a0aec4d7283a15ec132815d06561444138945f0596143c49a82c72a96214c02383b716c21334232415d8a2205742ba457b8a220cccb58815d2ad6240c0518575a4b20b2a287d2630a1e4aac98c82c7058a1c0c490456984ca09c20aed3c102ba1c9a2aacabb0589027e5228127013d135ea0e8a8085d726d44ff8a00857f053410c82be836b1c4c0da885d05d6196c43986e9274106d6389884510e206d225dc45728be069222fc1031419111e223932d1e6a11e47a6444d820629f2223cebf1d8e117c7624145a3163fcc11b90fe800b153c2f7814509ae213442a88050f12001422343998b2a256a05fc26d018202fc1cc44319d623a841218ea684cb2e6c13242798856073c25542658aea15ccad285750fb217a42b9826d0fae09ac1328ec7207633247b68d0104f10996132843084f3034c4c142658fae15d41ff85eb0bca09ac13285690fb217a42b9826d002e49cc1f8801304f215ec2a28c79097e491470587f12716474a13cc26d0bb6240422682791fda474c0698139131226444378b90889b3e1485f870501a626244c8886f154109e62a584bb1a223e5c7df8555111e0134a78822b0efe0b74177878b0f4a09e47da44318bd6179413587d704ca15d43ec85e904da3324205844d057a491421849019d5a3b7c25d8f5690df517c64047378f0a14bc39b480b80662ef2226c5730bd215a4136801708160f8415e85451ae612fc7468e0b055211340d1899f15962e045338997135e2b3a226c26d002e0cdc22695628fb315cc2ba84d2837300f40dc4503932a38c44eb41b9919a1e1c3b0877f100a1f640dc850325351dde1de8a408c3719bcaed861b2c5633123b7c54d23d9179e0cd85e700421904582471f9ba22602300c76f0eed13864d284e086fb4aa41be45c99a6e34ba290c88f1c05145678d8fc123ae21bc8aa43b78e3e1b2c35985b1053e0edc35f8521120217fc0fe85c9122a180494b84b10a29180607d92ab159a3a7c22c45158bfe1acc36486bf053e24042d883b70a42202c28a8601018e045c0678693125a2b4c8049071204a3db4b4896c4925b17fc35986c90d7e0a7c48085b1076e148440585150c0207f449480c72b3e1a4c664811715a64024838902520ae5a342c1890b24ba04bcaa688a08c0307f4acf9245125a24aa28ac5b10d7e1acc1db852110161b244808515248a240436485150b621afc35983b70a42202c063829f0c01202e2ff82ef023600846b746018d262b4c08b900920e24094b48880a876f16c406386cb0d661b2448085ff053e567c35f925b2af6520c14b81a521de1a5c1778015003a320c93983b7127a14549228600927b24ac300ca7115a6417c300492b921649121dbc5b10d961acc36485ff053e0a5c00a927329061afc00e8901034a55ec34b8c8305de496cacf8951265e24ac2ce890b076d24ae36586b30d9216c4480829f034a17fcabd869729060a5c00a927324b6254499786bf003a320c17780c70a2a0edc1c689c1154628e4048813b1e9d24062ff829f192116c62ff829f0c610fa61f4840a8a2b16c4192851505de09c472a94630e3f0a7c2ff86ef8aee18c228ac10d0b6229bc35985ff053e0a5c17781fd0a2a32941fa87d68b6317fc14f810d14de0a62086c10d066616c2320c25904550436320871f021a1444894929f034504360fe86410dde04346de46ef8c820ffc3eb46418a22031ca1786411b7e068a320c0ab2782031c2ff82710c820fd428784291b7e49cc6e88c9705960f2c69a84ad099a0cf45408a292352259c12190be8c8309c405580a32782031c2ff81fd080a16c4150892b192e24f4320931919ce15141f08a81146a28a2320c1fd0f320a14995802b0abe016a2d8c0c72831114636386c90dde495c35786bb02ba114406e85b10d5e1aec0ae830108a215c42eb86408ddf1abc35d815d0602114405480a31c721e64a0e8271285215c4320c6291c1d16c6a8e8270856f50a4a31415d8d9216d400789430bf2)))) (q (q (ReplayFast.packedGroup 6 0x198c6e882a492032ebc21385fd0bfe03f2475c67b0c6922f655581031d8122ae1f08bae91331a6c2408b788387070c466487190e254a2440d05b04864002319c26113510ede14f85ff076e18ca3eccc4b0a6a1f645b2805718990c5618a8a6c90e719bc1e784d290e31f7c3a58d6690df157c3ec46ed8abe05c2363c6c7088a58fa2f7c6c91a5208ee2f7823b0e42005c13085770ade244c04985b51ae517be11d9323038206fc39080170aee15bc04985ef0e06161c48e8da721be17f4b5184cd0d6b4f741708601989e2e022f7c78f0b1635ca11dd4632646070400b80e50476111448f423b802e0ddc51d842a83a71abc2f740e590de039435a86cd001e1b042db84cb0c2d0396a2f851107fa100c1fb850b0b6e16d442a81d30d9a003c36086b50d8e08ec99181db037a0704437861704c2003c44d85af0cd2132c4ad8913153e109c5b2860b10e203943768a3c81cb03944e48135886a300a072c0e51852270c4d389ad1696066c43989b681cb30a427e80e500c604d45538b39181202441a480b1029e18049e740e59952288ca3c80e490e3274c6158c0b156a296c4388b1c90e72bb410c95a290e3018c0488eaa90df1b342db88550d8e15dc049423b8b6e16d442a86cd001e1b0435a86c70476185c0eb809284771b3435a88550b6e1b1c44d85af0aee16dc876823a90ab074c366800f04da05fc16588550b6a100c4e28ae51576233c6ef48558d821b3416586b504da003c30b46a7827227a2165c6cd02fe074c2bb86a70e0602742018abb0596284a353c6cd001e1a9c64f8a808fd317042e18b3a889b045c038844d16d51e4e26985e3ab4a0b820e9c5e903a61b3436385e30126144436086b50a32098c366817f001e1b1c2cd87e90f2616d42a247e9822e20140388a110fd2170c53a8a90900b045c50580708fd357ec91a45e38aee074e36386cd0d821ad428c817103a601c400785e902a6100c28886a70fd20eee1568b6c847716dc36086b50a3205c4366800f28c616d463441d38d821ad428c81710d9a003c0a985b50b6e1a9c0e985d718d2518a0e9c6c10d6a1464366800f0b6a15142f681710a22100c28586c707fa194c0e99479022e4f0c40288e5160e08ec6cc8d7f15da4ac20e9c6c10d6a0ecc39783bb0bc61b1c36683fd07ee100c28881d300e21fa40388855055a284242ac435131e272408189948fd316ec2cd808702fe02743f98a0b14224c746e5894c83a7074c04e811683a70ecca3c8cdd03a629ac5288c290482564a0e9c3b30ef6108c0e98c291afe0f0c65443bb87660ff436086b50a321b3400786a70b5e248c32182e10b1632041dd474f8ada3eba39fcad3022e01c2375cdcd07cd161631a96e702150b8678c82e10b0a33244d1458585c216148e283f50dd516161d98e5f2232013417090bf0e9e474c2a583b300660f2c8df93830b0a1fa48a9873f0e961e2403f87a900ce539c12680cf048651dc2b49667064646a23a7c2e108021bae1d98e5e85c344641328855217e3efc17091b70e9e0fcc8e9854b0a1e1bac1d99153057a098c614474f9f7e42fc17091b701a6013442a91c51156453c3a780710e865c14b7b4855a17e3efc5e28237150617a48a98ccf2a2628648ea91190766153c02692a08ad71a2c343856a90a71b2c488484f9e8a213645e8c8c908b528c466480588be370c85b43c5878a20f23ecc3cd2b411f5e0208eb4807f00fc01e958c8f47284c038475f8a6605c23acc5af0e5f14640b843bf8e321c54623423f847e3d3c80682372051052e01e94e100d1015602a83bf0296258206ac0d5040d1cae3ac80e4833b36b40ce45cd807a090c9cc45a7847234322bcc2450a1d0c5618a8a9a89eb2bc435d851f1aad1376356827089af10cc60a418397762c520b8c2650af102f60b885cd19920f3c1ff80a108020fd40c183cb008a32e406d80d9055a033c1348263055207f4582802b15fe007c05e93dd08ae2e1c0e384f502862a042d384dc82bb135c0ae4701a04e402c11c90748d1b446c8eb90c11dd63c6a2e6c5cd07fe0fd4664826503060f3c1e5868d05560cf40a180fb1ba2182422b9371280a0a6a260c33d098250b2346ccc90aee173400b83cf008a1a3478583ff07ea01149ee8189021e0604051884e8d1b173483183ff07ea33242bb82650ade060c1e780451e16005c0c0942d1132318427f92468c33329416345cd802e33241e783cb076601141ff959907ea18642e6928508021a3419785770ade22642de8cd115160f3c1e58dd127ba2ab4252468da50a56642b487a10dfa547c558833b0f560aa22e6c265008a0ffc66483cf03260fd4acc8017030615bc44c82a907fe064c6e885cc8c330ffc0c18cc9079e0084a798265055203ec2e6c1430679060e66483cb008a50ac30c801703060fd42e68cb504e20cb4537418399920f2c02282a707ea060a30cccc907962f3a2d3c54111020ef46ba87011dd62922295c0a100fe01ec67f44138d1a16ba1c0ca6f250a1e8213ac3a9003d07763c587a50b4e504204cc8eb11b50026a388787001209d2039c7a310f901c60388f65070240cc03983f5206d01ce1c0903300e23d9402283d31fba332481d83cb206a104c0398577023d01ceb418b292aaa10942138017005624a40e481cf286a36ec65e93dc80e33aec1c0903301a633b4395903f0c32) (q (ReplayFast.packedGroup 6 0x13220e9c0bb023a0b2c393832906661bcc0c6809d01b6036463e8c270551047605d809d15ae074c0c682cb21d20ecc043830b0fe6555c15682a70f1a10eca3c811d070a251419c83eb27ba30e2185c0bb013a2b5c0e98cb9055906360c686f32c5e36a20c6c56f031a02ec165819d06662b4464f81fd05034acc154419d801e324a0c6c0bb013a1b240e9800f193d02ee13685772c7e02ea0b1c2690e522c0205dc269017609b42bb80a1014e02a40c69511193a0cec3948b011a8e242c0de81c903aa31bc39e40bb8aee06341eb87f315762d5c1368d53284a32742dc96170766021c134816302d60c9c0f4851d01ba02ec0ce8dad07fa248492682a91236358c06f828100ca2a04560406583963ef4032807082c71fcc19d8305063a0a7414288e912361fe40b185e500560044559418d84da0ea4043826d2c2e17643f98c5f15762644a8880cf0b3606342bb826304d257ec1858e7128be12d41e585ac896b12d41e8418d810e09b4b0b87f318be354c1d980cf079a0f3c134830b12962f7479091e7031a348c4dd45d98152029c1eb8f0a8b5b16b4b438a2f004e33822d6d12323c2433c4708f2887af09b41d4c9512c7d0bc608b82f1079a1fcc043826d12c60ea42868269099a4d7c5468f811426014c6cc8ad48753354c67e42f1859643ac0a9c26d0d921b0c35b94bd0a32045c12a815927c2098c2bb81530bb200c465584cc806300c4155d3dd05c1054e56b86c30db209b413193c9273a045a04ac09502a60cc419585e92851054e00b8153002e1c7435b86f7012a19cc56b95a10996108c2498dfb21e20764a2f9664812b0ea4b0e86ed0e3a0aac59780950cd221bc1eb855f0ef617a436c8c650a8a598c487824d0c16361c0728dc91dfe1d8c192832b05e22a444b042ab8e3a2eac1eb40b98e4e2154678405184d2284a018c64b0c8605c42d687030672192c321864f0de61a4c35c830704d2098c05c803104aa014454082e11ede1b7212ad2b30666254a05cc5ad0fe62aec35c86430e060f2c25382ab268232ac1f986a92cb900c613680cf07a2158c4538a9103960b840388a4b25b659640188bfb02761d942e1894d023e3c7c3e3854701721e6cb6082548b5b1c0c19c86470c86193c37d86f31e820f4465c85ad10591ae632587030de6003c0288cf08b5b1cf452a44e791f6242a155c50b0a22374427387210d821b142d686b9014251e43f9932705551ae65f58a51089d16b66e8930912fe0aaa273c50b1ba216b437d86fd0d721a1433f953909ce09a415545ad8a1637442d68a5584d2517c52a45ad8a16027430193092d850aae15585ad14ab284c73482e094a30054053838518b61022096c12d157602ec6a54a4f81de509a524c327173918163028dee948f354c0d84a4586c209c20d8c4250b9e16e421285cf148a1b3421381c926ba073c0e0942b018a005c138941d065e167467585771cb618045438b74818b005c1f98429084e10945d780c50e061bd45229633070a005c594802b286a06c452383cf0ce5291e9ee84cd05c209c41978600948b005c48e951101ca385a4fbca5514ae168c4fb49fb94c2390c4fd410b821604e47af4a3ba71256f49c0483390ba20ca50ac5771005283605e83d0932f33dc4cb496780423e32442c88512ce08e41228faa9413214443c4a01879655521f1c3e308110416123810483bb0ac40ee49ff8dba0b82481d56b120527b623288030285083610693d2872b023c1ca453f8bd214fa4d2c12d1cc502d60fa80b492a317a45d4444f8c8e113a320c013134914e629c8950877f1c6c1df4083810619022aac55f0aa90436228810c9017010440545e584da27b22c8c5e50b2127ce2c9854493df0ef45fe49eb99ba27ca0b1c02302c501462da80508e1b1434386401180222bfa24cc53b093127a62c38b5e82ab0ef40aa40e38906038a4c8cc9b2af116a62248b9688e316a423848d59322122c21988d493bf104c30385ae939b09fc16249c58ec62a42281c503118210d4aec4319a7120c649e5821a93831c8454293d10da126d609d80708afb0e345ef8139047d01962be8064935f01fcb3344318862282412282411e590e1e1c3940e934b008403f87a0934702746d549979e6e401c79e49838866291a4c0c3b31cf9259e7f88237231125860f781d892a314cc705484396e6210c82d847b243924fe2398c04904b5a0c00b8cb488bf117c6e18ed9005e3df2180c71d02a60c022cec407081203942894089930e00ac044878e841b045c063820c857f1e6c3dc82be88f30b843828e5912e50f56ad28f870b39046e1708f1d04861504787893f1d760f5408d8f1108f252fa08dc03d05d21e1c412807f0a960ffcb338f1b02d611d42848d7d0d36037c0708f1f02363c0a1eacf1d0a82090c787893f1d7600f417487870fba1dfc3d2807f1c7207ec17080d901b6098ca578a4f28ee0f5429982dd05de3c4478180452aee23ec78f8b0d27b924fe2a08f1d04863c3c49eccb92a2d0216042808981120762496cb0d0ce5248e3228934812b0f345a74065819e019404a4921815601223f6c671082619a43f6491f8c563a3a48ac7190e2e2bea396c7150e5a34ea489d62b0c5d0e5607f84fd02de0e520dcd1af2356469c0dc90b4921b109465a80ef1bf5234e007933900fe06040c4890d0056234c12c838e8cc7) (ReplayFast.packedGroup 6 0x21cc292840900b613c42888a6f00fe142c00b856f0e6209942aa866f0c521b6c11296c3157e0a6a292c4f1101a15bc13285550cde4cac76485ff0bf2142c31a808b10d24c641908729195913c604e887304ca155402f881b081d127685a94bf23450fbe4278070862b382c509412d807e400204ec5fd0cde18c4a4e805b002e02747ee812d16ba159c26484d2825b03ec0788a6f06660a9204ec66f293a17f402f826500b6005c04e962d16ba125400a92810812103c30d86bd0b1e132204ec05f04ca016c285840b081e0f7c1e7946280b7016c13685550cde18c49e984cd0a8617f4a1a8e95037e04b202dc26d0aaa19bc02f880d07660f3c02d8abb081e1fcc134840904c60af404e85250d96565c3f5899f1502289c732409d84da1554337949d19121eb474a852c80b720342b783cf00be09b42aa866f0152029c05080d904c609a42e5805b121618b4266849d11f6268c007405b81b6036405380a90766071c02d862d18fa1334a2f8a81013a5b0c47c8ba4813b01c404e8cc1080a343c18a84f102ca21344ac43159a1e01c426695fb038e12bc30683ef0b0e21fc256884d0c6e0c546878071109a2f9c6858c2c8b9714ec2a18629295e31f44758439038e35922d6d49d099a322453c45879ba212544d182a4829704e40a54585aa4619221dac13903590e5602f8395076a0b846db853f8aee1b721daced50236344a1cac66f04ca0e541da96470c350e561ca83b5879e0ed21cacf1b0bd619bc132805f076a524c7ee80711ac23a946898a1b07290ed678883b5076614fa1dacf11076a14fe5ee8ed4876b0f041da82e10cb63c4a28ed0db08ca03c423f4135939230ac2bb813489df132c17044518f96217422844b5822e28440384491873611b61ef84ee88ab044449044518e2a5b42222cd630ec5035603180d487d717bc06243d7873606c219cd46307f610a218ec3c318650c2e54c8aa910562a9217fcb2916990bc6384833a859b1a4c2c242cb9b3a33ea063d41d018e1c7413294630a22364ca144295a85615a2133d62b0dda2eba12ac61d1449017e13281090032005c2b7857700be58fc2da86da8213017c132810904aa099c2b68d6084cf05c43138d4484ab14fc007405f84ca017c08489130cca19ac580410984ca347c364800f0889017e132857700324bfc651823b04e2017c0a9942b1c1d017e13285771946114408b82650aee328c35d851704ca15dc00c92ff194608ec1388451002e24742c3825b0bae17f42ff8e0b261637343758a13234e468c23689aa80133aa409c8f7d08be0ecc7ea82551fae09941338fd308c6017c00481091fb63f6400786c684cf09547eb8fd51d5204e47be845f076615dc133847b1fb617f4a608fd903a23e4a133c1390766017c0048fdb29863f6212acfd51d5204e4128c475149500262a5813b00120ba2084c13b0766017c7ed85770b623ec407081090eba1d0c20a8f9284132ab46528bb883a70fd421241b982421dd20bec505012205f20c6c1e509222bca0bfcbe714960b4c616416d8c7e182a0b1c53b0b162eba0afc8ed11ce0b34457415387961bb20a4c88f2a423542089cd5b1ce5037e343868b12b502de0a686791b8901965ca82451579014e4ae894e80a339c414a4031a97e3b5200cc0870062014c165806502fe02dc00c840100a2037c0ac81e90f32029406c8b590cea2a1a06fc40102fe021c08b8dcd05fe1d8c5ba4051816e0fec0328053059600641bb82ed02fe00c42cd80a9022e0f9c13181d2803309b405b805300ca05fc00782cb0062021c2cd86bb08a21abc28c8d95022e16ec998891d003223a4050930b04121bac6e680511416253450840b780a6019416580312aae045c029806502fe0b2caab95fb010e1fcc98e80311b9a09b42cd83e7016e1aec3578d95141628442dd8a1e816f019402980870fe64c740bf80310596555c6e683e72bf6166c1368a0b15a628440a48d97143e12042e18a9080cb014c1658031010e1b240a98065064a044c3f996db01be0f3c1e58577159a02dc0a18157a7ba04765b082e081bf014c032808702261fccb6d832b064a1b0c35b85190d9200c40a983070596166c20380df0b16583a089c06500a60b2c1fd93710d92100419583250062054c35b8307010e166c06d80d902be037cb2e84551ba2255c4d288e910fd037e1368763138a15dc5b0880500e2146c508406580a600c40a982cb00ca09a4054833480cb363437140538062014c0328269066d0196029826d16ae50942bb80310b7204746a99511193a021c134833f0fc607a405484bb00ca0ff41c2816d1f35019605481e902d60ecc043840708be065c47487f901be0a2c02887a314e60192029cb5704da50942bb8263006216e408e9511010e014c7c08c73286e06f40e487f302ae172c13481130802517c40a8a6707ce09445b081b880a709b42bb81630de6099c018805316ae09b41318d5305da166c0c6905507ce074e842826d1422282c3f48a1e831b00c42bb80530766021c08b80a92aae0bc41fe8e691b2237d208ec5890a76121c31740bb801e1bcc2ae8d730e4d00c62bb80bb00621b24314800f061500c608e86f3031a02ec16590e9013a1c9c0e9831d2922095419c83f3195613343fb803108ca072a19cc0bb059643a420383cf150200c218ec0bb013a07f425f830b8b6a))) (q (ReplayFast.packedGroup 6 0xd5ca2f8365a85a3b0416882e797622e8c21989b0859f00fc029826504d2022458782e083e315144f985fb0bfe0d8cab8822d03e20b8451a86dc83e328a404e8d5902823b02044c0530abe017c0b8815300460fb41cd85450bfe382c5b880890ab20f8a044c0530abe09841f681710736008c2a285ff1c162dc404485fb04d200fc02f83612ae2066c0f882e1146a51d20f8c05f00460994029803f03e2027a044c0230042006c0098d7306ca022215bc0530b0a057c106826504e250ac02988d4841b017c04f826500a600fc13081f1a7ba07342d88a451c16187c5b885592489057e02f809f04ca014c01f815f03e20114b3383f51bda4f745408261039a53cc1b1832d1202164c31741f180a6017c04f803f03e20994138942b00a6161446a41f184c24f741ba415f84ca014c01f83d10dfd049e13882cf0a72428481040df84ca014c3068269017d027e029809f04c2315a04fc05304ca183404f80bfa8ea2c744fc827115920d242e18b1f213e268458c871703c602c431c812315aa370432c81b710c6216457781bb0f360b9a04fc05304d2315a029c2650cca19ac02f857700a6027c05f86270546003c4ad858f1972394205fc09f04c6014c2b686650cd6254c1068117017e27cc0f493e1014a19d204fc09f0aee0d9ca31409f81be014c04f857700be00fc2b38c290bb2161a06fc01700a615b42bb805f02662c2c06f96d50bca30a206fc56d002e04cc02982a305422c2c93f8577056d014e04f856d0cca19ac01f80df03f624b458585910ace049c099848904d2014a06fc09f007e1c1402f85770a6e25cc2a5856d0cca19ac06f80cf04d20b7c11c85750a622fec05080a7126a057c6ef81f10af60bb216fccf3128d037e2bb8b6d0cd619942b680170266163c315809f0aee017c01f946318520b7c0f8857d04e2121c66496d501be26f22f2c2a318fa267a2ecc5d915d230044cf45d9a97a16b65ef81410719161e6a894bd248914de01f85368acf005c585895b0bfa44cc488803f0ada19ac332892d1bfe096c04f857700be09c471c819b026a004c037841b004a49cc3828bfb0e76111c3a0824501a915561c6924502822f7a244c56d0cca19ac01f892d0b2224449f04053867e299c08b805286cf09c416fc56d0cca19ac01f8e550bae24b2093c9310911027e2bb8a3d14b622fc2b686650cd6027c31381330b1e1f4c719968e813f15dc51e809f04d21f4a04fc6650aee049c45f8a5b05be28f404f87d285bf18946d589292d1d027e52d82631406170c4fc8a31117e0c1c52f833f0b4625346ef956b013e233a093c56d00be1994335803f024e27e451a86231c7624b2093c56d0aee19943358653007e1554157956b28be233c3d390df075e071c0df812716164edc1b38ec3144a28c431582d914be12c43d9830d22460b7c8f445558aee28f42aa8ae91bbe1f4c2b6800f02662c2c02f89f90152267a2aaca5b0aaa09a41318a311bbe57ec50189f90c56170c4ee8b3d14bd15562bb885a8a93283c0818a7e8a6f0e544da82e08a3f032c3c744e185c201c43be84e089e301c4170877d072a138609d898c897318ec16444ad854254621f7d49d0c5a005c39485130a3e30741ef83f90b2212e21dac67d0ad10b268978b8f15e507366a894af111d02766a89477111d016ea4e8146807f0fbc01f805b002e09942aa880d095a052c314887300be19bc04e9555022216b204ecc7d259d00fe1f7805b002e09942aa880d095a052c31488730cde00fc0248536807f0274439880d0cde016c1328555095a50ac00b814b07de18a433d87fb0bb200b448885ff08220ecc02f803f07f2161c0e682c9076a37a42b38e2a839b13845ee8ecf1db6073476944e19dd23cc40e68f04876b0b246f48e2b09e208e44be42c997ba34f497785490faa0ed43f0895f200500fe20283df0b7a343c270803f0e023f145ee8549059100fe2708d0f162a2c7c01f932505a221042788f388bb355540564537aaaa16b21f7c66f07de016c00b82650aaa2034256814b0a76555404e805f0bb20d2c29b45d98cde0fbc31a8511022d14de53c84cc87df2b5425682650aaa203412e866f00b6005c0a585ff0a760274439805f1c16180451a92fd07de2dd2164c3b51dc1052e45584c8807f00fc42087d702964bbc2a487d50f160b2429b83b59eaa0ed2164cff719f2400a0a5cee321ce422c2ec900c807f00fc79d8fdf20b6052c870403f8bca3ba475f8ed91e6200fc16482e88bcb159c841900121ae176667c94b11b01159e405854b09e204e44be901520a627bc2d344f185d21e1c3a481d1295a449a11ac23507cd12b625685670bb213c4132855500be016c00b866f0c5a548c130859306c612e41528c7d0086028c2d644ad8ace1764278880d0ade0274132855500be016c00b866f121e18a4390832f0daa4c8c26681bf095a08241fc84b88bb3159c132866f0c6a1c841308c6c8b0f35d45ee8fac8acf099402d866f095e150e306852da85a28b4370865f0a2f0b4c76044f180b6017c406809d10e6145c15e840909e219bca578c890a2201fc3988853076609942aa84cd090a28a42928bdd285a0cf45558ec1020644e47fb900305a21f9a292c33d15563b0408188811b45145e02f88730a4a102448884f100be21cc292840900fe19bc35e852d1c72145a296c05f101a) (q (ReplayFast.packedGroup 6 0x99426486db0bfa016c170839527ba09e4227834b09c1029602a8089001200fc011805304ca1d7c0b89623143602ec2af88a1200a569409382e08113014c0a98055001200fc02f80170046099404480a50ade0e142a1804527ba14eca2f960b11f64f046a486dd1502599c4528bde814b0154004803f00be09940298cc92b4a286c40185208113014c0a9829480ab002401f801700a60994358850b0d7a1cbc28c805502a60fc41c2808905c2150c02d8da708490226029815300121ac435e872f0d96008c01f804527ba14ec46393090cc5015602982650c1a029402a93dd0a5a002401f8053002e1ac435e872f0a32017c052805b0c521b6c1e886cb0a22142c0118dd3125216740448598814b014c00b8265007e0b849ee8279161d016e37793d30bfe0e8202bd45f1501015600b805304ca517c13c88d4809309440ae404580a600fc26485fd02f64f72004c053008a16c402a80a501be016c2c281cb191218b4a4e81db0546015c2b7805f0766008c19d8009019e098c1178cb1052207243f980a700a600fc01585cb0096054c39d8c3f2336111a004c0df00ae01140248053014a09942d8805500b616140e58c89293a076c15183b3004600fc2b48d1d02be054c46a8c3f1caa2f7448880091ed1016e0fd81af2c5e0b14462833a8093014c02280a501be015c02a802328be06bc01f80530c6a0a8c316805b03e2113c0a981c7009224440c740df814a015c02a80450046014c01f860d05c20e5406f945f0c6a0a8c038813b030a0784316891103a1078602980df007e07840e381f1a93a18b42fc84a883c318340298055014a037ca2f803f05c20e540228635054601c409d8185031e015a0e8c05b089e054c024418f8ade10e20c2c8ad116e230c1b388b282bb446c8eb81d12181037e1ca803f014a01540228053060e099419f82a300e21834170813b2bf628bcb4389e3077e0d7c3e4885101be253437486e503c21a9453240df93f627dc31c82c8814b014c01f80df05c24f740298265008a029401f826900ae037c170839504c215bc00b805f056e07c4a3582a300e204ec76040df80a6029413080570ade00fc134801700be09941068053014a054c022826100ae15bc01f8269002e0d8c02f83b300aa008c13280df191213246b9822f0ac210242fe826927d64f7423c8a4b14be1cec2d18a5a814b00fc134801700ae017c02a802300a60f44a4e81470556599c0af803f008a008c029946b04c20c8404f822b1ae1015e13280530dfd015602982650dfe01140118053007e16143d6949d0c6a18b464482a3065a0c9c02b815300b601540af82aa80ab00fc02987ad008a09942c2949d0c5a322431a82a3065a0c9c02b815300b6008c118805f0766033c13182ab03961fc40ae82eb04320b7c05280551df63be42318eb680ab013c0c291112052461c02a9182830b27ec4fb919b09664272052d175221632cc0e8909680af017c02985b10046099401f8057039e03740298265007e50a446a84f080af0f442fc84a9014a015c0c2818f081d0296620894128520294024427984ca014c01f82b707a21d7cb11894304f10ade2af839b02e1076ea8c946b0629022671c93eb14de3ae42b482a5044a147c14d945f06ad01160228089001e008c1328053007e1bfc31a88eb07a202cc63e40458112011402988eb19723224011949d007e054c00788c7056e0aaa044c03f0112014c02f826103b626a44ff82650112098402f803f03b626a4029949d04d2003c30680bf12d6157c106c171073632240f841db84d2098402f826500a600fc3068153293a25ac9ee82e1111e02fa044c0532a46022208cc26500a600fc3af9623176612da044c00f00460994029803f0dfe3584a4e86350c5a322402f82a50bf202241e8840f02320e8cb1a84a91b5a357c55d83ee8233017c1738053007e0aaa044c053001e00fc0a9805b055600fc029800f02a6016c02f8c8900460adc04f826321c5008e029820d0232099401181db1912022401f955500b618b415b82630e52164a0edc05f041a04640118053059e076c2d886bf0d6614641d0837507d10e8670586db14250dd6011807f0102186454041db859e0084044803f03b62d7408c815928f2014c9e084a527ba027c3e28520859f014c3658089007e0b3c1e883ff07fa046410682e7280a2a02173c053007e0dd2106c089007e0b3c1e881190042014c17381db16ba08341fe83ff0d9625ac1bad3dd111e027a106c2e700a608342da93d30d023572106c021011200fc17381db16ba0464134802302f60832173c03f04d2022408c802300a6016c64482b6859f014c132805f2c461d7c011801324e61bfc66b84050102103a08cc03f05c2014c08c93dd010201f403f808900460084029803f00b656941e88401155a1aa45ae84a4823300fc170808900460084009805302324f74939805b03b62d740bd83a1094e14ec2da8abb07d21b2c4b583b483b71a0c2b241198112014c01f81188113008400980530abe054c0b8805f0112076c1f18471014215a20edc08900a6017c0a9801b0c1a0d5ca2f82cf04c62a04011802100260b9c05087f903b60dd425c8f6f163d0dd67b78ae286cf18ec0f042e795f202847b742cf80a6099400d835728be022430688d5285a28b437082c90c760b9a044c2cf00a6099413480890036) (ReplayFast.packedGroup 6 0x10041fe92dd067a30845148aab012614146cb83b7023206a203cd633070a10041fe83f3002e01e40498a29073e0bfc08780ef02a9024e1f9942507fa03149c2840125ba16e4b19801701261e3c1f680c9171236b40238d7902a9024e2cd8c2109fe05146cb8c61060e50b470796d5064e1b8451693a91056024a062c40107fa005c10182fd28c60f2c06242fd87fa5444a12963307e62ebc3c793f7079632040a981cf1ba2312434b420388020ff496e9511284a0fcc00b81a906b6011c1ba82fd0792080c2bb84f30b7a05145918a690cae118461642fd87fa0bf41ad8401018b0fcc2f480c5067a308455585770a0a50b46308ff31eba48ac3bb923886eb0bf41ad84010c2a0f2c2f480c5145215dc7c18d3e86cf133415542379d4a3bbc11b8ed482ab05541adc80303510bf60d48019100506a600482a9035204042db8b6d020200242db83f303520ff420082a9010e1fcc6c6889d05da4b843d78e16835300241548155803217a41e580c51c1d04062f480fd87e600241548c9d2a2203f40808e331139040607e800905522db207ec3fd2a22509464e83f300120aa400c83851c1e0f5c64280fc81c713fc516872d06b6024e33c8bd080f30ea471e403ba14a00ec043908f1da6002403c90a908021fcc04983c7215e0ff4a49826904c63fec1548c8705fa1a9a049c03b003201e485484011eee3b4c83e804d010e423c06796f70e8a0ff43a890b10352200c7fd407980763b4c83e80090202033c2a686e680773b4c04983b30bd200ec96e908f1aa642b403c80090202038c1e783cd215242ac2a681550faa215a071c5e90076024c2bb800902024294857865720fa21c485483cb148e50b2049ced30bd200ec62490af214a0504464403b8012024c08085e90d2642941fd83f31eee42a4072803b21621dbc23e87df0fb61d2c41f85270ca6195c85780e314320f348558ed301a6322a071c101214a1a4c2f4809307e642a407290b108fa0fec7bb803b0ede1f6c41f85270cae42bc3ef8757214e0a9ca37908f00463f8a049c5e9002e0d9c48780e3054e2db40728e070125038e85686cd21621b0c00b8367121e040485280e308023ddc0ac83752926185c76983b314820f2c85543759ff652440b78a7e81c71b3485886c3214a42a4203847d02b2153400b85b50a8a17b4487869301c616cc1d98f0106f5038e349865301c631f47fd4367802e14d42ae855b0abe2b5c5d782a70b6e383a0e1c54f03850d961b28f3d1d7e11ec79b436588922f8a1afd12d00e10d5ea2f845728124c821a5c03b274d0c5608b807105d715245ba4223844632b2173c56d0cd2319216cc4af288227f4425423392de08ca167c21704950b26a9d85a31b6d0a5614a8e86858f0aa46338ce9170d0a5640385a317690a4638d891515f909e60048cda84a344c43ce82451bc9026646d809911bd08be08684ac841b3c2c08b420381e223fc99041f184d204d208cc2a3023107862a5820283b715742ad8ad72c2d074672a9662839b0a5c45187232a21063e00c8092830b195c0a082d880bb04fc02e40fd81fa3e720bdc3b10675057eb5f84a108b50576729866c824f2bc433341198d921c3a06fc75f0a0d02fe1328b1c81770f245a740a5802e369c27a85ee81130ab415483212929016e0a188a707fe3e8c711805b048a2f24680405b914e050c1d983cb07fe3e8c044805b2492143c7ac405b90524afc02d40899d8e143c838405b88de48846c08f4c80ab0b84038846308f6473a024c5771a36012400482650775014e45381348093014cb6a8c7d04ca002402982a701de0154747800900a60a9c07780551a365b54024808900b5027e1e6825c81130124319405ba59e28a202acd1b047627a4283405395d2045a024ca150aee09940048d1b077501162cb86ac80472db470783cd28550046316853b0bf617fcab84009807e0044134802305c2005c02480090e42099402982610ade0aac02a89f30736011202ac03f00a609940048011009209a401182ab05c214ec02a832f0c61015699181bf03824dac5874023802e012400480110e4200fc029826504c215bc0118055008a27cc15b93dc80ab4f7429d945f0c620cbc99181bf03824dac1b2402380a60154011809f28be427a011c00900920044130805f0766507401f802304ca016c9918d51111e070499c93d9135e14945ee87051d81016e29d80110092002419786ee80ab01242b780170012014c26486db0bfe17e41638600809300240088721007e008c13280530c1a591c3af81711a3e286c397826904c24c8c3429069037e012408c8c5d029202fa008c0090046014c132803f00aa098c008875f02e2588c68f8a1b0abe1ed41178049085e517c63881cd013d01261708a35288100460088053150215bc02a80090022056402f803f04c6014ca2f93dd013e01242d886cb28120b14a6f81c71b06314c5c54049801e02745ce805a802300fc004805500a60b849ee805f04c6008c02486cb001e004436e8a350c4608ac053887f09cd012601f800900aa014c17093dd00be008c0448153070a113c3188d6b007e0b8402f8395076601c409d804881130e5401f82e104c6014c207840519720af436e80711f3e04ec128405580aa017c0448405014a0f840298265161e150a052c0a50ade022402a8009007e017c00b802300a6))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c1a18ae303ca55f453883d3057a2c6c09087cf13ca28ec0a781bb2d82093c7c743239a0e344c5738d1520fd08f6021820c8457040c6378070842b0c8c92a802483ff006426941f785c20f041db41f5896213ba0f9cd411836143c1d841ed83ca287a0f0ccb70745069ea2f81ab09a105be00b85330a760ebc6f7404180821a6c23e837482b3168c0a3c265181500de01b8ed6823318246d2403783c200dc79094bf17ba11dc23e846b09062b0c7948f2b1e4e1f641f3403782de00dc79685e90202046478780071576233c01cc2691bbd00de0048f2f02de3a9c122854b0b3600e40a383e710521e1c2208159006d05be2008f2d00123cbc05e83ff20c63cac0b78147828e3c3a0b7c89907cd05662188ea702de237424081e0828f3b5c0d381ed008e051c004820c828f200c1e594931e523cac2cd800f02b209941ee8c2f067a04d434d870d27ba3cbca33814683db07b40d38f2a83db524c794847303c3002479741a787fe0fc475385ab1e4901965ca8065034d0546269843681ab07cc0fb824880ef2d44195810d0dad019e0f2845115e500be1ef8a4d17b1001e55d87f3000e021c00c826d0012233c4b8802f2c561d7c738931d0b7100be007856d12ea317c29d8e70800f0354003802f15761fcc4c8823c805f10c413c8067078601ac01790e080d7090c1208fd880cf10c406780671e8e1e0a033c431019e00bc033908a805f10c412387e515ce3df2003c0d515761fcc4c880cf02a2001c11e8279005e3b647508753069601dc7688d9f1db900be01788411e7500be22f81e10f0e1f74977854b1d52110410a8f3304c60af4779400783da03540a880cf005e00cc0ff96810f0e001c02680090e921f74156806b028207d428792ef1f2e524c7c941f5a27a3e6489b854f024a524c895402f81aa054455d87f31322033c017908b00120ed413c8067ab4e4382017cabb0fe626440178f7300122b9c1da8f7c805f03540a88abb0fe62644067802f03ea013457380671072098c3a28751293208ac11ec009076907d60678009211a151c34e81f52d82421c6cf907a8457436415e909483db03540a88abb0fe6264453880cf03da05cc3468347005e08ac861800919be431434e81f52d8208f21a3ced51e3a21042d58f1105b30fc478a423da122367c85d422b8a1e490c88e41ed9d4a3de47c78eeb1f85054655d87f3132229c411592e113f207b411e83bb02a108f60818b14845709b43c0415184da2c741d98abb25c227e40f68a2716d22be44e682d90e362b8c090815081ab2aec3f9899104da033c1158b1d14e209a41318009073e0d1c4fc8ac915f2170c9b38a1f0f8e1e6c1dd8f0f1f7242d493b823d01a90eee62b81ab1d0d0d1e3d883471ada06ac73743478aee315a115c99f04c6002415e82ad045615dc728422b933e2aec3f98991068e51e4115434784d2188c55d89cd150106e61a381b8876f0b841e38f10876b2cd415643b1a0fe30cc85b43a983d20c9c33643a3a3760e860678f1d2b4e44721cfc74714e10db66c182c483eb49ac2c093be82770ecca2f84d11aaa25e411c95a881d33d8c20540dd801e41544d980dc81c3360c0d540a78aae02a405080a71b0624d40ec82c5139a1bcc44b8c9481773b5c05d90cf01c2434c2f490b502820f1c06280191479038605d90cf1dae0f1c00490d50a8e0db486680e10176433c76b81f507fe200c074924d07ce054c09d8653123107d607080bb03ea433a1b6c0e106da200c1f341f5a1aa166c0fa90d086db02ec86780e106da435423d8ed702760f1c51c436d8176433c76b813b001e17f4664836d21a20fc441a83c7131209b47198e1086db332407f80bb219e3b5c27e839e83eb1b5c49f40e18796038486883ff01d33b5c7bd83f121921ddc86540e18176433c07084fd0b361834239869b0dae30ba070c00921a902ee05d8fdd1ef502eea49808f1dae02ec1fe83a0817700fc86a949307ce023c76b90d301760fc486881a31b661b5c34d89e7027242d205dc03f21aa434c2a3949307ce0f3c76b802f011e432c05d836d00ee160486680e102e2054c2a990811eaa07d464740e1807e435432980e9216902ee86990cb0b023dec0708e6d082202ec1ec40e187523dec865807701fe00bc3f783a301c2429c01f82ad09750ea602690808747432c1b6873303ea42021d0cdb303460f9c86890b5027227841f3848100be43521cfcdb303460f9c8688475027627821c3d3711a9a2a5c9fd437d855e21da1bdc04311a50dd61be885e86b71354b7c42ff85de179a163c2c705590bf600b8b99270a3ae213ac9b9081103b61e7838724e616bc00982fc8057010c48580db01b201f40c080ed1976240c01587030c9a007c13a8bd9139a2baa17ec75f04610aae2f486c92a26585c21c40cd88360332101c0d3183505560ac82aa828b155c5d0940882330064080c5e9018b024c06288bb07fa0fcc2da8803002e099c2b6805f0e3a06740eb842924e606a400a82711cee1d6c1978292818b024c00b83fd0b6a0e141e783cb0aee13241f5833d161e0314064d42d145a145c17040c580be1c84a0e823b04c223441b089eb0285024e03c9463100604041fe80c508020fccb19942525ba30a49fb80930a060edc6cb40c587fa58cc03c840107e6200c5c4878f28c501e603c963307e603141e58424818b) (q (ReplayFast.packedGroup 6 0x50b20d0c007267105fe007890e8277003c47e4133801e23ea056c0070159047e00382708213001c0f740e9800e26b2070c00713410376003899a81b7001c4db40d9800e2662067c00f0a89030600389a68173001c4c940a9800e2752053c0071339028600389c2810f001c4e54075800e274a025c007136100ee00389c88073001c4c74031800e2762017c007132900ae00389d6804f001c4e74019800e26fa00bc00713a1003e00b8007804e003c0158269000e07f40d78009058a0aa465c8aba800f009c134800f150209a4007802704c636a43818039000e030460982ed07ea0fec00c804b1cdd0066003802f0055001e01c802704d2003c018801901b200ac00380db0012029a01cc2690056003c00380270fe600ec018803911d20a741b6403b9b52193c38186fb0056360c1318269001e001c013939d05da2f6415e830518a21334274892b18ad00e66d48d83004e003c13480310032315c327802b2b0e098c00393dd099a491400483a90aae0d5c08a805b02fd00c61368888805709a40078e81004d003e0138269001e377c2bb800f04d2009c217939d005607f40048280805709a40078027085e00c4381863f00560bb2018c263000e09a40078027085e00c414e939d018215b44778075067600e434481bd18de1fca01cc2bd18263942018d39d04d2001c2b688ef067600c429d828716ed00c6719802b87c2256a007c64512de36a2003c0070056003c01c8026801f09a400780270076001c015c0dd02224152003c02b000d00be6c195870061001e017800680630304302402f804e09a40078a811bbe18ac48f871d0ada02e4502400784d2009c0178031005601d46ef8295000e00dc06790d30012449405e88e123c9012e09d8c56805700ac025407584da354c5ab82ec8097012c0134031804e00c4015804b84d2003c01dc0e11d0100ae131800f00122e742ab8007054e0ab4a3b82831b0636a4050890b005605a400c84c907ca3292018c269004e10bc2bb8a80805f09a45b44027804e012c018803b00ea098c1368087005e0ff41f880a90aea2f7c64c85910b5d02a60fa89250fe609a406093e105da5a0c32e83150dfa173c63f94730926200c27d8e1318ce0a1c344402f924a07d43f9826904da02a41f982bd01d215d406093e1005e19741f0873f0266329c19d85bd05ba1452054c9250fe62aec183826904da59fc205804724d2166c70e81a91ba2333459782ed0b7625c4402894d0969021e49281f50fe62aec183826304da1a5c04383fd07e638744018dd10351021e1708db703ea2aec34b806d124a1fcc13480e91a262f7c1f883c7010e11340f48cd90a1a5ab41a6408784da302c17081f5197e0b2451981e080eb00c43c9403b804e3324018c5770062009c1e7803b05c100c600c803117be085c2bb804b060e098c013826902a60f3c12e82e104da596496d871b06b21f1c08f879b183e32847768a90806300c4013404b809615dc0138cc9004e09a43f9800700ea188c04383fd1b32515453d931d144d01d6136857527c21cfa025c02700960064200800703fe130c170404b8096134c2f1804b804e0f3c170803b0c4614fa01dc009017a39a2018c3cf0a7e0b82013c2690076012c1368075003207dc62480270b6a28643348ad10152100c56b86930ca606840848c0100e22a1c48494730bda069c1e18030834f42dc8de8801108901d60848075004e012c04380190b36069c85b8f11229a2004019826307f646cc0f084111a4e52ec3fa41e184da302c1298b371299069e08480cf17ba3b54862854d2b4e41fa01dc075004e012c8d190b500762f720d0c075004e012c06781a1234642d401b803b071646920d0c0270096006413681a107f607dc50c81db2d06312433482630b6a31920d0c075004e012c00c859b04da302c1fd968304a625341318b368213012c00c810880eb009c0258307007609b400c8c0b0806166c02f83fb1c2e098c17682531c222cdc84d403b801e100c00c81f700be22a426940278096021c00c826d0fe6009c1838007007607dc6248855263a5154513403b860e1fcc00c835116de07a442a81a0804f098c3f98abb009600642cd826d0076302c0138cd904a6384459b81ec8077098c043803b1afe0f0c11b403b8b3609b458e8af90a362b22013d5fb04c6012c00c859b04da302c01d8af5004e2b1201dc04b010e069c0678d7f046e00ecae98f8f0096021c11b8d7f0aa2441201dc04b003211347bc804b010e35fc01d82370fe609b41948c9d055643142a683b08077117c0258087019e0cd419d86930d9221545ee90c521823de4848847d00ea21ec1b9888b0be20a7401d41a79b323992025c1a7019e07840f2804b237642dc7888eeb222d012e73c81a703c2079406c80cf01b6098c0048279074207ec15e81f306fe1f543f0822b0c422b9c025907f223e1314493807084573b547738f1502364e0c1e68f1283f71504573888c83e7002413181fb1c7651dc7f3841305c202a463e8e47180507961d981f703e60f0c0f2854083e707dc1d98e4b03cb098c0fd8e3b28ee104c7f341e1834e09b40f0878113f203040548a7101b608ac58a41e19a82078442090c315ce41fa0f0c0cf216e09e441741a784c609a455d826d019e002466d845f03c20c8c58e81f3076607dc3c081a713f22be456493e10812) (ReplayFast.packedGroup 6 0x86a016c1f115ed007628585e92a2200b400e932908ae00240a2c2a904e100b60a280f3005a142c2f49511264200240bc41bd896206ba0a2c50b052d00b628585e9050a142c2f495112c2e0fdc0168577037a0512016c50d07fa045466e89810a1617a4a88828b28f24b94016827101fe4c84201963f27ba13c46c88bdd060e2ffc87d85f30bee03dc958417987ee439428585e907fa0ab418380f7052e014c0bc42978bd20a164b184cc803b0fdc28585e92c2e005400e837482f3366c61641678a1617a4a88850d07ee059c14590e50ffe0c84142932905560aa207cc50b0bd2544428683f7051603e487240f78bd21c44286840309fa05e407b8a5b149600e45298a2513c6184c31c84331b62290c2e19375140503de0bc96b70ca6133417085e90e220b2c16980f71526036c5e586132c7e2bbc0488fee81ef17a42cd834528ba19e443580f7155e2a7455a863904c220c42e18a7681ef166c9c7859f01ed05e6b5b8653099a0b842f48ab9188a00ac52f8bd7185e0ebc169814d02062fcc0bc82610eda2c845a4879b28010a2e34781672642134427b427181f603cc13785e9079a058a07dc0fb01e509be2f482dc84cf2a1c14a418b86c2062c08440fb8bd23122079c5e905ba03ec2bb80f302020f4415b8267039e0b1435a426781f615dc08083d1056e2e0407983e50a760e8447a8c4f05c1073638b85e0834b15dc0c74157990222820a2d637035d03de1cb8b1481e703cc07b82970a7614d4b4285e9028a32f4131414581e603dc14b85352d0a0a4c0d285e92a2203943ad8a13023e05c40c782ef0656045c72a8054828703943ad40558bd2015414a411d9caa104a07bc0f701f717a41cf40f78aee506407780f3034a17a407b811f14260b8402a93dd00764b6cb6382ba81ef03cc2f4818f034a0d84582826108820e4c35a40f38bd203dc08e8261028a03cc0a1801500420a2c07d80ef124624d431a86f3031e0d841f481630796229c5ba415586c6063a0a1c5e9023a051414c80f325ba09bc08b814501ee04742f480f3053205540d59519031e567c96e826f284a12ec268814282ab17a496e9617038e0b0c62f8363160103ce2da8de1037e03cc6c44145823a17a4a8885ff0c120394a0e81170287050c5ba411d81ee00242f4945f023e15dc0c781cd02aa544425c8145023a0e14b1987a0823b055c0cb93dd1bba04720abc51d02ad073619a833f051a1a142da82710d86018406740f78bd203dc0e6858d067252ba07bc00901ed073600481cd0a460fec2f48267035d07361fd8403080217a408f945f00120eac44a88a108ca300a07bc5e901ee15b465e83b704c618540e681ab0a46073c21b41cd8bd203dc2b683b72a2232f40e681a52b120054939805281ef03dc2c693470bd20e1a07bc5e92c5613cc27a80df01ca03dc8188c55096e238a27ac4f30bd2047c3fe80e501ee15c4393902089e717a450c44f19faa35dc86e44ef8bd213a672a81ae89cf17a40d741c18bd207040659323023d13863928b0089bb50ac0d744d58b86303c5e1871319a513461fb95b2899317a4a48839e89870b4402544c1834e0b4c1b644b9916a098475741278bd2049a25ac5e9052a058e0b185b8896317a42dc9633186d10462f486250d5e104421244a58276076217cc10905f207621c3c76b035d003e2ea800e817702ec863416f857a0e1a096c7d7101604b2003c00702dd003e007870a80ef001c03b437b800e0dea064c0070191031600380c480f3001c03c44a1800e216a071c00701c50406003810085fb001c17e4093800e024a155c00f0555122600388bc819b001c066422f800e08ba011c0070045029600380a480a7001c029414b801e052a19cc0070671058e00781628597001c1654209801e0822133c00f04cd0f5e00383d6826b001c09a4487801e345a063c007018d11e600387d288eb003c4b341b1800e06c2238c007126d118e00786da88c3001c5224095800e025222fc00f13bd116e00389848603003c18043d5801e0f52228c00f1219113e00788aa888f003c3f64441800e57ba0ebc00f03ad10f6007856a8873001c2604381800e0e0221bc00709b910be00784f4884b001c2f7423b800e08ea209c0070ad108a60078228821b001c0864399801e0e62147c007051d0e5e00383968823003c6ab43f3800e226a1f7c00f194d0fb60078dfc87d7001c61443e9800e224a1f2c00f0c0902ce00780b287c7003c26443dd800e20221ecc0072ccd0f26007870c8783003c66343bf801e3a521ddc00f19550ede0078dd6876b001c63043b1800e1b821d7c0071b390ea600389ea8747001c516408d801e02321d0c00f1c150e7e0038b6c8717001c4304375801e3d4a1b8c00f130d0db60038ec086b3001c4e34351801e250a1a6c00714dd0d2e0078e90868f003c6034343801e1a2219ec00f18390c8e0038eb885db001c61042dd800e383a164c00715550a56003833c8503003c6f64279801e2a3a138c00f193d09b600394f284d3003c5d64263801e25d2129c00712f5093e003898a846f001c40c422b800e0dc20ffc007145107f6007895a83f7003c4a441f7800e1cc20b2c00f02c907d6007843c83e7003c49d41ef801e24e20f6c007285107a6007960a83cb003c49441e1800e551a0dec00f123906be00394628353001c9f541a7800e))) (q (ReplayFast.packedGroup 6 0xdb41da81b50f3a0244261407d802e01542f4801d00fa1a5cb1f806107360f2c453829480fb018400b85e900aa0074036c49f160201b42bb872880db17a4036857702a901b62f4951109c218b2030c01700aa17a400e802d00be16e42c583d107fa0e1425587030bd23884b1f9405094e54440c78ccb0e7a02246c7827680ab007469086ed002e00742f48643001219cc62e92dd0b7208ac0e886ac805b005c02f85e9005a0c9c0ad8f80805b017c2f4802d023e0cb4a8e86f10de65b540f580172a220074316805507f6100c05580a305fa31dc099845907e612a202ac0170bd2544402f802d023e5b54316832d2a3a1bcc0f5801d07e6015463b925912ca571202ac05f0bd200b408f832d002e5444b6a850d002e18b42f4818f00be00747388151054d00b6130801700be0074016945f0bd254440048e70805b00742f4945f005a005ca88805f0322065c02a82592a262e941544055805a0ff41fb81970806007402a89210119015601683f7085206440c383fd032e015400e945f00be00242bb82a9292a2a042f48ac1052901562f480172c2e00740b881c5189201b2016c261003a017c00b861500c217a4b199617069616e42c5802d00fa5444a2f8055054a19ec3218ad880ab0c1c00e96c7002e01546e881450c1a0ec400b85e90b36038c1764055803a517c02f96c70bd2015420380ab120e0a7c222829480ab005c02f801d0bd210041c280fd011a0a7c34b8a8100a901f608781110f4100b600b85e9003a017c2dc858b2c66131c09383f3065a1ca4a2f8b010932125403e8101083200b203ec0170969018600b861509dd015e00b85e90379005e02f801d0bd216d41a8807d023e517c03080170d6e1a14303401780be16d400e83510bd201f408f8061002e1c74361818f002e1c742f4807d023e1bb426e40178bd201f408f85b5003a09e42eb80e500be0d4403086d3035e01f402f83332bf60ca418385e9023e175c2b885b5003a0d44030945f01ca0ecc2bb8057053a2f5408081a7052a0e8c16481ff176e0d743e787c70ee21ee40b3845b002e140468740578bd2031402f85b5003a0d442f4807d023e018407282670aee007403e805680c31aec357806108c501f602f832f0bd208ea02fc01d0126017c2f4811f04de025407983a502fe175c180842f07760fca02fc01d012616d41378095074a033c02f80f300fa1894269407d803a024c13785b500be02541d2817f074e1c841e080f30926039420e92e908465074067849b06a2050c369860b06c22c140ec8169002601f4b3f4095803a024c072826f0bd250ac212811f0e4202540ce81c10cb9025600e80930bd209bca15811f084a050c110941d00be16d41a88ad703ca50d414981170991017e04985b506a2039413780f30bd2131c1cd96c700be047c1eb84910286063ca0e8a8d15ae0d840648c5907da3a6c24b409384de17a407d839b02c5007600e809504e101e62f48092803b02542f49511003900b609381010ec5007604a829701be02542f4807901be17a4052801d08a600242bb80f7012a00749ee802c81ef0cb40c740df803a114c00484cb01ee037a016c5130b7a00b207bc0a5012a00742f496d503e2144c4f640a58bd2029408f402d88ca00b2052c5e9014a06bc04a8adf085102962bb80df0012029206fc09501bd02962f480952c2e5444394801d014a1a4407c92e502ea155c07b41758bd2585ca88850716ae2c0421b87a10ca207240c7838508aa0c1207cc5e9012a585ca88867c814b17a404a96172a221ca405280f78ca22c02052c0950bd229245ce81d504fe0bc204ac0a5158e0252064c5e90842108c0d840a589960256052809501e60cbc19485e903d9029604a85e90192133407980a5031e02540e085e90192133407980a501ca0ddc376842a8193070407284111dfe0ddc3b34095812a17a4072826f0e9e017c0c781ae812b09bc199832f0bd2139c2bb80c901ee2c74a3a809481ef0c1c137832f0666032436484e70aee17a419480e5003a03dc5f780f906ba1f3c3e387710f720b2403a81678bd20314183826f178e02440a6817501fe0aa4139844525960d6207cc719188503de183826f065e0ccc0648095095e139c2f481db023e0ca4072859b018a0e8c1e88823143e16ec2e940c98bd208dc16440958b6a139c2bb826f0bd20cbc0ed80cf2ade0c1c2cd83a3034e287c37485c1091620ea00ec01d0bd2025406480f701f2354c2f495112bae10f40c740f9803a025406480f70bd2585ca888af103ea575a07bc68300be17a4703818e8193007404a80c90bd254441f18d530b12575a064c6c9012a17a406480f304de0f341ef81b0819302542bb85e906520cbc0f680f7079a17a49ee80c881ef02542bb84cd02020f4204ac01d0bd203dc50c81db03f64ff407c86690ce232b404a84e9023d025600e85e901ee286407c89630b6a0024130832f05ce025423640f9803a17a407b81db03f628641db95111aa6575a07bc009003a17a470b80f7009215b413181fb1dfe18542c593e9086d03de2f486ed0ebe16e411d84dd023d00b627c90f6803b007407c816726ea09ba00ec01d0a1a142c0168be101ed00b600e850d0a162c7c5f0850d003a29c42f48b1d0a16166c0bc802d16422bbc4fc87130b3d05e653883af0bd22c749b287cf164238a409a89f90ee2) (q (ReplayFast.packedGroup 6 0xd4c47a8b75087e024c56a8413285610a41c483d3091a137c4098a7f0fa202944aa8b82812710fc31c881d103e203c3cf848f0a7a12340d98389285630f412b8b2680472d8c5bd8b7d002e1c5c32988f516ea10fc0f0860d2dce2e0c390808d150a29fc5ad850105b616ec2e185dd184a2c9c011923c811b0cc404680930cfe18c20f0cb7d16f6194c47a8b75087e18e438b865910c62044a238a0e809f480482d804f1e75071639a8bdd11ed06be30386d0834f3fd47c48fed1fb20f14758418fa48a08fc23d806482b319fc34083e281932c4406489f4828709749228b1e814b507400480cf014a04740c840cf8a2201dc98c409583460c6c013408783a65554a1586f507b25474209407f882601fc05181c506760cfc1a182f3050e15c406740198012104ca158017010e31f40ca80950326050c51a869f06f638ec12c89a5088e00620a1c5770171021e0a184132856093400b83b3079e336c0ac8003031e021c543835f07f2090c5ee91a31c962b6c478418fa23a46ec17191c082b315dc209942b0171050e1e7813b882650ac2bb80b900e204ec543818e827714440f0818e813f027c0cc408783b6168c043412f835e05ca094c159181d02e60f481a6806309342094027805610d409440198062006404380270286260c05c4087810e076a00cc13b17ca0062013c8b1004e04bc2198c18815310d4054404184ca01020f6c2650ae907a613284c0808b099402241e584ca12820f0c2650911008e132802280a7099402941a584ca06920edc265185504d6132813483ab099423c41d184ca11820e4c2650f010716132852a8383099421c41bf84ca0faa0dec265279106c6132962a835f09941da41a784ca0e8a018c2650061068e132838a833b09941b6419984ca0bb20c8c26505b9063e1328294831b0994467418784ca07fa0bfc2652c8105e613281e082eb09940d7417384ca069a0b8c2650e5105a61328c3482cf099455a416384ca296a03ac26500e9057e1328b7e82ab09945e9415184ca2d120a2c2651885050e1328a62827709945fb412f84ca30ea094c2651889021e26b8086819f1664067411b82760b12057c0b1015e5572078c82501e2114206ec25d1d91001607883cb2926011c41283df07c22804002886681b30f7412780d9061a037207ac00901e904160358f7c802300441a741019d663d7c1228ee48083028c0d780090166283201ecd51046a04f451a400586a207a2001ced500823c440808129072a3c7c6c28f1b1e3a000c752800529260b84239802c800b0104788810102523c7c6c28f1b1e3a01c4240802c80070104788810102520e5478f8d851e3a0014001893d07ea01c478a803d19ca3f7408d400582523c6c0208f1102023c747778ed50a82152c0028ea5020a01c41fa8f15072a02f478f896d1b0a2d9c78b4105872a3b5401e80411e22040478e854b1dde04a478f8d851a09001676a80411e22040478e8eef0b0604a41ca8f1f1b0a4dea001c3951e3e010478881011e3a041478a858102523c6c01b86a11daa1734121881700e2001467288371e2e000c93c896d06b62392082c03700823c44082807107ea04a478d8ea502e6010478881011e3a1a84a49839505c23c7c2398509104e1e2434c8ed4820b00dc09480ff00823c440808f1d07ea04147524129825201041ff8f1082533a940208f1102023c7476a85ab05b1010602080171e390106020812f1e36166c76a8d13025211f467a40419daa010401b824319ea0de40a14041828a3b540978f1b127a3bbc0208128825f0de42cd8155025e05445f68cf51da905560a2859b032a3b540978cf503421502097c379072a04bc1bc859b028a3b5468981290c1a11dc7d482e10fb23d8478941518b36344c695414586f2166c0a28d131daa3c441ca812f297d05160388ed51e220e54ada8f1e82870e54097cf111e3e3ea4241847d00e233bc78d4129872a3c7a082c1a30209049e032888508fa0d5207ac01701e901160658429168607b4022811f819e0a341d040fd84ca07b207dc26517dd03e6132839e81ef03cc19785770ae603e407b401d803a0d5207cc11f0bae06ba07bc4870b5d03d638e81f30d9d03ce00480171d1d039613581f080c304bc0304031984600c2071c2df16a9037e2ed829081930b4c0c640c582862a12055c0f502bd029600b8ae0802b005423a4095802e0e42049c0172125023600b821c80ef005c03b407d802e4b3a03cc01709c901b6132843680c306fc114405f8626066202ac30f057d00162338004809f013c8a5404b8a76113a016c54b040e1cdc9bd401d847e120c03240178bd2005c02a8c49003a005c02a945f0bd2131c1e68163005a12d40d382ed05920db4b27804b17262ec202bcaa70122028202ac05f00aa073c02b405f80c200b400e805518fa005c2f49511025e04a40e7805f25ba58cc12f811f0aee58fc7f24061802e17a400e8055039e06fc0e3806102660e14b19942500da047c2bb8009031e0d8c25183d080db01542f481cf002e4b7435685b880c3005c02a81cf038e17a496e8caf0b71015602a801d00c2005c2f4806d005a015403e8c7d0766005c00e85e90d2e58fc96e8079011a2c7461592db09e22f746f2408d802e015403e801d0d2e17a4b1f818f00f20c1c94b802d18fa01841cd859b034e0a5416482ed03fe) (ReplayFast.packedGroup 6 0x3e044806300a6028c085800e811300240318053014601640548725002e02243348cad0116353c206408981521c945d58cbd00c6003c13082bd02ad018e401805380a601641b080a90e4a018c004814905de020c0cd8c2701da148a031c0530152003c00487250292018c0128fdd197a148c05e86de80c7005c2be81d480a70024054805328be132c291405380b20524054802306420d84392800f002e02240298063039e21bc5d28c2703360984726817f084e0fe40f8406384c201640a480a90046022402986690e4a0d8439596d5001e005c0318fe5069a3a0a031c05906c202a403181d900a60524392853b097e06f42118ccc80c701640a48273002e336c05480232daa0c841b085c506a6003c0e381ab011204b4072873514462b0426d81a3004e04fc09c80632c4e036a043c2c705fd016606c81330152003c00480490376031c65e8413008603bc1c085a50f420164450808702f1036609980a9001e3f7402480d900122b0c0dd80c70ada21bc0218c7d031206040778346826702a40078017133e10c41e38133111d01ae00b806a81b302a4079800f002e104c00481330376031c6ac80431af21eac51080d88267002402486710826031c12d84bf073101ae0358105048e438208fc25900b20682085c0171d05041e1948022818f0a9c011405983121da402c84c48187005c5f640bba8be0eac592801b262a14a2059c01701763f1c12291e48153003c054814480db009439c400f981a003c06380c308260934094816b002e002403681490376008c19380b3020e000c88e807123b601340e188cd239a1dfc1be9494820f003c0b58c0d018e04a4004806d002e008c0dd83270166030c209824d020e3d7c89e810b009a3a7448b8414820f003c0b58c0d018e04a4004806d002e008c0dd83270166052406181071d96070c6b18f50820f153c209824d002e1d343bf878b020e406409c813728fd041e0268e9d1bb20842059c149002e3b8c84590c3201a44040268139020e11bc6b190f280db002406380c30252005c0598ee32116430c880806d022249cc870887121f2132caad8dda80db005c09490c30ada2dbc50390d30f4e063419b8eaf039e01b408f40b3804600240618413002e044408792730166065c193819302661e8409ad319081904ce209801704b6049c60140b38222030c0048413002e0a9c09a80b304b6376c51a40b38186104c0888009054e04d400b80b30266188a09ac56d11720a0c33e413380120a9c0618413026602ce08892730012031c06184130252005c22f864101660f545ee92148267005c3c18009002e10c44cf834f009a096c17d94dd0b5e223a061d6d50045003e6068133001e098402481d1018604d409440c383a2030c09ac5c50045030e27e8b3902b613540a3400f981a002400b800f01e606ec09495cf1006434c5ee91e4801f104c60680090266005c0fa800f1006069c094871d01ee19cc5d581d70c7e030c99481f704a204d20d3c00f1006104c004801703f61c7407b86731756075c31f80c3265207dc8988471034d07ee4018175023a24f403e400f8826002400788f102dd003e00481490826005c38e80f70b2a003c11984bf02122e94065817483eb30340fa87a7140e11320fac4131be605be72a81748267303400b800907de04a409980492b9e35ec8fb41338252051c183813304c22ce42e181f502de35ec00b90fd1eb644ec8eb924b110a01342a780a328fe1c020facc0f0252051c46083db181104ce1838147181e1c4c09480172bf60cec09988c1061643f47ad913b249601342a78fe113b63022099c13326e1034610c824b00aa1e5202ec0d100b904160828fc683e7487411c91708307485472b90dc82bf25f409c8d2482930aa4011413387be05d2051c041004501ee5ee8e6717ba3a74890404198fa010c01281eb065a2ba4a8e81950302043c99186f30de21bd400b8041039e01ec1b8890301660024738815f017a14d429d8609036221d419e83bf07664f742668149030637c2020c18100860764051813301661334215804083e31d8c07241e98006392ca27888c804b00940adc321004503160d984cc804b06e40f4815b004a1bc41818261295e14ec15e8017042a2ba406281f103d209840ad80250de20c0ca578ae9018a32240dd41f1832a12b4ac480bd080907a663e81e1801206ee1568022821b04345a841b9836e008a0d9c3df0736012c4bb844b07c5031600480c482cb195c0048ff482c3002454240f98a16005c0ce93f901f1057e0c982a681f30f7c9be8bf50a164ba40b0849129bd03a633c814d068a03a415c82b5037658ea074c679068a21f404687c105665122011c02302bd02360ef80b68047008c5c0857701f1017e32996e709665932011c0e90e2e194c00b80f90322008c1ef839d16522dd402f838502ca0f241ba86a912da02345c1405f802e06445ba83df0812101404784fd0a1a142c53f8b8303be5b9c02f8b5b21ca1be4046c2eb0599008e0c880f900465b1c59385c306922df438b865316ea06cc5b18a0f1cd206e40468b830cee07845f88b530c7620ccb0f41e181f2008c0c8839b151906e632980231cd2283c0c880f92d8e2c9c058839b16fa29fc0ef814f05d62a345f881b916a506ce0c880f900465b1c049c3530825008e5be8191086610d43298b7b0046)))) (q (q (ReplayFast.packedGroup 6 0x6e4595406180c22cfc0498b3300b6054400b8ac90b46018c18d8a7700462ba403681b7168e08545958613140608bc16891da80c7018459f80931666016c0608151002e168c0128fcd012229dc0088ae923e63bb45a3406181262ccc0ad805b9406016c5a481510182018421a8b3880c3002400b872100ae01760ac86d0808f194c0238ac880b72b2402580c1159205442d18b4700b629dc02e8b3e80b72d1c5988ac9062205442d180170022008c19691f3235a3384168945f1655012e32980478aee003a00ac97323750016002808f079e0f2c004801507b22834aaa8190802b023c1e583cf000a002400a8047029215dc2b7801700c21b740c38b1505c2012cb07805a80c32fec3828555048a09744b980b6808f005c0ce838504ba555452589f9015a063a00ac08f079e002400285770796011c0318015033a02aca15820d00c227e2031ca0d18010056023808f079e00240028577002e0f2c21d8117022a51e410680ab023603ac00a826106c20c8433693dd06ce0ea42aa95e90285001600480ab00c6023c1e780ab03d6028c0238261001215dc00b8005019a06740c381c1065a223a002c08f008e07ac1e783cb2aaa012c00280f11a320a041f88367147e0cb430040b783820b82055c08f0796104ca1583cf0aee0674054c1c1030e0114170408f83ca005c04781bf02ea003c32981531d2e09740e98554813f021c0f6809f099e0472047c08f09a5029604381ec800f15dca2f81ab0f4e073c0958023050607f40038178814302fc57a8d6d0c7a27c204fc3b3010e104c21481c88133598c20f8408811f194c00781be8117021c0df401d879a0072043c00b082501661d982030005007e57b80c9162d0076a1581868037007400c805900363f7463e8009079a04ea00dc3cf003a0064209824d002e002466d83cd081e102428580dd01320e3200cc01d0826093400b83b30aee0f341e780090ade50ac00c8cdb010e023c04c841304b6005c204808b2656007c0b8819909d6180c00d4099802e02641aa82e3110d023e00e83cd003215dc2098017003e344a043c01719b6104c1268087011e2f7479d408f9fbe2f74044d2a11fb1021e8458ee321ce0b8c87040838fba0daa039c32501e501c652f830f0072058c27180f914b1019e2e183490e2619e4039940080cb184c7fa401d8aee0072027ccdb17ba013c8dd401d803a133202ec31b0d561dcc0be401d802212bc263801d13c62adc02e826114ed01760b3871711ae00bc16585c30162517c54482d10c7611a494382c104162fe433080e705ca15fc2fa85a103f10076263801d0072058c1308a030076290c1cd80c504ba296471f8a5f00ba289418784e280bb005c0128325133d00ee0b18433007100762638011002e00ec081801d060e0c3c18d945f00ba0eb45eb807101460024a3c89c11a05017600b80250012267c542809e807730b40ed871700760e5c1d78261167e517c1a485c301622e9c16881210c760c5402e832f064230bc05b8bca80bb005c02e830f17960094311405d967e3ee40129477165a2f2a00ec0110206007400b8071062a028ca3c805d065e0c840bd8bde80bb028c00b8622803b0984a2f8011002e0f341e7800900ba26a400b8cdb04c20d8c1b0801d022e51e4197829d064205ec04c838d024e0d54032888711b201e418e846b1f65007600b8149010e007202ec009079e517c08184c70022005c1d9808f18fa0d3401283e702920a4c6b183ad038a0cbc5118345029a01740294061940629740118163065e0c8412a8a5e80230224b6a807700ce016400b899f00c2096460880830222043c0088371025d0186050800900c1028604496d509a5018603380770112005c4cf96d503d65b2c0dd80c70de2133408889a51a6630c40308261045a52841f1408984c2019c03b8017133e07ac26c841b20d6293c4d44077865a008a033c0a30012018e851802280b3005c0528511080a3f742054045803e104a010c0171db2091479d401f801602e40228a808037168c0b18169028a019c07d400b80b2018c00780170012002c009c06517be195c922400b80b2004c00f800f0ca61d7c401826100c6002c00b95a9114225e406180bb048a072c25e870707863f52009c01f001e194c3af80090362018c005814905de08c4009801b00420a6ca2f92731301016600f800f0ca61d7c0048059127a5484177814880b30164005401f80c6003c00b8009003e223c3118657069d007e007800b00c601dc12c80090376031c32981b106f6047c00f9589017a228203bc0171aa20f1c6ac400b84c2002a02bc32f0045002e0058bdb062e303c18490591786144403b400b97b60284044800f0ca639bc0a3892f0f921e5c0058c0f02ea395402b82ce801702240a3800f0ca639bc050892f0f921e5c06a87cd108e093400b81cd036a16fc307861101521dfc3c582890016084c88e40a9801e184405081470ca639bc49787c90f2e0224054821702dd02a612588cb04910226094808900af02a402b807701fa05d2054c51100ad02260ba8bdb1caa10a49ba81470252033c007871718124164553814f1b1614046014063a93e003a02cce5502f1003e007805902ea03f4011832700b2003c20981751caa03f417a82f70852165c26780cb26ea50ac054810903b20024055816d03f9014e01585a300e9) (q (ReplayFast.packedGroup 6 0xdc2eb81c8800f517c13f8283005a09840008009055a03fc1268039000e013c02c81a50ade336c33e82010efe1e2c1ab801f132e119489881f70af21e7200fcd69003e39fc013405996122bd44f8836f1605013e1d9875f11422c949b183aa800f001c2bb8b06809302fc06f80a715ba2bd458489f103ce31acaa0403795ba028409089f0805b008c0248001005a0a842098ae9002e010466d8dc3040a1e1c3ee8037009e01b436e909f05c1013e0208ae900b100de0168001082601046e182a1002e336c10287850f861e1c3ee80492a3a1bcc5748353022205ac0db8283120601bc0cf806d0dba00dc18f88650ef204941dc4049804600b4027925b000201242098041002e370c66d82050f0e1f74033806d911e0d3c218952900d701ac059406781c2005600a81be80bb46ec44191bc809300b4027800108260104024805989a6006c070909f00b1013e0118009005a00044998283009e104c0208049002e00dc02d8be1152a0904121889102ca188a02dd32319e25a5201bcdc319b608143c387dd006e016c059834f2a52027202dccdb04021e143db82af00b60d5c089405b806e52fc24e8db9030a479a027c4130092067a01cd45f026100b600081e0804f1ea488b400180020a7401140018012008c000802d009e009c5ee8066804f009c00b8cdb00ba00e403d8c671ac6335201cc03910da058a000c02d009e000400b8cdb025a08143c387dd06fe019c4f8805b010d019e03880031e6e04f475f402d809e0ecc00b8cdb000200b402d94bf00e60d9202dc02504c251dc00b81bf001e060c725865703e5013e00b806717ba008c000806719b612bc036802504c20cbca3b807d079a006c02d804f017e177c2bb8273030e2c7c0a5928705062b8a03ec1bf00f604a473d8e4a80db0174052801b030d017602e841280cf019c000802d004a52fc6b183c31445019e00080230766336c096820500c61dfc3c280870016003c008878b0f6e0d4c190865306460d34a3b81b11fca392c89082af28be33e416a8b252402057c8294063876606fa016c3b3013d000600b800100ce0ecc03183b300362102000c01700ce0ecc096827319b608143c387610e9201b40168071082a01a480b8001202901b603383cd19b604b410287870e920ecc027806d0af201f47dd406d80ce0ecc1e6804f003604b418382731d5216ac79984cf1de601b42d3407d9ed236047e8406380c6171a039c12d040a020c3c34071a5c62f32016c12d19b608143bf87910f0e000c7548f3b1d7e3cf41b28f37004204f432b802d11ba136c349816b06a634b44788e251de5019e00b806680db336c10287850f6e1e1c3aa877f0f22000c63a8ea91e763cf477985df0bba341493b8e25290202bc34a81df289234b407487bb05ae195443c4067881e04b466d82050f0e1f7403387bf08120d045118821182d019e20484cf06aa06fa031c5a908ba210a030c6390246023202ec0fd18ce3952014c2251a11009e1308060802b15dc0028017030e2c7c20483e107c60014130805900760b44571802305060e82009c01702d60244013801b00ba005400283d10026098402d8df90aa9004e00b801b000a00242bb83b30826017c0b880130676088c11282690ac60944031401580360ecc00b8009000a15dc0328067002a011447882e100da392a00ac01b0aee00141d98017004a098401494770e0a038c5ee8239002901b600d83b308922f74382806d04c2016a036ccc311e22a040f440678146010c1368253010201fa032ccdb037606842e48d59146a3544589804d028206b2031c1cb1f790176032805d0012009c00d801700c6019c07a80050026008c194813480270474009406780ca017420980671caa10a4083931880cf00240318027003600142bb80650d8a004c00b82748027005c009817280c701742098009004e006c0b5832300c61c0c37a86fd0ba217542eb8f41188215dc033804319c5019e0a480a92c1e3352031c16b00ca01742098009004e006c00b838100c60e142bb814900ce1b141fc850b145612fc1e884290f7a082412c82f880cf052400b847f03b61014267811d0575019600481bb02d6005c04880270012017470d84130036017c031c6410351017e1a7888f0fca10c4311800510e2041202ec0570012005c390805d004d01569ee839b038100f61308046804f009c0078653010e002c00b817502c2083c02a899f03ca134c051803c80ab015c04340278016011c058800f0ca6021c048801702ea009c0a38c0f02520c6c71f80d117863024012937300be300c19092fd00c9009e00580470162003c0b58435012a009c033806300aa19e4435827d03b5019e043802502d605d4002807c80c72f0c21a815480c3104c01dc05b0d26011c4fc941d13c601c401d8073144900ee00d8693002e011c0388a25064a00945a08a850a161c7c01d8a4307264f74447405b8aee27e4014c04702c6170c01c834914be297438985a30052517c50e863b00ce2894012805b13c638fc0ce81b314b1016e113850d14962964309867714121a8a014c16314be168c3898039002e294c31c8067144a009402d805f13c6089c2868a4b2d6e2964309802880bf02449da405b94be168c00d80170642017c5254047802e024c0a88b3300b62cfc030804716922d1c5428717140618340868a7704f6) (ReplayFast.packedGroup 5 0x1e00b801d0002001c0048d43018d001e00f803300020014003800919b608143c387850fba1edc0059565003e25e2005d1bb232644ac90a80412439001e002801f007e336c0038bdd225601340444007800a009c000801f007e336c0198023040a1dfc3c387dd00521d5406383cd10de00b4003800b1d060744190866c805b25a41e180d3232644ac04b81dc80530dac7ec4027800a007c0198001007e336c102877f0f0e1e2c3ee836b2376464c90083832255007e0138bdd003e001401982e90f0a1edc00e80010012031c014824d005a091411c8043127a0122016c00100660ba43bf8bdd018e1e143db87910af2010c49e826d043e0122014cbdd00660ba43c287b70826028c2bc8042804f007c002801d004e00241d980290002031c1d9803300460ba43c38755082607440518363064200b42168bc0804f0014450801f803a000401f84af000a03fc0138bdd003e0984003804f079a38d401b404f849a00040638d4300660ba43bf878b0af2572200fc02317ba000401f80c71a8600cc174877f0f16104c0e883210af2007c02783cd02b9013e7c98fd11f760e0c7d840278766009c014c00b00c5009e1d9801d000200fc0638d43000a008c2098363064200a47418001007e031c1d9841306c6008c190802700533264b298758804f000401f8027018d007e174877f0f4a152c0008fdb1f623e840148f930be2160c05a801e809300048b8910922d6450c020914c808700047ed8f931f763ec47ea80418cae050469c402d805a21246aa402d87860f1c7ea40298a963f6c7d08fd70d363412013c01d1a86008c1518005081e00cc17487870eaa1dfc3d2800107860ef400f92b7109200348b8910913ca110c8a1401f9f263eec7d88fd106d21f647e9401d800200240a440078036021a000c005004600040048007005a002c1d9801b003e0ab42bb80410ade007200fc01700d6223c41e834e803b0004016800b0766006c15680ef003e009c088801d050e38b41f1401d805a002c00d83b3002e000402894950a7600740ca952108ca072c51a4027802e0194311828f00bd007e000802d00160ecc00d82ad05060d5c33e801d047a010c0c4818103de129200ec01700d609442e34007800e00b41308009000209cc00e801f0fe220041008785107e018c02481a5004e0a1c1f185710051009e0008051292a17b420b89051ad2017200fc01d000e00b41308009000203cc65e8577004e525400f8d6d142e105a013c287005207f200fc01d000203cc003802d04c236bc7438a36803b001c016826104e6007c3f88063003a012200fc4af000e00b4130800100120ab407f857708be))) (q (ReplayFast.packedGroup 4 0x1845774003811600b40018029076600c4006801b001200841708005003e013401f8e792a521f543ef878b0e961ea4034805500810036016802901160ecc0188021001a0b84a3a84852bc201041cd8186801b0f34006402d8052011462b80298aee022a006c047030d001e1d98003007e39e401a8029003e031c0dd869d000e497401b852f0b020dcc006846b023200b201dc24d0075008e0d780228093093404e400180021c12023d42b008d010e00090888083000485c403f800242da01bc001218100d600090b48067000486e402d800242f2014c0012185009e0008ede8043000483f401f8002431200ec00121f1003600090ba801700048694007806a035c34d852f113d000600480070002031c6a18148800f005c0028dc3000e000c000800919b608143bf87870f0a1e2c3d287550f6e007400f8ee91e0a3aa479e800b056200842f883cd2a363cdc00680e70cae026c69c8b9f05ae0c64479401f803a0ecc5ee401d800a1024207801d0abe026400080090292031c00380030046007c0df87070202195c007401f832e0014437818b010a0e3c0ec84ed02ee144a00ec0051b86008c0048cdb040a1dfc3c5800b00020524063800717ba52fc0048005081e10244508be9032e36940d880f700f1002e003800300023ba478283831e61) (q (ReplayFast.packedGroup 3 0x405185ad1a62005c20440098016001c00b8009001a010c013804d001e0014019801d0c42009a007c003007a004c00f400b8006001c00b8009001a00f40088019001e006c001801700ea00ac029802f06361874005815b01b5001e07080170012003400389f9000600040518014801b000c02b872100b62a14011400781c227e400180bf095e00f42e18b2100422c7c0588009002e00141a484d3001a001c01c909e801b000c0f180bf0e2601dc0ad8a711c5200342348ae2804315dc0df401f8006005c00e801f00ee2ae42d18166803f000c0248025111d006e0098aa7086a059a006c003017e1c5ca2f81b91632) (ReplayFast.packedGroup 0 0x3007a0014003800b0012012c001800100765692000c003002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38550 : (runProg 6 (evenMask 217) (s38550,get4 s38550 0) p38550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h76 h84 h86 h88 h102 h104 h106 h112 h114 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38550 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3692,(R Z7043 u82 82),(R u1 Z3 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z4955 u76 76),Z7739,(R (R Z886 u20 20) u26 26)⟩,⟨(R u102 Z1969 102),(R Z5769 u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2952 113),Z6519,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3884,(R (R Z7177 u82 82) u83 83),(R u65 Z227 65)⟩,⟨Z1264,(R Z5112 u26 26),Z1264,Z1264⟩,⟨Z2155,(R Z5996 u68 68),Z2155,Z2155⟩,⟨(R u127 Z3152 127),Z6675,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z463,(R (R Z4354 u48 48) u112 112),(R Z7292 u82 82),Z463⟩,⟨Z1496,(R (R Z5375 u86 86) u106 106),Z1496,Z1496⟩,⟨Z2355,Z6135,Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R Z6792 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4730,Z7475,Z702⟩,⟨Z1736,(R (R (R Z5582 u26 26) u48 48) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2706 49),(R Z6278 u83 83),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R Z6909 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,Z7072,(R u65 Z28 65)⟩,⟨Z1048,(R Z4991 u76 76),Z7782,Z1048⟩,⟨Z2019,(R (R Z5834 u48 48) u112 112),Z2019,Z2019⟩,⟨(R Z2990 u26 26),Z6551,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4024 u106 106),(R Z7200 u82 82),(R u102 Z277 102)⟩,⟨Z1324,Z5147,Z1324,Z1324⟩,⟨Z2230,(R Z6026 u68 68),Z2230,Z2230⟩,⟨Z3197,(R (R Z6714 u68 68) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),Z4484,(R Z7344 u83 83),(R u15 Z518 15)⟩,⟨Z1527,(R (R (R Z5414 u48 48) u86 86) u112 112),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6166,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6829 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z721,(R (R (R Z4795 u48 48) u86 86) u112 112),Z7632,Z721⟩,⟨Z1799,Z5615,Z1799,Z1799⟩,⟨Z2766,Z6330,Z2766,Z2766⟩,⟨Z3542,Z6936,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3826,(R Z7117 u92 92),(R u1 Z45 1)⟩,⟨Z1093,(R (R Z5029 u76 76) u106 106),Z7839,Z1093⟩,⟨Z2104,(R (R Z5865 u48 48) u112 112),Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z6587,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4108 u48 48) u76 76) u112 112),(R (R Z7234 u82 82) u92 92),(R u79 Z335 79)⟩,⟨Z1366,(R Z5314 u86 86),Z1366,Z1366⟩,⟨Z2258,Z6063,Z2258,Z2258⟩,⟨Z3217,(R Z6739 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z585,Z4550,Z7412,Z585⟩,⟨Z1553,(R (R Z5495 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u113 Z2537 113),(R Z6195 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z6851 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R Z4861 u106 106),(R Z7658 u92 92),(R u79 Z744 79)⟩,⟨(R u40 Z1829 40),Z5662,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2814 63),Z6436,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3596,(R Z6978 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z156,Z3862,Z7144,Z156⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5054 u76 76),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2139,(R Z5959 u68 68),Z2139,Z2139⟩,⟨(R Z3096 u52 52),Z6625,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u1 Z414 1),Z4188,(R Z7255 u82 82),(R u1 Z414 1)⟩,⟨Z1464,(R Z5346 u86 86),Z1464,Z1464⟩,⟨Z2318,(R Z6103 u82 82),Z2318,Z2318⟩,⟨(R u63 Z3235 63),(R (R Z6760 u68 68) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4676,Z7439,(R u79 Z657 79)⟩,⟨(R u88 Z1646 88),(R (R Z5535 u26 26) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2632 113),(R Z6228 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3418,(R Z6884 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4914 u76 76) u106 106),Z7692,(R u15 Z761 15)⟩,⟨(R u102 Z1900 102),(R (R Z5728 u48 48) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6480 u92 92),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3642,Z7015,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R Z7048 u82 82),(R u1 Z9 1)⟩,⟨Z934,(R (R Z4967 u26 26) u76 76),Z7747,Z934⟩,⟨(R (R u102 Z1973 102) u104 104),(R (R Z5779 u48 48) u112 112),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2958 113),Z6530,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3903,(R (R Z7183 u82 82) u83 83),(R u65 Z238 65)⟩,⟨Z1271,(R (R Z5123 u48 48) u112 112),Z1271,Z1271⟩,⟨Z2192,(R Z6006 u68 68),Z2192,Z2192⟩,⟨(R u127 Z3163 127),Z6684,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4406 u26 26) u48 48) u112 112),(R Z7297 u83 83),(R Z483 u26 26)⟩,⟨Z1502,(R Z5380 u86 86),Z1502,Z1502⟩,⟨(R (R Z2374 u38 38) u48 48),Z6140,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u127 Z3260 127),(R Z6813 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,(R Z4741 u76 76),Z7484,Z708⟩,⟨Z1765,(R (R Z5594 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u113 Z2731 113),(R Z6291 u83 83),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,(R Z6915 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,Z7080,(R u65 Z32 65)⟩,⟨Z1069,(R Z5001 u76 76),Z7792,Z1069⟩,⟨(R Z2027 u104 104),(R Z5844 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,Z6556,Z2998,Z2998⟩⟩,⟨⟨(R u102 Z288 102),Z4042,(R Z7217 u82 82),(R u102 Z288 102)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5156,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2238,Z6031,Z2238,Z2238⟩,⟨Z3201,(R Z6721 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4500 u48 48) u112 112),(R Z7357 u83 83),(R u79 Z551 79)⟩,⟨Z1533,Z5432,Z1533,Z1533⟩,⟨(R u49 Z2512 49),(R (R Z6172 u82 82) u83 83),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R Z3316 u112 112),(R Z6834 u68 68),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4816 u26 26),(R Z7638 u92 92),(R u15 Z728 15)⟩,⟨Z1812,(R Z5636 u106 106),Z1812,Z1812⟩,⟨(R Z2776 u38 38),Z6336,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3559,Z6941,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3830,Z7122,(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1098 u24 24),(R (R Z5036 u76 76) u106 106),Z7848,(R Z1098 u24 24)⟩,⟨Z2109,Z5882,Z2109,Z2109⟩,⟨(R u127 Z3057 127),Z6596,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4134 u26 26),(R Z7239 u82 82),(R u79 Z344 79)⟩,⟨(R Z1390 u92 92),(R (R (R Z5323 u48 48) u86 86) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6072,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3221,(R Z6744 u68 68),Z3221,Z3221⟩⟩,⟨⟨Z590,(R (R Z4576 u48 48) u112 112),Z7422,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5505 u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6202 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3357,(R Z6861 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z7673 u92 92),(R u79 Z748 79)⟩,⟨Z1846,(R Z5688 u106 106),Z1846,Z1846⟩,⟨(R u127 Z2834 127),(R Z6452 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,Z6987,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3868,Z7159,(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5075 u86 86),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2143,(R (R Z5964 u68 68) u82 82),Z2143,Z2143⟩,⟨(R u116 Z3105 116),Z6655,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4263 u86 86),(R Z7267 u82 82),(R u1 Z426 1)⟩,⟨Z1468,(R Z5352 u86 86),Z1468,Z1468⟩,⟨Z2328,Z6111,Z2328,Z2328⟩,⟨(R u63 Z3241 63),(R (R Z6769 u68 68) u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z669,(R (R Z4694 u48 48) u112 112),Z7445,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5541 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R Z6234 u83 83),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3434,Z6891,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4938 u26 26) u76 76) u86 86),Z7700,(R u79 Z786 79)⟩,⟨(R u102 Z1907 102),(R Z5736 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6491 u92 92),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩,⟨Z3651,Z7026,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R (R Z7056 u83 83) u92 92),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R (R Z4976 u26 26) u76 76),Z7758,(R Z938 u20 20)⟩,⟨Z1977,(R Z5818 u106 106),Z1977,Z1977⟩,⟨Z2976,Z6536,Z2976,Z2976⟩⟩,⟨⟨Z261,Z3978,(R (R Z7190 u82 82) u92 92),Z261⟩,⟨Z1280,(R Z5131 u106 106),Z1280,Z1280⟩,⟨Z2214,(R Z6010 u68 68),Z2214,Z2214⟩,⟨Z3175,Z6694,Z3175,Z3175⟩⟩,⟨⟨Z502,Z4422,(R Z7305 u83 83),Z502⟩,⟨Z1509,(R (R Z5397 u86 86) u106 106),Z1509,Z1509⟩,⟨(R u102 Z2394 102),Z6150,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3265 63),(R (R Z6819 u68 68) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z713,(R Z4749 u76 76),(R Z7577 u92 92),Z713⟩,⟨Z1786,Z5598,Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R Z6303 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3517,(R Z6921 u83 83),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3771,(R Z7107 u92 92),(R u1 Z37 1)⟩,⟨(R Z1074 u86 86),(R (R (R Z5008 u48 48) u76 76) u112 112),Z7807,(R Z1074 u86 86)⟩,⟨(R u40 Z2037 40),(R Z5850 u106 106),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z3015 u106 106) u114 114),Z6566,(R (R Z3015 u106 106) u114 114),(R (R Z3015 u106 106) u114 114)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4060 u76 76) u86 86),(R Z7223 u82 82),(R u15 Z308 15)⟩,⟨Z1343,Z5181,Z1343,Z1343⟩,⟨Z2244,(R Z6040 u83 83),Z2244,Z2244⟩,⟨Z3209,(R Z6729 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),Z4522,(R Z7368 u83 83),(R Z562 u76 76)⟩,⟨Z1542,(R (R Z5450 u48 48) u112 112),Z1542,Z1542⟩,⟨(R u49 Z2524 49),(R Z6182 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R Z6839 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4834 u48 48) u112 112),(R Z7643 u92 92),(R u15 Z734 15)⟩,⟨Z1817,(R (R Z5647 u48 48) u112 112),Z1817,Z1817⟩,⟨Z2781,(R Z6402 u92 92),Z2781,Z2781⟩,⟨Z3575,Z6961,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,Z7127,(R u1 Z100 1)⟩,⟨Z1142,(R (R Z5041 u76 76) u106 106),Z1142,Z1142⟩,⟨Z2128,Z5915,Z2128,Z2128⟩,⟨Z3068,Z6608,Z3068,Z3068⟩⟩,⟨⟨(R u40 Z360 40),Z4170,(R Z7244 u82 82),(R u40 Z360 40)⟩,⟨Z1404,(R (R Z5330 u26 26) u86 86),Z1404,Z1404⟩,⟨(R (R Z2293 u76 76) u112 112),Z6082,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3225,(R (R Z6749 u68 68) u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4634 u48 48) u112 112),(R Z7426 u92 92),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5514 u26 26) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6214 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3375,(R Z6872 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4894 u48 48) u112 112),(R Z7678 u92 92),(R u79 Z752 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5698 u48 48) u112 112),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2847 127),(R Z6462 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3619,Z6992,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3876,Z7165,(R u1 Z195 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2147,(R (R Z5984 u68 68) u92 92),Z2147,Z2147⟩,⟨(R u116 Z3114 116),Z6660,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4288 u86 86) u106 106),(R Z7279 u82 82),(R u65 Z441 65)⟩,⟨Z1479,(R Z5361 u86 86),Z1479,Z1479⟩,⟨Z2339,(R Z6123 u92 92),Z2339,Z2339⟩,⟨(R u127 Z3248 127),(R Z6782 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z690,Z4708,Z7452,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5559 u26 26) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2690 116),(R (R Z6248 u83 83) u92 92),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3456,Z6900,Z3456,Z3456⟩⟩,⟨⟨Z811,(R (R Z4942 u76 76) u86 86),Z7723,Z811⟩,⟨(R u102 Z1955 102),(R (R Z5748 u48 48) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2921 49),Z6496,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3666,Z7032,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7066 u83 83),(R u65 Z23 65)⟩,⟨Z1025,(R Z4983 u76 76),Z7764,Z1025⟩,⟨Z1989,Z5827,Z1989,Z1989⟩,⟨Z2986,Z6546,Z2986,Z2986⟩⟩,⟨⟨(R Z271 u38 38),Z3998,(R Z7194 u82 82),(R Z271 u38 38)⟩,⟨Z1286,Z5138,Z1286,Z1286⟩,⟨Z2223,(R Z6016 u68 68),Z2223,Z2223⟩,⟨Z3191,Z6700,Z3191,Z3191⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4456 u48 48) u112 112),(R (R Z7338 u83 83) u92 92),(R (R Z509 u76 76) u106 106)⟩,⟨Z1516,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6155,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z6824 u68 68) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z717,(R Z4787 u86 86),Z7611,Z717⟩,⟨Z1791,Z5605,Z1791,Z1791⟩,⟨Z2750,Z6311,Z2750,Z2750⟩,⟨Z3531,(R Z6930 u83 83),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R Z7112 u92 92),(R u1 Z41 1)⟩,⟨Z1083,(R (R Z5014 u76 76) u106 106),Z7814,Z1083⟩,⟨(R u40 (R Z2053 u38 38) 40),(R (R Z5859 u48 48) u112 112),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨(R u63 Z3024 63),Z6580,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4082 u76 76),(R (R Z7229 u82 82) u92 92),(R u15 Z320 15)⟩,⟨Z1351,(R (R Z5189 u48 48) u112 112),Z1351,Z1351⟩,⟨Z2251,(R Z6054 u92 92),Z2251,Z2251⟩,⟨Z3213,(R Z6735 u68 68),Z3213,Z3213⟩⟩,⟨⟨Z579,(R (R Z4540 u48 48) u112 112),(R Z7391 u83 83),Z579⟩,⟨Z1549,(R (R Z5469 u48 48) u112 112),Z1549,Z1549⟩,⟨(R u113 Z2533 113),(R Z6190 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z6844 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),Z4848,(R Z7648 u92 92),(R u15 Z739 15)⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨(R (R Z2801 u86 86) u114 114),Z6412,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,⟨Z3589,(R Z6971 u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,Z7133,(R u65 Z129 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5047 u48 48) u76 76) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R Z5954 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3092 u52 52),Z6615,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4176 u48 48) u112 112),(R Z7249 u82 82),(R u88 Z382 88)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5340 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2303,Z6094,Z2303,Z2303⟩,⟨Z3229,(R (R Z6754 u68 68) u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z7433 u92 92),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R (R Z5525 u26 26) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6219 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R Z6877 u68 68),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z757 79),Z4903,(R Z7684 u92 92),(R u79 Z757 79)⟩,⟨(R Z1894 u38 38),Z5707,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,(R Z6474 u92 92),Z2855,Z2855⟩,⟨Z3635,Z6999,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3880,Z7172,(R u1 Z213 1)⟩,⟨(R Z1257 u26 26),(R Z5102 u26 26),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2151,(R Z5991 u68 68),Z2151,Z2151⟩,⟨(R u63 Z3128 63),Z6670,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4300 u48 48) u86 86) u112 112),(R Z7285 u82 82),(R u65 Z450 65)⟩,⟨Z1490,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1490,Z1490⟩,⟨Z2345,Z6130,Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z6787 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R (R Z4716 u48 48) u112 112),Z7462,Z694⟩,⟨Z1712,(R (R Z5571 u26 26) u106 106),Z1712,Z1712⟩,⟨(R u116 (R Z2694 u114 114) 116),(R Z6258 u83 83),(R u116 (R Z2694 u114 114) 116),(R u116 (R Z2694 u114 114) 116)⟩,⟨Z3463,(R (R Z6905 u82 82) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R (R Z4948 u48 48) u76 76) u86 86) u112 112),Z7729,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1959 102),(R Z5761 u106 106),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2940 113),Z6511,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3684,(R Z7038 u82 82),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3696,(R Z7044 u82 82),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4962 u48 48) u76 76) u112 112),Z7740,(R Z887 u20 20)⟩,⟨(R u102 Z1970 102),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2953 113),Z6520,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3885,(R (R Z7178 u82 82) u83 83),(R u65 Z232 65)⟩,⟨Z1265,(R Z5114 u26 26),Z1265,Z1265⟩,⟨Z2156,(R Z5998 u68 68),Z2156,Z2156⟩,⟨(R u127 Z3153 127),Z6676,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z472,(R (R Z4356 u48 48) u112 112),(R Z7294 u83 83),Z472⟩,⟨Z1497,(R Z5376 u86 86),Z1497,Z1497⟩,⟨Z2358,Z6136,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R (R Z6806 u68 68) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,(R (R Z4735 u76 76) u86 86),Z7477,Z704⟩,⟨(R Z1737 u38 38),(R (R (R Z5583 u26 26) u48 48) u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6280 u83 83),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,(R Z6911 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3745,Z7074,(R u65 Z29 65)⟩,⟨Z1063,(R (R Z4995 u76 76) u106 106),Z7786,Z1063⟩,⟨Z2022,Z5837,Z2022,Z2022⟩,⟨(R Z2991 u26 26),Z6552,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u102 Z282 102),Z4026,(R Z7201 u82 82),(R u102 Z282 102)⟩,⟨Z1333,(R Z5150 u106 106),Z1333,Z1333⟩,⟨Z2235,(R Z6027 u68 68),Z2235,Z2235⟩,⟨Z3198,(R Z6716 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),Z4494,(R Z7348 u83 83),(R u15 Z519 15)⟩,⟨Z1529,(R Z5415 u86 86),Z1529,Z1529⟩,⟨(R u49 Z2509 49),Z6167,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3295 127),(R Z6830 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z722,(R Z4797 u86 86),(R Z7633 u92 92),Z722⟩,⟨Z1800,(R (R Z5628 u48 48) u112 112),Z1800,Z1800⟩,⟨Z2768,Z6331,Z2768,Z2768⟩,⟨Z3543,Z6937,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,Z7118,(R u65 Z66 65)⟩,⟨Z1094,(R (R (R Z5032 u48 48) u76 76) u112 112),Z7842,Z1094⟩,⟨Z2105,(R (R Z5869 u48 48) u112 112),Z2105,Z2105⟩,⟨(R u127 Z3050 127),Z6588,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4114 u76 76),(R (R Z7236 u82 82) u92 92),(R u79 Z340 79)⟩,⟨Z1383,(R Z5316 u86 86),Z1383,Z1383⟩,⟨Z2262,Z6064,Z2262,Z2262⟩,⟨Z3218,(R Z6740 u68 68),Z3218,Z3218⟩⟩,⟨⟨Z586,(R Z4561 u106 106),Z7413,Z586⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5499 u48 48) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6196 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R Z6854 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4864 u48 48) u112 112),(R Z7659 u92 92),(R u79 Z745 79)⟩,⟨(R u40 Z1831 40),(R (R Z5668 u48 48) u112 112),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2815 63),Z6442,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3602,(R Z6980 u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z159,Z3863,Z7146,Z159⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5055 u76 76),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2140,(R Z5960 u68 68),Z2140,Z2140⟩,⟨(R Z3097 u52 52),Z6627,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4258 u26 26) u86 86),(R Z7256 u82 82),(R u1 Z415 1)⟩,⟨Z1465,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1465,Z1465⟩,⟨Z2319,(R Z6104 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3237 63),(R (R Z6762 u68 68) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4678 u48 48) u112 112),Z7440,(R u79 Z658 79)⟩,⟨(R u88 Z1647 88),(R (R (R Z5538 u26 26) u48 48) u112 112),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2634 113),(R Z6230 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,Z6886,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4917 u48 48) u76 76) u112 112),Z7693,(R u15 Z763 15)⟩,⟨(R u102 Z1901 102),Z5730,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2886 116),(R Z6486 u92 92),(R u116 Z2886 116),(R u116 Z2886 116)⟩,⟨Z3644,Z7022,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3704,(R Z7049 u82 82),(R u1 Z11 1)⟩,⟨Z935,(R (R Z4968 u26 26) u76 76),Z7754,Z935⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5783 u48 48) u112 112),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2961,Z6532,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z239 65),(R Z3911 u86 86),(R (R Z7186 u82 82) u83 83),(R u65 Z239 65)⟩,⟨Z1273,Z5124,Z1273,Z1273⟩,⟨Z2209,(R Z6007 u68 68),Z2209,Z2209⟩,⟨(R u127 Z3164 127),Z6686,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4408 u26 26) u48 48) u112 112),(R Z7298 u83 83),(R Z484 u26 26)⟩,⟨Z1503,(R Z5381 u86 86),Z1503,Z1503⟩,⟨(R u102 Z2382 102),Z6146,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3261 127),(R Z6814 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z709,(R Z4743 u76 76),Z7485,Z709⟩,⟨Z1773,Z5595,Z1773,Z1773⟩,⟨(R u113 Z2732 113),Z6298,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z6916 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,Z7081,(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R Z5002 u76 76),Z7793,(R Z1070 u86 86)⟩,⟨(R Z2028 u104 104),(R (R (R Z5847 u48 48) u106 106) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3004,Z6562,Z3004,Z3004⟩⟩,⟨⟨(R u102 Z291 102),Z4046,(R Z7218 u82 82),(R u102 Z291 102)⟩,⟨(R Z1339 u82 82),(R (R Z5168 u48 48) u112 112),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2240,(R Z6034 u82 82),Z2240,Z2240⟩,⟨Z3202,(R Z6725 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z555 79),Z4506,(R Z7360 u83 83),(R u79 Z555 79)⟩,⟨Z1536,(R (R Z5439 u48 48) u112 112),Z1536,Z1536⟩,⟨(R u49 Z2514 49),(R Z6174 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z6835 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4819 u26 26) u106 106),(R Z7639 u92 92),(R u15 Z730 15)⟩,⟨Z1813,(R Z5637 u106 106),Z1813,Z1813⟩,⟨(R Z2777 u38 38),Z6342,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3560,Z6942,Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z88,Z3832,Z7123,Z88⟩,⟨(R Z1100 u24 24),(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z7851,(R Z1100 u24 24)⟩,⟨Z2121,(R Z5891 u83 83),Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6597,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R Z7240 u82 82),(R u79 Z346 79)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5327 u26 26) u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6078,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3222,(R Z6746 u68 68),Z3222,Z3222⟩⟩,⟨⟨Z618,(R Z4621 u106 106),(R Z7423 u92 92),Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5509 u26 26),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6204 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3359,(R Z6862 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),(R Z4888 u106 106),(R Z7674 u92 92),(R u79 Z749 79)⟩,⟨(R u116 Z1847 116),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u127 Z2837 127),(R Z6454 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,Z6988,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3873,Z7161,(R Z166 u20 20)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5076 u86 86),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2144,(R (R Z5966 u68 68) u83 83),Z2144,Z2144⟩,⟨(R u116 Z3108 116),Z6656,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4266 u86 86),(R Z7270 u82 82),(R u65 Z434 65)⟩,⟨Z1470,(R Z5353 u86 86),Z1470,Z1470⟩,⟨Z2329,Z6118,Z2329,Z2329⟩,⟨(R u63 Z3242 63),(R (R Z6774 u68 68) u83 83),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z671,(R (R Z4696 u48 48) u112 112),Z7448,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5544 u26 26) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 Z2681 116),(R Z6235 u83 83),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3437,Z6895,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4939 u76 76) u86 86),Z7718,(R u79 Z787 79)⟩,⟨Z1911,(R (R Z5739 u48 48) u112 112),Z1911,Z1911⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6492 u92 92),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩,⟨Z3661,Z7027,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z7057 u83 83),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R (R Z4977 u26 26) u76 76),Z7759,(R Z940 u20 20)⟩,⟨(R u40 Z1978 40),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2977,Z6538,Z2977,Z2977⟩⟩,⟨⟨Z264,Z3979,(R Z7191 u82 82),Z264⟩,⟨Z1282,(R (R Z5134 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2217,(R Z6011 u68 68),Z2217,Z2217⟩,⟨Z3177,Z6696,Z3177,Z3177⟩⟩,⟨⟨(R Z506 u76 76),Z4426,(R Z7331 u83 83),(R Z506 u76 76)⟩,⟨Z1510,(R (R Z5398 u86 86) u106 106),Z1510,Z1510⟩,⟨(R (R Z2397 u106 106) u112 112),Z6151,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R (R Z6820 u68 68) u92 92),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z714,(R Z4750 u76 76),Z7595,Z714⟩,⟨Z1787,Z5600,Z1787,Z1787⟩,⟨(R u113 Z2743 113),Z6306,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3521,(R Z6922 u83 83),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R Z7108 u92 92),(R u1 Z38 1)⟩,⟨Z1075,(R Z5009 u76 76),Z7808,Z1075⟩,⟨(R u40 Z2040 40),(R (R Z5853 u48 48) u112 112),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3016 u106 106) u114 114),Z6567,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4070 u76 76),(R Z7226 u82 82),(R u15 Z309 15)⟩,⟨Z1344,(R (R Z5183 u48 48) u112 112),Z1344,Z1344⟩,⟨Z2245,Z6043,Z2245,Z2245⟩,⟨Z3210,(R Z6730 u68 68),Z3210,Z3210⟩⟩,⟨⟨Z567,Z4524,(R Z7383 u83 83),Z567⟩,⟨Z1545,(R (R Z5460 u48 48) u112 112),Z1545,Z1545⟩,⟨(R u113 Z2530 113),(R Z6184 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z6840 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z735 15),Z4836,(R Z7644 u92 92),(R u15 Z735 15)⟩,⟨Z1818,(R (R Z5648 u48 48) u112 112),Z1818,Z1818⟩,⟨(R u102 Z2782 102),(R Z6404 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3581,Z6965,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3848,Z7128,(R u1 Z102 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z5043 u48 48) u76 76) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2130 u106 106),Z5931,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,Z6610,Z3071,Z3071⟩⟩,⟨⟨(R u40 Z366 40),Z4172,(R Z7246 u82 82),(R u40 Z366 40)⟩,⟨Z1413,(R (R (R Z5333 u26 26) u86 86) u106 106),Z1413,Z1413⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6083,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3226,(R (R Z6751 u68 68) u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4636 u48 48) u112 112),(R Z7429 u92 92),(R u15 Z632 15)⟩,⟨Z1606,(R (R (R Z5517 u26 26) u48 48) u112 112),Z1606,Z1606⟩,⟨Z2594,(R Z6215 u82 82),Z2594,Z2594⟩,⟨Z3376,(R Z6873 u68 68),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4898 u48 48) u112 112),(R Z7680 u92 92),(R u79 Z753 79)⟩,⟨Z1871,(R (R Z5702 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6464 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3620,Z6995,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3877,Z7166,(R u1 Z199 1)⟩,⟨Z1235,(R Z5086 u86 86),Z1235,Z1235⟩,⟨Z2148,(R Z5986 u68 68),Z2148,Z2148⟩,⟨(R Z3120 u92 92),Z6666,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4290 u86 86),(R Z7281 u82 82),(R u65 Z446 65)⟩,⟨Z1480,(R Z5362 u86 86),Z1480,Z1480⟩,⟨Z2342,(R Z6124 u92 92),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z6783 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z691,(R (R Z4710 u48 48) u112 112),Z7453,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5562 u26 26) u48 48) u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R Z6250 u83 83),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3458,(R (R Z6901 u82 82) u83 83),Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4944 u76 76) u86 86),Z7725,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1956 102),(R (R Z5749 u48 48) u112 112),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2927 49),Z6502,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3668,Z7033,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7067 u83 83),(R u65 Z24 65)⟩,⟨Z1037,(R (R Z4984 u76 76) u106 106),Z7765,Z1037⟩,⟨Z2003,(R (R Z5828 u48 48) u112 112),Z2003,Z2003⟩,⟨(R Z2987 u26 26),Z6547,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z272 u38 38),Z4002,(R Z7196 u82 82),(R Z272 u38 38)⟩,⟨Z1287,(R Z5141 u106 106),Z1287,Z1287⟩,⟨Z2224,(R Z6022 u68 68),Z2224,Z2224⟩,⟨Z3194,Z6711,Z3194,Z3194⟩⟩,⟨⟨(R Z510 u106 106),Z4462,(R (R Z7339 u83 83) u92 92),(R Z510 u106 106)⟩,⟨Z1520,(R (R (R Z5408 u48 48) u86 86) u112 112),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6156,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z6825 u68 68) u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z718,(R Z4788 u86 86),Z7625,Z718⟩,⟨Z1796,Z5606,Z1796,Z1796⟩,⟨Z2753,Z6312,Z2753,Z2753⟩,⟨Z3536,Z6933,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3816,(R Z7113 u92 92),(R u1 Z42 1)⟩,⟨Z1084,(R Z5015 u76 76),Z7833,Z1084⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),Z5861,(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨(R u63 Z3025 63),Z6582,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4094 u76 76) u106 106),(R (R Z7230 u82 82) u92 92),(R u79 Z328 79)⟩,⟨Z1355,Z5190,Z1355,Z1355⟩,⟨Z2252,(R Z6056 u92 92),Z2252,Z2252⟩,⟨Z3214,(R (R Z6736 u68 68) u92 92),Z3214,Z3214⟩⟩,⟨⟨Z580,Z4542,(R Z7393 u83 83),Z580⟩,⟨(R Z1550 u86 86),(R (R Z5484 u48 48) u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2534 113),(R Z6191 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z6846 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4855 u48 48) u112 112),(R Z7650 u92 92),(R u15 Z741 15)⟩,⟨(R u40 Z1823 40),(R Z5656 u106 106),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2806,Z6430,Z2806,Z2806⟩,⟨Z3591,(R Z6972 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3859,Z7135,(R (R Z139 u68 68) u83 83)⟩,⟨(R u88 Z1159 88),(R (R (R Z5051 u48 48) u76 76) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2135,(R Z5955 u68 68),Z2135,Z2135⟩,⟨(R Z3093 u52 52),Z6616,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u88 Z393 88),Z4178,(R Z7251 u82 82),(R u88 Z393 88)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5341 u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2312,Z6096,Z2312,Z2312⟩,⟨(R u63 Z3232 63),(R (R Z6755 u68 68) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4660 u48 48) u106 106) u112 112),Z7434,(R u79 Z647 79)⟩,⟨Z1629,(R (R (R Z5528 u26 26) u48 48) u112 112),Z1629,Z1629⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6220 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3412,(R Z6879 u68 68),Z3412,Z3412⟩⟩,⟨⟨Z758,(R Z4908 u76 76),(R Z7687 u92 92),Z758⟩,⟨(R Z1896 u38 38),(R (R Z5713 u48 48) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,(R Z6476 u92 92),Z2859,Z2859⟩,⟨Z3637,Z7000,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3881,(R (R Z7173 u82 82) u83 83),(R u65 Z221 65)⟩,⟨(R Z1259 u26 26),(R Z5104 u26 26),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2152,(R Z5992 u68 68),Z2152,Z2152⟩,⟨(R u63 Z3136 63),Z6671,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4306 u86 86),(R Z7286 u82 82),(R u65 Z452 65)⟩,⟨Z1491,(R Z5370 u86 86),Z1491,Z1491⟩,⟨Z2347,Z6131,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z6788 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,(R (R Z4718 u48 48) u112 112),Z7463,Z695⟩,⟨(R Z1733 u38 38),(R (R (R Z5573 u26 26) u48 48) u112 112),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2700,(R Z6262 u83 83),Z2700,Z2700⟩,⟨Z3465,(R Z6906 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4950 u76 76) u86 86),Z7732,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1960 102),(R (R Z5764 u48 48) u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2943 113),Z6512,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3689,(R Z7040 u82 82),Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R Z7045 u82 82),(R u1 Z5 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4964 u76 76),Z7744,(R (R Z888 u20 20) u26 26)⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5773 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2955 113),Z6526,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3886,(R (R Z7179 u82 82) u83 83),(R u65 Z233 65)⟩,⟨Z1267,Z5115,Z1267,Z1267⟩,⟨Z2189,(R Z5999 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6682,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4379 u26 26),(R (R Z7295 u83 83) u92 92),(R Z480 u26 26)⟩,⟨Z1499,(R Z5377 u86 86),Z1499,Z1499⟩,⟨Z2367,Z6138,Z2367,Z2367⟩,⟨(R u127 Z3258 127),(R Z6808 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z705,(R Z4738 u76 76),Z7479,Z705⟩,⟨(R u102 Z1751 102),Z5587,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2719 49),(R Z6286 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,(R Z6912 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,Z7077,(R u65 Z30 65)⟩,⟨Z1064,(R (R (R Z4998 u48 48) u76 76) u112 112),Z7787,Z1064⟩,⟨(R Z2024 u104 104),(R (R (R Z5839 u48 48) u106 106) u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,Z6554,Z2992,Z2992⟩⟩,⟨⟨Z284,(R (R Z4034 u48 48) u112 112),(R (R Z7215 u82 82) u92 92),Z284⟩,⟨(R (R Z1335 u82 82) u92 92),Z5152,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2236,(R Z6028 u68 68),Z2236,Z2236⟩,⟨Z3199,(R (R Z6719 u68 68) u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R Z7351 u83 83),(R u15 Z531 15)⟩,⟨Z1530,(R Z5420 u26 26),Z1530,Z1530⟩,⟨(R u49 Z2510 49),Z6168,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3297 127),(R Z6831 u68 68),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z723,(R Z4798 u86 86),(R Z7634 u92 92),Z723⟩,⟨Z1808,Z5630,Z1808,Z1808⟩,⟨Z2771,Z6334,Z2771,Z2771⟩,⟨Z3553,Z6938,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,Z7119,(R u65 Z68 65)⟩,⟨Z1095,(R Z5034 u76 76),Z7844,Z1095⟩,⟨Z2107,(R (R Z5870 u48 48) u112 112),Z2107,Z2107⟩,⟨(R u127 Z3051 127),Z6594,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4118 u76 76),(R (R Z7237 u82 82) u92 92),(R u79 Z341 79)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5317 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R Z2264 u48 48),Z6066,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3219,(R Z6742 u68 68),Z3219,Z3219⟩⟩,⟨⟨Z587,Z4570,Z7415,Z587⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5503 u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R u113 Z2540 113) u114 114),(R Z6198 u82 82),(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3353,(R Z6855 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4879 u48 48) u112 112),(R Z7662 u92 92),(R u79 Z746 79)⟩,⟨Z1833,Z5671,Z1833,Z1833⟩,⟨(R u63 Z2821 63),Z6446,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3613,(R Z6981 u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3864,Z7151,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5056 u76 76),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2141,(R (R Z5962 u68 68) u82 82),Z2141,Z2141⟩,⟨(R u116 Z3099 116),Z6628,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4259 u26 26) u86 86),(R Z7260 u82 82),(R u1 Z420 1)⟩,⟨Z1466,(R Z5349 u86 86),Z1466,Z1466⟩,⟨Z2326,(R Z6106 u83 83),Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R (R Z6763 u68 68) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4680 u48 48) u112 112),Z7442,(R u79 Z659 79)⟩,⟨(R u88 Z1652 88),(R Z5539 u26 26),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u116 Z2678 116),(R Z6231 u82 82),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3432,(R Z6889 u92 92),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z764 15),(R Z4919 u76 76),Z7695,(R u15 Z764 15)⟩,⟨(R u102 Z1905 102),Z5731,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6488 u92 92),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,⟨Z3645,Z7023,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3706,(R Z7051 u82 82),(R u1 Z12 1)⟩,⟨Z936,(R (R Z4969 u26 26) u76 76),Z7755,Z936⟩,⟨(R u102 Z1975 102),(R (R Z5784 u48 48) u112 112),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2965,Z6534,Z2965,Z2965⟩⟩,⟨⟨Z244,(R (R Z3959 u48 48) u112 112),(R (R Z7187 u82 82) u83 83),Z244⟩,⟨Z1274,Z5125,Z1274,Z1274⟩,⟨Z2210,(R Z6008 u68 68),Z2210,Z2210⟩,⟨(R u127 Z3165 127),Z6687,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4410 u26 26),(R Z7299 u83 83),(R Z485 u26 26)⟩,⟨Z1504,(R (R Z5390 u86 86) u106 106),Z1504,Z1504⟩,⟨(R u102 Z2383 102),Z6147,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3262 127),(R Z6817 u68 68),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z710,(R (R Z4744 u76 76) u106 106),Z7488,Z710⟩,⟨Z1775,Z5596,Z1775,Z1775⟩,⟨(R u113 Z2733 113),Z6299,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3505,(R Z6917 u83 83),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7095 u92 92),Z35⟩,⟨(R Z1071 u86 86),(R Z5004 u76 76),Z7796,(R Z1071 u86 86)⟩,⟨Z2029,(R (R (R Z5848 u48 48) u106 106) u112 112),Z2029,Z2029⟩,⟨(R (R Z3012 u106 106) u114 114),Z6563,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4050 u76 76),(R Z7219 u82 82),(R Z294 u86 86)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R (R Z5174 u48 48) u106 106) u112 112),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2241,(R Z6036 u82 82),Z2241,Z2241⟩,⟨Z3203,(R Z6726 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R Z7361 u83 83),(R u79 Z556 79)⟩,⟨Z1538,Z5440,Z1538,Z1538⟩,⟨(R u49 Z2515 49),(R Z6175 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z6837 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R Z4822 u26 26) u48 48) u112 112),(R Z7641 u92 92),(R u15 Z731 15)⟩,⟨Z1814,(R (R Z5639 u48 48) u112 112),Z1814,Z1814⟩,⟨(R Z2778 u38 38),Z6344,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3561,Z6944,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3842,Z7124,(R u1 Z91 1)⟩,⟨Z1129,(R (R Z5039 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2122,Z5903,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6599,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,Z4146,(R Z7242 u82 82),Z349⟩,⟨Z1400,(R (R Z5328 u26 26) u86 86),Z1400,Z1400⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6079,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3223,(R Z6747 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z621 15),(R Z4624 u106 106),(R Z7424 u92 92),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5510 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6210 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z6869 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4890 u48 48) u112 112),(R Z7676 u92 92),(R u79 Z750 79)⟩,⟨(R u116 Z1852 116),(R Z5691 u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2840 127),(R Z6456 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,Z6990,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3874,Z7162,(R Z167 u20 20)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5081 u86 86) u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2145,(R Z5970 u68 68),Z2145,Z2145⟩,⟨Z3109,Z6658,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z437 65),(R Z4270 u86 86),(R Z7271 u82 82),(R u65 Z437 65)⟩,⟨Z1471,(R (R Z5356 u86 86) u106 106),Z1471,Z1471⟩,⟨Z2330,(R Z6121 u92 92),Z2330,Z2330⟩,⟨(R u63 Z3244 63),(R (R Z6777 u68 68) u83 83),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z688,Z4698,Z7449,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5547 u26 26) u48 48) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R Z6242 u83 83),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3451,Z6896,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4940 u76 76) u86 86),Z7721,(R u79 Z792 79)⟩,⟨Z1913,(R (R Z5743 u48 48) u112 112),Z1913,Z1913⟩,⟨Z2912,Z6494,Z2912,Z2912⟩,⟨Z3663,Z7029,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7058 u83 83),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z4979 u76 76),Z7761,(R Z941 u20 20)⟩,⟨(R u40 Z1980 40),(R Z5822 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2979,Z6539,Z2979,Z2979⟩⟩,⟨⟨(R Z269 u38 38),(R Z3986 u86 86),(R Z7192 u82 82),(R Z269 u38 38)⟩,⟨Z1283,Z5136,Z1283,Z1283⟩,⟨Z2218,(R Z6012 u68 68),Z2218,Z2218⟩,⟨Z3182,Z6698,Z3182,Z3182⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4444 u106 106),(R (R Z7332 u83 83) u92 92),(R (R Z507 u76 76) u106 106)⟩,⟨Z1514,(R (R (R (R Z5399 u48 48) u86 86) u106 106) u112 112),Z1514,Z1514⟩,⟨Z2401,Z6152,Z2401,Z2401⟩,⟨(R u63 Z3268 63),(R (R Z6821 u68 68) u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z715,(R (R Z4764 u48 48) u112 112),Z7596,Z715⟩,⟨Z1788,(R Z5601 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2744 113),Z6307,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3527,(R Z6923 u83 83),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R Z7109 u92 92),(R u1 Z39 1)⟩,⟨Z1081,(R Z5011 u76 76),Z7810,Z1081⟩,⟨(R u40 Z2049 40),(R (R Z5857 u48 48) u112 112),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R (R Z3017 u106 106) u114 114),Z6568,(R (R Z3017 u106 106) u114 114),(R (R Z3017 u106 106) u114 114)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4074 u76 76),(R (R Z7227 u82 82) u92 92),(R u15 Z314 15)⟩,⟨Z1345,(R (R Z5187 u48 48) u112 112),Z1345,Z1345⟩,⟨Z2246,Z6044,Z2246,Z2246⟩,⟨Z3211,(R (R Z6731 u68 68) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z573,Z4534,(R Z7388 u83 83),Z573⟩,⟨(R Z1547 u86 86),Z5462,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2531 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R Z6842 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),Z4838,(R Z7646 u92 92),(R u15 Z737 15)⟩,⟨(R u40 Z1819 40),(R (R Z5649 u48 48) u112 112),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u102 Z2787 102),Z6406,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3582,Z6966,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,Z7131,(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z5044 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z5935,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3075,Z6611,Z3075,Z3075⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4174 u48 48) u112 112),(R Z7247 u82 82),(R u40 Z371 40)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R (R Z5336 u26 26) u48 48) u86 86) u112 112),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2295,Z6084,Z2295,Z2295⟩,⟨Z3227,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z634 15),Z4648,(R Z7430 u92 92),(R u15 Z634 15)⟩,⟨Z1625,(R Z5519 u26 26),Z1625,Z1625⟩,⟨(R u49 Z2607 49),(R Z6216 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3378,(R Z6874 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4899 u48 48) u112 112),(R Z7681 u92 92),(R u79 Z754 79)⟩,⟨(R Z1892 u38 38),(R (R Z5703 u48 48) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6470 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3632,Z6996,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3878,Z7168,(R u1 Z200 1)⟩,⟨Z1247,(R Z5088 u26 26),Z1247,Z1247⟩,⟨Z2149,(R Z5989 u68 68),Z2149,Z2149⟩,⟨Z3124,Z6667,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4294 u86 86),(R Z7282 u82 82),(R u65 Z447 65)⟩,⟨Z1481,(R Z5363 u86 86),Z1481,Z1481⟩,⟨Z2343,Z6126,Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z6784 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z692,(R (R Z4712 u48 48) u112 112),Z7459,Z692⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R (R Z5568 u26 26) u48 48) u106 106) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u84 Z2692 84) 116),(R Z6254 u83 83),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3460,(R Z6902 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4945 u76 76) u86 86) u106 106),Z7726,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1957 102),Z5750,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2930 49),Z6504,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3670,Z7036,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R Z7070 u92 92),(R u65 Z25 65)⟩,⟨Z1038,(R (R (R Z4987 u48 48) u76 76) u112 112),Z7768,Z1038⟩,⟨Z2015,(R (R Z5832 u48 48) u112 112),Z2015,Z2015⟩,⟨(R Z2988 u26 26),Z6548,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z273 u38 38),Z4006,(R Z7197 u82 82),(R Z273 u38 38)⟩,⟨Z1320,(R (R Z5144 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2225,(R Z6023 u68 68),Z2225,Z2225⟩,⟨Z3195,Z6712,Z3195,Z3195⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4466,(R (R Z7341 u83 83) u92 92),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1525 u26 26),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6162,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z719,(R Z4789 u86 86),Z7626,Z719⟩,⟨Z1797,Z5607,Z1797,Z1797⟩,⟨Z2757,Z6326,Z2757,Z2757⟩,⟨Z3538,(R Z6934 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3817,(R Z7114 u92 92),(R u1 Z43 1)⟩,⟨Z1085,(R (R (R Z5017 u48 48) u76 76) u112 112),Z7835,Z1085⟩,⟨Z2083,(R (R Z5863 u48 48) u112 112),Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z6583,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4096 u76 76) u106 106),(R (R Z7232 u82 82) u92 92),(R u79 Z331 79)⟩,⟨Z1356,Z5192,Z1356,Z1356⟩,⟨Z2256,Z6058,Z2256,Z2256⟩,⟨Z3215,(R Z6737 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z581,Z4544,(R Z7397 u83 83),Z581⟩,⟨(R Z1551 u86 86),(R Z5489 u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2535 113),(R Z6192 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R Z6847 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),Z4857,(R Z7651 u92 92),(R u79 Z742 79)⟩,⟨(R u40 Z1825 40),(R (R Z5659 u48 48) u112 112),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u63 Z2808 63),Z6431,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3594,(R Z6973 u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z146,Z3860,Z7136,Z146⟩,⟨Z1171,(R (R (R Z5052 u48 48) u76 76) u112 112),Z1171,Z1171⟩,⟨Z2137,(R Z5956 u68 68),Z2137,Z2137⟩,⟨Z3094,Z6622,Z3094,Z3094⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4182,(R Z7252 u82 82),(R (R Z401 u68 68) u104 104)⟩,⟨Z1447,(R Z5342 u86 86),Z1447,Z1447⟩,⟨Z2314,Z6099,Z2314,Z2314⟩,⟨(R u63 Z3233 63),(R (R Z6756 u68 68) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4664 u106 106),Z7436,(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R Z5531 u26 26),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6226 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3413,(R Z6880 u68 68),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z759 15),(R Z4910 u76 76),Z7688,(R u15 Z759 15)⟩,⟨Z1897,Z5715,Z1897,Z1897⟩,⟨(R u40 Z2862 40),(R Z6478 u92 92),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3639,Z7007,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3882,(R (R Z7175 u82 82) u83 83),(R u65 Z225 65)⟩,⟨(R Z1260 u26 26),(R Z5105 u26 26),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2153,(R Z5994 u68 68),Z2153,Z2153⟩,⟨(R u63 Z3140 63),Z6672,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4310 u86 86),(R Z7288 u82 82),Z455⟩,⟨Z1494,(R Z5371 u86 86),Z1494,Z1494⟩,⟨Z2348,Z6132,Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z6789 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,(R (R Z4720 u48 48) u112 112),Z7466,Z696⟩,⟨(R Z1734 u38 38),(R (R (R Z5577 u26 26) u48 48) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2701 49),(R Z6270 u83 83),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3467,(R Z6907 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4952 u26 26) u76 76),Z7736,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1967 102),Z5766,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2946 113),Z6514,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3690,(R (R Z7041 u82 82) u92 92),Z3690,Z3690⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3701,(R Z7047 u82 82),(R u1 Z8 1)⟩,⟨(R Z889 u26 26),(R (R Z4966 u26 26) u76 76),Z7746,(R Z889 u26 26)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5775 u48 48) u112 112),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2956 113),Z6528,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3895,(R (R Z7180 u82 82) u83 83),(R u65 Z237 65)⟩,⟨Z1268,Z5116,Z1268,Z1268⟩,⟨Z2191,(R Z6000 u68 68),Z2191,Z2191⟩,⟨(R u127 Z3162 127),Z6683,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4402 u26 26),(R Z7296 u83 83),(R Z482 u26 26)⟩,⟨Z1500,(R (R (R Z5378 u48 48) u86 86) u112 112),Z1500,Z1500⟩,⟨(R (R Z2370 u38 38) u48 48),Z6139,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3259 127),(R Z6810 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z707,(R Z4740 u76 76),Z7481,Z707⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5591 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2727 113),(R Z6290 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,(R Z6913 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3749,Z7078,(R u65 Z31 65)⟩,⟨Z1065,(R Z5000 u76 76),Z7789,Z1065⟩,⟨(R Z2025 u104 104),(R (R (R Z5843 u48 48) u106 106) u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2995,Z6555,Z2995,Z2995⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4036 u48 48) u112 112),(R Z7216 u82 82),(R u102 Z286 102)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5153 u48 48) u112 112),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2237,Z6030,Z2237,Z2237⟩,⟨Z3200,(R Z6720 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4498 u48 48) u112 112),(R Z7353 u83 83),(R u79 Z550 79)⟩,⟨Z1532,(R (R (R Z5427 u26 26) u48 48) u112 112),Z1532,Z1532⟩,⟨(R u49 Z2511 49),(R (R Z6170 u82 82) u83 83),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),(R Z6833 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4809 u48 48) u112 112),(R Z7637 u92 92),(R u15 Z726 15)⟩,⟨Z1809,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1809,Z1809⟩,⟨Z2775,Z6335,Z2775,Z2775⟩,⟨Z3557,Z6940,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,Z7120,(R u65 Z70 65)⟩,⟨Z1096,(R Z5035 u76 76),Z7845,Z1096⟩,⟨Z2108,Z5872,Z2108,Z2108⟩,⟨(R u127 Z3056 127),Z6595,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4126 u86 86),(R Z7238 u82 82),(R u79 Z343 79)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5320 u86 86) u106 106),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2276,Z6067,Z2276,Z2276⟩,⟨Z3220,(R Z6743 u68 68),Z3220,Z3220⟩⟩,⟨⟨Z588,(R (R Z4574 u48 48) u112 112),Z7421,Z588⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5504 u48 48) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6200 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3355,(R Z6858 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z747 79),(R Z4884 u106 106),(R Z7665 u92 92),(R u79 Z747 79)⟩,⟨(R u40 Z1836 40),(R (R Z5683 u48 48) u112 112),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2826 63),(R Z6450 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,Z6982,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3866,Z7158,(R Z164 u20 20)⟩,⟨(R u88 Z1218 88),(R (R Z5074 u26 26) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2142,(R (R Z5963 u68 68) u82 82),Z2142,Z2142⟩,⟨Z3100,Z6654,Z3100,Z3100⟩⟩,⟨⟨(R u1 Z423 1),(R Z4262 u86 86),(R Z7263 u82 82),(R u1 Z423 1)⟩,⟨Z1467,(R Z5350 u86 86),Z1467,Z1467⟩,⟨Z2327,Z6110,Z2327,Z2327⟩,⟨(R u63 Z3239 63),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4692,Z7443,(R u79 Z660 79)⟩,⟨(R Z1655 u92 92),(R Z5540 u26 26),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 Z2679 116),(R Z6232 u82 82),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3433,Z6890,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z766 15),(R Z4920 u76 76),Z7696,(R u15 Z766 15)⟩,⟨(R u102 Z1906 102),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u116 Z2896 116),(R Z6490 u92 92),(R u116 Z2896 116),(R u116 Z2896 116)⟩,⟨Z3649,Z7025,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z7052 u82 82),(R u1 Z18 1)⟩,⟨Z937,(R (R (R (R Z4975 u26 26) u48 48) u76 76) u112 112),Z7757,Z937⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R Z5785 u48 48) u112 112),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2966,Z6535,Z2966,Z2966⟩⟩,⟨⟨Z247,(R Z3974 u76 76),(R Z7189 u82 82),Z247⟩,⟨Z1277,Z5127,Z1277,Z1277⟩,⟨Z2212,(R Z6009 u68 68),Z2212,Z2212⟩,⟨(R u127 Z3166 127),Z6688,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z491,(R Z4418 u26 26),(R Z7302 u83 83),Z491⟩,⟨Z1508,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1508,Z1508⟩,⟨Z2384,Z6148,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z711,(R (R (R Z4747 u48 48) u76 76) u112 112),(R Z7567 u92 92),Z711⟩,⟨Z1785,Z5597,Z1785,Z1785⟩,⟨(R u113 Z2738 113),(R Z6302 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R (R Z6920 u83 83) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3769,Z7106,(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R (R Z5005 u76 76) u106 106),Z7804,(R Z1072 u86 86)⟩,⟨(R u40 Z2036 40),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z3013 u114 114),Z6564,(R Z3013 u114 114),(R Z3013 u114 114)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4058 u76 76) u86 86),(R Z7222 u82 82),(R u15 Z302 15)⟩,⟨Z1341,(R (R Z5179 u48 48) u112 112),Z1341,Z1341⟩,⟨Z2242,(R Z6038 u83 83),Z2242,Z2242⟩,⟨Z3208,(R Z6727 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R Z7365 u83 83),(R u79 Z557 79)⟩,⟨Z1539,Z5441,Z1539,Z1539⟩,⟨(R u49 Z2518 49),(R Z6176 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R Z6838 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4827,(R Z7642 u92 92),(R u15 Z732 15)⟩,⟨Z1815,(R (R Z5643 u48 48) u112 112),Z1815,Z1815⟩,⟨(R Z2779 u38 38),Z6346,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3572,Z6945,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3845,Z7126,(R u1 Z92 1)⟩,⟨Z1141,(R (R Z5040 u76 76) u106 106),Z1141,Z1141⟩,⟨Z2125,(R Z5907 u92 92),Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z6600,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z4158,(R Z7243 u82 82),Z353⟩,⟨Z1401,(R (R Z5329 u26 26) u86 86),Z1401,Z1401⟩,⟨(R (R Z2292 u76 76) u106 106),Z6080,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3224,(R (R (R Z6748 u68 68) u82 82) u83 83),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z622 15),Z4632,(R Z7425 u92 92),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5511 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6212 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3373,(R Z6870 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z751 79),Z4893,(R Z7677 u92 92),(R u79 Z751 79)⟩,⟨(R u116 Z1858 116),(R (R Z5694 u48 48) u112 112),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2846 127),(R Z6460 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3618,Z6991,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z7163,Z194⟩,⟨(R u88 Z1228 88),(R Z5083 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2146,(R (R Z5982 u68 68) u92 92),Z2146,Z2146⟩,⟨(R u116 Z3111 116),Z6659,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4286 u86 86) u106 106),(R Z7278 u82 82),(R u65 Z440 65)⟩,⟨Z1478,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1478,Z1478⟩,⟨Z2338,(R Z6122 u92 92),Z2338,Z2338⟩,⟨(R u63 Z3247 63),(R (R Z6781 u68 68) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,Z4706,Z7451,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5550 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z6246 u83 83) u92 92),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3452,Z6899,Z3452,Z3452⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4941 u76 76) u86 86),Z7722,(R (R Z810 u76 76) u112 112)⟩,⟨Z1923,(R (R Z5747 u48 48) u112 112),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6495,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3665,Z7030,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7063 u83 83),(R u65 Z22 65)⟩,⟨Z1023,(R Z4981 u76 76),Z7762,Z1023⟩,⟨(R u40 Z1983 40),(R (R Z5824 u48 48) u112 112),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2982,Z6540,Z2982,Z2982⟩⟩,⟨⟨(R Z270 u38 38),(R Z3994 u26 26),(R Z7193 u82 82),(R Z270 u38 38)⟩,⟨Z1285,Z5137,Z1285,Z1285⟩,⟨Z2219,(R Z6015 u68 68),Z2219,Z2219⟩,⟨Z3188,Z6699,Z3188,Z3188⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4454 u48 48) u112 112),(R (R Z7333 u83 83) u92 92),(R (R Z508 u76 76) u106 106)⟩,⟨Z1515,(R (R Z5401 u86 86) u106 106),Z1515,Z1515⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6154,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3269 63),(R (R Z6823 u68 68) u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z716,(R (R Z4785 u26 26) u86 86),Z7604,Z716⟩,⟨Z1789,(R (R Z5604 u48 48) u112 112),Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z6310,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3528,(R Z6927 u83 83),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R Z7110 u92 92),(R u1 Z40 1)⟩,⟨Z1082,(R Z5013 u76 76),Z7811,Z1082⟩,⟨(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R Z5858 u48 48) u112 112),(R (R u40 (R Z2052 u38 38) 40) u48 48),(R (R u40 (R Z2052 u38 38) 40) u48 48)⟩,⟨Z3018,Z6570,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z317 15),(R Z4078 u76 76),(R (R Z7228 u82 82) u92 92),(R u15 Z317 15)⟩,⟨Z1349,(R (R Z5188 u48 48) u112 112),Z1349,Z1349⟩,⟨Z2250,Z6050,Z2250,Z2250⟩,⟨Z3212,(R Z6733 u68 68),Z3212,Z3212⟩⟩,⟨⟨Z577,(R (R Z4538 u48 48) u112 112),(R Z7390 u83 83),Z577⟩,⟨(R Z1548 u86 86),Z5465,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2532 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z6843 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4845 u48 48) u112 112),(R Z7647 u92 92),(R u15 Z738 15)⟩,⟨Z1820,Z5650,Z1820,Z1820⟩,⟨(R u102 Z2793 102),Z6410,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3585,Z6970,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,Z7132,(R u65 Z127 65)⟩,⟨(R Z1154 u24 24),(R Z5046 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z5939,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,Z6612,Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4175 u48 48) u112 112),(R Z7248 u82 82),(R Z374 u24 24)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5339 u26 26) u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2300,Z6088,Z2300,Z2300⟩,⟨Z3228,(R (R Z6753 u68 68) u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z645 79),(R Z4652 u106 106),(R Z7432 u92 92),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),(R Z5521 u26 26),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6218 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3380,(R Z6876 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4900 u48 48) u112 112),(R Z7683 u92 92),(R u79 Z755 79)⟩,⟨(R Z1893 u38 38),(R (R Z5704 u48 48) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6472 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3633,Z6997,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3879,Z7169,(R u1 Z201 1)⟩,⟨(R Z1256 u26 26),(R (R Z5098 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2150,(R Z5990 u68 68),Z2150,Z2150⟩,⟨(R u63 Z3127 63),Z6668,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4298 u48 48) u86 86) u112 112),(R Z7283 u82 82),(R u65 Z449 65)⟩,⟨Z1482,(R (R Z5366 u86 86) u106 106),Z1482,Z1482⟩,⟨Z2344,Z6127,Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z6785 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,(R (R Z4714 u48 48) u112 112),Z7460,Z693⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5569 u26 26) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u84 Z2693 84) 116),(R Z6256 u83 83),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3462,(R Z6904 u82 82),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4946 u76 76) u86 86),Z7728,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1958 102),Z5751,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2932 49),Z6510,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3680,(R (R Z7037 u82 82) u83 83),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,Z7071,(R u65 Z26 65)⟩,⟨Z1046,(R Z4988 u76 76),Z7775,Z1046⟩,⟨Z2016,(R (R Z5833 u48 48) u112 112),Z2016,Z2016⟩,⟨(R Z2989 u26 26),Z6550,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z275,Z4008,(R Z7198 u82 82),Z275⟩,⟨Z1321,Z5146,Z1321,Z1321⟩,⟨Z2229,(R Z6024 u68 68),Z2229,Z2229⟩,⟨Z3196,(R Z6713 u68 68),Z3196,Z3196⟩⟩,⟨⟨Z512,Z4470,(R (R Z7342 u83 83) u92 92),Z512⟩,⟨(R Z1526 u26 26),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6164,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z720,(R Z4791 u86 86),Z7629,Z720⟩,⟨Z1798,(R (R Z5613 u48 48) u112 112),Z1798,Z1798⟩,⟨Z2762,Z6328,Z2762,Z2762⟩,⟨Z3540,Z6935,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7116 u92 92),(R u1 Z44 1)⟩,⟨Z1086,(R Z5019 u76 76),Z7836,Z1086⟩,⟨Z2084,(R (R Z5864 u48 48) u112 112),Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z6584,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4106 u48 48) u76 76) u112 112),(R (R Z7233 u82 82) u92 92),(R u79 Z334 79)⟩,⟨Z1364,(R (R Z5313 u26 26) u86 86),Z1364,Z1364⟩,⟨Z2257,Z6062,Z2257,Z2257⟩,⟨Z3216,(R Z6738 u68 68),Z3216,Z3216⟩⟩,⟨⟨Z582,Z4546,(R Z7411 u92 92),Z582⟩,⟨(R Z1552 u86 86),(R (R (R Z5490 u48 48) u106 106) u112 112),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2536 113),(R Z6194 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R Z6850 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),Z4858,(R Z7655 u92 92),(R u79 Z743 79)⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u63 Z2811 63),Z6434,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3595,(R Z6977 u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z150,Z3861,Z7140,Z150⟩,⟨(R Z1181 u83 83),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2138,(R Z5958 u68 68),Z2138,Z2138⟩,⟨(R Z3095 u52 52),Z6624,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z406,Z4186,(R Z7253 u82 82),Z406⟩,⟨Z1452,(R (R Z5345 u86 86) u106 106),Z1452,Z1452⟩,⟨Z2317,(R Z6102 u82 82),Z2317,Z2317⟩,⟨(R u63 Z3234 63),(R (R Z6759 u68 68) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4666 u106 106),Z7438,(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R Z5532 u26 26),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6227 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3417,(R Z6883 u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z760 15),(R Z4911 u76 76),Z7691,(R u15 Z760 15)⟩,⟨(R u102 Z1899 102),Z5716,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u40 Z2873 40),(R Z6479 u92 92),(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3641,Z7008,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3883,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u65 Z226 65)⟩,⟨Z1262,(R (R (R Z5111 u26 26) u48 48) u112 112),Z1262,Z1262⟩,⟨Z2154,(R Z5995 u68 68),Z2154,Z2154⟩,⟨(R u127 Z3151 127),Z6674,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z4344 u106 106),(R Z7289 u82 82),Z459⟩,⟨Z1495,(R Z5372 u86 86),Z1495,Z1495⟩,⟨Z2354,Z6134,Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R Z6791 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,Z4726,Z7467,Z697⟩,⟨(R Z1735 u38 38),(R (R (R Z5581 u26 26) u48 48) u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6274 u83 83),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3488,(R Z6908 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z4953 u76 76),Z7737,(R (R Z885 u20 20) u26 26)⟩,⟨(R u102 Z1968 102),(R Z5768 u106 106),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2947 113),Z6518,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3691,(R Z7042 u82 82),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38550 ok38550)
