import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s28838 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 6789167521225479897124) (lf 155653)) (node (lf 1368227) (lf 7379535378184181071888) (lf 1368227) (lf 1368227)) (node (lf 56630687883271) (lf 9150566947541339553850) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 738667307118723080) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3359103) (lf 9002776811174164250662) (lf 13624254603)) (node (lf 11745452175) (lf 7527172385566955733016) (lf 11745452175) (lf 11745452175)) (node (lf 44535388921869) (lf 122604941836296) (lf 44535388921869) (lf 44535388921869)) (node (lf 16443662515) (lf 97862440861704) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 981891931620196380) (lf 945853785262669874) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 900805695703154716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832787653) (lf 122609640030228) (lf 14832787653) (lf 14832787653)) (node (lf 1130536563082215610) (lf 8117306059743079727116) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 18143888187405) (lf 119857706909760) (lf 107759119499332) (lf 18143888187405)) (node (lf 35738222026781) (lf 1117010363385823276) (lf 35738222026781) (lf 35738222026781)) (node (lf 6241869853) (lf 122607492595762) (lf 6241869853) (lf 6241869853)) (node (lf 3326229) (lf 891802890870751252) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3424599) (lf 6936804524210208047140) (lf 1597587)) (node (lf 6912532487) (lf 8043699229632225706000) (lf 6912532487) (lf 6912532487)) (node (lf 1646665) (lf 136347764326464) (lf 1646665) (lf 1646665)) (node (lf 1958123) (lf 97859890479112) (lf 1958123) (lf 1958123))) (node (node (lf 81000833945388945089052676) (lf 918823943845543952) (lf 91265371340838) (lf 81000833945388945089052676)) (node (lf 92487031319406406267060242) (lf 927825094444171288) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 13758931085) (lf 122608700391432) (lf 13758931085) (lf 13758931085)) (node (lf 136905641205941) (lf 103361072824328) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3691175955) (lf 117660831105068) (lf 909828285167910968) (lf 3691175955)) (node (lf 66524279136309) (lf 95661806960684) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 882810541331480612) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105583) (lf 7748398199865981878284) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489084556) (lf 109959484866595) (lf 134148204068952) (lf 990879889489084556)) (node (lf 68723570810909) (lf 7896026217641687826484) (lf 68723570810909) (lf 68723570810909)) (node (lf 8657805401) (lf 1004411581171810364) (lf 8657805401) (lf 8657805401)) (node (lf 3260709) (lf 93465468026900) (lf 3260709) (lf 3260709)))) (node (node (node (lf 107763146522757) (lf 3539297) (lf 9002857874867945439268) (lf 107763146522757)) (node (lf 3825508361) (lf 9150287705672744402968) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 8855419050058031251528) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 882795691481792520) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 837759151089598488) (lf 846770194340085802) (lf 3154255887)) (node (lf 64325255864371) (lf 963856087935975452) (lf 64325255864371) (lf 64325255864371)) (node (lf 999912930287337614) (lf 1004392886252634124) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577650871) (lf 6979977224) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619751945) (lf 878304193998700596) (lf 882808888037507132) (lf 18143619751945)) (node (lf 8120639513) (lf 100063880069164) (lf 8120639513) (lf 8120639513)) (node (lf 48934106505241) (lf 1098983323445657636) (lf 48934106505241) (lf 48934106505241)) (node (lf 8658034801) (lf 9002839847275296391180) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564833) (lf 1117010368419266646) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 7896125296833490157620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892581) (lf 122608700686404) (lf 1892581) (lf 1892581)) (node (lf 3227955) (lf 891816085010481172) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1677795335) (lf 3309941) (lf 990882084149657636) (lf 1677795335)) (node (lf 1053937981793255562) (lf 7379508360984463310872) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 99740291233316286277107722) (lf 1080976069077368908) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200723048) (lf 1098969576328445960) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 44531361898505) (lf 107212585271320) (lf 7748461271151486107698) (lf 44531361898505)) (node (lf 134702591025331) (lf 7600896313666168111132) (lf 134702591025331) (lf 134702591025331)) (node (lf 7583965257) (lf 105012756545548) (lf 7583965257) (lf 7583965257)) (node (lf 140754200477940) (lf 891789696731086860) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3959660571) (lf 1116999922186387510) (lf 1098981670956695612) (lf 3959660571)) (node (lf 103916399648923) (lf 927851479636181036) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388745191374874) (lf 105014501376038) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3424519) (lf 891789697939456012) (lf 3424519) (lf 3424519))) (node (node (lf 270365) (lf 7526974222785304559632) (lf 270365) (lf 270365)) (node (lf 97926681079912863791333380) (lf 8043681236124437119030) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 122609640030288) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 134148203872276) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 8117333094534983532580) (lf 1106053)) (node (lf 3557138469) (lf 927820693310537744) (lf 3557138469) (lf 3557138469)) (node (lf 98531217821732469624815622) (lf 981894675969933376) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 828739301008310280) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624369291) (lf 117658683621443) (lf 6936804525309719674918) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 8855337958876459368472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132727140421) (lf 105014500835336) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846315699) (lf 882806686598234120) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 107212853706780) (lf 7231970454783723536440) (lf 15944596496403)) (node (lf 101717107859607) (lf 8855355975473992138780) (lf 101717107859607) (lf 101717107859607)) (node (lf 134155184259268) (lf 12818645012) (lf 134155184259268) (lf 134155184259268)) (node (lf 14020102025499227619388) (lf 6936723446222775697420) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 51131384569869) (lf 136352529055808) (lf 108857557385286) (lf 51131384569869)) (node (lf 68723570860085) (lf 136347764326444) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241755165) (lf 1099000916571226162) (lf 6241755165) (lf 6241755165)) (node (lf 3522841) (lf 90165859352596) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3277145) (lf 7748461263454904713252) (lf 1409359877)) (node (lf 127005338427527) (lf 7896134284241535614992) (lf 127005338427527) (lf 127005338427527)) (node (lf 40136939708425) (lf 8855355999663247949896) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 108856348934152) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 981891930814890000) (lf 990883184466690086) (lf 112709673787531)) (node (lf 102816485367955) (lf 9150566928849641881624) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523139655) (lf 12818448392) (lf 44535523139655) (lf 44535523139655)) (node (lf 8121147507) (lf 107757508788232) (lf 8121147507) (lf 8121147507))) (node (node (lf 10268893319) (lf 10939760684) (lf 101162049732664) (lf 10268893319)) (node (lf 3825655833) (lf 95665833492524) (lf 3825655833) (lf 3825655833)) (node (lf 12618104419557713690646) (lf 909832139095752740) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2056431) (lf 6789203536828359393292) (lf 2056431) (lf 2056431))) (node (node (lf 990895282853224588) (lf 927853684363739212) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12685099188) (lf 900818886352961588) (lf 12685099188) (lf 12685099188)) (node (lf 1585337443753328720) (lf 122608163684412) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3162411) (lf 891810587452260372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3342691) (lf 882795693897973796) (lf 2617368583)) (node (lf 1333096278577676296) (lf 819738698689380376) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 57730333745161) (lf 1080973870054113352) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449731119) (lf 90165859352584) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 900827138058944536) (lf 7305793452179133595690) (lf 5301723143)) (node (lf 29140480991253) (lf 85770228826140) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465229) (lf 1004400582834143244) (lf 5436465229) (lf 5436465229)) (node (lf 66528306077785) (lf 1098993765584617480) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846089) (lf 963877534721294388) (lf 891816086218522684) (lf 48932092846089)) (node (lf 136901614280857) (lf 927843783054671916) (lf 136901614280857) (lf 136901614280857)) (node (lf 8120901657) (lf 1004400584578973734) (lf 8120901657) (lf 8120901657)) (node (lf 8657969217) (lf 7748479264659274694668) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 684626311150501904) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705568800) (lf 8855364995867386429492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876131) (lf 1004418178912763974) (lf 1876131) (lf 1876131)) (node (lf 3424567) (lf 1098981670956531732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899086345) (lf 3424633) (lf 90166933520420) (lf 4899086345)) (node (lf 24741897609229) (lf 9150395792063801491480) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 9150548944137946316878) (lf 129207314784459) (lf 129207314784459)) (node (lf 1657395039200673872) (lf 882798990016725000) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10035389081661512728588) (lf 819744752848519196) (lf 8117414167024857743410) (lf 10035389081661512728588)) (node (lf 103916265447589) (lf 900805692213428252) (lf 103916265447589) (lf 103916265447589)) (node (lf 101553901283135817486237712) (lf 105014366601236) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140754200477880) (lf 76972793430028) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10537361555) (lf 918841538850160698) (lf 990895279094595644) (lf 10537361555)) (node (lf 138001394393243) (lf 1117002666804314156) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439131) (lf 860288695306485802) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522827) (lf 909804097522712588) (lf 3522827) (lf 3522827))) (node (node (lf 4362346513) (lf 79169132527632) (lf 4362346513) (lf 4362346513)) (node (lf 125907840344261) (lf 900822184887844922) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 14966128720) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 120953259130900) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 7231925407792333471780) (lf 1597573)) (node (lf 98967120789636) (lf 7600959357463881646096) (lf 98967120789636) (lf 98967120789636)) (node (lf 127008023060679) (lf 927853678659469376) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121032805) (lf 76971182751752) (lf 8121032805) (lf 8121032805))) (node (node (lf 15944059559947) (lf 783715955024183312) (lf 828753597881057318) (lf 15944059559947)) (node (lf 16107552912) (lf 7896125281440327368728) (lf 16107552912) (lf 16107552912)) (node (lf 12249052440094493458444) (lf 105015306240008) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 68727597867109) (lf 101162049536008) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10182836929063844724740) (lf 102265520603180) (lf 846777890921480248) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 8043708243428550230044) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134155184259268) (lf 1004393987374891044) (lf 134155184259268) (lf 134155184259268)) (node (lf 1056887) (lf 747674509326467084) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186381) (lf 918844288233209928) (lf 108858631192646) (lf 103914386186381)) (node (lf 35738221977645) (lf 9150395804158429397038) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832853149) (lf 1004411580903374904) (lf 14832853149) (lf 14832853149)) (node (lf 3522845) (lf 846767993437601812) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 9002839860469435924516) (lf 2483134469)) (node (lf 1035927981061849222) (lf 9150548910053085855760) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 8043708267617806041160) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175161549) (lf 120952453234696) (lf 16175161549) (lf 16175161549))) (node (node (lf 112710479126669) (lf 878287699444989976) (lf 6936804527508742930474) (lf 112710479126669)) (node (lf 8929061901273753084066) (lf 783712100156801052) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 61028197556295) (lf 14965997576) (lf 61028197556295) (lf 61028197556295)) (node (lf 16712130803) (lf 108857020432392) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429642899) (lf 900815593925050414) (lf 990893080071340088) (lf 14429642899)) (node (lf 35737953542169) (lf 900818886352863276) (lf 35737953542169) (lf 35737953542169)) (node (lf 999917328870719638) (lf 945860936114782244) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023647) (lf 801717706465624076) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 1080976071694614604) (lf 221207) (lf 221207)) (node (lf 12685050012) (lf 7527172400960118521908) (lf 12685050012) (lf 12685050012)) (node (lf 1585337443484827680) (lf 1099000917242314812) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3391789) (lf 97863514603540) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79187223900077411688054791) (lf 3408241) (lf 891802893152731172) (lf 79187223900077411688054791)) (node (lf 32438747504683) (lf 918817891967926296) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490503876) (lf 927853681746493516) (lf 13490503876) (lf 13490503876)) (node (lf 16175194287) (lf 765703198936973320) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 963859940656201752) (lf 909820590197129258) (lf 11745239183)) (node (lf 64325255864357) (lf 7527082315773431414812) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523123217) (lf 1004406080392364044) (lf 44535523123217) (lf 44535523123217)) (node (lf 66527500640313) (lf 134148204068872) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107194376) (lf 107214464319540) (lf 7748542341442337062972) (lf 84628054252200188107194376)) (node (lf 136351858475160) (lf 109955995140140) (lf 136351858475160) (lf 136351858475160)) (node (lf 51133398278219) (lf 882810541465698342) (lf 51133398278219) (lf 51133398278219)) (node (lf 3162371) (lf 9002857861673805905932) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 7600743184681767469072) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 9150666023434607001652) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 122608834904134) (lf 1892515) (lf 1892515)) (node (lf 3473723) (lf 945863679390810132) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1812045835) (lf 3187075) (lf 1098968476817358884) (lf 1812045835)) (node (lf 1351112876580225036) (lf 9150404799263056248856) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 8634058124478226456770) (lf 1117010363654537302) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7852679251) (lf 93464394285064) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715085) (lf 900827138327379996) (lf 7748515314347014651954) (lf 10805715085)) (node (lf 846777897163571364) (lf 1116978477548437532) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 12470512451469747699730) (lf 122606955347988) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615675) (lf 6789140486433576091660) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627475) (lf 1116999922454822970) (lf 891820484265033796) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 981896874993221676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 1004423674591936554) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375377) (lf 945832894541742092) (lf 3375377) (lf 3375377))) (node (node (lf 10805813393) (lf 79173159059472) (lf 10805813393) (lf 10805813393)) (node (lf 13758931077) (lf 1116994970222854202) (lf 13758931077) (lf 13758931077)) (node (lf 1876165) (lf 122609640210514) (lf 1876165) (lf 1876165)) (node (lf 3162439) (lf 6789149506826970382372) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 7748434241857140441124) (lf 1204363)) (node (lf 1026919682161262724) (lf 9150485859658302554128) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7896134315035445444742) (lf 981897974504865856) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121032777) (lf 1098955282677071880) (lf 8121032777) (lf 8121032777))) (node (node (lf 24740957921293) (lf 107212047908880) (lf 8117414160427787976742) (lf 24740957921293)) (node (lf 30240126951443) (lf 918817895189413912) (lf 30240126951443) (lf 30240126951443)) (node (lf 121509793849485) (lf 103358321360904) (lf 121509793849485) (lf 121509793849485)) (node (lf 13724936103172250566708) (lf 909830483788398600) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1677910035) (lf 13086752812) (lf 882806687403638840) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 9150566931048665137180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426915254355) (lf 860288694903832612) (lf 65426915254355) (lf 65426915254355)) (node (lf 974959) (lf 9002758782482003574796) (lf 974959) (lf 974959))) (node (node (lf 121506840682637) (lf 963880284506996808) (lf 134148203937872) (lf 121506840682637)) (node (lf 68723839311917) (lf 900815591307804718) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827035) (lf 105015709204536) (lf 1827035) (lf 1827035)) (node (lf 3473695) (lf 828755793682972692) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 846766895268331556) (lf 4630814725)) (node (lf 7046750245) (lf 7379400274593406222360) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874309) (lf 8043744296414825070664) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957100675276) (lf 765702099425329160) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 918820095555379338) (lf 878297595049787416) (lf 9002839863767970807850) (lf 918820095555379338)) (node (lf 1482805) (lf 85766202294300) (lf 1482805) (lf 1482805)) (node (lf 12322920481182758518798) (lf 134148203733000) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577880279) (lf 108858631045128) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 981880387217866798) (lf 882808886426894396) (lf 1253401)) (node (lf 66524279119897) (lf 98964368425004) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973401673) (lf 990896932388569124) (lf 5973401673) (lf 5973401673)) (node (lf 8658067577) (lf 7453313345080875483148) (lf 8658067577) (lf 8658067577))) (node (node (lf 10551816850932691550222) (lf 1117005970372755534) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 516143) (lf 8855337974269622157364) (lf 516143) (lf 516143)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 3408175) (lf 101160975794196) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 909817291662245924) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 1116976278525018136) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033081294923) (lf 963882478765523020) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911023) (lf 91264834125832) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 1116976278524944408) (lf 93465468403754) (lf 11745222791)) (node (lf 64325524299797) (lf 7527091322972686172188) (lf 64325524299797) (lf 64325524299797)) (node (lf 5436448841) (lf 1004418175020449804) (lf 5436448841) (lf 5436448841)) (node (lf 113643749955258445145505848) (lf 801717702841499660) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12349284502) (lf 900827140072210486) (lf 945859281344397372) (lf 12349284502)) (node (lf 32439015923739) (lf 119852807749676) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 122606687223846) (lf 67626072694859) (lf 67626072694859)) (node (lf 3260675) (lf 7748515293456293724172) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 702640709660016656) (lf 1318945) (lf 1318945)) (node (lf 1728707) (lf 900819985864589366) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1004423676739420234) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 1098989367538040852) (lf 3408193) (lf 3408193)))) (node (node (node (lf 80396297311661228071944203) (lf 3416479) (lf 7453250308979743342630) (lf 80396297311661228071944203)) (node (lf 61026049810471) (lf 900803493190172696) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634058124478159274122) (lf 122609640030271) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 882803388063301640) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570207763) (lf 918841536836894748) (lf 7748524321546269409330) (lf 5570207763)) (node (lf 1098981675520925860) (lf 7896107269240841109532) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430134419) (lf 122608700391444) (lf 14430134419) (lf 14430134419)) (node (lf 16846315707) (lf 7453223273088327909388) (lf 16846315707) (lf 16846315707))) (node (node (lf 1286173) (lf 113260637044800) (lf 8117477227315245695044) (lf 1286173)) (node (lf 9224227823600260169882) (lf 963883575726948396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 1004406082942500914) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 747687700647411732) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 9150395787665754980368) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 900822188377571386) (lf 47834058006599) (lf 47834058006599)) (node (lf 15369543845) (lf 134155384815704) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 747687704002871332) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155655) (lf 3391821) (lf 6936741473815424745508) (lf 155655)) (node (lf 1400995) (lf 837748703850086416) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768226848834) (lf 918844280247222336) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 747674506507681800) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3383707) (lf 6789203551122010554406) (lf 11476787339)) (node (lf 16040452267) (lf 7600959361861928157208) (lf 16040452267) (lf 16040452267)) (node (lf 51132458688581) (lf 14965440520) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880275) (lf 97863514603528) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 1080953531236483100) (lf 97863514914866) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 7600977378459460927516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443482323) (lf 12818513940) (lf 16443482323) (lf 16443482323)) (node (lf 68727732084797) (lf 738667311682322444) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 33537050976269) (lf 119859854393408) (lf 1098986069003206724) (lf 33537050976269)) (node (lf 68723839311931) (lf 117656066375724) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605901) (lf 1004423675128807474) (lf 68725718605901) (lf 68725718605901)) (node (lf 3375385) (lf 909817289648668692) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7231952429390097743908) (lf 7158066364012550996100)) (node (lf 56628003266567) (lf 8855355968876922372112) (lf 56628003266567) (lf 56628003266567)) (node (lf 44535120453701) (lf 7600977402648716738632) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056427) (lf 101158828015624) (lf 2056427) (lf 2056427))) (node (node (lf 81000834017446539126980612) (lf 927831143100301328) (lf 990883183661285414) (lf 81000834017446539126980612)) (node (lf 102816619602099) (lf 8043744270026546003992) (lf 102816619602099) (lf 102816619602099)) (node (lf 14832738445) (lf 108864469516296) (lf 14832738445) (lf 14832738445)) (node (lf 16712114357) (lf 1098981670956531720) (lf 16712114357) (lf 16712114357))) (node (node (lf 5838659591) (lf 119857706909740) (lf 909828285704781880) (lf 5838659591)) (node (lf 4362543159) (lf 900815587817930796) (lf 4362543159) (lf 4362543159)) (node (lf 12618104419557713788998) (lf 1004410480049553444) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2105567) (lf 765688908372852748) (lf 2105567) (lf 2105567))) (node (node (lf 990895282853224602) (lf 109962102538312) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570745373) (lf 837768491032854580) (lf 68723570745373) (lf 68723570745373)) (node (lf 6241853473) (lf 1004413780195098684) (lf 6241853473) (lf 6241853473)) (node (lf 3309861) (lf 1098971775351734292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3162467) (lf 7305793448880598712356) (lf 1105927)) (node (lf 7046897701) (lf 702645113075236888) (lf 7046897701) (lf 7046897701)) (node (lf 57730333810761) (lf 9150566955237920948296) (lf 57730333810761) (lf 57730333810761)) (node (lf 7584211023) (lf 891802890870751240) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 89620398735384) (lf 8117414162626811232298) (lf 5301739535)) (node (lf 33538661834789) (lf 981870486713892892) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071978770998050958) (lf 860278797688422412) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9150697582724241866934) (lf 134148203872264) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 31337759285257) (lf 107214463828020) (lf 7453376421863937851452) (lf 31337759285257)) (node (lf 101717107974297) (lf 102258876825644) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426882073) (lf 1099000915631702052) (lf 66526426882073) (lf 66526426882073)) (node (lf 1056889) (lf 7231970430594467725324) (lf 1056889) (lf 1056889))) (node (node (lf 1826977) (lf 117660831416406) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601592) (lf 8043699249423435006004) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925349) (lf 1099000917779185732) (lf 1925349) (lf 1925349)) (node (lf 3309875) (lf 103359462211604) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1140924421) (lf 3342709) (lf 90166933454884) (lf 1140924421)) (node (lf 1053944578863022218) (lf 7527082313574408159256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410416455883) (lf 1117004866096398412) (lf 120410416455883) (lf 120410416455883)) (node (lf 1657386792662138960) (lf 801734195516096520) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 44531361882121) (lf 89620667007004) (lf 828760193877082162) (lf 44531361882121)) (node (lf 103915996995749) (lf 8855274910680699322396) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436416017) (lf 122604942589964) (lf 5436416017) (lf 5436416017)) (node (lf 1153058410315284664) (lf 76971182817292) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107144219) (lf 100066497888310) (lf 990895278289256508) (lf 6107144219)) (node (lf 138001394393267) (lf 963880277192015916) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696388745191309338) (lf 122606687420454) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211529) (lf 891789699013197836) (lf 3211529) (lf 3211529))) (node (node (lf 2214797329) (lf 7600761199080276983824) (lf 2214797329) (lf 2214797329)) (node (lf 11953940559313576148996) (lf 8855337975369133785142) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7852597349) (lf 14965997648) (lf 7852597349) (lf 7852597349)) (node (lf 3547567) (lf 115455700910100) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 765702103586127908) (lf 1138821)) (node (lf 3020201989) (lf 981863889644290064) (lf 3020201989) (lf 3020201989)) (node (lf 118211393167559) (lf 1080973869248479296) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 846753699786227720) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 878285499884830736) (lf 7231952430489609371686) (lf 13624500363)) (node (lf 16174669969) (lf 9150485864056349065240) (lf 16174669969) (lf 16174669969)) (node (lf 44535388872717) (lf 122606686879752) (lf 44535388872717) (lf 44535388872717)) (node (lf 16309182643) (lf 101160438923272) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 95668450738220) (lf 7305757431078695960632) (lf 29139004497941)) (node (lf 135802102669479) (lf 9150503880653881835548) (lf 135802102669479) (lf 135802102669479)) (node (lf 14765670596) (lf 14966128660) (lf 14765670596) (lf 14765670596)) (node (lf 114852675792889672658288700) (lf 7231871351402665394188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 10939760704) (lf 990900775847329862) (lf 85837127663781805736280084)) (node (lf 33539064438813) (lf 6715425586424339398702) (lf 33539064438813) (lf 33539064438813)) (node (lf 8389369885) (lf 860290895269298232) (lf 8389369885) (lf 8389369885)) (node (lf 3244315) (lf 1098968476816801812) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 828752497295687716) (lf 2483101701)) (node (lf 819750800901554310) (lf 8043708236831480463376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 9150503904843137646664) (lf 48933703852103) (lf 48933703852103)) (node (lf 16846250187) (lf 111055640625160) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479093899) (lf 1116999919636250640) (lf 6789203553321033809962) (lf 112710479093899)) (node (lf 133603213615283) (lf 981868289972715544) (lf 133603213615283) (lf 133603213615283)) (node (lf 61028331806795) (lf 14965932040) (lf 61028331806795) (lf 61028331806795)) (node (lf 8121147479) (lf 107758045659144) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282175639) (lf 837765199141748782) (lf 1098979471933440056) (lf 12282175639)) (node (lf 8120639543) (lf 819754091852234796) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 1004413778584485924) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056415) (lf 6936777489418304241676) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 927853686511222860) (lf 270363) (lf 270363)) (node (lf 103916332548252) (lf 963869282075672628) (lf 103916332548252) (lf 103916332548252)) (node (lf 1585317652275527712) (lf 990896933999181884) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3244331) (lf 909824986230177812) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764852231) (lf 3178857) (lf 7453376408669798318116) (lf 4764852231)) (node (lf 1333122668064718856) (lf 837753097467297816) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 13490503876) (lf 1117002667073142856) (lf 13490503876) (lf 13490503876)) (node (lf 16175194347) (lf 990882084149297160) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 918823944382414872) (lf 882798990822244394) (lf 5301985295)) (node (lf 64324987412517) (lf 6862999529118679597084) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535523155985) (lf 860288693293219852) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306077753) (lf 6980042760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107210772) (lf 981891933230809140) (lf 8117459208518689669180) (lf 84628054252200188107210772)) (node (lf 101717040857240) (lf 1080966172666970156) (lf 101717040857240) (lf 101717040857240)) (node (lf 66526426767385) (lf 860288695038050342) (lf 66526426767385) (lf 66526426767385)) (node (lf 1056833) (lf 846753701665669132) (lf 1056833) (lf 1056833))) (node (node (lf 1826971) (lf 684626312492679184) (lf 1826971) (lf 1826971)) (node (lf 565315) (lf 9150512901047276126260) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 122608834773062) (lf 1925351) (lf 1925351)) (node (lf 3506487) (lf 891820483057057812) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899151881) (lf 3449251) (lf 1098968476817227812) (lf 4899151881)) (node (lf 33538124898317) (lf 810731504132325400) (lf 33538124898317) (lf 33538124898317)) (node (lf 120410282221707) (lf 9150666037728258162766) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974511) (lf 891806189405683720) (lf 1974511) (lf 1974511))) (node (node (lf 10035389081661512728584) (lf 837759151358033948) (lf 846774593460338738) (lf 10035389081661512728584)) (node (lf 134702859493557) (lf 918820090991345692) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728595) (lf 122606552645652) (lf 1728595) (lf 1728595)) (node (lf 140754200461496) (lf 1098955282677137420) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10537361547) (lf 927843788759089210) (lf 9003002003250161090620) (lf 10537361547)) (node (lf 138001260109995) (lf 109959484866604) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003542139083) (lf 860290894329774122) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178765) (lf 76971720179724) (lf 3178765) (lf 3178765))) (node (node (lf 270353) (lf 900799095143497744) (lf 270353) (lf 270353)) (node (lf 112713432342661) (lf 918836583665762362) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564517) (lf 134155384815696) (lf 7852564517) (lf 7852564517)) (node (lf 3260741) (lf 134148204068884) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 7305712384087305895972) (lf 1138823)) (node (lf 125356406513826) (lf 7896107262643771342864) (lf 125356406513826) (lf 125356406513826)) (node (lf 118210990497927) (lf 981896874993221696) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 76971719622664) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740152582155) (lf 878301992559493136) (lf 7231970444888118886438) (lf 24740152582155)) (node (lf 1966224) (lf 8043699234030272217112) (lf 1966224) (lf 1966224)) (node (lf 13758980293) (lf 122607492284424) (lf 13758980293) (lf 13758980293)) (node (lf 68727597867061) (lf 1098979471933243400) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931262867980292) (lf 4295327779) (lf 846777891995222072) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 8855364982673246896156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16376365252) (lf 860280998322323492) (lf 16376365252) (lf 16376365252)) (node (lf 1056879) (lf 7748380185467472363532) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230797) (lf 927851485340483656) (lf 111056580640842) (lf 121506572230797)) (node (lf 35738221977629) (lf 819750793988456494) (lf 35738221977629) (lf 35738221977629)) (node (lf 121510733389981) (lf 122607895183416) (lf 121510733389981) (lf 121510733389981)) (node (lf 3359007) (lf 891803990382395412) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 7231970443788607258660) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 981863891926204432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 8855365006862502707272) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175112397) (lf 6979485704) (lf 16175112397) (lf 16175112397))) (node (node (lf 112710479093893) (lf 89620398571544) (lf 7231952432688632627242) (lf 112710479093893)) (node (lf 8929043885775664726162) (lf 810733698323677212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 43435743043599) (lf 122610311200776) (lf 43435743043599) (lf 43435743043599)) (node (lf 16712130791) (lf 945864778902454280) (lf 16712130791) (lf 16712130791))) (node (node (lf 12282159239) (lf 900827139535339566) (lf 1098979471933636664) (lf 12282159239)) (node (lf 66524816023605) (lf 918833285130780716) (lf 66524816023605) (lf 66524816023605)) (node (lf 1108007568553951382) (lf 1004418176631062564) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023615) (lf 9002812825677532119052) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 1117004870861127756) (lf 221199) (lf 221199)) (node (lf 532543) (lf 7600959377255090946100) (lf 532543) (lf 532543)) (node (lf 843877) (lf 1004411581708681284) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 1098976173398310932) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 909817290051633188) (lf 11208351879)) (node (lf 25841543503883) (lf 927825091356885016) (lf 25841543503883) (lf 25841543503883)) (node (lf 1646790) (lf 8043744298613848326220) (lf 1646790) (lf 1646790)) (node (lf 16040943823) (lf 828753594659684360) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 963877532842246168) (lf 990885382684540970) (lf 13892722831)) (node (lf 64325255864341) (lf 9150395794262824747036) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965263) (lf 1004410478438940684) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445950943320) (lf 738667307118788620) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 101165808427158) (lf 837769597188259894) (lf 909830484728037436) (lf 101165808427158)) (node (lf 136351858458776) (lf 112155286831148) (lf 136351858458776) (lf 136351858458776)) (node (lf 67626206978131) (lf 1004410480183771174) (lf 67626206978131) (lf 67626206978131)) (node (lf 3187075) (lf 7305793435686459179020) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 7895891089861657165840) (lf 1564815) (lf 1564815)) (node (lf 1614019) (lf 1116991671956865076) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 1099000917913403462) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 107759119400980) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 6567806593440074252326) (lf 2885787659)) (node (lf 1351112876580175884) (lf 7379535382582227583000) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 8043708269824413548682) (lf 14965792776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679219) (lf 93465468026888) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 918820090991108124) (lf 882803390479368242) (lf 87970662170764)) (node (lf 1098981675520925874) (lf 85770228989980) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12470512453668770955282) (lf 122607492284436) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255332443) (lf 6936714439023520940044) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111123) (lf 102265521143866) (lf 891820485338775620) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 1080976068271767596) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 105014769811498) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 990868890010189836) (lf 3457297) (lf 3457297))) (node (node (lf 10805780625) (lf 7379508356586416799760) (lf 10805780625) (lf 10805780625)) (node (lf 15369543813) (lf 102262903406650) (lf 15369543813) (lf 15369543813)) (node (lf 1876133) (lf 1099000918718709842) (lf 1876133) (lf 1876133)) (node (lf 3211591) (lf 6936723459416915230756) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3293523) (lf 801730899531415588) (lf 1335435)) (node (lf 1368103) (lf 900799098633388048) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1080977167783411776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751488355205487820872) (lf 90162369560584) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 42333143965709) (lf 900799095143424016) (lf 846767996390572070) (lf 42333143965709)) (node (lf 92487031319406406334308386) (lf 7896134288639582126104) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 13758980237) (lf 105015977410568) (lf 13758980237) (lf 13758980237)) (node (lf 16712114419) (lf 103359462211592) (lf 16712114419) (lf 16712114419))) (node (node (lf 1677910023) (lf 109964249595948) (lf 882806687940509752) (lf 1677910023)) (node (lf 1515577) (lf 981870488995971100) (lf 1515577) (lf 1515577)) (node (lf 48934106587159) (lf 1004403882979688484) (lf 48934106587159) (lf 48934106587159)) (node (lf 14093889000144529899582) (lf 6936741460621285212172) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121508719763613) (lf 981894683016511560) (lf 120953259130960) (lf 121508719763613)) (node (lf 68723839311901) (lf 8855355985369596788782) (lf 68723839311901) (lf 68723839311901)) (node (lf 1827031) (lf 122607895248952) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 846770192460890132) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 846766895805202468) (lf 11074117765)) (node (lf 3825524745) (lf 7526974227183351070744) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 8855401035659521736776) (lf 44535120437257) (lf 44535120437257)) (node (lf 16108044492) (lf 801730896981164040) (lf 16108044492) (lf 16108044492))) (node (node (lf 918820095354028164) (lf 878300893584719896) (lf 7231970447087142141994) (lf 918820095354028164)) (node (lf 33538930286643) (lf 900805692213264412) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532717255) (lf 134155384815624) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880247) (lf 1098989367538040840) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 1116999921649516590) (lf 7748515319844572790844) (lf 13745439023113)) (node (lf 4362543129) (lf 100059853537324) (lf 4362543129) (lf 4362543129)) (node (lf 8120901719) (lf 1004423674189283364) (lf 8120901719) (lf 8120901719)) (node (lf 8658067569) (lf 828739302619283468) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319067) (lf 981902379597906006) (lf 1319067) (lf 1319067)) (node (lf 1564859) (lf 9150485879449511854132) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 122608700555332) (lf 942187) (lf 942187)) (node (lf 3457327) (lf 101162049536020) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 9002920925262728740900) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 83571205570584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50033081278475) (lf 8855419052257054507084) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 91265370996744) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 1116982327987077144) (lf 7231952437086679138354) (lf 13892706439)) (node (lf 64324987297813) (lf 837755296893321244) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535388905489) (lf 105012756414476) (lf 44535388905489) (lf 44535388905489)) (node (lf 113643749955257345633878072) (lf 828739301008375820) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 101165808427158) (lf 963870386754863158) (lf 103359999246396) (lf 101165808427158)) (node (lf 94905178124558541550665754) (lf 136347495432236) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 1004418176765280294) (lf 67626072694811) (lf 67626072694811)) (node (lf 3285391) (lf 882782498684698636) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 6862891436130552741904) (lf 2214830105) (lf 2214830105)) (node (lf 1613893) (lf 1116992771199598646) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 111063493050442) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 5906235412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9597722763) (lf 3441021) (lf 765703201487142950) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 963853888912883736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1679437) (lf 14965997631) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 891810587452260360) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570224147) (lf 927831143905607708) (lf 891810589734125618) (lf 5570224147)) (node (lf 1499191) (lf 8043681221830785957916) (lf 1499191) (lf 1499191)) (node (lf 16309248211) (lf 122608834625556) (lf 16309248211) (lf 16309248211)) (node (lf 16846250203) (lf 738667310071709708) (lf 16846250203) (lf 16846250203))) (node (node (lf 15944730714125) (lf 113262784528448) (lf 909834883848290372) (lf 15944730714125)) (node (lf 1548349) (lf 1080977167783411756) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 1004411580500721714) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 801730896981164052) (lf 3195157) (lf 3195157))) (node (node (lf 352291) (lf 7379517363785671557136) (lf 352291) (lf 352291)) (node (lf 56630687899719) (lf 8855355991966666555450) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 122610311299164) (lf 1892455) (lf 1892455)) (node (lf 3342663) (lf 8117315080136474017828) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155659) (lf 3359055) (lf 765702101975515172) (lf 155659)) (node (lf 1466531) (lf 900799095143661584) (lf 1466531) (lf 1466531)) (node (lf 98530627489893313900199942) (lf 927851479636181056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911015) (lf 765688905285599240) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3506559) (lf 6936777503711955402790) (lf 13624270987)) (node (lf 11745419407) (lf 7896107267041817853976) (lf 11745419407) (lf 11745419407)) (node (lf 42336231399437) (lf 105014366601224) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577880243) (lf 1098976173398310920) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 1116999920441557020) (lf 9003001997752602951730) (lf 14161240211)) (node (lf 101717107957927) (lf 7896125283639350624284) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443400389) (lf 14965997588) (lf 16443400389) (lf 16443400389)) (node (lf 68727329235005) (lf 6567788564747913576460) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51129237020685) (lf 131952334995520) (lf 107759119564868) (lf 51129237020685)) (node (lf 33539064504365) (lf 119855089664044) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605853) (lf 105015306682418) (lf 68725718605853) (lf 68725718605853)) (node (lf 3424537) (lf 90165322481684) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3539287) (lf 7305739405685070168100) (lf 1089541)) (node (lf 100617059360903) (lf 9150503874056812068880) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933166964805) (lf 7896125307828606435400) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925323) (lf 103358119706632) (lf 1925323) (lf 1925323))) (node (node (lf 81000834017453136196747268) (lf 927848735286345744) (lf 91266445082662) (lf 81000834017453136196747268)) (node (lf 100617462112403) (lf 9150548914451132366872) (lf 100617462112403) (lf 100617462112403)) (node (lf 990904631520952460) (lf 122608834625544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117027414004498612) (lf 891820483057057800) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 5838921751) (lf 136350381572140) (lf 909828286778523704) (lf 5838921751)) (node (lf 35737953558553) (lf 918829986595848236) (lf 35737953558553) (lf 35737953558553)) (node (lf 12617969311018801217558) (lf 891817740586237988) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2105535) (lf 8117333081340843999244) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939724) (lf 109959484866627) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103916399665309) (lf 9150422829054728552500) (lf 103916399665309) (lf 103916399665309)) (node (lf 8657805393) (lf 1004418178241675324) (lf 8657805393) (lf 8657805393)) (node (lf 3326245) (lf 828760191729549332) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 7453367401470543560740) (lf 2617319431)) (node (lf 7046733833) (lf 783709901133545496) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852041) (lf 981894678251782216) (lf 48933703852041) (lf 48933703852041)) (node (lf 7584210991) (lf 909817289648668680) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 107212584779800) (lf 846770195413827626) (lf 5301723147)) (node (lf 33538661834773) (lf 1080949679992438812) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071978770998018190) (lf 1004393985764278284) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2039929) (lf 115454627168264) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 900827139937992756) (lf 891816085681651772) (lf 48929945329673)) (node (lf 136901614297269) (lf 900822184887795756) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901705) (lf 860280998456541222) (lf 8120901705) (lf 8120901705)) (node (lf 8658034753) (lf 7305757406889440149516) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269911) (lf 1117012567442522202) (lf 1269911) (lf 1269911)) (node (lf 96718788228421268288241696) (lf 9150503893848021368884) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990885) (lf 1004413780866187334) (lf 1990885) (lf 1990885)) (node (lf 3326259) (lf 103359999082516) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1677860873) (lf 3252619) (lf 1098968476817162276) (lf 1677860873)) (node (lf 8633913991695749628042) (lf 7896017195049270280216) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509478091) (lf 8043744299713359953998) (lf 129206509478091) (lf 129206509478091)) (node (lf 1657395039200723024) (lf 828755793682972680) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 44532435656717) (lf 783715955829489692) (lf 828760194950823986) (lf 44532435656717)) (node (lf 134702859460787) (lf 9150422815860589019164) (lf 134702859460787) (lf 134702859460787)) (node (lf 62127843385361) (lf 1098983321835044876) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153058410315284664) (lf 945832893064839180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6107389979) (lf 102265520652346) (lf 103361073053756) (lf 6107389979)) (node (lf 103916399583387) (lf 981894675969933356) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733439179) (lf 1098983323579875366) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 909804095912099852) (lf 3260681) (lf 3260681))) (node (node (lf 4362346521) (lf 702640715028725776) (lf 4362346521) (lf 4362346521)) (node (lf 11953940561512599404548) (lf 900819989354315830) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258181) (lf 122610311200848) (lf 7047258181) (lf 7047258181)) (node (lf 3178821) (lf 120952453791764) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 6789203550022498926628) (lf 1204357)) (node (lf 6778363941) (lf 79173159223312) (lf 6778363941) (lf 6778363941)) (node (lf 127007486189767) (lf 1117002666804314176) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 882782497342062600) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 7453250302387237781643) (lf 734172510832263184) (lf 828753596270444582) (lf 7453250302387237781643)) (node (lf 1425552) (lf 900803496679899160) (lf 1425552) (lf 1425552)) (node (lf 51132727140365) (lf 105014769303560) (lf 51132727140365) (lf 51132727140365)) (node (lf 2007157) (lf 101160975794184) (lf 2007157) (lf 2007157))) (node (node (lf 10182728842672787832836) (lf 98966985670700) (lf 7453331383668640809016) (lf 10182728842672787832836)) (node (lf 100617327796375) (lf 918820094212669468) (lf 100617327796375) (lf 100617327796375)) (node (lf 16376365266) (lf 134155384815636) (lf 16376365266) (lf 16376365266)) (node (lf 14020102025499227422780) (lf 7305658327697637818380) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 85837127663781805736280076) (lf 13087244352) (lf 108858631127110) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 6862999539014284247086) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718491165) (lf 1004406083345154104) (lf 68725718491165) (lf 68725718491165)) (node (lf 3391773) (lf 765703198936973332) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 8117396144929766834212) (lf 4630585349)) (node (lf 1035927981531652258) (lf 9150512881256066826256) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874311) (lf 918844283468480584) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846250155) (lf 5368872968) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720901) (lf 107212048400400) (lf 7748434245155675324458) (lf 86321394720901)) (node (lf 133603213631667) (lf 9150666008041444212760) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523139599) (lf 122609640030216) (lf 44535523139599) (lf 44535523139599)) (node (lf 8121147447) (lf 107759119400968) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429659287) (lf 95668450885678) (lf 101162049798200) (lf 14429659287)) (node (lf 66524279136281) (lf 837768490630152236) (lf 66524279136281) (lf 66524279136281)) (node (lf 135804116066455) (lf 105014366961700) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056383) (lf 7305712370893166362636) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 963882483530252364) (lf 270359) (lf 270359)) (node (lf 12685099164) (lf 1116991671687970868) (lf 12685099164) (lf 12685099164)) (node (lf 1585337443753328672) (lf 1004423675799896124) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3309867) (lf 97861903990804) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 891802891542118436) (lf 4764917767)) (node (lf 1333122668064702472) (lf 83567179038744) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 13490503876) (lf 7896134317226884448332) (lf 13490503876) (lf 13490503876)) (node (lf 16175194343) (lf 90166933094408) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 918841536568459288) (lf 882798991359115306) (lf 9731956875)) (node (lf 64324987412501) (lf 810733699129049116) (lf 64324987412501) (lf 64324987412501)) (node (lf 5436465225) (lf 1004403881369075724) (lf 5436465225) (lf 5436465225)) (node (lf 66528305946681) (lf 134148203937800) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252196339615170568) (lf 1116991674574110772) (lf 891816087292264508) (lf 84628054252196339615170568)) (node (lf 136351858475188) (lf 1116994970222805036) (lf 136351858475188) (lf 136351858475188)) (node (lf 12691900403601495359512) (lf 1004403883113906214) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 17249018097) (lf 8117414146134136815628) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237135) (lf 7379382255796850196496) (lf 1237135) (lf 1237135)) (node (lf 581699) (lf 9150548929844295155764) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1004423676470984774) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 909834881834975252) (lf 3359035) (lf 3359035)))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 990882084955062308) (lf 79791760533807327459983364)) (node (lf 33538124849165) (lf 819738699360550936) (lf 33538124849165) (lf 33538124849165)) (node (lf 129207314800843) (lf 1080977168588996686) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105585) (lf 909820588183601160) (lf 2105585) (lf 2105585))) (node (node (lf 10035389081661512712200) (lf 89620667170844) (lf 9002857882564526833714) (lf 10035389081661512712200)) (node (lf 134702591025317) (lf 927827290380304412) (lf 134702591025317) (lf 134702591025317)) (node (lf 63228026216531) (lf 105014500835348) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 6125057699778824273932) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 963877535123947578) (lf 1098981670956892220) (lf 12550643867)) (node (lf 138001260109979) (lf 927853678659469356) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003407855819) (lf 1004406082405629994) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293453) (lf 990868890010124300) (lf 3293453) (lf 3293453))) (node (node (lf 532513) (lf 918813493921415184) (lf 532513) (lf 532513)) (node (lf 15369576645) (lf 927843783054721082) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 122609640079442) (lf 6778560549) (lf 6778560549)) (node (lf 3293509) (lf 6272640672762163413028) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 7453286336677250744356) (lf 1204359)) (node (lf 125355399856260) (lf 8043681215233716191248) (lf 125355399856260) (lf 125355399856260)) (node (lf 127008023109831) (lf 1080976068271767616) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 990868890009567240) (lf 8121098345) (lf 8121098345))) (node (node (lf 24740957888523) (lf 837759150552727568) (lf 846767994779959334) (lf 24740957888523)) (node (lf 1466419) (lf 8855355973274968883224) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 105015708942344) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724918087124272316468) (lf 882808885621522440) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836931263069331460) (lf 10939269164) (lf 9002857885863061717048) (lf 10182836931263069331460)) (node (lf 9076653869361651925142) (lf 927827293467426844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1761367) (lf 860285396368900132) (lf 1761367) (lf 1761367)) (node (lf 1007735) (lf 747674509863337996) (lf 1007735) (lf 1007735))) (node (node (lf 121508719730843) (lf 927851487487967304) (lf 990902974870585418) (lf 121508719730843)) (node (lf 68723839311925) (lf 7527172397661583638574) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832738461) (lf 1004418177973239864) (lf 14832738461) (lf 14832738461)) (node (lf 3408159) (lf 1098969576328445972) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3375457) (lf 7305757420083579682852) (lf 2483200005)) (node (lf 3825524773) (lf 702645107706527768) (lf 3825524773) (lf 3825524773)) (node (lf 57729259986953) (lf 9150512912042392404040) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957100675276) (lf 134148203380744) (lf 131957100675276) (lf 131957100675276))) (node (node (lf 702640716170477700) (lf 107212584615960) (lf 828755795830571050) (lf 702640716170477700)) (node (lf 8929061900174174208146) (lf 819740897712635932) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12322785372643846045710) (lf 12818645000) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16712130775) (lf 108857557303304) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429642887) (lf 927837191689322542) (lf 7305793462074738245692) (lf 14429642887)) (node (lf 3825639449) (lf 981883680853491756) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568553853078) (lf 105014367027236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1958079) (lf 6936804511016068513804) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 112163273277516) (lf 188431) (lf 188431)) (node (lf 516155) (lf 7896107282434980642868) (lf 516155) (lf 516155)) (node (lf 876645) (lf 1004413780731969604) (lf 876645) (lf 876645)) (node (lf 3506477) (lf 846777889042399252) (lf 3506477) (lf 3506477)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 7748542328248197529636) (lf 13355835527)) (node (lf 58827026571307) (lf 963853888912719896) (lf 58827026571307) (lf 58827026571307)) (node (lf 1646788) (lf 8855401037858544992332) (lf 1646788) (lf 1646788)) (node (lf 16040943791) (lf 846767993437601800) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 981874339165716504) (lf 93465468338218) (lf 11745222795)) (node (lf 33538661720085) (lf 810733703155580956) (lf 33538661720085) (lf 33538661720085)) (node (lf 5436465169) (lf 1004411577950584844) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955258445950812216) (lf 747674506507747340) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10738671766) (lf 100066497396790) (lf 8117477222917199183932) (lf 10738671766)) (node (lf 1531963) (lf 113254932676652) (lf 1531963) (lf 1531963)) (node (lf 67626206978123) (lf 1004411579695415334) (lf 67626206978123) (lf 67626206978123)) (node (lf 3219847) (lf 7453367388276404027404) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 9150269686876188377104) (lf 1826959) (lf 1826959)) (node (lf 1630403) (lf 837769590544482358) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 122609103142986) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 1098986069003108372) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033271307) (lf 3375485) (lf 6789167522324991524902) (lf 5033271307)) (node (lf 1433647) (lf 7896044216647034552344) (lf 1433647) (lf 1433647)) (node (lf 8634004080183119200394) (lf 122606552866852) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7986896979) (lf 1098971775351734280) (lf 7986896979) (lf 7986896979))) (node (node (lf 1204243) (lf 918823944650850332) (lf 9002893911361545863218) (lf 1204243)) (node (lf 1098979476296319140) (lf 7527172387765978988572) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14698602707) (lf 122607894986772) (lf 14698602707) (lf 14698602707)) (node (lf 8255135803) (lf 7231862344203410636812) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 109964249595968) (lf 909834882237677636) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 1117004865827602476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 1099000916034355242) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 76972793987084) (lf 3490065) (lf 3490065))) (node (node (lf 88521156264080) (lf 7527082309176361648144) (lf 88521156264080) (lf 88521156264080)) (node (lf 8412634141899923931268) (lf 7527172404258653405242) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 122610311200856) (lf 16443547845) (lf 16443547845)) (node (lf 3227975) (lf 7453232293481722200100) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597579) (lf 3342675) (lf 8117369123332002562084) (lf 1597579)) (node (lf 3691372583) (lf 7600977371862391160848) (lf 3691372583) (lf 3691372583)) (node (lf 8486466154191170060422) (lf 113258019799104) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 91262015406088) (lf 1925227) (lf 1925227))) (node (node (lf 42334217707533) (lf 900809545336029200) (lf 9002857875967457067046) (lf 42334217707533)) (node (lf 92487031301390908245950482) (lf 8855364980474223640600) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832738501) (lf 122608163454984) (lf 14832738501) (lf 14832738501)) (node (lf 136905641320629) (lf 103359999082504) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691192343) (lf 113260637044780) (lf 882806689014251576) (lf 3691192343)) (node (lf 35737953558581) (lf 9150666010240467468316) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426915254343) (lf 860290893927120932) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105595) (lf 7305676342096147333132) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730829) (lf 1080973874818842696) (lf 1098999263142838352) (lf 121508719730829)) (node (lf 33538661785629) (lf 6863008549512073887796) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 1099000916973879352) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 882798990016725012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 8117414159328276348964) (lf 13221601413)) (node (lf 7046897703) (lf 7895909108658213191704) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 9150548940839411433544) (lf 57730333745221) (lf 57730333745221)) (node (lf 15705342156) (lf 828752495148040200) (lf 15705342156) (lf 15705342156))) (node (node (lf 918820095555379332) (lf 819744752580083736) (lf 7453331375972059414570) (lf 918820095555379332)) (node (lf 31339638579237) (lf 918820090991181852) (lf 31339638579237) (lf 31339638579237)) (node (lf 113813078204559) (lf 122604941901836) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577781975) (lf 5906235400) (lf 16577781975) (lf 16577781975))) (node (node (lf 48929945346069) (lf 95668451377198) (lf 882808886963765308) (lf 48929945346069)) (node (lf 8120705081) (lf 900819985864507436) (lf 8120705081) (lf 8120705081)) (node (lf 5973401625) (lf 105014367158308) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 828739303156154380) (lf 1056893) (lf 1056893))) (node (node (lf 1319063) (lf 1080981571400237142) (lf 1319063) (lf 1319063)) (node (lf 1564855) (lf 900818889842688052) (lf 1564855) (lf 1564855)) (node (lf 942115) (lf 1004423676336767044) (lf 942115) (lf 942115)) (node (lf 3506479) (lf 1098979471933243412) (lf 3506479) (lf 3506479)))) (node (node (node (lf 891803995751956615) (lf 3178869) (lf 945846087204864036) (lf 891803995751956615)) (node (lf 837765199679471754) (lf 783709902341521432) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99739700883462732043010058) (lf 9150566957436944203852) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 990883183660941320) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 1116999920173121560) (lf 7305739413381651562546) (lf 13892968591)) (node (lf 103916265447603) (lf 7379535384781250838556) (lf 103916265447603) (lf 103916265447603)) (node (lf 7583965261) (lf 122604942458892) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554745) (lf 846753699786293260) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12349341849) (lf 963877534855512118) (lf 990895278289190972) (lf 12349341849)) (node (lf 94905178124558541550600218) (lf 8322023468) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388745191374922) (lf 122606687289382) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293443) (lf 8117450174931155845132) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 702640711002193936) (lf 2214830097) (lf 2214830097)) (node (lf 11953940561512800755778) (lf 7527172402059630149686) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1597603) (lf 122609103339594) (lf 1597603) (lf 1597603)) (node (lf 3473729) (lf 120952453726228) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10403029131) (lf 3506557) (lf 765703202024013862) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 1116976278525181976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388921925) (lf 14966128703) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846332147) (lf 97861903990792) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570256915) (lf 963877533110681628) (lf 97862441107506) (lf 5570256915)) (node (lf 31339772796967) (lf 8855337961075482624028) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698569875) (lf 122609103093780) (lf 14698569875) (lf 14698569875)) (node (lf 16846250171) (lf 7748371178268217606156) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025429) (lf 117658683621440) (lf 107758045757508) (lf 33537051025429)) (node (lf 35738222026805) (lf 1117005965339246636) (lf 35738222026805) (lf 35738222026805)) (node (lf 6241869901) (lf 1004418177570586674) (lf 6241869901) (lf 6241869901)) (node (lf 3277077) (lf 828752495148040212) (lf 3277077) (lf 3277077))) (node (node (lf 417827) (lf 7527091316375616405520) (lf 417827) (lf 417827)) (node (lf 56630687948871) (lf 918836586887086138) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 134155384815720) (lf 7047274567) (lf 7047274567)) (node (lf 3162443) (lf 747687705076613156) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 765702102512386084) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 918813493921579024) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 963880277192015936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 801717702841434120) (lf 16577781959) (lf 16577781959))) (node (node (lf 11476885643) (lf 3539327) (lf 7748434242956652068902) (lf 11476885643)) (node (lf 16040452263) (lf 8043681219631762702360) (lf 16040452263) (lf 16040452263)) (node (lf 51132458688525) (lf 122606552645640) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846315731) (lf 846777889042399240) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 89620667662364) (lf 1098976173398753330) (lf 14161436819)) (node (lf 135802102669491) (lf 8043699236229295472668) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482309) (lf 122610311200788) (lf 16443482309) (lf 16443482309)) (node (lf 14020102025499227619420) (lf 6789149493632830849036) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51131384569877) (lf 131954482479168) (lf 1098986069003403332) (lf 51131384569877)) (node (lf 33539064504349) (lf 1117024657037197356) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369933) (lf 122607492726834) (lf 8389369933) (lf 8389369933)) (node (lf 3490073) (lf 945846087204503572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3211609) (lf 828752496758816804) (lf 872488965)) (node (lf 127005875364007) (lf 918813497142902800) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 8043699260418551283784) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925291) (lf 107756703088648) (lf 1925291) (lf 1925291))) (node (node (lf 86321394720907) (lf 963877532305375248) (lf 91266445148198) (lf 86321394720907)) (node (lf 133602945179827) (lf 963853891463200792) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 111063492804616) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 909834881834975240) (lf 2023543) (lf 2023543))) (node (node (lf 10268893331) (lf 136352529055788) (lf 101160975990840) (lf 10268893331)) (node (lf 66524816023607) (lf 1116988373152940076) (lf 66524816023607) (lf 66524816023607)) (node (lf 12618104419557713788950) (lf 1004411579561197604) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056439) (lf 765688909446594572) (lf 2056439) (lf 2056439))) (node (node (lf 990895282651873420) (lf 109964250021960) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 103916332548252) (lf 837768495059386420) (lf 103916332548252) (lf 103916332548252)) (node (lf 6241787937) (lf 105015977639996) (lf 6241787937) (lf 6241787937)) (node (lf 3424553) (lf 846774590507466772) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 882795692287361060) (lf 4764803079)) (node (lf 7046897673) (lf 810731499300421656) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874249) (lf 9150666034429723279432) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 90165322481672) (lf 7449960495) (lf 7449960495))) (node (node (lf 3154239495) (lf 900803493189935128) (lf 9002857878166480322602) (lf 3154239495)) (node (lf 64325524299827) (lf 1116978477548273692) (lf 64325524299827) (lf 64325524299827)) (node (lf 8781650092016033906830) (lf 1004396184787566604) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926621122649) (lf 115455700910088) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 48932092846101) (lf 918841538447507508) (lf 7748524327043827548220) (lf 48932092846101)) (node (lf 136901614297241) (lf 918836583665713196) (lf 136901614297241) (lf 136901614297241)) (node (lf 5973286937) (lf 860285396503117862) (lf 5973286937) (lf 5973286937)) (node (lf 1056881) (lf 846753701128798220) (lf 1056881) (lf 1056881))) (node (node (lf 1269903) (lf 136352529088632) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601568) (lf 918833288352202804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876163) (lf 108864469598278) (lf 1876163) (lf 1876163)) (node (lf 3359031) (lf 103361072824340) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133852274697) (lf 3375481) (lf 945846088681275428) (lf 40133852274697)) (node (lf 33538124898341) (lf 8855247886883911794712) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813212455051) (lf 8855401038958056620110) (lf 113813212455051) (lf 113813212455051)) (node (lf 13577380161132323209296) (lf 846770192460890120) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035172900632860393480) (lf 878300893853155356) (lf 846774591849726002) (lf 10035172900632860393480)) (node (lf 134702322573477) (lf 837755300919853084) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 1099000914021089292) (lf 7583965201) (lf 7583965201)) (node (lf 136905708437688) (lf 76971719688204) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85232590957988797898440714) (lf 107214866481210) (lf 1098981670956761148) (lf 85232590957988797898440714)) (node (lf 138001394393259) (lf 1080973869248479276) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003542139091) (lf 1099000915765919782) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326217) (lf 8117477196528920117260) (lf 3326217) (lf 3326217))) (node (node (lf 270361) (lf 837748699420786704) (lf 270361) (lf 270361)) (node (lf 13758963909) (lf 8855355989767643299894) (lf 13758963909) (lf 13758963909)) (node (lf 7047258149) (lf 12818645072) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 6980042772) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 6936777502612443775012) (lf 1335429)) (node (lf 88255274414894044026257412) (lf 7527172381168909221904) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 113812943986823) (lf 109959484866624) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121032807) (lf 891789696731021320) (lf 8121032807) (lf 8121032807))) (node (node (lf 1155085) (lf 878287698908119056) (lf 828753596807315494) (lf 1155085)) (node (lf 1966254) (lf 7600977376260437671960) (lf 1966254) (lf 1966254)) (node (lf 51132458639373) (lf 122606955347976) (lf 51132458639373) (lf 51132458639373)) (node (lf 68727597867123) (lf 990893079265738760) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182836931263069331474) (lf 100066497314860) (lf 846777890384609336) (lf 10182836931263069331474)) (node (lf 135801968418983) (lf 7896134290838605381660) (lf 135801968418983) (lf 135801968418983)) (node (lf 16376283332) (lf 860278799299035172) (lf 16376283332) (lf 16376283332)) (node (lf 14020102025498824769596) (lf 7453232280287582666764) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 85837127663781805736230924) (lf 918844286085726280) (lf 945864780378947654) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 7527082325669036064814) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853197) (lf 1004410481391730744) (lf 14832853197) (lf 14832853197)) (node (lf 3490077) (lf 801731996492808212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 828752498369429540) (lf 1409392645)) (node (lf 1035923583015338118) (lf 927820696397660176) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 7896134315027861192776) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 5905743880) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 734172511369134104) (lf 9002812842170206535722) (lf 112709673787525)) (node (lf 6863008549520194945170) (lf 1116976278794076184) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 61028331806791) (lf 12818513928) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986667575) (lf 1098986069003108360) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 107214061174830) (lf 1098979471933505592) (lf 12282159251)) (node (lf 4362543157) (lf 98960341893164) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 122606553006116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023663) (lf 7748434228663000907788) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 981896882039767116) (lf 270351) (lf 270351)) (node (lf 103916332548252) (lf 98964368523316) (lf 103916332548252) (lf 103916332548252)) (node (lf 1585337443753263136) (lf 105015977771068) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3326251) (lf 945853783786012692) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 891802892078989348) (lf 4765048839)) (node (lf 1400875) (lf 900803493190008856) (lf 1400875) (lf 1400875)) (node (lf 13490503876) (lf 8855365009061525962828) (lf 13490503876) (lf 13490503876)) (node (lf 16175194319) (lf 1098968476816801800) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 927848735823216664) (lf 882798992432857130) (lf 9731956871)) (node (lf 31339638464533) (lf 7379508363183486566428) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434569) (lf 860290892316508172) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926621024345) (lf 120953259130888) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054252200188107210760) (lf 1116999922052169780) (lf 909830484191166524) (lf 84628054252200188107210760)) (node (lf 1116994424628740248) (lf 102262903357484) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1794139) (lf 860290894061338662) (lf 1794139) (lf 1794139)) (node (lf 17249009904) (lf 846753702739410956) (lf 17249009904) (lf 17249009904))) (node (node (lf 1564823) (lf 7526956208386795044880) (lf 1564823) (lf 1564823)) (node (lf 614467) (lf 9150566944242804670516) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 108864469794886) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 107757508788244) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3539321) (lf 9003001990056021557284) (lf 1138699)) (node (lf 1351112876580225060) (lf 7379517368183718068248) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 120410416439435) (lf 9150566962934502342742) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990771) (lf 93463857414152) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 107212853215260) (lf 7305793456577180106802) (lf 9731956877)) (node (lf 134702859460773) (lf 1080949679992602652) (lf 134702859460773) (lf 134702859460773)) (node (lf 12470404365078690807826) (lf 122606686879764) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615707) (lf 6567779557548658819084) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698127515) (lf 981886984287633466) (lf 891820483728162884) (lf 14698127515)) (node (lf 138001260044443) (lf 963882476215304236) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 105014769680426) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326221) (lf 76972793921548) (lf 3326221) (lf 3326221))) (node (node (lf 10805813401) (lf 927820693310373904) (lf 10805813401) (lf 10805813401)) (node (lf 13490495621) (lf 1080966172667019322) (lf 13490495621) (lf 13490495621)) (node (lf 2007269) (lf 1004423677276291154) (lf 2007269) (lf 2007269)) (node (lf 3342661) (lf 6567788577942053109796) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3227987) (lf 801730898994544676) (lf 1597575)) (node (lf 1026919682161262724) (lf 8855337954478412857360) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489772093634) (lf 112158508154944) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584161865) (lf 76972793364488) (lf 7584161865) (lf 7584161865))) (node (node (lf 42333143932939) (lf 89619861864464) (lf 846767995316830246) (lf 42333143932939)) (node (lf 32439284441139) (lf 9150503878454858579992) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832738507) (lf 122607894986760) (lf 14832738507) (lf 14832738507)) (node (lf 13724936101522781798452) (lf 891816085010481160) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 4496818220) (lf 7453367412465659838520) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8043744272225569259548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106587207) (lf 1004400584444756004) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007679) (lf 747674510937079820) (lf 1007679) (lf 1007679))) (node (node (lf 103914654638221) (lf 963880277192015907) (lf 6980042832) (lf 103914654638221)) (node (lf 35738221912093) (lf 7600959373956556062766) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510666272924) (lf 101160975851576) (lf 121510666272924) (lf 121510666272924)) (node (lf 3440927) (lf 801734195516096532) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3408225) (lf 7453331372673524531236) (lf 4630683653)) (node (lf 2617548809) (lf 702645109048705048) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852101) (lf 927851482723237960) (lf 48933703852101) (lf 48933703852101)) (node (lf 16108044516) (lf 747687700647411720) (lf 16108044516) (lf 16108044516))) (node (node (lf 918813498284261508) (lf 783715955561054232) (lf 828755796904312874) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 837755296490553372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12322920481182758551566) (lf 14966128648) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16712130743) (lf 990900775847247880) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429905047) (lf 963865988708352046) (lf 7453367414664683094076) (lf 14429905047)) (node (lf 8120639541) (lf 1116991671687872556) (lf 8120639541) (lf 8120639541)) (node (lf 9076798001593970114710) (lf 122606553071652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445859000902036996286) (lf 7231952416195958210572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 516119) (lf 963883583041880142) (lf 516119) (lf 516119)) (node (lf 516151) (lf 8043681235024925491252) (lf 516151) (lf 516151)) (node (lf 942181) (lf 122608700489796) (lf 942181) (lf 942181)) (node (lf 3359023) (lf 101160438923284) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 909817290588504100) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 1080947480969183256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 9150548943038434689100) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 891803990382395400) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 981891931351760920) (lf 945849387216158762) (lf 13892706443)) (node (lf 64325524299813) (lf 7379517370382741323804) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843434513) (lf 122604942393356) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643491687329514818043960) (lf 765688905285664780) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 101165808427158) (lf 107214598045750) (lf 909830485801779260) (lf 101165808427158)) (node (lf 33539064487979) (lf 117653516058668) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398212635) (lf 1004413778718703654) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 882782498147827724) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 684626316519211024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663171) (lf 9150422830154240180278) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 122609103208522) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 111057654333460) (lf 3375425) (lf 3375425)))) (node (node (node (lf 5033517067) (lf 3391869) (lf 6936741474914936373286) (lf 5033517067)) (node (lf 25841409253391) (lf 9150422813661565763608) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634058123378647646346) (lf 122606687084582) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332435) (lf 846774590507466760) (lf 8255332435) (lf 8255332435))) (node (node (lf 3422724115) (lf 918820090991370268) (lf 7453376416366379712562) (lf 3422724115)) (node (lf 1098981675319574692) (lf 7600959364060951412764) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16309215443) (lf 122608163454996) (lf 16309215443) (lf 16309215443)) (node (lf 16846315739) (lf 7305649320498383061004) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 112163272884288) (lf 909834882774548548) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 112158508154924) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 1004403883919212594) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 1098955282677825548) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 7600869285471334072336) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 7600959380553625829434) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 14966128728) (lf 16443547813) (lf 16443547813)) (node (lf 3260743) (lf 747687703466000420) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335443) (lf 3359063) (lf 9002812838871671652388) (lf 1335443)) (node (lf 6912598055) (lf 7896125277042280857616) (lf 6912598055) (lf 6912598055)) (node (lf 8486466157489704943750) (lf 131949717749824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 93461307097096) (lf 7181262891) (lf 7181262891))) (node (node (lf 42334217805837) (lf 900827137522073616) (lf 7453367402570055188518) (lf 42334217805837)) (node (lf 92487031319405306755432466) (lf 9150512885654113337368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121509793800333) (lf 107764957872136) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712114405) (lf 990895278289027080) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838675991) (lf 117658683621420) (lf 891813887195267128) (lf 5838675991)) (node (lf 3825655861) (lf 1116978477817331740) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1004406082002976804) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105591) (lf 765688907835981836) (lf 2105591) (lf 2105591))) (node (node (lf 846764701413228684) (lf 1117002671837872200) (lf 134148204068944) (lf 846764701413228684)) (node (lf 68723570810925) (lf 819754092523339828) (lf 68723570810925) (lf 68723570810925)) (node (lf 6241853521) (lf 1004410481660166204) (lf 6241853521) (lf 6241853521)) (node (lf 3178789) (lf 93463857414164) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 846766896878944292) (lf 13221798021)) (node (lf 7046750217) (lf 8043483061248158040088) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 963880279742267464) (lf 48933166948361) (lf 48933166948361)) (node (lf 16107995340) (lf 846766893925957640) (lf 16107995340) (lf 16107995340))) (node (node (lf 1171471) (lf 878301993096364056) (lf 846770193803214890) (lf 1171471)) (node (lf 31339638579221) (lf 927827290380140572) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770998051014) (lf 860277698176778252) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 120952453726216) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346057) (lf 837768497676632116) (lf 8117450201319434911804) (lf 48929945346057)) (node (lf 66524816023577) (lf 1116992771199516716) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426882121) (lf 122606553202724) (lf 66526426882121) (lf 66526426882121)) (node (lf 8658067521) (lf 828739304229896204) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319055) (lf 1117010366271782998) (lf 1319055) (lf 1319055)) (node (lf 1564847) (lf 7600977391653600460852) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 107764958167108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162419) (lf 882808885621522452) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1140924423) (lf 3277173) (lf 90165859713060) (lf 1140924423)) (node (lf 1053944579064422562) (lf 810731500105793560) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 99740291179273090748661770) (lf 981896877275037772) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856913489) (lf 91266444738568) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1187857) (lf 89620399226904) (lf 828760193340211250) (lf 1187857)) (node (lf 101716973740197) (lf 7527109337371195686940) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448785) (lf 1004423672578670604) (lf 5436448785) (lf 5436448785)) (node (lf 141303956283577) (lf 882782497342128140) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1269787) (lf 981884785264377910) (lf 103361072988220) (lf 1269787)) (node (lf 103916399648939) (lf 918844280247222316) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765561280206010400794) (lf 1004423674323501094) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3326211) (lf 882782499758440460) (lf 3326211) (lf 3326211))) (node (node (lf 4362346525) (lf 7379400270195359711248) (lf 4362346525) (lf 4362346525)) (node (lf 11953832472922519257092) (lf 7896107283534492270646) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8929278100447367282850) (lf 1099000918181838922) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 6979977236) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11476770955) (lf 3539325) (lf 765703203097755686) (lf 11476770955)) (node (lf 11745452199) (lf 83571205734424) (lf 11745452199) (lf 11745452199)) (node (lf 51132727140427) (lf 105012755791880) (lf 51132727140427) (lf 51132727140427)) (node (lf 16443662547) (lf 945853783786012680) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 981874339434151964) (lf 1098976173398556722) (lf 5570453523)) (node (lf 65424633258023) (lf 9150485866255372320796) (lf 65424633258023) (lf 65424633258023)) (node (lf 8929206034056095482002) (lf 14965932052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846119099) (lf 738667310608580620) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569883) (lf 117660831105088) (lf 990899676335702084) (lf 51131384569883)) (node (lf 35738222026797) (lf 113258019799084) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369947) (lf 105015306551346) (lf 8389369947) (lf 8389369947)) (node (lf 3293461) (lf 846766893925957652) (lf 3293461) (lf 3293461))) (node (node (lf 1351843) (lf 837748699823554576) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 9150548933142830039098) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 76967156219912) (lf 7047274535) (lf 7047274535)) (node (lf 3195211) (lf 9002758795676143108132) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p28838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x972130c20304c1097e101825e87eb0f4c1fa45718b3215c223cc3d708f111c61eb84708983167426044bf8b3a12fa262c59d09890c4e1de8312862f0ef418b4319877a0c621bcc3bb06f10dce1dd837286e30eec1b84231840208c2116c201045908ce100823284c7080c13142af840a0aba159c205056513fe1ec84fe84570804115441d87aa107229bc59b0a6d14d62cd85348a67166c2994311877a0c4218ac3bd06290ade10282b68563081415842b5840a0ad2132c20304c9107e1ea841e88370f5420d441787aa105a20cc3d5083111d61eb847488ef0f5c23b452f8b3614ba298c59b0a614a9e32791ae8af316642bc45758b3215d22b9c5990ae515de2cc8576a34f0f5c8d3528787aa4a1a940c3472501498e2f991f8a4a3080c92845dd8bba498a91ec1ff2479475e2cd91d6835308140d451df877a477a952c29d243e044a951c49d0c794a8641a85aea53f052c94ec8390f0b21ac3c247958f2a06e294dc53d17994a6691883e2a52f03e45ed47a790d61e9a94ac7cb104720fc41147c990d61f2210bc22b045a00242e08216a52700dc948c69507c64a3e3f68860a51b03dc5ed42818502020c130528b8efe2182944c6090dc54a1e02d860b083d035606c80d500450f8e1e583e2a50b00442e38214a507173c00b822ea5030ef435b812b062949fe3a585aca4b349fc19d9258a4ff29e41948bd8a4fb170410a527b83be0e040b0818aa4f3062c3c8c7e30f2149960f69264a4ef193432585dea4eb0ef40958310a4e720e4434c86b10d149c61a0832b067a29b2718cea11c2e060c7194e15a4e238540c381891bfd385671881831c2949c67128e0b030a3a7a937c27f04bd49b65208a7707162962917c5f9245d2f6e1e58037022248c41f14a7197b629c25a6c3d907a6143a572cb4d15e22b941bf8ac6a4d7166c35e84110a6949a654580651431499e53e8a7706fe2962932c74b0b5a47ec8d54b4d97e22d6c1c08b4ca4c7173c00b823086eb0eec1ba47af8faa1eba5edc33b06522f6a930ce551c3a060c701525f838607440a94a7194e20c8c53e525d8c12181439b429d83fa0a7292dc1ef02a52fc61c5839717e14966537832314f1495e2f98214a4ab07cc0ad5253818209f21bbc3bb06ed4946317808b04c5493e32c86550bbd153628b854ca49b07ec0398258a497283c57a809916bd45c69259185086a45c2925c44108524642924d2490292051476d52499e7a050c7735247888217941f15179891a122c24091789f3339947cc814521694916393871d0dd1316e62d857f18c1490e0968532a48306ec0e28154a47f07ec03b8258843307fc10c47ed90661fb291ec5f9007e085a91dc5f70d49474607c803505b647648e881108eff20cc3bf42118076084291cc5eb102a21c442e923786821a5210cc03b043148d62f786a4a4670f2c247818523ba47b4918c7ef0f031f543c0522f807e0852916c5cb0b9a1c02915c5c30b8a1c028d8c60b236148a639687290e4e089c18c81cd051108a6396872904520a221e3c73d076607b41cc83c6a44f1cfc1e252258e8e139c2d752238f521e7a910c67301ee044414e921f8f7e1de290ec3d50b3a166c20f40858512021406e8474a43701dc12b47bf90e21efa90cc1f302bb034c079415982b206f40ae5217820e13fa180c3b7060147d61d991f4a42b00b41f0521387aa015406e841e88e7020423952118b3618fc011816903ad483e3eb87b791061eda906c1c103a603ca05ec8790f1902e605c800b017908be100822ea417020423a51b1840246c2904c1630ac5481e32286668987167406e84c2a40b020423b52038dee13ec2ba52018c4a18e28ffc1ed23ea47f62d791fb8fbe20f641f883ca3f300ec10a51f7876e0c8c8fac1ed079147ce0f98154a3e31bd40b2835a8dfb0eec37e864b0e6d47be2cc83bb0dfe1cda0d4c68b020e0aca0d3c1a7037606a28f6c2cd01ee044a8f5c601009e10223b1c8730ec547968f2912ca3d312a489346eb81be0a42373c6eb0e3e1b9a40fc81f11061e0a8f3c23f211d479674685f3048a40aa8f1c7530fc947861aa83ac87bb0f2c1ee43e587960f923adc75b10be1a5a8efc6c1026e0c523fec7fd10e21f928eec5e9006e0f928edc0f9022547662f582db041d475e36081370a6547560f081b90b5a1e4c4418834a3a7044c8e8c7a10efb213c3be51cf837220b443c8794a39b00f41fa51cb823e1aac0a786d910db1e1c41f886c90cf0edc08e86ad06061b643e3888310cd47261eb862f011611d28e3d1c71f920bb47da51c785de0ba47de51c58dfa0dca261c65b0985470e2ce865b098d4706095834302a546fe2ce84c28ff320cc3fc47f190e21ff23a9c7530fe11ea643887a88fe71fcc3ff51bd825a075a632c5510a2e319240cc75b103121362fe84068eab1d5442647f38eaa1fca3e0c80110ca205a10ac1ff04291eae3e088650f5546ee0ff8218a37320ec3b9c8570ee546de0f880ad034118fe0988135004518ee31f85c30c7546d6099812f004546ce0948127004546c602d8230a35f166423184c2a35b1f344418874a3570ecc1e351a9837a07140d24a97952e14f462b51a782d605bc23b51a5884e110421e8eb4a347139c5074a1789be285a1efc3cb07bd3b4e8d191a5004e00ac76951a5a346386c0188dfea34700a401780351c01) (ReplayFast.packedGroup 6 0x1e2a9a7c16903454d362d8929d02a14b563a592d4a6971ae439b44b788b2192425b53498df20dd4342c6850e6d4d0e324827aa5ab0e641e392d526864d1e3ef883d0b614d1601980a4a6874b342bd91a924de15fc0dd81ef179e29a429e8bcd268313d42ba87270a6549be966857b0afe49bc0d2533f82c20e040c652f387364bca903c58b0e7a16ba435c83b108e1dcc41a87b701821914903886b047e03aa99ec16126771bc41ae53398c4e097a8dec59b23794cde39f9335a3564cce3869331908a1f62997c8210a514cb60f692d4a6574b14332532983d6019c2a393278b624a740a7532581660682991c7a50fdd4c868dc85b0a63f0f1498ec787029d4c6e06584b8a6331bfc2bc531789ea15e298ac6af26270494294531189ce4b52987c12b06294c368d592db01d14c2e38693098f2221fa983c1650dea0d72966c37b17a61cf45d681ed259a0ec496c92d50fbe15ec2c3857f107a20345e28bcf0b6205bc98389f907521bfc2bb857508ae118c27a8bcb179a030c25a853907ee2eec1f3844ca60f0ec45e9837b175a07b496692d50afe2f3c0b78587178a15ec982c0b125ff07c40d052cd97a64b3497f8bc5260a27e426a8bcb260e15fc5e792a701ba0a32983d30513f213545e584e317764bfc5e2837b175a07b496c87d9108a1f7c3ea83b117a61cf42ae84c30519157622b8463179e1bbc2ae870b09d61a342ca83e70a114c1697f8bc526070ec41d4816d016207c4980c59503414bfe1d88bd3259a0dec4a7894d09b2137c2c384c9177627e45e581f12536193c0698a69098a103c97ed1f302ba049c05380ad0045474622b846323a22f3a97dc1bf039a055297cc12b062d4bde96d91aaa5eb047c0a752f38e7e46aa978c16f0aed4bbe305841ca5db071c07952eb8dde158a974c7d510f94b9690c8a688cc7185c33152cd8c762f441bd8bd30e760ec45d681ed23561f7442392e525aa15ec2bf8bcf02de4b32973c1ef03414b365e9873b07521bfc33285770c864b32972cbd109ce134c4fc8bcb25c702c4970c1f102b94b7e23184c28e2705dc37f85768cd3102c262872f0a69198e33487130cc54b763a491aaa5b71dd43ef52d98e9646aa96bc7510ef2044296ac74b23fa46aa969c0d3254d4b469628666a59f211c33352c38e964b0a966c46317954b2e04080baa537132426e8bcb17a2034c32784c5175a102c94d9264a5931f8442d52c78ea21f92962d2bb0b611e1e3c387dea46748cc2d752c386760f0a960c6f10e194afe3218666a57b16bc95dc83d10b11dde3bb80eaa573192413e52b790321faa95ac6ef0ac14ace2429046a5631f9c3aa861b0cba0a4a957c4a301714ab64228836a5571bbc38651d98c9e4a9c8ec91bea5531fb43c9527f8f5e1e5a938c5f3042549be0b78bcea4a71d7c41a52478106022c8df52398e7a16b4919c837108a1c32913c3e708a948860dc879c8eef1ddc42d521b8c9e131290ac5e9252148261239068a3ff07bc0aa51f78156008a8f6c40b0a6947665e7845723a31bbc90451cb818603aa538c73d110f162c2d64885820e1a2c15a487b90f61e140a7488385a248e2440c1fd244102161eb808490f3150c8e54867865a219a43bc3b323fd21ce016924690e30804937486b8772494a432d27114e1217e1d9922690af07dc8e8485587964852427c0372465213630f921a90930f34426483f806a4762419c74b23ed20be01b91ec88bf1acc37043c987660f2213dc3b904f509660fd825884b707ec12d425783f6095a201c3cd080510261e6840886070edc181427d877209f21e7c3cf08bd083e0fb820e854307f4150429f83fa0a7a14dc1fd05350f161d983c487870ecc1e143c187660f021f0c3cb07c11f8e01b83de89e30f442784405879a1012203c3cd080d13be1e884ee8ed31f8c3b440798fc601e23f0c7e30fc11e263f187888eef1f8c3bb41b9907e06e23c7c83f0f1d203641f880c8fab20fc4174775907e1dd23c3c83f0f0d001e3ea80068f4b1f543d2476f8faa1dba3b3c7d50ecd1f163ea87c48ebb20cc3ae476d90661db240dc8331035211e42b88549017215c40547bb90ae1eea3d9c8570f6501464358050904321ac410484590f221da416c8791059200e43c88028f9f21e43e747b190f21ec23cdc8830f351d7e441875e9057220c4154805910620123e6c8830f991f1e44187c69087213c42f4829909e20a20b3c86502cd204e432881290032194400482790e6209a408c87310211e6643887988ea321c43a8481590e2205238dc8870e351e76442871a8f37220438d45bf908a16fa3ccc8430b7d1e5e42485be8f27211c2df41b98f3606e23c5c79903711da63ce81b88ec31e5c0dc475f8f2606e20b3c78b02cd01e63b4807880a31d8402840078ebe001a3aec75d000d1d663ac80068eaf1d5c00347518ea2001a3c6c1e10b5e20dc43c878d02c2062c43b86f10e1620d444187cd059a0d6e1da835a86bb0ed41ae445d879e1172230c3cf08c113ce1e884f28503080c140524383da49fa91fc59b248508460ff8210a44b07ac91251f58e9647d2114c61f247d036606c822888e70f5c23952178d16485a902c3d7240947761e591dca3e30ed48f8520b87ae482a8f5c3cd23d547361e991cca407166490151c587764712144c3bf0511084e0ff8212898f1674263425d8406)) (q (ReplayFast.packedGroup 6 0xabc2e293c7801a46ea9e2d3bb059a351a9e1cd610bce1794687923d1aa14efe1dd83bd01ea03dc1578d46a52b4a5429453bda77e073c0e08ced19124ef49e18d4aa77b073c0e083bd27794f0e0a981430646297a9e0c2c919d94efe9dd8d47039e07041de8ced057e352c9dec15506954eee1dd83bd05620abc2e28681001a33b48dd8d6505b6343a9cec54327394ee61ca885e876b0ed4378879aa76f1f1c3eb468983d24c32342c6890d0944ae7db912b05b6409a9dac5f523991b4e355853f0da54ece0968154a3a315fc377873d03c2481c1d091d0a76302c40f881a4a75f05dc37f8574a69b079c03384e326994eb606680cf00454b6e96d83c8a7570584378835aa7531afc18c53a78e7a15fc2d753a58afa11642649194a6ab07ac26a9354a74707ac27185b0a7431abc0928302a67b0e8c128933ca73f162c0c6539d823e1aac2934a698b1a29a29cdc68d05ed4e662f683e294d30e3c53453978afe31729cad1b500460a9418a4c6b98d613842698c34a72713842668b12a723134c57e538f8a8a152429d852f150930060f0858b18014dfe196811d0d5a0c0a9bdd37b26fd4e362a3854514813b9e0c381891dcd4e2e9c48b850b022b229c4c57f0b162b0a95fc615257d4e1e9c393890a76310c2bf8c4aa7132be42c58c3ea70f151429c8c6f0afe31c29bdc54726f54e1609b8536a64f079c9934a438afe290a9c1c6ef18014e060f3814ea6ff4df461e854915094df629d853d15154dee2a2853915494dde35586d4820b152454b4101820a04040eb4b1b8b0e16242be8b1aa6e705b41d2819e866307941ca873f06620f122c1c73f0dde160c99a5371877605b40eb535f81b6193c9af536582da0dda9b0caaf0afe2aa29acc1ef179e05529a4c1c707ee12f429284eb0ae54cbe2ca932502d2008a635cc47099a31aa98ec2610ca64dea985c65b01ba13125e2c12517894c1e1bf8251260d4bf61ae92fd23554b660f686f584a20dfc37a816525b20d7497ec7cf0fb14bae03f92e58c4e09828dcc1ed25b128b68dc8a2d099a28628dcc4e309aa30d2508c4c909be1364508478ba37203a23b8c78b01d104f60f580eb0ee21dcc3af883b027a16c296ac4f50a654a6e94d8173055d4a6e0d4929b05614b363168262a5371a242ba480b901620ea937c3a9034505a60b481a0a467047c0dc51f18f9a47c28fbc1370a6947660968534a3a34ab43854dad87e20102600c73d24652eee5dd84f50e4e15d25e9c3d907ae15ca5e8c16d03452f3e2ca81c50252049c973932523ed2f2e0da80ea978b1abc1804bbb89ea15cc299846b0c7d20269978808975b15dc0e391be974b1bc43778c00966f4c240c64a6982c21bc4985818c8f1b162c3c649f9825a47b24a7c4f523ad2536051855d8ede1fba207c7550fcd063e5e98b3717a64b542ae89f91796034c5e8864f098a063c0f8894f129a2e945e2858709b22eec207929b25fa29a25d2c55d13f22f2c0698bd10c9e46fc22b818f174a4b345d681ed25b21f7c3ea81f101624a9c0d2926f179e057c97549f9831e4b545d292cd099236b22aecbd313f247440df855d175947460c78ba513f24b345d691d10abb4b540c78bd103d64b643ec88450fbe1f5439e84d51796193c2718bbb09be2f1495391bf179e15fc2ae51d1838e068a5e8cbd126c227e40c78ba525aa4b3426e8dad978a36ae05881a6974b2e9459b8bd2974b2f4c5d6818f0af61cfc0f693350dde16445e74b91a63a0f2259bcbad07322cda569c3bb2691063e5e98bad0e962b4c0ef92d507364bcc2c587d9031e2f1426e8bd125ca023c9be935902be4d920c7cad3175a077c97987df0f1e4b345d2839b0b1636ac9328dad0e964dc44a7894d1722023c07880ef015e02a49ac818f1d3e057c0a281d7236629a25c8cad3175a077c97987d70f6e4b345d2858b07364dc496a8f4d23a22f2c2698bd105162e4459b80cb268609a4938903ca3a32b4c9b88bad03be4bcc3ef87d523b22eec2c58ba523a24dca8ecc58b25aa13842668bd123b22f2a99fc39726b12f363c287db07912e962bd8ad3175a077c9668bd307361cfc97987df0f1e2f345e2937717a24b940479359267e057c0b18ba5179e1bfc1bb937d80fe4dc496a84c917960a2c077864f04c24dee31791bea6f3181c20e52e595a62eb41cd937917764dc496a84c917964a6c972537989b24b529bbcbcd178a137496a4bcd95a62eb40ef8bd325e61f6442287df0f1e1f5439f839b0af64dc496a9265179a2f448ec8bcb099a2eec2bd83e70b1e2f3c0b186ef0e161584346937589d6143a8ecc0d323b12f362bd92d509c2134c5dd8bcb01a64744260840b179a14f4534858f03e62f3c0ae8163011e06329b8d37113f14dce1f384a4a6e34b5427184df1776489c5e2536f817a06329b6c24522d14d8e8d88452a6c3139c96ad2d5175a2cdc9668bd307324d8a96acbd3175a2cdc9b081ed25a94dae058863aa6d304ac0ab53678bee084a9b0d36117a54d9639f92cd017a211499f870d174a1bb41bb53639d36457c108824520714d8656981e115a6481c42087e125e62eb29afc40f098939667608e47047239629aec0e90ee620ec903535b905a20da9acd1ab031a4d5e3c787dea6ab030c0745353a6460f8a908c0ad24214cee0b0933aa6a305a40b58022a6770e3c99d478b8ee6) (ReplayFast.packedGroup 6 0x122469642bb9a2a08cc17e8cbf0f8216dc2f48d4105762f5c52e8ce901ee00dc088921f053929766768d1304660bf41dd83bd02720cfc52e8bd504a22cea5ebcced1a260eec5eb83571a3a0eb40bc8ce901ee00dc9524bd787760ef45ce86a317ad1f066748d1501ee0afc6538bdb1a5a10dc69a42b1965632d41588d41192a0e9e68c823304763212158cb2b196a32fc1588ced1a250ac65958cb5197e0e9c1dd83bd056e03d46a78d310ce21f045958d4f196a34c43388cbf05620ae469083a719d20eec1de82b7001a03d400c803719ca1bd42a784f3103a1e045fb4ce59a5233943f591dd08fa34b2672c0370efa2fde089817901750e9e1d38d4f1a6219c42e98bf71a261f0463f4ce18ea21de23e0c47b0946126c69c8d2900ee187c2a884f30f8211821d3d3f119d10ac66a783bb077a0ac43408ce107760e9c0ce851099c3350467481c10392347416c8c7f094634e40d18705030e2b52654c143195132d66658cb524c63392665c3bb077a1a0417382b0996b498c65a8ccb05be4f2265ac3bb196a0b8c1d44cb583820724667819f06361a341dd87250e66338437186cb15c932a62208bda994f051c69a4ca3801a006405b4c91802602da595cb2b192132561dd83bd0d020b841584c91846608dc65a4c7f8b8a174c31e4bf787760efc9ef4b97846608d411b8c94965708e411947f38d961a5237ac49b1aa116d62a8846084cb011c37a4233a7d208cc250920d27d908ce5cb823317ee31fc5958d6104ca09a4646423384ca16d412287f304661fcc13285b50bce4fa423d8b2b1aca1e8c3f68c9f27c20f82119c2650b6a179c1038b2b0466083a5cbc7f3172e2cac6b082650b6a179c9f4847b1aca4f841f087e50fe22fdc6518c8d0936329c65480770c3e12a41e74bf784ca09142da4b9784ca16d41228c9e8fe7099401c8031005631fc64f84a127d11bd625484068b6b2cac6b28dcf04ca081c9f4872d07761cd40e981c9077e32d401585b50fe61284251849b046636fc2bb84c71bb6371c6f3844f1a4a12a45cb8c31180a2fdc3f781ed0f4a1bd410747f384ca081c9f484a127dd16d665a8ce1192216d43f94c9199c234f41328cb50056081c9f48b2b1a1232446b9861f1bb6124c1198dbf041e4c8c6924d3d84ca2cac1348d611ae51fce5958d651b9e011c132820727d211ec2d993ef0926379c6ed842f095201d43f984069a1333841328cb500562cac69e820f05724f8c6848d849a7b2cac6b28dcf27d211ec3cf87a30fe21fb46928dbf0926379c6ed84a900ea0f3a692c26500564fa423d93f707c10996692826527f232140138cbe9a4b4fe413293e927e612846904c919ac22caa132cc9127d211ec5958d6507760ef41df822b045a010c00985cb04ca4fe469e8d25190a344c6908435094232fc03984931a5a34a4254861f10921fce3f983cea7f349f45954c919656324493e8d3c99232cac93e83bf16560ef411685fb0bca4fa423d8d6527c20f843f38755190a091c68c93f90cba186c362834d057232429fcc3bf051d4fde5958d651b8d4fd607c81109b8f10a421d8dc6a7e700e40168c84a7e303dc07c8d151a9e34c23fcc7f90f2549fe30f927f045149f61de83bf045600241de83bf24fa08b210ac009042935861dd83bd077e097c6b0825ca7df4fbc2f385e51a414fbe6df85ed1a794fb61df828ca7d717042e58638a7d32cac1de83bf045a4f9e2e085cb0c79482e312920a99234f8c9f38d15027232429f3c3bd10ca0d4468c53e58d461b8a648d28d19d108ce64882b90466345467482c52782347215dc2b907760aec1d48d1c99230ae46488d0985860b2468483bb048a0ea464d4c91846636141228c90a7c70eec1de83bf0456005415b85cd045908ce1dd83bd077e0ac415785cd002a08ca9f0c4270882328a9efc07f04c94f7603980a2a7b70d5c5a253bfa77e13c2082ca97020a2a429ecc61f079d2a5e28a853b152d4f3e2f182cd279d4f5e27893d590321fda518ca310a7a27529e8c725077a1ccc9e853d3819606e29e8c35106961a8c37053cf8ce6322204bc79f0f461d443bf809702254efe40d87a29acb0ef41df860b00b608ca6b0c5cb002608ca6a8c6252409343e3b680a499131b2434a4b93871e2d0a52ec3bd077e2e4c1968a5c96572cac6878d61048a32226a7c3bb077a352e083868b056d351e25083f49a8b17dc10a4b2ba4c62caa676c3bb077e4efa661c00b04292cae6618b2b1a8a33b401782e31a8e0bbc6b293cf1a960ae491b8b2b05de35942f48d509a8b330c6a78d45279e352c0e081c9077a33b40cf8183156a0c8c55c4d4584d635129e7cb2b05d20bb416f8d4f1aca351c676926319864f3c6a8d22f1aa14f3e0c1867301ee2cac15c882f0ef21efc14f83571a8b35149e6c3bb077e4ce2945d28b022148de33980f7279a0a743e187bf0efe217491b8110a79b0ca4195811125161a529e5c68105614f161c08ba6a7872b34565838315a94f061dd83a8a77f01fc12e53bd886a17f40238408a77719e407f84f0973f051c0884b8b90861a52595cb8b1a8e4eec5954b8b973e343c9e08b2b877a0efc9de8b8b07762e745958251267235125cfd3672792351c91e8d5127864ef41de8d6519da4efc01b93c5173e19cc14e87c30f7e1dfc42e81110d2a04e419f834b1a954f261dd83bd0562))) (q (q (ReplayFast.packedGroup 6 0x32f401b83e30fde1fac3c087a510861ebc67386e10d921e5c66685bd031e0b6416d8cd10f4233022ded3cf19921b2440b82b905ba0b7c64486990226334466085bd074620fa3d7ccbd19c61c8c39887af0d8a1ba435180370b6a17941f187e70eaa17bc3f787a50f02166c2ce886319a2084c660823905aa331465f928704ce335466385fd0c4e186c32e863690c7205c3d08cc1047233141d881790226043416481391992215e182834a8f5f32f401b85b50bca0f8c3f787a50f021ebc3cb8ccd10c6063c42b8cd1246a1e843408cc105923322431c817006e1cac0e582b905d60bb4170811319a233041ba8bf1197d1ebe65e80370b6a179466e83e30fde1e0440b87af0572218a3d7ccdd197a205c43192350d02332416487ae90c715240884857997a0b541628cc11992206e340923a902f166c2cc80f501f203dc66c8cc90d1613fa3d7d27119811eb61ec92168f4317cc3ccc2e904251e5e1238c808ec333549438cc48cdf16642ce85bf8c4a11c22dac4411901100639e870e87f71bfc0bb837687e71cfc377933487e315242c386d524e616b212dc05b25dd095e9c9939115ed088e5218a3e84431d34374418181ee19cc1668111243e0a7a091c1bb25d9031e2a48a30812f178c644405180a20fc41f9863c80a30144338803f004a003430e85d3012e03fc07c8e211c3617ac063879f0f421ea44218e2f02461a543648e3282470ae416b82b51c4a0d541af8e1f04d24932063c5eb0ba6031c15c82d10566388c1828e1d047238ca04bc0510c4a174c30e867107de00fc012800d00120f4404b8e1b1c5607dc2f5807503021e7c06382b902460b5c16882b505663894711835506be0c1470f8e1d04d2493493f87ad04421d720c0c5cb0c3a0f4440a87990ea213c428a84011a81031e10782690c4e387a04bc0510c4a172c30e867107de00fc00480971c8a01d406388171002391c2408d61079d025e02885eb012e0b340fe861d0ce200941e88223107e215c3cf87a30f421efc40a87990efe210c14e84f123b61a5c34a832d0b6a060439c85fd10f1088e02885eb012e0b340fe826900a218942e5861d0ce20fc41f7800907a2189c31186211cda32346478e710c7619b47398e6f0e6e32243648481088621746158bb10f321b9c1a286b50bfe17f4118841d1cad025e12d82230bd60b6c01f82570c4a172c30e867107e20fbc012800907a22074431879709e21a5428a841d0b6a17f420083fd07f6025c41f82690c4e39ca04bc0971846194c25f45b587de00242e58515083a189c73582691d6a150c42b425b804a088c2f58d2505b600fc12b861d0ce20f443c087a523b6044441f8181030a09a404a80070236096c2df884310321a5c34a84f309e21bbc39c83410a8621ec386425b8b960fc41f980090442096c2da86271cc6344c72845b59a62399212dc67107de00240a3888309e21454200841d1d69088e01f82570c4a172c30e8671004a00341e88e451c76189c03a8e39018e207440d87810f5e001c69c8e3f1c9216d43c982231c7a0b4c5cf42238ba6187416e82b505660d54182825b044638da2dac5e31c99153e03a84870b69031e1f7803f001213c40638e4884af07dc0fd86271c71031e28a8517018d048e09182cb059a386a091ce2105b638ea063c41d1c8501460288ebb007e393c0fb8e3501f232e41f883f3004a0034005800907a2189423b854f0ec21ea440a84f317ee13bc2dd85b70cde3a146928ea31a6234f473a8073249a095c3a88355018e048c15a8ed1057234243d1877f022606040bd81b90fa6371a3b0c3f1007e393c71a83f3004a0034004879f1a5235ca028ce35007e393c1f883f3004a00340048d851da203e42f38d2500ea07dc65c83d11a5234c46848e750f3e1e8c30f87a90ea21dfc926884d02260444063818102f6046c0dc87610fa6371c3cc8d650bfa01426e3c6770cf20d6a6c2cd8509023b0a6c2c009001a00941f98e35007e393c00582c91d0a0b547518d3d07e20ae46b980750f3e1e8c3d4876d014a05e46988e750c3e49341aa83aa9ae734247684d3d84d239d43138d3c9a4b09b46924d658c3e1ea43a88799044621326b0c4a70952106c7214d518e5215c26a0c41d1c5134f61af82629a730b640c191da9a63189c31e4d2d84fe4b92694c2690c7a189c73a4d098bce083c16482cf04723a147498e61060a34242e682309a4b0b540c191d3041d11d631284749a4317f421a8047080d09962fe843504c9345627993d51091344e18282309a130ae416782b3060a3a4a676c305056533a63c0811099cb1b049c24cbf8072083a642cc85041d32d695b83e4994f2cac1584c9587760bac1d44c858f7e1e7a5fbc0ff0cf213ca5ebd3d30f390016002829e973b17bc24d8b8d8c4a18f23e0c383165d0aee3f0886e85630ac468a8d21197e0aec3e08ce91a3a0b1411983bb077a0efc6768d1306ae2e3410e8b9c8f8333a415c8d1d1a2a1f040bc803701ee34d408987790efa1efc3f58ced1a260d5c14f85b707c610dc69647c5853e1f143cb4bd590de1f841e44a5d8e8a0f223e0cd1d19da344c1ab87c107762974573839915b529761dd839707462fca3e0c3bb156e2d0c17ec39b169d0aee1588d151a420aec68c93c1197e0ae41758ce91a8203dc2f4803707760eb40bc819d022634e43be87eb07ca) (ReplayFast.packedGroup 6 0x15541f38a97154215f45fb879f08e6141c3b087ed005e32269458c889ac3166c2ce8d5b250e37226a6c59b0b3a32949438c8a9a8f166c2ce8d91250e35323b0c59b0b3a1d826a0c239048a322a69fc23f190d31762cd859d18b934f6250863a9a7301fc130406f8d021c8c398806e99a714ec2a48a648b6b16d46694d298f22012467582451905349e943844a9a0f17c401e8d4699e316642ce808108f132f62cc859d092a11ca647c431084e36ea3d2c03b1a891e460019263197900c607f86790f89000e2cc859d000600c431284790016495c675471b8f221c6a107c40f07c100c600187af006209a4678406f8dd248d2018c0030cde11ec01880490bce01bc3f78c8f1a4d01be2cc80030b3a189423c806f0cde11ec63e803100921dbc3d280a5041e05e415c83b11a0e062467b4d27800619bc2498cf89a4b15740524cff9a4a1f9a67ec44110a9330e2f28c8e996f189c1314c8f87c231be21e84391bc531762ff85fd10e334449438d2686bf10f494842a183da1d2c1e491fb2485010e2ae83e080070d7c0248cfd18d201d462e8c6f19f217940198485084e0f843f287530f7e1fc467f84a9080e32dc1e78003008633bc2dd861d0c3e33c413f887125ca08ac1aa800b05f6495c1508ceb19e60c146614c6f80921c8c3988c6f0a0e343468286e10d9214043d185171a0131be2188d0498bb012467d859d0b364a1c677823f19050d7e04781c303960d7c6838cfd034231742894c698b3616742ff85fd19de4a1c67d4c5d890e343402487230e62341437086c918ba323c63783e718d1323e2248c8298df160457f4c5d8b3616646378c5d0a720f9c6214c698b022c2a62bc2451a6d30d661a86cb0d92366a61acdf90da236725fbc59b0b3a17fc2fe8d57250e37122d1c4d5018607ac99080ea8b43019405045558b3616742ff85fd0a3b354c9438db28963166c2cc859d186a310c61e84b30962168c2d085570aaa147c28e9220970b038c6f14b198b3616746ae92871b951fb62cd859d1ace4a1c6e947a38b3616642ce8c6f187a31a41f3845918ad1e7e2cd859d0bfe17f43b6cd5f250e37322a7c6270c6d0d7e04780490386072c6838cfd0342121c03a854f0eda1e7c2828cf90bca00cc64787e50fde1dbc052818906be33da3cfcd07011e070c0e581a11a0215442cc938917091db603a848705721e7c40a8b1919d6179c018820f0f461db43f680a507ca062467c8cf70a0a0b9468083af19e52c6635182ef05da33dc67a81891a0a1b44563479f8d460ae403a84870b321dac3cf820f19d60bbc1768cf719ea0624052803319f214146808d050aa21b4458c420f8bce00c4107454f8092153c5fb82ef05d633ac661c24319e92fde04781c3039606841d8854f8bde33dc135826d19e233ac10986270bde1cac0e582e706ea330c13143af8aa22fda1afc8150fe2121c1d78d291a0215442a78bf70c3e33cc1af8cf09a5317bc395859b039616641ec92170a0a19fc1bc8cf91a0a48d410186270bca00cc1f2843d0d8a177c31b87e70bf61974692c7550c35342e17791ba9a13375c2cf8dd4997f17b465f4ce98c4a11e261dc4d3187532de0278601080d01260248cb6962316642ce84a90aa22c42024c0491bee05146854ce383ce33663a185ad191b49cc36c4c7d892e19ba555c11f03ce14f439e929f0b591d6e3ad87ea93af32e42844863890a0f92024ca310091205e01f91ba8fc733a43f747af8b321674045862f08f113b634082b4809301246fb40c9802602d2024c0c9102e1274064847b0f5e1c8c3988dc1009237f468486e10bd214ec29c88dd07ba1fac42184ed0d2a143c2cd8599242e361c1668d0a89db166c2cc84ed0ce637c490b8d8680933704064881708f6275c3d7868d0a06342c6f8803701f2145c28d8dd11556218c3f187e50fde1e0408883a10091218e21f8cb68093032440b8049092e3772024c1e113ae1cf42ce859b250e358c0fc80f91b8200dc1e588170af631f44318ce300ea05ec3a880490ebe21d4387486390c60322555c037021a14e43be87eb0fc5032640b87af0b32165c0bc80c91bee336429c85070a0637046858df1006e1f8c07c8a3e819337dc2cc88170b2e05e43d7866f1bba032428385031b82342c6f88485006e03e4671810d0efa1fac55086a3042234fc2f6853907c52a862cc8aa108b23232550c59d1a4903263d787230e62167469440c5818a03243a849d78b3216744eb866f1bba2aac5508459153134a63708d0908b2349629d8a9e9a1316643d787230e6237dc3708c8c99b31c8c3988df70dc22a5a4ebc8171bd2128c0ea81c30b3a2a8426a80f313ad205e40b8de899ab070c0e582110341331e2fb82189973166c2cc87ac991f123c1f24c8d8a762aa262cc5990446070c0e5859d0afe15f49b08aa115321d0c0d081a3011e02c41bd89d714fe13540f580c32619088e11185810b162aaa5f8c0cb26852a8e2cd859918a615fc62c4a4385d20ec251fd2310219205e40b8dfa8f5f1ebc518c1d103860552441c59b0b3a220c50f84c91451220e2cd859d09aa137c62647978f2e0f2243dd2bb0ccd218e6f48817094637ea40bc59f1bed1ebe2cd8a550b3616645518aa70afe29ec0f6839907e51e5e96787dc8d3307b43a586ef0afe0e549dc85bda6621c2a2daccdd19c616d42f287230e62)) (q (ReplayFast.packedGroup 6 0x1c5c3af44af8b3616641ffc67f09fd0246379813b191e179401b83e30fde1e041fb845101220ffc2bd850b0b36166433f84ff001a157c65881431b3612bc62b455f8b3219fc2cd84ff01ea00341ec9217028e051464b8c93095e321c1648113030e14f464e82eb17690ffe04883ff0a0637d40a28cb287ff02440e181d102aa04ec1fb84510de6323c2f2803707c61f9c3aa87e5102a1d4c2af8145195a03e41ff455f9962050c6cd82450b6634da1ffc1e707ee0d7c398938f028a14f430d8cad18e6100c278864309a61d1c33a86770f364a82048c1c303a2055409d83f708a21bcc64785e5006e0f8c3f787670f021f9402687230b361cc42cc859d150a2a1c54188c707fe1d843d1809101ea03e407b8ded1afa4df434086e90d4633b2048c3ff079a0434062875103c2058c22d855f18f632c46f6806d0a42135404887708abf147c28b8c79239e157a3d1c1c303a205542ce8a830b322a1c2cd803707c61fbc3b387810d1a140c33f84ff196603d40368bdb021a13548e88a8c8ec3166c2cc857b0b02142c086867f01ea13fa379c13b191e0fdc0e8859b038616646dd8d29194211440aa8145150a2a1c28b8db90a062a342bf8dbc8d9f17dc17782128bc317bc2a745b38bee0bb410944b18ba618da257c5f705da46ea204c2eb06a501366ae85b3009a354c2588d28809b34a43b085e50b6604ec2188c77079a0d7c2cd859d07c61f943f787eb0fce1d4c40a8781108620a43aa87a31abe2a842f08d5b0a2e13c42778997185e102433a86f3018a01344268431021a1534367816303c206e43af879d106a12bc2d745e18b3616641ec92170a061782550c59b0b3203e407b8d5b0f5a3522426c5b3027610c41af859b0b3a152430d853d185e134c6ac47a38ec204ec21885e507c61f943a9835f0f4610240238c8a8f4715ec3b0813b086217941f187ef0f020f6c2cd85990a2e356c1ec92171a92144c07b87a30a7a2f6c15c82c9198e34423d1ccc5030a14f408645b382760fdc2d9844a816b006400680b48ec300dc01c87911a2117866a493cf1acd16ce2f08d57027610c439187310b66357c28386e10ec2140442687a28bc331f42f044b1827610c40e181cb0b322a846af84b11aae32f466281a1030a2bec58cc57f16012a8609d84310e46166c39885070dc21d8461e8501109b145c6ad44b1827631dc6af84b1109a359a258c4310e461cc434686c90dc212c2426c5070bc1205e0fb883f244621323b0cd670d9235722f0cd5f0b67167c6ac421987ce02da09dc13b0bc61fb42f2851d0bc2361443887911a9a07442cd81c30b3a141c0aa876d16320514283803f043246ea09dcb1902760f4c2d987ed102e36144388791154235340148145247a0ae464445b39b0a21c409d8d4d0f2207442cd81c30b3a141c58c8155028a16cc9438dcd247a08660e181cb0b3208622d9cd4d1b0a21c43c8813b163205140e181d102aa141c0e585991abe48f410cc2ef0346088a09dcd4d1b0a21c43c880290b36167428e83cb088221cc3f7878118b24a1c09d8d610b6617dc2818b191abe051410c45b38276358428e83cb1a9a21cc3f588430ec21fb209dc51d0796353443987eb108636144388791154231a42d98c5d0fda4f3c09d4c5d8a3a35342208d8510e21e445508b19028a2f6c15c8c5c98d33614438937505ce31766c2936710e1316628e83cb1a9a21cc3f5884318ba1fb43b0850e82770f2c43987e5102a1efc22082cd19522f6c09d8c588ec3361443887910b3616641ec92170b664f3c58c421995422f6c08682b9030a08643b04c5d8d1a14741e58d4d10e61f9c3aa87ef0f0211046c288710f222a84014835f03a2166c0e185990b3a2c640aa8451028a2a145418a8717b6043429d861b151a134c8e848718b361674438451d8b36167428e4c598cf20a7427893a10d5e4a52550c0f901ee2a846b0868b0b652fde182834c973f17042e586369543166c2cc80f501f213fc6b048178b36166433886731ac2485c2d9479f894218f22dcc0f9173d0d7e2ff85fd1a9a0d7c15c85fd0bfe17ec39581cb048a091c62e8d470f221e7c90e85b91aaa35ec11782c504fe36841bc83a88f3f48f42cd8599001200548dd85c50bee17d627f850e8b7348746898d548b67166c2ce8bf686bf17f42ff835f1631155601b83e30fca1efc07b829d26fe2f6a1afc5fd0bfe17d43f685b30aaa205c1af879118b916ce6948aa10bfa17fc2fa87ed0d921cc439186e10b6628c42808599155231643cf45b3954217f42ff85f50fda1b242d985b90d2a21843bf8d6101f2361c0888c5d005e17e48fc876086bf1b242d985b906bd2a8669485fd0bfe35ca40bc6c90b6616e421e92928beb17f42ff85b30bf6166c2cc85f51ac2141433f8c690aaa13fc21e80f5002a2f6c90e8145194917d65508d650bea364440b8c5c9b2317fc2fe8d849b0f00d40884aa1954217f42ff82ed18ba36161228d4c9ae705146a64d658b6616e42aa843d18d203e401b8bdb07c61f9440a853d09e12a862ff85fd1a8e2a843c8824318b90d7e01c835e954317fc2fe8d4716321b4439887230dd207442cd81c30b3216740a3815711ba2a8407c80f71ac2485c5fbcd7b250e3522550c1d10386055c2fe85ff1632351c0a387310e461ba4368859b154a14e45458599155216cc2dc859d17b6) (ReplayFast.packedGroup 6 0x161c2bf8bc2a3ab16040b191d49507134c54152d1918a0cb44ab480b899a0fe42d8880b26354b3e271924c8973032c26684b8a5970c541898133045d052e39e810b0b16052a95dc4f70a6500c60fe8030a53b4a742d652b78c4218da714c595034d052e0ed85ad107220dc3c280bd1c52052a587c657161d4aa6346850e9ae70ba46b952a58a6614bc09a841a924f0f641ea852e8d1708141ec868b0bbd22d645988b50bbd249649289270bbd4a7e0c980baa52b0a9c18a5293864e371a948c12b068e49525c0c5450a722e02945c68b0a1d1c4631f85348db713dc91f46d78db61c4436b527f83c22772939c12d25a949364f784cd13d516ae0f085ab106e027c05e87e6a477020c1304c51a47613642668c50a47730b42648c36884f465c8be84272311316608e8c58a46f207c9c044b9824a12e2911d3090315387608f8e1ca443488426484d91505488654084cd151d487626484d9180912e61fc86af0971485e2a392078e7a4c9a8fed1fd09b213345b651fd96c213245af51f7908a4aaa8edc7210e5e2cda4f1c4c913c5474e3a185b0a3a3026c55d51cf8546477a865d0d50882432a8d2c1370631463e0928526a2e71c8439786e0a2e3128c31d4d5b88464122404c4e11ab512e640484b8a08f30f48314b1783e22c5a821c81f029d3b1e2c5839b1b9530f661e90469d77071418c4cc58e9647f46624e618d5614a26adc6131cc11e0e6ad87829d731f241814eb3956a0e6c5a04eb1836a12e26f6d1711bd93a9672390470882418a730c5451cc13a4e01c83e49cd7151c2a48c0c9cc31d1c968486d8a921d0c0a7886d0da9395e09b83169c77151c9d14867852e439a2a5c54b10cd38ae2a48dde9ab71f1c181485f83be0e6c42f4b378d3e1b8238dc82d0fb106b60b18b372555054638d8d5a829b05440d6814c9c5306c40c5478d8e7a1e32207c40f07b9388e02b82309c3b079498f4dfd910a0c62646c743191937ee0bb83789bef016c1174c1b899a306a6eec0571bb9374e3a281e51ba537d60f28df1878a0aec36c4ded9d9646947554c478a8e15246234de98b1e13d42844de78e721a4c36a4de38e86079c2a485b0819300240644de18a7629526efca590a7a2e026eec309046137260f68dc89bb701f40c880ba9ba74dfc9db83c49ba315145274dcf833a144a6e6c19d0171372e92191fb198937263a593471989040608084fe991b151464685b09b8f1ab436c4dc5a55247726e0c547149936ce6d9839506fa2d3a6d9cb4307122d72670cce1022536861bb936502ea02ea6c8c1f1033d361e01b8d858ce648526bdc67301ee0a7a6b9c2df06e90a7607b829c9acf004c130403187a200c2654c5e51951359616992368fe7178c3f94c598a8e31626b1c03710c535862bf93829abb151c9a6470f8e761c3a6adc1e1273d2f3e0de8bce9ab3138c994478d87121e32440c2cd110102161df808491a70784469478b83d61e2a3f3c5810fcd355e2f786369aab0ee49e944b7819612da6a9c5952649344e0f59310842f07fc10b4ca58bda329267ec38f275533b60ef92f299bb07849034873879621ca41fc1f7107d33163a583c2997b034c90d404d809a358a652c03907c1323e6478ca512e60e044834ca587060e6c4754c8f92ca262c1c788ec991710b421c9042991308141018c7d875231ee1d8816d06f131e62f28cfc892b00f424a92ca98ef159423b4c738d8247da515c591145531a6356830098bb16bc40584b8945713d42ba4a159456285426a8c308aeb05bc2ba4a2b89c613345154c5980d60ca49c04c5798ae111c2168eb298af463c2178ec698a707140de81a0987301540eb4a1d89b2138c2668a1c9447138c27084d9144512d606184d509692de60f880cf03ad10a66298b79085210d461c4b7998a62de4754842d1d59314e62b842918a630e262bcb791d49314e214844722dd31361a2822c987330e48c04429887610a261ec42708724132214c4410852463261cc447085e45ca5bccb791d82109c7584b798872108c75c4b178b3a034c0eb4b1183ca052a469c5810b59234646888d30bbd2a5e3628a970a922a423d1c53b0f4526fe29e89be961f194c2ef478b8182139c3c59224954307843a5933e90ef1d2c43b4a998186135c32184b8932f1a8c37347e782c61f9a463c1e1031521360f584d5274d1f9e0f0818c8f471d0c9bb477190821f848fa47559bbe1ebc6ba429d8ce60a72337c59915f6162c622455185b60b3468b40918276070c0e58599012214143aa877119ba37b40018507034237d40c287a30aa219bc6eb45518aa2121c58347a3800637d40c28de31622124c6eb4771812214143b887a30a0e37ba3d1c13b0122145c2838d29027602443aa84310ee21e8c0e8859b03860554659814507ce2a123d1c59b0386072c2ce850703421e8c3f38b0f099237923d1c59b0b3a31346f284a90f451f9e66f859b0b3a027c6f284c916f11e8e3378dd88ee304ec21887550122070c0e5857b0ee2145c3d181a10fce166c2cc85890b02314a3f3c59b0b322c142be8b168f47145c2bd859b0386072c3f381a10f451f9e28b859b0b320f9c2c08c388f470f9c57c4771812214143b84755812204ec25087548ee3167c6f047618afe2a623aad3b507ee114a048c0911a511c5e40a84f08de7134c5b0467581f203dc6be455f8ac2)))) (q (q (q (ReplayFast.packedGroup 6 0x50b61a392f8a8571ad437054298d6a102c8f681cd0989509e0f48065284b4b6c075429985320c02a11c0650f0f4e043c391f49cc3047c2a18e60a8431d1ca104bd58e860ccc5ea87a2a84307ac27385b08ab70cfc8fa45278c920ee43ed87df0fae20846aa879b0ab6149aa0fc3bd06a221945cb8d18a68f1ad429a4cc785de331a97ec0b3034d4bde20b8bef0a7f181c39b43f98a7e0fe296ec20105110ffe28983ff0a15015602a8418983707a48d548538e82306a1fcc6430e82184c333885310b220841fc40e9a5b603a21fcc80d07f14b462ea85c70c6d2cb659684bea5772ef494acb3116a20e545b54bbda52a2ea41cc8bbca52b0e441cf8c0e9bfb0f6428540eda5ee03b2596c41d00aa46fa3e0cb2d0f822ce23e7c1dd074602640d647b9872a1cfc2de83308a9718642a5427b826e31cc8eb87c51bf906be3a281ed23ea15149a3411586fe09443a48645022a09ec0d781b325f904563dc87b70f9e1f5c1ae81ab25b9043e048804880030454000810e9caf1ae495d481b85ce206a715c6bb25291b6e35c86da9bef1b0472b47c58c1637da0fec1fd0f890fc639c83f097772f4c5dd4de18cb6193c1474ddf9bbe38ac6f049bf8e8616b246dd2d1137e236a968c5490a76234245ac5df116a14f448f519396da134c5b9424b84961e9c3ed518d96a64b4455e468b8d16475a8b7d18d22de10c48c0518d887a10948c64c4f89c213642668c4ea2fb109421e843723193dae7b59193090a45f2a0ed03f1e9e09a486250a9829e1e1c1e04f6589063d927fdc269217d3be677d847d1df13c2e7858ef504723d7a725ce4b1ff6091411b90a8a3cf479c74646618cc24ff295ec747257a1992379c6f316cd506e43b8b509c07385c11e8e02a8333b2c72d82391c91505e8938e8d088e44b2964ce87211208fc8894661a5921982860d0c125b94fee035814ea7f32a0c54453d9a7f630a2860d2c927f101de03b93d89cbb3d2c81d8269218138161338e049c97397472582391d9d505678182371e2d5046a088e01282709ac71c5411a6a609a472853539c0608e470b53239e0608fc7764ffba0da08fc7fd4cbf997e17b401c93529ca7394c1a85059a0b208fc7fa5091867a0cac59d4ffd997e4c8c6524e5f805a3612729c30505ed38de7f88e531c9a38dc11e8e3c9ca7394c12182351cbd394e7298e909fe33fc4123823b04823ff27f8d0911fe208fc8175091848a08dc84846058c0a08ba729c2391ca5503e01692149ce719c43398e7e9ca339cc11c8e508ffb1ff47508e3f047239523fec7fd207e08fc7f947fd846e091484d43cf8ffa0f3aa06ce8d205608dc847540b9d7a091482f49b189b213844d850a19d7a417c11b90a0a14b300c19d8a80a11b44a4846823f1d1539668528e58a813446474584412251501e847912d047e3a32619c4c91865433e7e9843b1c6541fe83f823f048a3fb283fd00b046e41fa852d0a5047e09147fb50a5a0c608dc85250cba19639a473984391cdd432e8658447219d5016a028ea11d2a10e474d5405a80a111c2209138a80b450421d915ea8073e240a1902aa80350045748b5107162fa260acc1509ba13846015401a8020e5c1c08b44a8032aec1bf8adca7ff2dd42a48a50a5a30e041cb8b4696970e2c5f54ae396962b141bf8ae2a243003c00d80ba9837184c3334c0ba5a24482602cc1b180a302a60dc4e118354ff63a483c8a7f7134c61153ab8a6a4dea968d3ab067e4b429fcc7490cc9433e21d90ce980b134c602532b8e8e4caa60acc1509b2302a9fbc1ed0e9616c48fd91b88cc31d2433053f3828a3ed29f8ca590a8e2da25a5c39707022d2a9f7c0a9015e46d29f6c1bd039a03ca9f4c6ab0a454f8e2a48a389ba315246e85137a7c6122423f9136a7c7455423e913ea7470f541e9844ca713041c28752238de20584911870ca6770adc17b417382e64e22890d3a311b9379e2429120941b276c5064c69838a073404691b286b731a40d8835a93ef27dc26689f293ff135460242bb8576379a443c7390a92221a4edc9db13ba0e3c4ff4339867215240a552efa5de4cea1c3c38707122bca9f0c71126f5276e1c1839b13b54f7e15d9376a7a70b547f053cf83da16c29e4c8450e0d4ede0cb81f4a76b284450e8a0e945f133451745f58b1e17d2827ce49085e413a063c139018d4c9e7b084351ee926ae993899509b226aa9d5d2d1064e22fa9d1c989064a2582541c4e115054e7e3a483c4a7271d141e25391a7222c341c18adea7233b1c1c08bfca71f180c20f538989fa15e29c2c68105654e0e06984c09be31d146f8537d819e01726fac7451be94dd627c853298c331842c58b08a31346249b0d361088e10b475a53619d9610bc8c851899d7a462421a9196946f07b40f081e7146d4d369a6843d08923a529a6d141087e3a829a1cebd22fa11048cb533f98e64dea5f7c603082d2bbe60f8aef071e2fba5efc11f023a2f7a388c9270e210df61be8393072a2b9a994d329266b151429d8998a653270429c899ea64f13342648990a64b25d4478839312893ac603e807b03ad14a602a841a87f31aac1fc8eb10a514c8614b8bc4a63f021c0eb521d8012004c05d4c11a43a30442668c02a63725dc264897a8d1704dc3458318a6231104709530d8b1e15c2984c7390a92161c2d652f3a67a4bbe8d692c0a5db) (ReplayFast.packedGroup 6 0x25ec44c84d50af624644c680bd0f9f165447740bd83d61cf42d78837017a0f5c1ec83a3031a1f3c600815f13061bb42bc543587b215142a3853913122314a1a897ea8ef0f541ec812d0a6151d635a8926a8e70e3c960546d8cb651b2a38c9670dde4c644c1546f9306519c477546d87aa0f5c06e84c6a8d707140de81a2a8d3193c25f546782de2f4a8e1c0dd238551960f781a295970a8c56552898d6e0c4c94492caa8c70d1c9b4546189ba4af29e2c1ef26e10e1e1cd838686fb0e1c1be93c4a03f407c16b8caea03f407c7c582c71ef5407e16282d9203d517e5238547166151762a2854914c1516e24b91be8fd31fa4274544f85460d4a9e1c3832581159e2b387009a6b15b42884bbb8b1e2eea310c6210c461cda64fc549023a0cb49c0433987420ce2345c6c10d1509663128c770bde096469a850a98ef31dc24b851295df130c64f4ae395c62bba989c16f0e01410e357811f20864c4a9bac6b526e94d6e39787210dd1295e2a48a56903f047c29e814f103e14929a5c6070d6a107a98fc48b00660f822b2c5970aca143a905c49b24154b7601b83e0a2a717a42f291328cff456c23e915284b319fca1d400586ae001412c5201892e480291bc53b0682047c91b8e60a5af1ad4374529981a650fa8e9c6b50a6547460f085810b5d4696a2a942a9f9307ac8e94fb38256388a6d3d299000127266d3806900d627226d3c9eb00ca293a6bfc6c1234935be205943c9a9f0bb417391de993f327c9434d03a3a227aa66dc62b0ad611da317c08b0c5e0982665c2cb05ae0b6c7d34caf995e0b2416a90ec995f3f241618fb296571adca1640ed83d20e5c04c80ec835b16140d64387a7860df41c38ada88e72cac239922f0ed9029603a8189090e0292424c493171911ce11981cf03a607040e483cb16564f346b78cdb006601cc68188490572332c6bf80f71a9e0ba432f8473195d353e6658d7f1a06336c04793cd1ade0eec0e081c91b4e067c135818306ae2ada665cb2b07b6332a424cb2b07b621246bf8ccb9996353c2874849a782369c9e68d6f06ae340c66d808f077607040e48da7033e212266dcb2b24c6336a69ac4970c792cae5958d34a5673d842118f5aa233166c9a551178d0a0ada63bc51318ee143a822c48507bd3cee142822e9e7314b420f4f0f83e2068a6f3c1c1039e05526f2c1c506e9376635d831706320a9c1a94d678b5e4d6c2b143898e764b02190c22d0456172c6b3425d87120c82041c25d01064c7a6dfc33d23e936f62a385b08a9708742a548cd866a0d040c748cb919a232c0114bcd829a07945e64d839e2211f47874d719ae24acc8294d718902122c8224d5f8bae513a69dcd3b1e6e3cec23e8f389a7734ec88c8481222d34ee2458de68abb122c01983e10aba02825fecce909492d1e5fe8b7707062d1a5fec39906fe2ff2678d14922b612a48a946358baa171c31a4cdf8b821072659c20325b9327e8eb91b098df31cc3e28df695971adc18a489b807e17e41fa4849858a060c565476d993e08cc11f8dbe88e707e4022814325ad028e2a4811f284502566598d711b7a0254a2d8d3b0f2200a43b6804918de379411f91f90276170c4248cf11bb10256a2d8d3b245e379466f80e30386075407981cb28b634ec0d0879100521db46c1804918de166c2ce8dbd079611cc63c87e50fde08fc3b78d5f01464a1c227889b13be02543a844739bca122c2398cde98df31bc6b88dbca77b07ec03987509ae3516c9178d3a88e716642ce847b08fa11cc6ec40a381464f7403a8d710f5e37624a6c94d10a91db62cd859d008a011c3b651e38a2e4ef2661c23f009132963629234909311f42548cc323c62122637cc6f00910f3e23e83cf1949516e6599459848a01226f7c2390091360e07c80f71b0632e46f753b589ba4ed2a10c039006e3dea1adc5f124010c8619082970de21ce4349835b10ea1c221adc7c70f9a0d6a8fdd42123f64ff2a2bc6b50a5d515634f869b0bbd514e17291dea8a304b48ff45bd8b7a1c222b9c4f50ae54e4e3859331272514de29b84c4a89f172431e544d8dee177c2368576a89705dc37f83748b7b21fc3f091aa878b16f41e254498d6a47b2a23c657082a1312a1dc3d70bde50ea33dc67d0cfe19ec0e78532a88b17342e8841528894c361a4815888d311a49865445961e12fc262846d039a4e742ef5333a6660f12a21c62508ed14de0e68536a88302c4252531982ee4c6237bc6f70df6177aa1fc64f237d50f606984c4a87718942ef48118cd61cda3ffc8110ffd50e63a6942aa86f102c65e408180f602048df54358d6a48fa9dac7470b5d491e327924725c933160f68cc494234ed450884d5184550ce1de86b70e6d4f7e02d93dea3a302748e853df8c16106a9cec6bd0a694b361b392cca573019451c51ad80ca29ca341c6870d061cda6cdc6b90e6e1a1c29b4d998be20fd21aed1ad06b9204e5408065141d1fa640987e88cfb19f433d873683bb07a43a293df079106360ee83a30132063268ac39923551e1e06592b88cbf366c6cc81d68aa71d2c0f683c90fb621a435586d90fbe20f42d8811f0f0e184c19f86ab0e9607b41d984d30cbe0a841e487db0fae1e14410879b162239849ce86770aa603e40238d148f0f0cfc3c354318d661ac42ef54238676508aa17c64309ae1992a12c1e92849)) (q (ReplayFast.packedGroup 6 0xf541ec87df0fae06e4172851b228d12ae18082350af612ac248455988962322255c3d307aa12ac4e184b3099a1466225899889670e6c3a581e10b5e20dc5a688450d1a157a255c74b076607840b183d507b214f43cd87cb096614648a3851b0ab21d7c25592a08a330b9425492a089671f2c1ea83d90a3212cc2ac91468f370e6c1c989c711c22544351834905f114660da874b076607840b184ab265912b60dc87950f3a20b43cd44ab8f960f541ec84a9095612b48a381b90a321e723e5c3d507ae0f648a1851722a11f1e1cb892086030f541eb83d919ca249c298947528ee1a9c393872f022e07140e68579098e302c42883010f961f1c3eb889911ba27144dc88b1120a076c0b18d551276200c05e48b1a8ea0f541ec8531039a0f5c493872f098e26e40e287270af22714a3b88dd0d4e045c42883010f9620f40f385951366271c26493a6913308d41ea83d919ca51d4a3b8531037a302c0e285491132067c4584899a8ee15241ea83d90a6207341eb89270e5e131c46781c50e4e15e446b86a7022e214418087c70fae1f2c0f081631aaa22e452e80bc90a30f541ec947728ea339445f854912c11a963528b4c900f40c485c82691e81200e42f89c68f9f0f5c1ec927b03161ee64b6931913751eae39f83c28317077c0b1818a8abf1bbc39f870a8a3f0f5c1ec93190b220eaa1c3c5d90b8e17542e788d11376270c37787b8846b08d415c83b10b2a0e1a212c3d507b2406428b9012878b0f541ec8faf0a2e3ea2172c82b0a2e147c2af4235969a0dec2bd85d90042171c1eb83d90d1a0b943528951046a0acc15a931912961bbc212831b068e22ec248873f03ca0f12212c6b70b8e17541108636846b109411a42e585d60b9411a44258bb2171c1ec82eb0d4a51d44a484250a2e406488082451cfd10961ea901321f6091473d423587a608d480890db048643ca11ac7ab0f9e0074a10842510063e947bd8ed9197e09a411a8f971a5a3e3a401c4250a2e00741eb80f91006403477790150b7248c48224803884a17b465f83e317b61f940a387531e5247ac13490831a5a42aa3e7c3d307aa0f5c87b90ef20263ea479690dd284217b46b192310b711eae00e83d307aa0f64878901921f23cbc8708425197e08d413490871a5a42b23c6c4a3017519960e58736875f00e42f68483196a0eba114c6b7062503fe07f8357053e1eac114463582da0dc22eec427084610e48c845a988f60e1e2e385d50c790df61c3837c8b1b16542844521817a098225bc3d307aa37b425b44cb85460c4c18887271bc912de25b85210bba16a42c690a7047608dc26590688b1b0914123823f211e16347fc45a99cb63b2c11c823d1c92163474645218b5214847658243250a3922290c3d51d6a4e8c1ec8ce513323b1429084b71d1a0d0c1a284911192267c0f28745172116a69d183d507b233944cc84b707a64a142d4863506860d1424888c9133e07943a286ab07921f6c43492a90da918d69d185a907aa0f5c891911f281a4a0ca3691e9132916a612092088b1b0bb45a644cb87a60f6489682ed0a1d12de9d184b7099616344a285a9065e12422d4c4b70b5218d405e92831ff208fc8344635928a0e544d345a987b20f4c248850b0af6372a2c6ce4909974e8c4a28209123512de2e38011237512464c6873d0b1a23bc3c680bd125e0ee446284b70922519c4c1857f0c6a132c4c4947512fe1994383887d107a1f542d785a903561e6e28c85608ccb12441e983d928f118d639e83d307b21e6c43a947a8923199424844b7892218d44c3858d11de0f4c1eb92d112f6135444c80b10b2a1292248c635130e1244968931a892325dc31a89870b1a23bc248946713060f5c96893a512f512464bb85870c6a261c05e892f0f9e214404792d112f612dc22c880710061242428c3d307aa0f5c7b59435089625d23e7c58d11de16444c146658b1a1f3a31ac6350af6250c4ab80bd125e191439e878d0cca214442287070d1a2d3231ac65d0b1a23bca3389830afe250c1e983d7288218d24abc3d507ae134c6654943817a24bc322889903d6139c95e478d87ae0f6437894708b1b23142c689890e72132c05e892f07720f5c1ec81e10b161e342d68835107a1e741da9470918b02f449783d507ae190432484bf12f51e3629d854912fe51dc462458d8f1a1cf42c68983128650d49d18974928751d44bf80bd125e0ee48ea811f024a23144ab86b7250650b23c6c0bd125e0f541eb80c10196332c44c458d8b1a0f4c1ea83d707b24c642c7857117a61ca40e384c712f61e3435185088f1b259c1c7858b02f20f541eb894307561e348a584a922a9163631a83d507ae51a40f0873d12ee163405e892f07ae0f644bd931b0b5e20d441b8805108a12dc4c1931928e6259a968c3d507ae51a2665d38312f502f6968828b017932be6658caea82b0c2c1185323a6460914a0a4dfd87a637f2702ce0b1c0a3802600c53d11612466321932a89970f541ec86ad0d56255c672897e817b02f439e898c817b2264a36897b180225dc26580bd0af607ac48c946f0b5d246644c8c0112ee027448c4c01980202f644c946d12f6135405e546f90761dcc9aa40bd83d60f4c1ec8919131a1cf4a378837108a02f44779467130615fc377947b8e0e51e63468510817b162c05e546f99ba4e9ca374c01a8da) (ReplayFast.packedGroup 6 0x4d5449a864f237e12fc05f81cd0d12138c498840b126e1ee41d2892b278615fc2cf8939269247fc08f88b68f7324f43cd86a5125a0ea464484ab0dda24e42bf93368f371a943cbc1ff04021ff23c5c2010ee23c2411c8f4e8ee30804101826920ee1d7e11c90c48e9307b486046d59ff63d1a352c90b125a0e6449e4679840a07fc2ecd16b207a0b2c87444ab82ee12aa2eac6550511173e1ec86e70d6e0d2a2e3c1e10b1626fa2ddc011024602b49a845a9806e17a46b2455f86ea0dc43168d388ab308fc1228ff884c314f4130452184fe0a3a28cc0370a31147e359860c8a3700dc07c8519947e0f8a28ac1bf038e49ba279c74b284912e61d88370896f39cc74286791d9112ce2598433088a462a259cebf08563ada256cf4722ba06147e144ab840a080c37f83788923162c386446181ba034c146445d8e921e5a22cc5e907c5112e1188e58884b192425c43d98e9a1b821ebc7dd07810c063a5830087ab1adc11043d38d6e0c5a1e2c73d0b590e1e348868f1b8900761dc801c86bb1ab419386d4835706ac1ae433183ca4ff2010c73d07320084921431d902a4eea180c771279d0b962698918856b1d0c4694261823e2c4211ac1e72611062e324880a82170cf476340bd874a2f42010d1f7106d00763248bd68023004425b4017a79220da008cdfd017a00749d180110a7a14e44644011804202f49d19329003a004429c849109e6023c0f6874b0216005c1e487df25a21e3c4d585950b1e23c499287e71335042e1978944804302f49d19329003a0044047857b0a7226742798021113e124400b83d507ae134c9c18994802f15ec9968877264a08d400b40218f164894499883b28da1dcc9aa8994803b12442ea85cf0b8e176401088d107a60f5400e4021821600842ec85c70d4900860858011129215ec2ec802107ae0f644e183950abe26dc0c5895d25020ad498c89bb046a23f49d184b3099a266211ac19928c5062e2af89b727460c744cc84cd1989042e3a581ed0af60f5c1ec84f3169a270434689c3067a042c47e839b27261bc437787b882170cf43a581ed0af616444dd86ef27260e6449040ff8cf203fa008d2850021005e4a2831d12b100462d483d307aa112c00b85390216269c2c7899b0dde165447881630a2a4ca429e88c905ca078439e8011052a4a044ac8125031615ec9688235132a1354386889f10fa0a2c6aa89328317042c0c5826085cb0e6c248418b802e004414a818b046b005c29c857b07a60f5422585950b1e269c47882351335062e29c83d307aa0f5c26984e7089626549c1818a84c3005c1e983d50a7211344ce4235896612420c5c7470a7a14ec2bd83d507ae222c45592810b2a163c44988ad111e22a41db81250d5e078437781630316229426084bf017e1904256418b8e8e134c32182348217005c29c93a31321005e00b80bda8ee51d405e810b2746062a11ac79d107a47420c5c549133d042e1e983d50ab102f62a3947728ea151446e4017817a004400b83d307b2109424882950af60f4c1ec89490a3e4aa44dd89c3070e1a64940831d12b9005e00b80bda7464ca200bc01711fa00442bd849113860a542ec85c70baa173c1cd84f3129202f44ae928111a2042c19893570f9d02f639f839b07ae0f6414b831d12da217c98c87df0fb226ec3c788450dde062c166870a802f00442bd85950b22270c4d689bb002e13cc4a4849107ae0e542af89b70992116466282bd206d005e2ec85c70baa173c13040118bb2171c2ea85cf046a0c0405e801111fa005c130c9c10a9223440f79241033d005e1e983d90a1e270c2ec85c70baa0f4c2e783d5002e234400ec5470a31005e34684f3129216444dd81ef28c61244130895c802302f41e28011121216544da4011817a08d41e2801108c2005c22e853b1209005e11a80bd078a004423081390b2a14ec5a689b30d460b944a340118042005c00e80111802165429e88ca88c315ec23088f90b1e2404377849103da4cda230c57b03de16542c889af169a067c39e86ef0d1a05b4385896923e221d21e2c235017a0f14230853b0a7a146c46e89c703de067c0b684ab12e1146e11a80bd078a118427982e5117625440f7819f092205b41c1894085cb13cc2ec802105ca0acc248839511c207bca3144f38d462d32255c3830921118629d8905121211761e983d909220e5447384258d46143a1e2c7cb0a36121425540bd817a0c049d1933485cb0f1416a842484c30c7434c40bd860215ec1eb83d905ca02f44dd931912da270c3788cfd0e7a0e3c3e68875169a1a3438540bd85ca08d41ea83d90a72117428d80bd04c2145c77b82d51dc1098677e82d51dc902f600e85d507a60f6423085171dfa3d6465f839704ce02f41308f2088c300742ea83d307aa3d4c77b8cbf04ce0e5c2908f1c88bb11740c1853907a60f5427985171f0211847e544f38a72060c1e983d91fa23e1c230c26d197e0e4c248445d8a720f541ec87cb00ea12ac019848507be1f943f8881508c211742dd84f3228e12a48ac44f38a2e13cc07c8fc089570f4c1ea83d92276145c89a42e589560c042bd849105ca26dc3e3855f87aa0f5c2af9383114d157e68992d113790b9611a84ab092214f43cd85390af60f4c1ea83d705ca02fc260844d1329146e1ea83d91e8a145c7a442e58e960ecc0f081632356))) (q (q (ReplayFast.packedGroup 6 0xe9425588e912be224c4aa421f8b022a820fec0f70ce607f2018c1ad04ea081410085d104061f4200fc801006209a42ed87d50f9a1f3c0d68275051a063400d800f0176128400f4031835a09d43e6828d051e06343ea88010bb60c4c08a82eb063606b4128825506f600c4114888f06a2200c1e0874d0dc208743ed86a70f4e1f241248303027e1f2a018c313057206b410281ff040241a47fc901b1f1241ac2ac821f01ee178c33987cb03fa00c41e6881f11111f560d682750faa0a32401c8bd0a7a256a3eac18d0fa92006100820303fe41fc7288e388fab0ec408a47cb822a0dec46088af118612ac0ef88df0f9623523e9c1e52151176e10282011afe176c1a587cd840207fc71b45db840207fc71b8201040a35fc0d68275022a0bac3e6828e803f04542ed801f05d610023e8c3112596071439383788f9b50e41a847bb9afe0d423dcc23d00911eae35a82208f2f19ac3368665839219923c5d3ed23fd06360f8818d02464c046af47718e7e1ee23afc3990f551c2e069945a8ddf0dec80f467b83ce36f233cc59b0cf517d60f691fa85332874508412182420a62212c5390849175e1a28aca8b93181c79c45ab825249521adc49306b5158e2518dcc88af01fc96640d5802209d40d680d4880317d428943f1871e488a1e7c57d0b550ed60f383f087130cfc6fa42ff88424b3a0c5c5390315052e1d0814a84fb322c61e427983b6221a129c3251ba506ae3a29292831b02c46af416182da06820a8c0d3237d045e8dc920f04f904560d68275051a058408a81510bae045c0d681ab04a609440c6885084a7162c47541ab8b1623b20c6c5d702c2045413c8d5f02a21c2c08b81ad23721f5c3db87cd17e24b4c4b5933d11f505863858117035a07fc101818d04a2400c6af8277016205820c6cd5f035a054408a857b04ea22740b793b1051904566af81ad022e0bfc129825502a206344b281150e16175c0ff81ab207a09a47a691690942126c058915d227e455444a843909aa0f3a17fc151031a259408a870b0bae080c8618d5f0357164c4b781ed07e506363858117035a07fc10182512006430c6af84a302c31dc478d411582a21c2c2eb8117035a045447688eb04a21bc439f93c303564cda08ac11502a21c2c2eb8117035a0ed44b2825102c24cf43e987d10f9a1e3c3dd8875031a0e2444b898505fe1d7a1dac117035a175c67687d70fb21f3499e884508ae1c2c2eb84010d1a054433c83b5127d115e08a858f1abd0bfe06992a71abd045608b85d70e16054417f81ad11da23fc47586ef04a24c1c0b281150fa61f443e689030faa1eec3eb856317e2172422b929911f50bfe0a8870b0bae045c0d682ff130225bc39f92f285ff054438585d7022e06b4377816305fe2594128933d0fa61f443e6878f0faa1eec43a818d0ac60e2444b8457130a4a643afcbf112f10bfe38588910bad054638585d7040a080c255837110da05b40a882ff12be224c47442798b1609e217fc1510bae1cfc102820306e20dcc376816d09561c2c17f870d10fe1f8419187aa85ff1cfc8dc87d9108a124413cc57f11fd054643689550ebe0814101837102da448404788ed0bae12ac4c0858510da25540af83730dda1c2c0d683b90402128c87490c321320bfc13c873d02a11d7e3858117035a07fc100821d0f163fca385c5d7022e081410183990746200c31a88ec8baf045c102820313161e5c1bf839712e618d448345c98e7e306c676888c876b08140ff939b08010d664008076862707b40f388c284ef06b413a828c829f50f45fe41178e1622640d68275122a24a447189110e7e0e0c0f691b90fb61f7c3eb87850f6e0a3408b8787123a4b8c6af411783fe080c08b875f2005045e0088205040206b410e890f1afe247c2ed81ff0b92175c2e88279076a1a9c35583190626249408b812b063609dc45988b506b2053c11b900e913b25cc2bf896e8e1722640bc8c8f125208140ff891512221cfc67686f102c2162c3ef87d70fb21e3c3e68845118e33f438582cd0d1a0bdc4864277835a0ee41028201043a09dc4878d7f1656247c91988b2913324a4102820306e205b447188990736245244cc20504060dc40b684ab122a248c47188938b0a22460ef83f290db0814100820306e60dc43938eba8d4b047c39e83410d5621b49c087052539199e30a86668453176c10285c90bae08042e88d7f04520d0c1a288da845308141008d7f0bb617242eb85d124ea08a446d41ad835a07fc1008e58835b06b4428828b0d4a224445184c9099a2284913889c912306b435284df09c613544d492271325223e461853d12f9222e061942490fb405c81382bf1f0921462e485d70c6d20b630b845c901707a49fe4803922a262c1c689648fe309a486847cf83fe08043e3d32326a638023dcc38318351e6e19d94268d4b037432d8cb2835b357c49e87c7127212ac49586f10f36164c0b7892d0e7e1a943dc91ab0fb221143ef883d035a4b9c45b81a103e2224471d893107ce144c34687088f8f24f42bf893d125a1a943e347cb8b0a0fca3cdc8e5127a1e6c1d684ab127224b435285850f8f0fcc3dcc1ed125906b6047879b0d4a24b449e873f0f7223941d681df095606b449c47b9925a24f439f85c90bae18dc24d84a3011e1e6c35280b1112207a460d87db0fbe1f644108775108a) (ReplayFast.packedGroup 6 0x43c160804880030124000824307b6012400085e70cde11c423d8d8f1b3a3a4c3f5884307ca35dc1658673186a1a521f2c57b13ad0f6e23883e70cde146492f83da80031464337847103a2070c0008ca102a60f9c1edc66f0e46166c39880038dd24dec6584001800200dc3c880490bca11c423d8d37087a000c1ee40018a32321c02485e508e211ec1f287ef0f020f6c28c857b0f2200040878511095e32e4649400187b615ec10d80010a2512be33780f702220afc1668d9c800319bc39881d1062e1e4402485e508e211ec1f287ef0f0214640008185030e12bc3f980f702220afc64b47f39af2331c66444af8cde1cc40e8831705ce1a02000c10d000203d407b80f9057212bc9c28d7c858308f428c866f192d08a6166928c800719bc68d80490006330411e866f1a361fac42180490b3616642ce810f1a8623243f982c11a2e482c3d682288a33012412385190f22012433782451a35149e47680488a3319bc39187310a321ba4478451991de149c65c80490cde11c421083e711f2363c6bb85e501ee14645ed8185030e0b341648ccd1b1a36746638d1a91f3091c02448f191de149c65c81c303a219bc0a98029009207542cd81cb26f6360432f80f7057e0444654877f1b7621842828df90ce61fca293c66f1196149c6ca48ef809213ac46588ed847e043a3f1c0e31a5d0cb68ee87e50f7e03dc339829d0bd247743f187eb065a2e2a475c8eb006e00b464148eb99f200a465048e99a664fd467542c185820af46a148e78a2e236c9ea93ba91cb2a1c2bf8a8c91c30cd41978a78828707540e881c30396050a460cd37059e3412337c8c1043619bc09d80488b8b002411844b18b8a12c2337c8e711c20124238857b0386072c472866e91cf11c41f3859b0b3a349c46048bb91762a32472c431086a32c2470c57b0a26230410d810e8cdf19bc25081a091bf36ec2248ca091bb00dc6d343df806e044c91883de91b7145c8f5466f8cde160458c48d781c6253246acb350afe2ce245bc5990b3615443d688b71a0123462a2853b187d23263388673119234ca460c8c1009a233e3248048919715ec28648c99972345a463c01909fd1a062fb8681278e0aca460c5b31181231607b8d889187179401b83e4918315ec45c48bb8a7a151c61f47e3a3ba00dc3f148b9a45e144a0a1c65f1962050c6824761828a051c64b46498436350469f45278476043a15dc1ed0a761aac15d41178196192408b4471918228c423885990a4e1d8419d88c48a4f149c45c84710b32231c35187230e621b8245cca3108e2166445c8aa30a7a1d8245cc8bb08e2166445c857b19aa230a450ca270afe2882293c57b08e218ec51888cb0a4e07b42cd8a970e86070c0e58599017a06845a38aa311721d8404788a125861aac3ec8df10f620914139452783da166c54b87430d8a16642ce8cd506a6346c4648b6f16da2dc452886ab023e508c4f6828b164a149c8fa48c983da166c54b87430b32167410491f517822f0c5df8a630d56047c05185271191232e2388599118923265c7828b13e9231e9cb8c62918b304c2bf8c168ec31d8454948c3841234da460c4710b3222fe45f8b0d0afe2c1a45fc5810b16317a45dc4710b324bb45e348b996e215fc5bb48b79be60b6c69945518aa2343467582cb19e515462a88d890592350a2e9c5d30b8a18e2238c8bb0b3a166445b84711baa122445c8db4917b0114023813a9177120c23f88b71b6e22e62f8863c916f22dc23f848719ae01249318cab048a34ba45bc6251a1122d60048c909167161c43b456b8ad634d21d3cb97074d22c639e8d58915f0baca2948ad8d5e463a408c66d102122ae318863304911a862c38cc48d3b1a8434e82488d171a2c454c7c518e5229e15b82b305ba0fea452c1770dfe0fec1ba862f03524c62451c09926b922862a18e1c913f13d4298489d84ee05522c9c59302de4c1244cc0591871225e2c393b4912b0264344489390821f842ad489186161b0a447d041059a403a446c0db004522261cb932c910f07bc0e2819f10bf029c0568276906316440b794648e37058c1cd92b50e3620c40a392788e37058c95a871b10bd212e3e284c327bd1fe60b181e11acd100e2fe84430c36212c3a984c90805101e3fc84068eef161ca30460383c6019c3bb88528a7f180c29f42bb86660aec9dc40118022469243ac01128a921b6008944c8def004437b481f80225112401c0112421200600893508fab0044a1847d180224fba3e7c01118d11f360088b0e8f9700449d6478d80224e5231fc01126b1177e008932e8bb7004492745bf80222f3a255c01124ed0c4e00891b484ef00448d94255802218fa011c0110045092600885de845316644388d371a5634bc69984a918c9082e24b85be830306b413a81810519063623181508303003c3ea8181022a0dec1d284ab11c624a449188931229060608a818d0759007e1e5931f00664b1a00dc20504020d0c93a400f84ee04543e6818d0036003c00f80bb0faa0bac3c684a10a25007e0d687cd003e1f541a18181043a08a44004181822a1f343ea8277031a0bac00f81390492082c8f08249040a0804101825504d241cc7c681812101095610282011daa3c140c08f18849306b410281ff0402080c7f68fef1ef23bb47ff8251005e0602114c11506f606b4128895312c6)) (q (ReplayFast.packedGroup 6 0xf9c2838105099237aa18ec0fb03aa0b045188075000e000404a88eb06be350c28182e11a6623a468b831d0ef10d7e00080950e56166c0e582cb0a060bac1708aa706ea29d416a838d1bbd0b560038d9f1b4a33dc2f692968597001c6e18d0d0a1e17b45ed8cb911890b0600381d10b36070c0c7815519a50afe6dc85170a39025e048813b00ea0afc1609459000e33ac014814511d21dfc430809700910b0607d80750002025465c8501058208dc162cd1719d6348c0a281f685830b0400080950b3614042ce82c5028a0b2a162c8eb03aa166c0e881c302aa167416282cb9a4e33ba162c88105f60d42160c001012a166c2808cb90b3a349c6a442bf80ea516446442298d1a1b820eac0fb00ea1c8c39886e11a52051400080950a06012400394590a0e348c6998d290bca4a5a09dc0fb000e074439181c30e6204ec37086a302aa0754530420b980e14f453c41d5800e166c0a1c53d176904ee0e8859b038605549bd40fb88920122048c1d503a21c8c2cd81c303961cc40a9809108420b2a048c1c303a233d464b80751a3607540e580910ec2197a048c02b000e02446c780fb0eca1df407e93f51b2903f60008501012903ee0158001012a07540e881c3039608dc6a3804700da037c32f8d9301c6333424f88830a02145c6ca4091800e000404a85ed252e36542818cb91b3a07dc6bb4075828601d404880fb01fa04ec2108d9d000202540ea81d10386072c65c850119ea35dc32f8d8f0ec207de2f48228828701d407e8c97028607dc6618d4683ef1cc403a8723012203f46ca86e5039607540e881c30cbe03ec2cd8517154a1d8467a414380ea02440a1413b83aa0744391859b0386072c39886e5058103f647c80fb012201d4391859b0e6201243718cb101fa4dec2fc823d08a20fdc09d40fd812203ec03a81d10e461cc43728cb123f203f418a886481fb3204003809119761b340c780fb0386072c1718c83033e32740a38183148103ee03a925e8123012403a8091047e08f464b40758f2201240e881c30396055491787a124c616d40cf80751b3e36ec650818301f6051422a8a3880eb48bc03a81d103860554391873101fa166c087c45526f501d602485e524c61e8491785b50b3a16640008095041623ac3c88da91962375c0c18441090a01d41f087ef0ede2e1405040fd8b661b82037c0f707bd01360038ca1242a32ea003c007057249c2017c59b0b32324c3d68cac800f001c0178c87198621c2017c007021e001c024823f0275001e01788b701fa0134003802f0092478c65d82db1905001e3fb882910321fec3b3878101fa145c02681f7079a28c401780010b3616742a8806f1a1a32ec07c8145005204340238433000e13c42778a9b00da153422d867709aa1d0c3fc406f80de0ae416d8c83046e215c677404d81fa01340178d43119234cc28b82bf0fee206427880f919d50afe07e8c870866013469982c51a2e28c403782b911b6215c6884217846e1fb2087cdef1a9903f6682802f1bf20b6c69b402f8092043c324806f057e00ba07dc43d11bd00be01780fb193a321c16a8c8281f7012447680fb005e350c6d882d51a1903ee07d802f1a3e0b6c67b40fb85b234a207acc750ce2000443883db008e1534278840500da1b1c07d80fd018613540f592530b5d0136000809509d6140c45b402f858a000404a804d005e140c65c8d88805f0134162802f1b12149c649402f8e56072c07a8377009a0ae41af923d0f2200bc02482171be635d465d8dc307a203e40fd8073117a4b1c439435f8e56072c07a8377009a0ae410b821119cd085e15c85f708e103d610b804d057201243c8936701ea093c3aa8ce71976060c15c802f00ea37cc91e8dc30bca121443984410fde146c3b785a0842f12bc026c79105b2013466880f585720842026c5990b3603d43d6879105b2369407c867107a201242f1835f005e01346b681fb00e6085c3c9875d117a327210bc001012a16642ce861f0416368a026c79105b20ae4026923d1b3d01363c882d90f5e368c03a802f0092178c6b18c9d009222f43f285990b3601bc07a87ad0f220b646d280f907a20ae43a881f9009a0c1413f821681eb0b146bc82d919e501be07a82b90a3201bc1098d1a80df03d403784ed1b3914662f980f500de367468d84ed85b633d2037c0f5058a35dc15c806e88e34f1c27642c588e20b1469444719a520b3423884af9b62149c64e44719a5211c402480f5059a367404880f5047e325a238c29500921e842a883ff8c92043a1f2c43111cd0afe2fb879882af274c29d89d4822701143f1806c81eb03d4024879105a6044c08782471975044e07a879105a6044c11d8cba82270c6c39880f50f220afc39186e9103608ec64940f59182000404a80f50a06055c3dc83db059e166c2ce8113250e340428b8cfa82af0cbc19a831b03a2166c0e1815714f50f6e699851710e1050e61a8048822733bc1678d1081eb03d46a182d319d503d616782d11a190006000866f1a5203d40a3814281eb34a4024866f0af6166c2cc83db0a260ffc087800d01ea044c11c8d1a822717dc685866f0e620744087821b062e11c423d804907b6363c46187ef0f0200dc6c6818702260ae416286811aed0f6e23883e7000204e433781d503a21c8c2cd81c303961cc4165c6e905834dec32f40018002) (ReplayFast.packedGroup 6 0x164c380481982f608aa40ac72706c60c62408c15700e91fee393836306291b8e1a2869d0dc51de61df80750d821de23fcc31706321fde16e835287bf09d40d68191015a0f7a3f9c58b15551fb63288275035a0efc3a687d500e91fae1a1930e8fd3024411847e380ea02440ab82308f730c2c03a47af83ea0d44184804c8f5b1c9c59b87958c461e4e37c82488f23446435e8248804315fc010478da64e384a3c0d12f21c6447c7dc8d970096446a3bfc5f11a611dee0f389ca8ef30efc0e892128edb49246ff81471c251d969248e088ec7074420d41578d7e1aec12440c7818e055a10cc03d0431195613a81ad0cb219543b0c87522e518ae31580748ebb1b7436f80748eab11242188e0e8ea3189c124436586ca021c65b473b86ca01321efc3bf04ee0f7a39bc4cd16291bf607a85f689df016427746cd838618da365c6fd0d9645b436691648d971b2c36891668e2b1db464d84411b5d10d6683849b02a21c52217c42f1d421cdc74d442f886a4534217915e886b10d439bc42d088e3a5a398c09f013a277a395c09915d110d621a91448e473dd49888f5a8e2f46fc38ad3df08511c1e884910d08fa443a37ed11522261b2488846779caa424c8428f910cee4272372c1c30c79051672a8f91028a425a037cedb1e5201bc79b46c78be6153a34ac60928291a1685f848121791a0e74393f322211a0610d8233018a0c3c0e1824880fb01f494f467d8d8204dc089878c890744dc24191388cef00b4162467584622004189804c8ce31fa442a466f899a282232fcea50cbe390422390488cbf10e421d8e4c8bef197c2fb8ae88cbf0e641cb8b008c930b3c7c246219ca60d4a241d13709050b6e16d916089074574241914e8bf300f425080b68bef0e8c60745e7a072111c71f45b99bba08bc04b921c8ac3088437385ef0fa9149607880ef0099148e41c8835104220ac29185250e2a06c42b045b79dde3bb477b8eff07ca3bf22dac0b10b4105860f881608b670c9429c8a608b431a8c1d845538dee154a2cec11300450bfe17f924c85a751740c742cf859e0b4c83242ff85fe13545b04325975629941928ba08b371ad495242db85b63f0a2ccc0c50565147628e84cd0a3a13845e445538c5611e2125c24b079115464ff8a048a9b138c517453f9436135461b452d8dee15da07cd05720a6415482d8ff5209610ac28b80f90ce24f5c46d452796722acc0858b2e8593011428642bd85920b3c15e8fac85933edc16490de8a3b2ee42698bb28a372e045b4853b16c514662c5857f15f513c60ba8171004513be2969378884f45bc21344ed81ea4872257c397175d11c62a3846989c60c0222dc3bd02560132211cc7b06e510164498de287ff07c404b43df83e6034402643db995e223c7bf43cd8686496a1afc4f508d10c7627a858f275d0b860b1873b0746161414fd2ab25d24ad206ac0d50511076e220940e82f7015c029804c81ef108c245804b8bd200cc33983cd01ee47740fb82cd058a1f943f581db242a05ec3df8843053a0a7c34b811d0de21ce438692ef108a4ef4025879485ab00b424588d685970b3414e42c5905e48c422c42c180520a8215fc0dd2435085e397860702a2106a0eac1d503af075c0a481451ef9075e71e81471c350756a018e488003000444c41d1800214fa0e5c0011021070e000862082cb00049e240838002020a0adc001222d04ee0008d9a82270004758411180021a0a080c0010cf903f600092f681f70004a1940f580022de2062c0010d09025e0009370812b000456940918002497203cc0010df901d60008736809b00040eb404580021a0c08040398faa1b92017c0011132106a014cb1b117d001e19f855280071f846df400180020254026800300ea3282001c04d1962000c0178cba800700a401c804d008a32c40018007000202542818cad27321fbc3c085b9190501d6283804d1962024465d400388420134022831b03a21c8c2cd81c30e62056c001404d91f20112014c07519d601d46438d3701f6000404a804d0052140c65c82c51a8500a603a8c87008a34dc0a4804d1a4600a407d80071a6623a407c929704761de42db83db0e2d013603a8c87005234dc07d80450292001c000809501fa34cc2dc87790ef61d4c40a8763104e08ec07a85071a8501260f386ab19b1011602280751a6e51646584045808a0124017c075190e1a3403c8091194200e4641850f09d600bc33981f70a920132048c075190e17ac00080950a02320c65680350ce203e404884f10a2e233c6a6409181f219c4003881d102a1e0442e81110a921a5203cc1d10e46166c0e1873108420554370937a809332ec03a83ff009101160488097027603ec0ea82c1146201d40038001012a1cac2cd81cb008a2a940a28ceb1a1a0bac170850718e233dc1ba8cf906be2ffa022c0fb03aa0b045188075000e000404a872b039616642ce821711d60afc6a18ceb1a46140c17582e1028a19d41e583db11d22abc68f83751a2e2a7c55488d9008a1de43bd873d174a29dc1ab8751018a1d8c0b2870708b6044c03c887e857f14f40038001012a1cac0e582cb0a060bac1708aaf05aa0dd415f8a76842f000404a85010a0e37cc6a18517042d04ee0488097027614ec18e42bf871a08dc65f82be86bf0e3465f431d83aa28c400080950b3616742a48a9b063a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c4a380750ff21734305849107ce462415a449188a64cfa102c94d04be00c418d8631077a0d4c10285cd0ba21afc3e887f90c16113c214933f03960ad61bd86ed055a0e9437f8a37118a0ad46068c0f09222ba215ac3c10fbe20f415a8519266d0ad66258c45056a2c02156c81d075908160c0894d04be18cc31883bd02ae1f4412487f9040a02c41d686f9039508163358123051619b4117879301ea0eb2018c6330c620ef401881570fa20ab446181cb06c648b42c983ac80630804102803106220eb405893ec855b09243e882ad11851f463e893ec855b38ac15683a8879f08bc00485dd02f5097e4a6825f0ff60a2c1e787f78f8a114a1e7c5f10c7a189494c877f077a233c0e586c10d7e114c20f83cf060e1fda3fdc25f0be2233c4a683bd1a0e0fd4004800b0516072c97286bf0d8208bc9bd894884bf253412f844f05161f146af93e718fe0f3c1a9840905ba35fc13987f7083e034c94c86250ff6241c2cb8477118e14423fbc3bd001204cc45f43cfa7ce357c14587c51bee09cc1e7841f01a64a643fb87fb83e24b8405380ad127d1fde1d883ad0546215c18886f527d90f3e1de80090266177418880f5111d09ce92392e50026107a12fc94d077a0dec14593e70fee32f4214933f06f20c6c139830b061208bc0e5800904be177407a8907079e0b0460843cf86020f3a139ce59244230440f283c10fb21ec43fd8949011e09cc4a58e5b04723b2a4a5c559046e429a4a4c9490ab2252c72447fb849e18bc13888e90902122c8bb4379a7ce0ef471b822f0012004c02b85dd25ca03d41d883ad0ff60de23fbc28b129a1f144aa87f71c6d25569f3828b077a1f146bf841d082e00240999247117f177407a88be929b25544ab83e712aa255c25093ed09260d44336828b08f6219432e80df1c6e23ac3e2872704be14d49bd94171299255e22a835110ca2554492866d0516197406f800f283e38dc47587c504561c9c12f8cbd0012004c02b93e112ae256405888df0a492566009812317fa03d437f83ac92af11ec24b894c92ab0d444a9d3e7051608b471b4905921a114a46fc369075917766ed812288572f645f283f317c1109e4828b9484fb09f42ee842711be09a48be842b219104ee09d939d0491254685b8f3f04d240ba207c5e5081d25164668945065e0cdc53e4945928a063a4a6d0b52246447c03b9126918b2314543494b847241f41348f14929343647ba826920d1251e0ab879325fe0eb2388c6bd0c191ae612a8711273a1ae445544f9826213e249fc3bd00460c4c49f804c928b0d0419e8a5e928735c477c49418b224bfa49fc80102e20eb249ec08d100205d41d6493ba1663cdc13490228bbb09f421385dd11be09a48664927972a2f746158a81124e300a49cc21d022d24de44092548cef24c4499823f0ced24d64988933047e424c7c890851b0e4272499d14122da43ac6c38fc692633a8c74a8e251b0e39da497cf9103ee4212496d22f1d4239547518e95047a3a1c16f8e2503ee39da041c07f1a72020c98e85cb12570164096841e924b5024492844708764472494c2eb0695249e10e8252924b3a2421c8e9092474fb4490d1f306a10de61518378923f0c5ca278318805f048c079802f0b960a02474c8e9184524760e28309122920a61718828923717dc0b688da92330c4c13b8350922b0d440f9881892234164722490f890201da427c4f1075903de42780f6881f103c30d48e9972a300c6168bf1241e0f1a216c42d1c1d1ffe3ff8f6310ff10ac7ba47ff888621fa274c8e9209a417c2198e46820b0f9c0824077895213a43ff8076822707cc8ff811281f303e47c1490b815e242a486c0f10a4a00042e4490b815209dc3e8835092130d0419d8c0c920f0ec41d682dd10ad241610e8bdc920714f461248e9a09e11142158e4291bf4acc21584371ea51a2e46f88e915b60e34579404b909e012a03cc6c10d1601e413d490185460d14351928891ff0ddc15b48f18e9a1b8439988f091fb4c8c9a948fb9ee2419c13490d691e31d34370943911e123e63608137062e0b7c6bf4215882e10642e0821491e31c9c07e48efa6f64cfc9ef8d7e91db41a41238e4891d738dc1d3809104590c5617182e9062923a61bf839915cd239e5a38beb071a305a154c8db05520dd246fc39707460e2c5f948db91b6303c1c68be891b70e641bf8bf885532ef42fb82a903e202b43e5809691b330441cc8c50895f0e8c25748d78202031417b439d87220e741cf8af2919f188c31e48c9984e2e5460192d917e906760ce8880918b28dc1118a7907e62a32324cc25185a2ec460182bb18550b462a28a7c859f192416782d11fc1230e0ab83148edb0d0c1d447658eda1d92460c157063122061d888810759021e043826289f313e4298449184f21d0c9568490917f0c643938828911f223c1d848bd8e821b6245bc79506f10f3e6018ae9079e302244cc10111270444287488f85460eb22efc0cd0bbd1e4e1dd807500f21e4a39dc0810175020e39d808286cb4b941b293cd019a0132441c7d50dc1220616e837890ff10b47b0487188fa3d9a430c5ef0d992176053880284bf18b412f48578dfe37ea13ec27d208e356c8284113822602ea3b0c1012469192e32587609087000420f425f86ce097a414c3790759209e23391be89df13bc25e804c903b) (ReplayFast.packedGroup 6 0x4b941388013083610a44744113824611549f380450cda0a2c00d87fd06161f14117830500264b941b8827d077a083a04bc7fd282241fc1359322808b0a2c9f3822d1c6e044c02281f3012e341c35f4097808a0a2c9f3822d0226006c08a81cf25d603bc10287fd03e617dc46d885f012d0816a0282050cbd073e022828b27ce08b4089921900361222022c1130036045402281c90e5a073c11993cd241a023c68382b10ad20aa411b8c9a8ad31c54102c2672195011600d834b06a24f9c089866d0cd6045410280450be2341c1fa863d02460bdc00686270c460ddc0ad44898ffa236472c4045891203bc078828b25d6006c08a866d27ce0d441a5820518fe19aca1c82f70a1e041c45380448913006c08a866d27ce0d441a582050911123632f826d11f9122600d835102260a2c9f3822d2872048c2898d910aca4a6420b84290bee1ff2102c6dd0409044e08981cf0806495400d8113279a100c24487330cda1ba443244899b1635a41338d188807379c9e84113880619b49f38c7f022611542f892550c7a188c31281c3127e4a64244411398fe4f9c201866d08aa17c431e86230c4a070c94c8489127e044c491448983e61ad422980f91256044a240cf35204209a485844038806254a23ed0c31e9a09a481e440380360d2c1a8828b022a4f9c20186270c7a1a742f8943904e6113a201c28b00360d2c1a893e7189a31fc336866b08aa17c431e86230c4a070c3ae92990d6a114c20f8009002a100c215cda12675100e9f385f10c7a189494c841f00b2188c00d812306ee03d434587fc82070ef41898023009a040c18c43e59cba0f9479182671dfd0f96135826d200d0f461348684879f444479e826b21690d9600d933f1cb909c61388364879b347466782691ad509f600d827d267e236c72e4365856609b46c18f0a84e30acc11c826d04e23dba159cd7112863bd2138c23904da3d7c23e8f68841f070c59b863c841b236c21392590e0d05a635b81c30dc5006e00d820c809f3a3c89882452059006e00d8169009d06ee05881f1241a4fb409180f301ea177a0b4c6330c62003c17583b1075216d40f8816d0b2a03cc6a9816903021f2a028c5e5041e186a007c74d001e220a027c05102b2006c6af804f00a20d249e083b10322217c292419d8bde32541e64051809e006c02885f11a0e00f4467863d0bba18942299299033a1ccc9e88220833b24340e5405180361d34145866b00a2491407d88ea80a3006c335804f011e329c2b4801b009e1d3414586e10e4e0174975819d0a25013e3fd81bb0be2006c3a6866b119e03ec3bf8c7f241a01d4027805107ea00344cb825f856631f2028d3e708a61ad407c86e703e21682027c01b0e9a06ec2f888cf0cd6483403a86b5024618f4312929901f64f9c3bf828b045a1874362837b063622043ae834b03e20b7407c92ff08a614041fa84531cb225249108c1103ca0f043eb87b7009e1ffc222805118ad013e027825e840b070c34e41bb803608140de81f107620eb42eb81bb03b211549f3828b045a0d942149259041a10a465e801b0e9a0a2c1d693e71abe09c43d6888084e30dec127862f11d2396460883c10fb21ec413884810916427c753823f22f50d96106801b040a07c49f3828b037611546af830387620bac1d6874d0f5a23c49238880840b08149f3828b241a0f3c71b420d8cd6006c3a6924501f60a2c475420588aa4f9c6af801b0e9a0a2c90693ed024603cc0ae83cf06ca0334294827d08ea4d1c4a4820b03da39649108205038621d437042059cb20dec18d83c10fae1edc3ed87c90d4e1c9c35b888117be097c10683690b2210ac10283030b0608745cc420d9cb2392c24684891e1503e6091920d02ba210a027c65d009e03e47fb9063209a405c1f2905c81f303e411c907b04d23c4207cd0d504d23dba027c0f9041a013c1e88f0d1e2e3c4c28b840287a31204134907881f303e424085b71e05013e0fc8239041a23ec1e8876d1eee3d8c7988673009e180420384a91ed11db624087f08ad317bc1e6c8cf0eb90da6246847f09123d5202ec5130a1e06542b48596806308743c3401b879a18cc318803100ba231c05883b102e2006c0ab417187620eb407ec2a30fd501761e69227079a18cc3188031118e126c05880a9015e4a641d683bb0eda20540e383690f2e05c4145866b0cda003c3c8802301fa0174304822c902b02c41d683bb0a491db60078276879b00c440e83cd02560ef49f381f30e4e0a2c1e788150eda4be21e6c031103a07cc1e688df0322223a46fc031103a0f3409583bd0a490f3609583bd03e6048c14581cb06ca24dc92d83cd060e31f240ec8df103a233c45fc5f108a9207601893e718fe237c45f881d0776073c8ff83ac903b24fc40e48df918e4f9c4a3871d0e521cb44678457051617bc116894b0322237a4a5c0ef1abe00c40f98525237a217c68380ef006207cc71b8907008a165c288494798fe4f9c01881f3128e1e5c9d986c2928f231c683808f194e231c63f93e70062149449fc12d0d86072a463d3ed23e600c245fd3ed12464952447d1c10761207622a8113807a044a3fdc1f30d7f4fb40aa45d1a1a609a4830459380121774000425f884e2e543c38c22840b309c2648c308063253412f803106a60c6c3198631077a0814250849d0cd64fb4091866d0302)) (q (ReplayFast.packedGroup 6 0x7f60078dde80ef11543358077244e067203bc4530be21d340c083d911061c9c39986270c62189494c934b00df00242c985dd03e22202024c04900af294429e8b6e809301245ab853d149901268dc874b198a1f64264884516fe4b045a4404586a2048c9f692e10ff21c9c44040399bbe2d5c5ad8049149900be326864a801f00bc007926327da048c92b800b05164b9433685f3042648bc0ff804506f6015c6c8868b06e20ddc16f82e70546188c92a892500722192022c02f001e498c9f6866d051617cc1099257001248bc0ff8045280a01bc117822b0b9601dc92a88c305ce00e436581fc80ef0a2c0079257001201bc2f9821305da498c11793e70b9a1f1491793ed001a4e74200406f801e498c9f6807724aa01bc9178045280a00bc0fe86cb10360c4443292c883fb3034545833b0d0505a64848a79067a2a2a03bc00f0be607fc03b863102d20924007922f24c64834336866b113105a600785f304260b7c037926327da4ea44904117a2823f1c8b681f721d501de037802f001e495c00485f30c7a18943369263241a070c10b92990c4631fc9f3821305da0b7c9178045280a048c6c8865d01be144c2cb93170d860d0c477913d22ca456c74e8cf10bca19fc338406f801e48bc0229405005e498c9f6806f24aa0f4c92c92c880df01bc318800f0cda17cc10981ff05da220a037c00f245e0114a02802f24c648349f6812324ae002c14592e50cda17cc109800d03fe4f9c63f863d02d2188c312837725320adc037925524b20834844406f8d8a003c917940524c600bc14585f304260ae4176806f18462e546018427022d01be49989310cee08fc04f8f08808b003c93193ed051617cc109925700120114117822b0c120c52022c00f24c64834022866b0cda48bc44c4045801e48bc93185f3051600bc10982e924ae4fb4005925503fa0b8c1888865124a081423d86cf02464b9415c866b03fe22ac022860d0e221c9c4148179236e01bc9bd857b0f01011600781ff245e498c2f9828b005e084c174925727da002c92a81fd05c60c444328925040a22ac2fd86310d9e4834972866d057219ac32e860703a20ab41aa91ef041e10546748077055a47bc1d2847b10ca249415a88c5008a1524207420fa6f60ad2102c8650c7a189469d892683fb003c2f9821305d21b3c37340cda2fe45e47ae40959d2a08fc8494077a23a42dc8998fbb21ca44941e591530c3e07f2022d08b047e3a22017c00f003748bc22a400f8036197406f828b008a11ec1e8800f0936128405892eb040a17dc3fe87c5005e02541229003207240d403b9036812b4534862915f00ee455a017ce971d363a6403b8e66801f0f4400d800f024600bc02b84e904da02547b1887f1edd0256122842d1c2100be9f68123241a003c1e880450cda19ac145801b022a1f141548493093a4a649d8868b012e38dc04a92e5005e22ac00981f303a2106410780cd0f750aa614587c5241a003c1e8801b012e491c01781f1091a17da02bcd910bed003e1e880450516006c32e80df001e124c24e81232762015c99c87130ffa1f1421783cd02271464580858118890336a15850523a5015ea0e8057012e1f1415440578bce0acc22386d4801f197400d828b008a11ec1e88057024650141ee84a50c5e044ca0e8097019a07cc24087c50c6618c4336866b022a0d9400786c5020250ec2fd840e890308b492c85fb0902103c3628914819b0a2c00d804507ba129431794050246025c3e28cbd283a044c02b86330c6211ec08a865d01e620640bd80cd02ae08bc5fe81cb0b9a17ec241840f0ad64704652448380360a2c02283dd094a18bc1e894050246025c02b88190f8a05ec11785fb283a044c23d865d081e1b141b243dd80365014022863108f60a2c32e80df092e11fc3fe848325ca48ec00980f3045608bc0f985fb09120f748a6903f22be455c75084a90bda19c21eec5e5081e0f7436287e509221d4c74e914919e23482244ce95228209148194483a80a5074154c2a9048a0aca23fc7c50ff90f469138044879b40f49b68e9e8567382c158c2691ccd0aa68018ef3207240d4487903684fb3c04135900884e309b41338f24841f0dac99c41139e8640cc13490ba820712bc1ce8acd07322b5202bd3cd0799011602b81031a0e00f414592eb0be201141de866d003618f431186250386368494c807d0226239c3fb8e591c9611fc488826720fe39b2089c0570206341c14587f70225068e08a85bb0345044e00d87fc80fb00f403e890482070a2c02b85f102060fd400592e50012006c9f3820e8207015c2f8863d0c4e0a2c00d87f7012d03d61bf839715bd033e05380ad0205015e02283bd0516006c9f38455019e03d4975820504e238dc14587c5045e32f402b84ed243a482c0c9816f02da120c46440f5a7da048c067845527ce01141de828b003638dc3e2822f197a10a400980f502f64b9423a85f703e6120485282b304820f4470240cf88aa0114145801b019e4bac10281130ffa09c648d8bbd11b60a8c2af411381de03c463f93e7077a19b4145830b1bba08bc2dc81cb03861494989921c819f4f9c022828b0036048c08981f308b6033406792e5041f08bc04b41cf85460dc2089d3ed024611549f38045077a0a2c08981cf0f8a08bc21486fc839f11549f3828b0036025c12792470c5e) (ReplayFast.packedGroup 6 0x341c9f6429d9a0e4832107c31b001e017406f91f50fae1edc04a828b041e045c65e842904e731cc5b08b2300622cf2107d20d011e498c653411785161f1400780df012a50e435a874d0056060433585ef038605dc33c8249082a1a8c0dd945f04260e541c98e590e6e2daa06fcdc116a1025615a85390a8e295203ec1f10696235c9a780bd2675017602e800f0516114c22a87c5245e428403e85f1244e2d4c31e84c90c4a4a645aa407d80ba11cc3a6922700fa0d1435b81770b9d01f622a83ed07de489c0c0922f08a61d3418d802b06f60d2c35186e11106117c63f87270c4a189c94c934b002a10ac150857b0246069c29682c080db047c0c38ac080bb0a2c22984550f8a48bc72c859f1c960174283943880bb115491784530e9a00ac1bd818105164f4491383ed0a0e1b848b988830b9e117c46b82f704e61c9c35b862525324d2c03e8015024623fa023ca5300622922015c11703e6017404a800f00564da4041402b805602540a2922f022e04e414580df1d0e444c884823f005a110484487c52216011c03687670fde21ca08bc09500560a2c173811680bb083c08b802b012a05144cb805c822f00ac04a8145245e003ca028b51022e293c19d829c85cf045c3e2844f245e05160a282e7207e090475042e78486091c71f4145a22640841228e86822f4b2408b8ea10476426a08bc247047a395204ac20f028a0c6c015828b001e025410d87c5197a10bc1734095812a04e401587fd245e501408b927082a7003c0374095828a0d4c15c8351041e0c6c015800f053a1ff491788f905be0bb4a0281fd16c6054c5a88a4f0d56047c3a283c307121f4c3ed80950c2208fc3e4909d1f224214339855486ab1d141e1420f80560a2c10743158a4e063a08bc7fd05be0bb408b892d012a08fc497909c86230a2c3e2835106a623e4188831502664fb420f85c123f10c561a982df05161f141a888f92752107c004925686230d4414587c50302193c206935f06064fb4097803b0102008a181d29906a206046ec88ab0c4a17cc31e42e796d22d445918b610e8a1e1c90783c285934fdc5a942b79d4210c474b4145828a0d1c1a482c900560a2c007820f0ffa1f1465e842f056d0b260f982110d7d0ade5a88b23167a24e45b042b5949e14f45b1429d80560a2c007821b0f8a32f42178b61149e2d4414e8b2282a71ff40a9922f28090ace5978b391d8e2aca0a9c2b90ffa48bc16f89348297293c5b5814b157505163a6802b001e0604145820f028a0d1435b86e102a64d9c3fe415380560a2c007821b0f8a32f421782b2828b083c3a686c50696051462685c10b96054a0a2c2b90ffa48bc16f82ed280a24c44998a4f047e0512107c45508a648bc23f41538d46220a02ec1f304224fb40a9402b80ba4c0c02e9271051600ac02e8379041e07c41d842b396a22c8c5988a4f16c20cbc14ec1e50f0e483c1e04177830231fc0e185ef27ce0922041d09116b60c8c59f405d853a0174015808302b248bc007825302ed020e041829d00ba00ac007818102b2094c037892516a22da45b5810b03762aea041c08300560a2c159922f06f10ace14e808300ba00ac00782a903e64da2154c25300de24945af8b6b0b0e085a14ec02b08aa48bc71b828b0fed094e1298b5b06762962129c33d06822932119cb270f0e2df2107ce37074e08ac40c80090bb90246400884e81070174015800f0516020c9178159012221940bbc06f019f40ac89682451d19024622987c51c6d020e02e802b001e11540ac886500de2494746912d16a22da459e8a4f047e094a037cdd127e101760158996809308cc048402b805607cc024818102aa0ec41a493ed121600ac0f98049001e0eb41dd815527da01bc1d883492766146c145891d039a0bac52180830a26125494c805c81070eb41dd831b0af6165c10b890701064622024c02b008b06048ff885f27d900ae00781810056083c1a887d1019e0ec416e82eb00de0c6c145820503fa05dc117804523121f149d48416808b06041a887d10516034c94c8cbd0c9e18bc3e280450ff203c424c871f0091083e067802b0302083a117c113042f0a845a84177875a241c0bb86ff0b1e18bc2bb420f8e9a0ec4175820d8dc218c431987d4819f00ac0c081ba80930ef410282c88057033c024806f06a20bec1a982dd05d20ae4204828b001e08149bd802b05164a6465e862f0f8a241c0229205243a172c20e40cf80920d4c16e82e9057210241a8806f051608149bd82fb001e033c015d1fd20be466475e8fdb21fa17ac14e802b1909033e0f883bd03020a2c0699299197a4b843e28593032213bc067416180d629320aec161075101768fe8e58809301743a6806f06360a2c007866b0be21dfc0ce8d07119e18f41fa942b024603ec312888106964a648db83a523fa15ec024831b068a37245ab8b3b16a22c842128b5481f30bac289405d8cd606749f3874d00de0c6c14594390dc21c9c07c815d25d60174440415d85164f9c335819d0e9a1b8435b822d0e4e1e84007818102464fb4440830326fa491c8fe844a81f3003c6e781f10246057407c81a123fa10a42bd941a840b22a46bf406f88aa0f9c22a85f127ce18f4312929900de07cc03bc45312560552037c4550be218f431292991a62233c9f3866d0cd601dc1a883bd00ea1b04229806f083d))) (q (q (ReplayFast.packedGroup 6 0xac1bd828b08aa114c91792910f8a38dc03e8e59069201141be859f114a392c913859680bb2df42648b7480730cec180401d801e00e402e8b51149a007406f806d15722d740f3828b001e2c84015837b0e7a29c41d0838f00f220e45978b4316aa1e1465e8c590f8a132c59d406d801e017452681e70072037c5a8816105162c8400e802b16ba1cf403c8b55197a01b43e28b5b0a961a9459d8df716ad01e60f384cd031619ec5ab883502ee09ca036c74d001e01745ae803901be2d440b08a4d003a00ac1bd828b197a1eac1fb87c516ae01b4194833516762cbc35b93e480db047c0f392172086136459d8b530d6e0c5c2ca81c52761017603c8a37007201740a9800f04a60074015828b03fa01b41e482a10fb61f5c43487b701de00e40a9800f04a600741458cbd0f8a38dc917892505524b4c1174079807201740a9800f04a600ac1bd8301054215ec03c8cbd029901e600e800f00ba094c01c8153225a0a2c3e291e680bb00e400e802b001e1d3402e8a3725ae01b603c833b23ea1f7c41e8311019601b40358b6b14e22aea065c541056901763a6802b0516003c02e833b065e0c8c1028a471202292202ec01d0f56003c015805d00720dec06582a10af60c040a6cdab23f9032e007802b00ba032c01c801d06f60a2c65e87c5054215ec180814d16c613645b780b11c51053608f91f50fb61e149c08ff124c6069a065c37b040a0a840b6857b2762053202ec039003a003c11080478d6a025201cc01d001e0174129804716b6293401c8ab916ba1524145800f164200ac19c85c7071e032c597883916862d5c3e491cf02ee4dfc59d4039801e011c02e801d16ba003c52681e716b61d0c2a4828b16421084015837b007250dc5aa81770f0e1ef441e85ad046a15ec6d58b5282ef086c10e8df7167500e60078a4d03ce2d6c3a1828b16420ee42a489171226094c015818116ae1a94355806103762d4c2c38235076a00e441c8835107a1a443478703047e183c41087b70f3a1e1c7308647080d011e02e801d008e05dc0c941a3957e132455e4193801e094c8fa87d70f6e1f6c434878505421d2c015828b00f2064c188943701df31bc018c0ef03462ca45bf80311681068e1cd870506ba2ad20c9c74b04c2061c5638ac90e0a4dda0bbc00f04a600740bb417d94a21324529417780560dec150857b034e0c040bb8211019d05de015837b001e06042bd811704f64d7c11b414d94b6161c5284047801e094c1458ddf18de50dc8fa87d70f6e03bc2a48047148903be5938b3f043a08ca02ec01d0e9a0a2c3738221248a265c35b936711d5007602e800f02ee2d6c00e8b510c322934035815306a20ef418d874303ce21e45ab86c1026e05340778ab8829b003c5ad8b51063600ac1bd818102fa05345ae417d83e214940c981a4829b01ac0f386190e8621e40af816f16b215fc1e28ce3107220d435487850f4e21a44159381029a093436b92b502324efc41f401d801e05dc526805d16b60d4418d801d157205f45ab86c1026e03be5ae828b001e2c845268b5b005609e41c7883516861edc48f821b0f8a1e1c077417d801e2d74065c11f03ce0a2c0078b21077200ac13c87f3107221040be88210ed2398406583f701df32f45aa401d801e05dc526805d06a60d441de80ef16ae2d740078b5b0d56047c0f881e70e860a2c590802b06f606040c981a3017a3c3c9af8b4302be2d54378801c840b296c1c18a4a82ef0174173815302ee0a2c1a8835318e608143e282df00f90b9e02e817701de0d441a9802b0516003c03c836508a601741734365840a0a8c2a48ae481df0d441de802b06f606040f88193034e03bc05388030826114a188cac107362e0a0c9c1930607048c0cf4193814e02b40c989190a4907f63a2873f171105de02e81fd063600ac1bd828b001e47d418082a106221f6c2bd8785060632f49b091fd02ee2d8c6d58261030e2aea181c05d03fa0d44015837b03020a2c3e2807d042a193c18193ed0fa251ac01d873a86070d4c16f835127520c0a188c45300ba07f4173c28b0f8a0c4403e427b83e206ec05e8b46846f13242c38b7e822f07c40d1407da8321564853823720d101b68fa87db0f0a0a843a58bcd00da4e0203cca5b073628d202ec11700ba003c03c8b5100fa4622139c7b70f0d01f6007805d00f22d440b0811705161f1475e8ecb1cb608e421c8e49245e3aaa03cc07d022e017418d828b001e47d418087d70f6e01e465e936104e5052e0f880b101e501e608b831b054215ec180807d0d6a01743a6802b06f6003c0c0828b28721a7c351869b069609ec255820500f203ec4a7836d082a2354787839507261cdc0a5417783da1d2c52a8a4502ee293a14ecb6b07362aea10bc5f1092618f20bfc00b288505de0c58a5280fb045c02e831b00560dec145800f00fa32f48c48b61042e2d445918a4f16c615ec8fa81ed023e1f7c6aa815f02fe3c3c55d407d8636017408b828b001e0fdc3e2807d16a229340b08b5703ce410c7658e5b167608e41a292711c9101f603e86dd063611cc3a6802b001e06040bb86a303760acc107c39507262b2203ec31b054215ec18084730e9a00ac1bd818105161b848b988f10d661ac435b9299248e107445586250012004c23b925707f601f49c884d92801045e007805d012a083c14e8117268e) (ReplayFast.packedGroup 6 0x3ec4a2936701f600ac109937b0287140c0988e3681f71b9c0a180fb03be0c920a1c1ab01f703ec109413f801e27ca07dc6e701f600ac9b3847f1c6e082409f848081f71b9c015857b26ce38dc07d8209028604fe281813081f703ec34681d5151229e45de8a8d03da4e7c998870e805700ac09f829780de113c109413f8056251409f802b282e08ae169820908fd04fe015813f04172334545833714c104fe11593670056084c169820903aa2a2c19b832c8263475c8d8852f0a621824711402b84564d9c346831f066a00ac5989245019e02545b58b51252a1a640a2844b16c900ae19a831f04564d9c01580cf01f7088435a86a7248a4d6c3a680fb001e050c71b82090436082c71e829703da0e441e08065027e1f6c75c89fa80570c7c1159367019e491419a822b26ce38dc1ea820902861a6c0988293051a14845de8285028a00ac09b825e852f29841e1924526b61ba408080fb0706012435a8a6f045a46c400a8a8504fe40949c28517201a40a414b84ff10ae29ca1eac22b26ce0c7c1964335863e505c18f83350892111489443359d22110c745431f84564d9c18f839c864b4d9c1ce431f835608ac0efc1df26b6491418f82930e9a0c94110431f863e0cd4197829307aa29b2240c5390a8e29920efd367073a077c0d5439d91da09041218eca83bf0e6c00781df0a8e299c52f84e10cc629ac42d87e1078d077e9b38539065e0cd418f81df14da0a3453d839f01a204dc015814484570e742408212826b31bc11587c5045a04d49ce44818dce0e74037848105a5084e8f28213019d120610488b9065911fe23f8449087e40bc917911c88ff38f4748922f087a3a22239c0990fcd113e4668a59066e291a225ca2b076110c6068923a873b1b9c4a2432581f61ad4192439b87360e72192c3250a8216ca216ce131d3a09ac738442b842e130a213ce3d1d0e09b470444258f9a12fa147c3bf051b0a3c14643e3a4a2130a1c7c4dd0b0e312216dc651030218c412e8157044e183216bc2d727a50b2e16d9038834b1efc16540cd819a06941f1838e8473466c851823920c1105e1b383ac88270f9c1e2428f801e0a3a1edc6ef07b5101e184802a87ff1d3c36643f99bc24e3a1f1c48f1ec90f7e318870103950b1e0e282c6832b066c0ca804c87bb13345bd4197832e064402643d395de1f121e8c4c916f50f16007863a87871ccc39286e8876b05bc4a043a796d218545b343a1844e147a0a1c14314c10e76597833b148d0e6e19a832f14990e56314862a87274fe454184cd15390e3e7ab848722e90e2662793d8835723840d58ba8870703ec3f4405780ae02521bed3ab267e1c7c39387e8859f1b7c16743798b122c0214ec29d16a10dd61de881086db45747b681831fb90da67b981831fc90d96945840086bf1ca4440405787ce015a1aec7270e3a1b8219cc3a503e90cb6813859f205907060e0819e8653185c30c8b1c862f1f3426243159612134c58143119612185458542fd85460dd4393891e85cf089c12442d594ae2e1a168c5e519fe0f8a167c6dd038621d2163c1bd033d0b1621d82d485830b3419642b5872e225203cc39d00f1085e31282168567029c1ef42ab801e4ada154c03705890a2e08a888684f7170440f4279899e0fe20c9c6f9032509ce37d835e84bb0604455413182624dd202cc0590b91012610d8048849b003c14642378c4a31da11ac741257d001e2a18006846707b45ea422f89861f12107c0ef16b50816167912a83fb0b5c163901c83bf0cbc19a8a7e83570cec53041a5819a46547b6848522fd03361b480cc834715e4280852c83270aac1b9418b8b1630b209dc12d23b21ccc09d414d829a2bfa0bec1df02ef1cfc9994161a2ca40ec1228e9c82a739ac1688a78829b2b74580825d15ad005e39e80170b5d0336066917910e104ae09585390a8e2a42095c9031501032e3c8807481772ce40a98b2e810736cc3e04079841e02ea036c30116a1017605380ad004500c62b2851280570ec41ff83a8803b01742a4817c801f0074007828b00620534065802b00da04ac8f9406d96b62cbc19b8b2116760d3410e85ab0456423a015c00f00622d74007803101962d6c3a1814d003a00ac1bd8181051601e455c81e114e20e3c41c8b4310d201b45a8861902c22d5c041834318dd020e5ad80831b8e2cea0b0cb5b0c321aac36986d90d1a0c6c04182a305e505360078031003a07cc0658b5b0a764ecc5ab40cb801e00c400e802b06f606049868b2f00f202ee55c83a116b901b6145845508a648bc3e2807c806301b400e802b001e07f405d80cb041e03bc0f68315067a0f2415087db10d200c414e861903561b5c36c87050d4e2b245a087eb07020532018c00f03fa00ac077833d03da0f243eb87b70fb621a4150857b003a07cc0c0828b244e470422a924108a60b0401883ed2406103443640bb80da00ac00780cb041e03bc2a2829d01760582077cac707362e2205dc01d00560dec007828b08aa114c91787c51cb238dc2cf83431c96248c01e849f092a02ec2cb929900fe068c1fd80df87020bf2065c045003901b63a6801d0056003c0c0806d01960a7406f80ee82c32ce40a9c39b156505361518b4e81df083c077930d056503be18d83230dd21adc75940df801e00ac0f9853927660c42065c37b00f3221c8ff406d803a)) (q (ReplayFast.packedGroup 6 0x3cf488d8fb9216a449c2f2848b25ba07ec03980e30fde27343b780610142042400f4135805604d20a2d343028a3b2c21c8eaa828b111c21d9184826b501c09a8ecb047a396a09ad407048e08ec853410fa4c603c601580b7873a033a027c18108aa114c2f887c5021e4a1c42484c280770374144402b809e48bc063801d028e4dec0a9802b067a0cec432816923be473c1719267269900ae00e802b001e013c14780f1018e051c9bd81350076054c0f682850ca204c427a922f040e11fc05b866d24ae002400582370a26212c263857b267e0df411887e9037a1bb491693730bee21dc99b8a2d0193152454640b789ea48bc6a28d4f0a06002400591b1046213145fe93e6807748bc0c087a523f200ec2e080b7046219f4289819903e902de00980c901b202da078c0c7028e4dec6fb886501e2031c0a3814526f60a3c027922f040e00ac007801d08fe495c846800b029208bc13592c905de08dc287851309ea15ec1468153098607b450a83f3151a152462541498cd619b444c85f30302189c65b80cb04920dac96693e705e60bbc71485f72591051e00d804e828b082c701824704763c5a078d263009d03662ca8512809f031c027937b1c6e11541f683e708a61f149438b8d098502f613f828c809f00ac0c0801d01b238dc098866b0cda17c428282f5009e31bc1138680809f036471b8131018e00ac0c080bd01e219ac33685f1021e007427a8501051e04448d8828d10ca4c2c18f89510886013a087c453082246c434091de81e309fc63782a681b300740158e3702620a3c0c080d918de477c8e786c118e6089c328866d0d02072c22a884b0ada48aa06cc0bd0082007401580c71c6e04c48d8845109ea13dc21480d9028e0b8206cc2a70cda46c4147800f0302063c18f828d050a4c2c14c825d0d72013c02480d9092e24f205ec02b017a38dc098803d051e003c0c0801d01e231bc112867d276e141417c40f1803a0a3c015800f0a0a0be417a80f11a9618241b181ca817b0a3c063802b001e007471b81310cd619b422a811109ea1bd442584bf092210a4432831f0532128c027c00f063e0a6412e8609273a0f7c0de80bd0226013a078c2311c4608b41428197019100ae087801d0d46090c015922f029100ae121801d021e1a8c0c0802b051e38dc0a38213028a0bc4151822301e231cc09885050a060c940d340f1803a1a8c9bd8455054a1a8c28383ef01e2069a111d26d0da214ec1868131129e140c1118ecf048241b2186ca3d07462a9a109c243003a043c35188af0425090e015801d021e1a8c432410f803a090c18682f905e648bc152810f1bee0d9431d410f8486007417c922f0a260c340878c730be64804190410fa45e1b9c08743258c76126c190c45510950c3601586e710c90a9e13f83208487090c0158e37245e1b9c15342e194de0cac54542d3803638da153c8651bee043a121c6e700560074121922f05c60a9a156cb9f0b8a495a153c86523be043a121c02b0dce219414682870526007414782f5061e0a9c15183ff0c761d3c2e182ad00e903c64328293051a089418680f10b3903ee146829301a20a22015c2e1005617bc16980fb24c638dc22a92b7173a0c7c42584bf072503ee17080fb005600741968207066a11fc35183252226090c79f433585a61152196ce370a42063a169d22f05a618ea170c0fb0056007417c820708fe48bc37382b924c60cb454583250d963eec899911d05c23cfa196c01d00360be2170c1830bd2237207dc02b003a03ec103922f05de0b8c23f86e705c21154192ca890c2a2a2a170cfbb223a44cc0fb90e481f700ac00e80fb05c234f40c08e370bde2e7422a84b1063e212c212839285c338dc29089510c760b4c49d843d08aa2a2430a86a315150b4e24e831f0b3e013a07dc0fb035634f407dc6e71c6e14840158951100e1b24556861701f62a2a14bcc73028508be85b8e65047e41d2105cf3f1c1208fc78341d587a6114a015c1d524c61d94015801d03aa498c3b2820b24ae00342f9922f0a92151c17784b10c7618dc200863b04e6144c287859509d6115457f8c4718960b84621420b845e1b9a0ebc1c7051107560eb801d132e38dc2a4820b03aa1d9413485211f3107565cf863b1c6e126c18f84551096124463591c30459063e0a28951084e0914778826b200105266a7810e828f05240a3818f03a9090e363826b216d08be177802b8d8e00aa109c0fb26f5082e31d85f10942153c3b282691f31077e7118534805700ac7cc418f848638ca082c22f250d031e4cb801c805709ac341401d852e031c2278213052e031c6ef844f041600ac22a82d3245e0f9c00e831e818f0a5c0ef8297128a063c105829700561154229922f063e031c26a84df020a102c1f38a8e818f0f9c063431fa2523a2c1229026818f003c06389cf05a613244e8418f852e23341098549052e00ac0c7820900360752169c18126be193c20584c509f2113406b83ef00450a5e01586e726ce38dc9b1802b0d6e088407d422b82960ec2105c0fb005506ae8b88512828746c4711934681f7489c31d402b81f60a5c01580fb0736084a015c0fb012a00ac3739367028503ee07d81ab05a6077a0d5c0fb0356077e4a28212835703ec0d58945045506ae07d82090356082c0ef8a8b24e240c43498a8c83bf082493881d68357) (ReplayFast.packedGroup 6 0x7641e081490735085691783bf040e50141248113063209bc24b838b0986076451b91bd04290f5608a8d7306ea49041a843b7882a14d218fc3b707662f62186c067061908b6185822c8563381418f826d05610f4605e807c879f4f8c57f43818a8e29420e6c1cd0d9250721b4cc3b185d0d7e1af838116bd06160c28ee706d106167e28f4b030a458a1e5c71919190ef61de8aba8787138458443bd89c22b121d1ccdf07e90e0626e8b66860707c418140ef81de30841d18af086bf13641af42498702092455d43ab899a319a1d3cb9f0be221442a788b687171ed43d9883d0fba0f044df8c0c8703372c5a8435f89c22dca10fd3f71571031610f80c515c20dfc57640c587160e5c5f6401f818a007c03a432997262d72169c2d30519021e0438288857b074420e422fa2be425411f8e9a81130224117866485670ca457f861515f90a2e1f181fa84ef07ec146422f8ade11da10fcb55157e0e045a441f3860e061c0ef8ab2808b0a1c3dc401d808a00720aad15f045e40e206bcafd09ba2bd205dd1c501ad02a603c80ba803b07cc0aa87fb003a04541e280a9015e09da00ec01d003506ae0d58e83087239e20d5c447087643ca00ec00f003a1fec1d882eb0355040e5d48bb71662087c56740bb820602ea131c2bd10f909262c08b64840721d4284420184b60a2401d8bee832717a43ad41298e4e1c74430401d803a006a093d3af075503be0778399072e2c7a026c28f0099007600e812703e6055414582b30519049e3c5801c81e74ebc92882630df615c206bc193049101fe07980d1051900f68b28e9d047e425a00ec7fb03e6007408a803d113a02a424a81550252049c9d9800f0be2341c2e993eb01ad0076007801d03e60554920807f0ff600f41af82030152080413b4203801e47342e08fb301f501fe0f982030ff600f403f889c803b07cc0aa812925f6490422d93b3074e003c22991b100390e9e1f781f325f6080c1d3889c8777464c26e83d0874f01fc0794201840203ea15bc2b7089210cc8a6438783da0e1a1d0c73d0b610e76261828c87370e6c3f38aed26aa27721cdca0b26aa30621c8c0331bfd0e262058424870f07ac3bd4177873205da157c2af0b31033e06786a113e1032e14780ca870b162c2c48a26811b02349a3437d93c2161c4f2436d83d24b6c07343659142161c2be8a3285f34c7c24582f881af114c06b841e84e3161413842cb989e0b2a1b0c65907410c5e18b8db285e31af4178423b8c4608ea050c59101410cde39f8d14866b080c3a8432d840219d2195c4210e2d0c96210843486430f2c1c341a38dee068a13ec4e50c0509c60f2871a839b3d44863826920810716138827d08f902360e281cd01190c7ea098e3e86333a7c84c823f22d10c5e1c88385073e2fca0c3c18706d903d607a918c86272ae456285f513b10c361808a4c860f0c1c18686d484e309c423e430d84da099c78f43079df64014135903884171c7c10542f98066349217ac1eb24fd0bc6208852e85df28344ed8a0307022792171d213250e0a22170c40d0cae12fa16cc3bd060e070a153c2a715f214f451c40db89861f1406d40d781ae1f348df42a394460a8a0c3c18709590b5e8ca906121a6467440b8fdc85834e241b242af87760aba011c02301ae209a14ec29d058210e421d8ed083133f3c7ef84411c59061e0c381891dc50b56032923685470a8c26e8a1685a708941a642cb8712137461940db898212fc06d8604833f071c0df819e847b07141b08318828b051411e82cb087a112475442cb847a460421f8ec0858704c444842c19d5e111c8c342ad9892134c61b42a78a8e14e451e41bd822a118c18b81bd24590a96322879c81af035c44642a39446468c614429da33e460c2208ec284ab4dec03e42538f9e0552121c1131c9509061058532847b111421b84431d5908ee3438566811b023412a423786260c62117c2451d35088e81e8ffd227d075e08a819306e2176c0eb41fd83fa1762109ce4f20e208fc7ff41fd83fa41bc161910484171c9c3978733019507ee98591b1007507d601d91b12385077e16582d720ca0b647c240cd88ea033207ac0f516962baa0dec1c706e106960f588a283434cb40a4419984d64f720b4c1692495065e39181971c2e10f47064197887e11247af418f8bee0a720b4c7311a0505263958a04828f46fc21280db083904d639f85bc803f0dac00f410f93b2135455f40178b0e005a084c30113d103c60df81a0819f2ae404d89e8818f18343c940b796da13544f640a189fa15d2030c1810f261c9c9b2404f98e6077a015c5f1093a0fd49f385c4803f18b4380401d87f203ea00dc159003a265c00d802b003e094c05b922f08aa3a34896911b08820e9a00dc01d132e00ac00f806f05aa489c9ff801b003e094c26e831e805700744cb802b001e007c1298e8d1392006c05b402b803a265c00f806f051a1944336804f05a5007e015801f245e02da00fc135003e007401580a10c7611ec06380b705de0b8c03082471d5638bc76685a91d01031e31d847b1d1a44b488d80cf18f20bbc17182ad0fca44bc7dc90e305f60692050c135017a043c015842d079e091c7ba916504d64362030d1851fce468416091028077196c01d401f818e003c01580f1245e043c09a80bd24ae11540a2802502d2051422a8e8d225a)))) (q (q (q (ReplayFast.packedGroup 6 0x3e549319271245e02f477591c708aa3e8c071826b13d5078e2c383788393138c4fb405584b600ec02a820083830a4c14686510511020e18b8083175e2ce41bf8ba68107020c1c68399174502de05b84df099227ba088c28f022106de5cf82308363190c2698748835350ec37341858e4e1c7c024822c82fb286429d8a1282db158c25183c4823f047c00d413d8016031a08fd10724e20ba48768e8524c63ccc91790f50bca495c00580c7215e09ac03982c521fd031e06392e4821f0f8442a8390816b4bec8df408783920702033c3e500cd01e60e3816d010d019e0d381850005008e0d493af2535005e32892b68007005c51a801d0526008c0014039817e4a9a001c0391572000c00b8a35003a27643a584f310ee222c05f8abf00ce2af4953938a80cf01e455c40399572005c51a832f15664c3419e8ac68007005c51a81590636019c560800300722ae49138abd00f322cc5644039802e28d400e803913b1000e55d817d0a72000a033c017146a019c096889f016a2b14011815915720c6c9c5887680cf019c55d8017146a02d4562802300f22b1c096926b0db600744ec83f708162afc0ac831b157236fc43b87df0eea20349aa84b5090e097455e40b580f22b1c0338abb002e28d405a86c1156a4ecc3a08017146a04b400e89d9037e2ae4193880b0fba043c3348abe821f211c00b8a35003a50bc4ec40b580ce2aec00b8a35025a00744ec91ed23b22afc1fb8a99101e1f840ac831b10162ae203cc0671576005c51a812d003a27649a386b528920fdc56492d5157e2b0c03c8ac51532201441a884c80f3005c51a806715762b2409686b524d61b6ca1c822104ba1a8c18d8abd00f22aca033c017146a007403489d88073008c2738ac480072ae40018ab5002e28d400e89d903d62b241d088410fc220ca001c017146a00744ec81eb15920e8442087e100062b1c35b8039043d000e55c8017146a00744ec81eb15920e84001884080732ae400b8a35003a276456480a90ee203f455b401780722aec00b8ac515921cf40f388e31572047c19d87df107a225c55e8067016a378c1808877158e14f42bd938b158213d413983e705e2080a033c1e7002e2b14564873d1572047c3ef8775067600e455d806713b20c4c27380652396152429e8abf158e50a456040b580722aec00b8ac500ce134c55f826f01a646bc9c5403995921cf400b8ac509c219ec41d88470cc5005e00789d900ca043c05a8ac700722b0435a874d00462b240f38067051e01d4376813d157650e4913868d002e2af209ec73d116204f46ae410f816a2b1c01c8ac106361eaa01cc0230a7a00e455c40b58362008e007806711c605f41038249021e2af41f5826f26be008c05a82148363003c4ec8ac90e7a15240f385b110761dcc03283411796481a09ec1b5036206dc09e411f86760f22060c11f0a824fea033c235158e093c55d854500ce2b143278abf001e276411a8ac7049e2aec3a180690b45019e1638235158e093c55d86410e5e214c42c880d03ca27640338a35077e09e41488a9880cf07944ec82c7046a2b1c320824f1576214c42c877500ce078c13e91cb01820b320f2c235158e093c55d8613058e190400e8a351572079419f845c858f093c0be4235849e05f411a83bd158908d69ad8235146a00744ec81eb049e2aec320831b105a2ae2148cac107ee4762127c8e305222b14127802f158d093e16383c1003a043c55f824f13b10a4632e8291058e0f0455f801d13b2135c127429185222b1a163c23514690a4611a8a35003a19541484235846a0b1c562836f13b20b8417e436f86de0e2a170c6530cae2b1c39088e305c2004456042fd958a079c17e838b07350b1e11a8ac711c600ba11ac549046a2b1432782c7157d08d60f38549046a378455f42358e8e134c96282348783193c32d86eb13b200741b78a3485c314f417043bf946a2afc32d8ab10c9e2b143a086410e5e07ac4048abb13f22b0429d886b1f91093e0f580c3049e15241df8a34849f093c7e443bf8e861904397853b158248fc8ec84f507ee4e2c62e43bd8e6a1ca439781ca8737276455f8abb0a8e019c2d1873d15910e2e0078ac50e8e190455d83bd0cf6185c43d436f801e2b140f382fd85fa489c55e42fd8c821ddc56442e183ce1904273932a859b2ac432d8abe858f003c4ec874300ca168a0becabb077a138c0be426f840e2af413784631586119447182c704922b143a384e713b20074a1e8d6f146a0fdc2068ac103ce14f42d688390a4620842758e61158e21d428742c7840e0f9c55e426f840e2af40a889d909c6139c55d8ac507ce092600789d909c60922127c8410fc236fc55c424988aa2aea10ac57b0c9e238c9c58463094a2eb417083e90ded081e26e84df158a05f600789d880f300744ec80791572137c35040438066010c9a241659432026457f4153859a35ea063c1150be6189c93882ed0d8e031c3a68882818f49c49319257001632dc313828104fe031c163816502da0bf41a840c78c4e17cc31e9257001632dc363827f050219b4917927105da0b7c006800f08aa1944a25824f0636081c08a83d50e4e1bb437c836f018e05140c78113042a05f413782490f6628dc1eb815282fb063c55d8b6b02fa2d42124c14502260efc18c826f092e1ed43d984c308021e3c3ba87dd237a) (ReplayFast.packedGroup 6 0x12e7128fc700963dfc02182471f69012e1228fc680870014938403f831a118c6a8403d87720a92019c10900d900b69c683ce804b204c034806b139d0036985828c800b00342f9800505d20b7c176925724c604f49178009004a00b422a803f006600f4021804b00e609ac0018635010e0a740d5835702a6279c3e184db1a1d021e1358073168a0d5c08f8e831cf2178c17c404b9c1a381c70b8e1908720aa2021ce69219639d41548e62807b501401e403fa45e07fc17682df05d200142f9800d24c604f492b8009005a009470a817908aa0a3c15c8293051a19ac336804b0dca00fc23d849701760dc40eb860b044e071c195831f031e010c751404b851a0a3c393869500761d8c214818f1d46326474a8e9b1c1639dc07b8e96807f0a4c718866d0cd60a3470a8179051e072c372823b08f6125c25b84c3009649840fc85ff007e0bbca008183018a1344708403f9d463a54733940512623a6401f861f0641012e142884b065650047518c9900873a547058e7700963a5a016c28f001e0aac07d8695005900f67518e95055239da019ce7d1d523b0c74d8e6f06ae20bc90f8152801b0ba42f9800d007a498c92b8009027a021c0cf80330c7618f431181cb0d2a070201ed26305d238a40064033a4c600341748302801b48bc22a800d245e0512006c03305d204f40069263245e17cc00282df05da0ae40ff800f040205a4a008f431ea23cac7a785e503ee19cc154940f027205041398739021629a4409400da45e003401982ed0cd619b41478892801b48bc0a2803d006648bc22a82e9027a0b7c176800d28020dc40e38513092e50fa006d22f006600f412e845524ae0034174813d05be0bb402184150801010e12e81ff0be612aca3484c5037a125c23181d30396044c3048318807b48bc0a2922f08aa063c021803304ba003c91784550c62495c00482e9027a0b7c17680a50c0e1064a1c85130a1e100c6f4857b09d6072c380837102be4904934822f007a032450a8739053d0296021803304ba07fc2f984ab245e495c00682ed0e221002021c03304ba48bc92b800d00120bb493e86950c16072c126824f06ba0d448ec8400807f064c22c40338be60a4c1749263027a495c00482ab01f61a54906802d836e0d141ff4027a572277a002c2e905be0bb415c802d24c604f40198fc71dd23ec47198fa1004e038c1358fd701fe187c7f180050ed61f940528fe9007e14047e9403f804e17a443140338086498c36282ed005a0b7c15c803f1c4237fc339922f1c4e00cc0c49214807f010c93182ed005a0b7c01f8ed90ce648bc362802d0572076c76f410b88aa46b4500403f85da00b42f182e9008604f493185f306920d1436280e30216495c004803f051a07d40c481b708aa272411f822b04f21214958810e84f317ec2fe823108363e4a115cfbf04d63e720dbc00f055606dc07d40e3804e010c17680e300860d1436282ed005a0ba416f9257027a0a3422a818903f6002c15c847519d2125c1fd92fd28023e9c6c28fbe82170bb416f8043245e00b436282b91f9a3eac2208e5e81c717cc0ff86250faa0f641ad4043a4ae00fc22a82e924c6042c181810b02f20ba49319257007e04f40c482ed005a038c7128e331bfe389c7168e1f0bc6122c039826b0085038e174926324ae00fc09e82df0312042c0bc822b0c6a09e40718fad1f3e09ac9ed42799db23b5c1ab88db1689038e174926324ae00fc09e82df0312042c0bc822b0c6a038c4f58a0106fe2812115cedd1f363efc7e38fc300e61794071855c82170b7c17485f324c6495c01f813d03120bb401681ff04f208ac0c78e251dba3e6c7df8fc71f86038c03985e50aba28645028a1b0d92042a115c47b005a0ae4007801d04560d44a0082fb1f4e38947df8fc70ce631e42f282b3033228dc3f282730f7e162c1f8829a84f308041e2816928023b72100d3e7017506260c490cf0312111c10040058f521efc339800484e71a5c9478872808f011c03742718e82199a137c3bb001e02da029c0531e7509a635e83b68363003c0d841ed83da28dc00e82f4837b17040de41478f9a051a12ac6090585093e31982da848707c442e422b801e06c48e28636827f2ecc28e84d5027d031e0638b30843f13742648b128363189c218863b0362153c2f885f308aa05140a5818f0a421ff209ec13d24ad06c6146828304fe153c115801b05ba1e8431d86270862178400e85c10be222fc127835107a2087c0a2814b06f6007472c81b10e1646bc12141b1855a166c12b8c05072613ac1388de9188206c4618421f803a144c72c870b072614f410f424f868a35fc12a422b8c4e10c431d822b0c76189c363854f117e17c40a282810296063c146827f0ff90926616857f184d08d6781900b04d6507210ac215055908b627083dc843f0da427083aa842b13342708c6c840f384473782691c8d080e2e88f6c840338cc21c8e2683cb01f42cf8e4a82130c3408441998e861d2c60640c793e60264567402d840600b49318eea805b3fac1018e351fc2038c0f282011faa00b42f98c790fde1dbc1038fbd24e2495c3cc91c70016031c0cc4207848e38d20ccc1991f45079610185f304023f540f2847b090a18e43128fd884073e2c71a82451fd5080671a8feb245e09147c541e59c6a003c7f58fe1048a091c11f84471f16)) (q (ReplayFast.packedGroup 6 0xdec44d91cd001e057c14681c1004a130c0e3852903460494103803882bf4bec0e0415d8542303a059c0b300810566a0e823504ce09b4793406980ca01a447240ef81de15140c7414d88261152086d03f200640d481b810d1c7d026e04d81f8828f2f7426e8be2827f05740d3408588ee336c2b680f30109003600680c4824b17c406283f502fe51a2090ca1f09c63092077c0ef041d047e45f801b1a62070402d869481e3071c078410d84ca12a41ac87f481fb31fc91a40e9845a00b2038c60b00b6056a02fc4930be20d6c46781408043017c01080fd00e22c1400789e115d603a418084d5160647d43ed8821054215ec0ee868d051a0afc1fb93e909d6143207ec071160a14ec010405f80e22c14010853b161203a40108071160a1aac3628311117a21bc3f08aeb01d2202c198805f13c103a6575833d004101c60108aeb00e20cfc07e8a3a80e300840388af50a8a2bac0d784690786003c4f0407180e227845758021028e28ec20284d51606102c229408186821ab464f811d043a1e0a038c071001e02046b786410042007451d81e716121b1418883410cc22baa038c021001e2c2400e8a3b0d8a01c46f1883910d2047c1384071803a28ec0108859107a378a02fc01d1475008631d800f13c22bac02f8b0300e2008418d846900c62bd2010c07100be2c0c3278aeb161623d40018b0d18fe4f9c1cc80210442499458387270af606a45d6407180be2c0c58588f500e208842b086b70c4e09da038c05f16062bac00789e116160c6c0318af509c611c429c8a3b027e2c12031c45508560a3202fc00f13c2030c26a84a715d61d2c1d981eb161623cc47b879b1476053457a8147160a058c02f8063034247d443b80e90fb61f7c3e4930d15a205641a38ad9024a1abc9d08bc5264204840dc823f052a2b7c0af80710eae1d640b3877d0972155c08691c91fad068618d832304421adc56c41639616030c26a84f306360cbc4cb8ad0829b030c26a874b0f3628ec03485a309e614e407e8b04823f1c6432e831116160d042a488bc81fb0c6c00e89e1028e2bd408f8b0b064e0ccc56c8ad109c6151436080fd01ea4fda08fc6b50442047a0a3c15925f6490418d8aeb029a051c43b414d803a278409684d50cd22c0a0a3c12d0af64d04014411f9612047c42087e1003a27840f48b0d066e000a08fc01d13c21ad408f9224827f1ad443b811fa4e600a2083c0491bb9040e00e8407069503de5db810302c62b3a05fc7551ec610cc70b40ab85ba1eea052c4e309be0922047c38506f9020e0e4813e8103087c18a4015861e18241188015023d01ce000934a80c30d2c11380fa809705ec118403996be0e041644037808a0d42016c2ff001e1bca013c1e1034222246078a0519ba069441b81b326dd008e08981e3031e003c011858b16d6286c6078c2d01321d2c34480bf01864a9c61b402383da044c0f1818f001e2c0400189df15d22bd439e833727ee1f7c3ba8037007203ac011802d261a009a016c08f03020594016853b15f205649208bbb000a36b2011c18f0226000c57481e315ea2c0439e81ed066e1f7c3ba803727ee15ec00783b1159e012c01180e3129e0a9a011cacf001e277c0118ad72896219c07b404b83c62bd4580811302ca1a4c1198af9129e0c740a64039801e277c05f80c3254e2bda01bc00f13be4d54344803915ed00be01b80810442003c0c085610c62328c0178625017222d431386b726b61d3435182af0d46084435a86b1248a02ac27f86b726b6097c211808300964d2c22980c51a0e01ca025c515237d00de0408221001e06042b08631005e189405c88b50c4e1acc9ad85ef0e9a141c0b680610d46084404184550096088435b86b50d661ac4922874d0d8a003c0c0865d028e074414c8145227202948a2915f006e2ed45d983fd05a102ae2c892f0810300bc3a686dd027a02040a2800f030206dc2fd85ef0d46084431e849b08f61154362865d015618fc14692bb0b42130c0aa813f05fe0824819840f207d02ae017874d0dba04f404081450bde060434d84ab03061a8c108863d094611540de828d06964aec05585a10ff902ae05980ab046e142c442810706d603520dec181005e17bc3a681b70d461b7409e863d0936020422a884b051a0d841a540818bde1e7a017c74d001e06040de84a11a0e17e422f942b116a00bc040841f08a506f63a68181041a19ac3a6800f116a07fc1ae81bc83ff0d740078455116a498c0a086b30d6a1074146930b053239620fcc09d000507de06981cb25c107d60f8807e83b7107425e810e81d307a407441d7800210620e9c28f162d074614782bc803f0a3c00f4045851e01120cac28f0329072e147824282530a3c09441c3851e0e520dec28f070506de14782ce83570a3c46b4193851e1d820c6c28f0f5d062614787e883070a3c3ae417b851e05ea0b4c28f0dc9056e147832c80030a3c0004153851e07420a0c28f039504f614781c2823f0a3c0ad4101851e0402087c28f237901d614780748217139c9fb4109851e1f8a07fc0ff0cde154207fc4e30aa103de5a2809915b9038e1a386b7003a088414940df8d16000c06f8328819346a4460407380e64572062c2cb001e0a6205dc8090c2613841e540a5840a4f2c1314087800a48f2039d0e722b244e481c83af229d01b617b800505e5) (ReplayFast.packedGroup 6 0x1bdc06380f680af066437680bd051a010c18d801d03020d0c8d881fb027603fc17f8a2d06aa1f6c3ec8869108a0194346805680cb1c243d18c3e80af01b41608d07093a0734033404b817a19ac336828d0c6618c4021810900921fb444082d303560972006c145093a085c68392fb0c6618c402180010cda19ac006803f017a212c033842f01520d24077403f83ca3962006c145093a085c021801d03020ec41d683490e26003442581c100fa392c1b380cb270d00360c0813b23124e1c259400183de000401f924127ce0034021828d1cb20a1422d804a807f49040f7818125f616fc0264001808607bc0008631051a19ac02b92fb03de043c01f81d680af071c0b58079109601c410b80b2807f50fc02684970936314a000c28d27ce000449591fe800307bc2618625234e00040ed4035a7ce01da010c45307da0f9c0b4860700ed001e175819d01f900165b580070bee0014546945111a1001e0038021000a2a32010cc0f0e8a2dac60d87df0eea07a401080e701d6027461688d109aa04b461b86db04d20972010cc0f0e8a030c61b88d1025a09a436d802109be09746164021825a303c5b580ed23fe2c02003cc0f067a2dac0f4874507921f7c3ba878f00ca2a3400380e111a2331409691ff0045001e3a288d1025a47fc5808099056a11cc9aa84df188a30dc616858f04f6193c02b4005806a286c6078405001e312426e8c2d181e0cfc2a4815d000e15ec61f8005022613d401040358a92303c19f85f5189200fc26f8c2d006a0014580403f880a303a01ac5490e8600d462288d310821f842ad8c0e806b003c50d84d5186e193c96f8463173212fc1fb806505aa020461f894f17c90086007803f04290016010800516d500865b586c502721524607833f00360d3c1508405004215ec5de8035016204fa01acc0f0a920cfc15084050042286c04780a309aa30fc61b813704d2395c12e40058a92303c19f82a10ab61f6c3c2840500421d0c034801b000a0ae40bc89a1134a268c0dd8a1b00ca508c72481b50232046c01a836d01263382034c2a10272268c5e68b1104c2047461f81bb17ca253c0348a1a816f11ec06640b581be073c05440a5a4ca48e460e82e5183d0286041820905fd00b6016941a811f303c50d810b18910226142817b02b50216175851080f7070c044405d817e1e32028d03300a240fa02bc463235e2cb40e38572807b00741a84021807a0084007805709c213646304057807a008400780d7071e062a01ec021001e0604062801d00f6167c2bd816f03a600f4a1e87290aea28ac05084eb00ba04cc02b84e109b22a5462a8be7115a20943c48c5880af0314010803d287a15ec03d816f0e520284007818106be074c02e81330aea13ac515859f028e015c61288ad104a1f8461683c71829015e010800f071d00f6062857b00f6008406980a5097607c40b78001022e11b4237800f007a138426c89b100ae01741da91b704b60e8c05084570dfe0d7c0428bfb17360944865403d8af6031403d802101a6029400785a50b3e023c1c7803c814b46fc39492f0807b003c61481f102de00041fb80c503a611bc23684bb00ae017412d8c25014204bc3768147010a4c543578b95104600f2047c9a30b0e263a02ec05d25fd015e06981cb25fd0096080943a80430314151818100f616942d3859f0af6023c27184df185a162c01080b50242006c00683f70636300c1e487db0f0a208498a8bdd004a0d0c1a38648804b0c6c02b802525e9023e047858709b2286a047c07b011e0a8c0c080c50af602d4052801a816b193c27a8a2b0e4e14dc20a86f70bde1432052c1210b4e1694062808f00f6281c18d83c90fb61e1450780c100ae20c4052828d074a0d0c14540a58b4e16942bd807b144e281c18d83c90fb620843c28a0f0b3e27d41d493af09d613d409080c1115a0aec02b89fd068e289203dc07b014a003c1b2407b80f613742c384d9189101ee12484e118b5015e02b8063802a115202bc015028a2a0200ac01b0c7619b42f88105002a00e63e291b1119e011200ac0390c76003c9178063002a060433585f1042e34c463f8057012e086403d81c080af02dc03e8389016a015a082c4530071018e00d803900c618ec0c080f5001e17c446781410cda19ac5c6828d0986233c2298153020a0d3435d81570ef20cd42ea41059a620a340e082e325f602aa031c63b007217c446781410cd61ac435986b5066a0a3403182e308a503d62f888cf02822e3422983d30a56041200ac03902c618ec336800f0be218f409e801b1a62085c91781810cd605fc0b383ef02e6165c092813d0c4603d40369365002a39620b9c62318fe16440b9890701ea01b416c88a682cf18ec0078039245e006c33685f10c7a04f40bf81630c4634c410b816725e20084483818682cf003c917866d0be218f409e817f1a62085c0b3417f916a1a5472c4167801e059c01480f1023e114a0b3c2390406061413a82d682c718ec33685f10c7a04f400d8c7f245e1b7428282551cb1057e0d381f2824b15ec18d837b02da057c2cb81250336094c1c3415f8b22241a092c8771826358460b40f5860e077c599403980361dfc01c85f107ea002444d91cd0c76233c00781410d2a07040e3819f06ee03d43fe40398efe17c41fa80090c76233c0a086950be218ec0c093e7171a))) (q (q (ReplayFast.packedGroup 6 0xd42001c5f125450006000922700021154336800303de085c1ce802080070054000800f0016010c05c84550be2060410b93e71a620c1c00181870b2e49040d140158002003c031800b08aa17c418d837b171a0e7400a80b91a62241c025859700523db200ac1ef0069002e1468015004e002c22980170cda194422a85f1001e2e3446784c300ea01648ff811f038e06fc3bc807306a1005e005800f002a018c01384550be2021c05c8b8d01ea130c13787c7013e02744f14015a44e002a006c11104b9002e1468033001e03fc00f8387002a00340168493004e18cc318831b002e00ec0058013003211ac04580d50d2a4f7c336814108521bb429f803102ee093c08981010d0e163201dc033003e0054016800d004e18cc318804308f200f401d84fb0ada09743f6835126f6089c03e403b801a009c0168015003e00cc007803d0c6211e43198017092e126c249804301e60154214866d007606040188375044e154a01ec63108f218cc00b84970936124c0218181041613d407981410aa600ec9ef822728ae0d4201dc289012e03c40428126806700b40068467004e193c00f84930c6618c40218181028a19b414680330fda037498588830d4600941a592bb288e089c02a92cd0ff900ce3368497008606041468351006600fa00fc001004d0056006802d004e003c17f800108ce118c24b849b0cda007c319863100860604146835103f61f540a092cd002a38a49c5401f8c660604318846708c6193c24b849b00860a34985803d003e096c1138010803f0dd40ab803b1c964b3400f80c9271500f61468181008601bc03e8033a61618cc318864f06ea096c113830904ba1a1c120402d873a009c000866b0cda00343198631001e0bfc016853f0066212c14680ff070e0e640188045049e1bb4080868711964cda018c53f01fe0e641c3818106a21f543f686ed006100ce0078027005a14fc335866d008600cc516803d010602840c98693042500f60078033004e00b429f82ff0002010c07f835107321ff416e88ef00f900ce007800d004e00b429f82ff000219b43198631030200ca016c00f05fe009c000800d0c6618c402181810a9a00b404180a1073e13a49ef87fd051a0ea41a583530fda0d9c1b192290f2900b6007800d004e153417f80010cda18cc3188181005a186451680338faa050407f83870dda0e64018c229026900b600780270a9a0bfc000866d063603fc1c383990ebe1f6c3c2873f0636133427189d100d603041258ea11452086c175942b0155009e0078292801b031400782a3001a4f9c000801d03020a341ce803b0116096200ec66d27ce31fc3278043001e060406d8ddd00a61894a1d84c50c7a016c12d87c50d2a00441a9803700f60134310856b067248aa006c0c5001e0a8c10b800d287d005605e8e4a801f00542bd8033001e06c40a6803101f6009c021831b0c7611ec385849d0946125c9ef8429031e00b41838159056209140864015829a0074018800f036203ec01e835106160a3402393df060a009c021815100be18946ab8014808f003c0d8814d006203ec146801d007a0d4411282270066009c0218047063628dc99f816115c6500405d8ae4808f0c1408a81b1001e0fec1b883730f2a05d4278863b0be202bc0a7403d807a00cc00781b1029a00c407d8027008600741a291b1008e18ec5cf814300a2037c0c78377064a048a028c161056e0a9c45d858b0799011e007803106ba04a40c1403d801e06c4018828d004e045400e835300c206dc007814d036200c400e80fb06960c14013804307b6144c31d84a106b6057c0a8851c80670a34068814b078900c614680d1001e00c40a5863a8063010c013814d051a0a1c3fe8de1001e39646028257072e03a2013c0270362003c01880330162029c0f880ad03224fac146808901f500ce018816d029a341c07c83b08063009c0d8800f024601fc07d81bf03e2040c16e8031074e0eb2018c14d003a01fc0df8027001e06c407d810305d607c40ec93ed02460dec018857b0c76220438587270dda4f7c052835d275500c603f81bf004e003c0d880fb01f2040a013c1b10e52009c0188123110100c60fa8027801e4dac39783ad004e0a34143823d007a476c15540278e5206c44404015a61606c401d805b04ea06b402a81f7098618ec23d92df0936048c05a9405022607140fe8222800b011c0198ebc8003490400293e718fe0074000818125f60054062943f042e50ec01840158172010c18d8023004e05142f880151a62233c025888106ee037a025c09b0096027c067404b93ba1a844f2402780ba1f1c0cb828d08564f7a006c4610189001600e831b00020034011866d051a063c319863108f6010c32e8181000a1b140718349005e3b4c44183b10ffa21d405e91b10bf607ec050810d09260142011c18f0046506c013887715d1001697d866b0cda0004006818f0c6618c4021801d0302015c065837500960d3403e87fd02fa146c002858f0aee124c07c400580fa063c0898e4b255e125c3e3943f02ca03940a48a1507e6001202bd2fb0002063c021801d00ae070420b87fc80af1bb439381990cd619b41468001031e18cc318831b003a02f402b890702e2044c0fd80ff145a0d543ec88450e1a286c002815c80af0a340c78043003a06040aa8057069a064c5fb822707b6) (ReplayFast.packedGroup 4 0x9411389288023102406c40098016010c00c8007000200bc24d937b109631cc1a84005800e18c400280030002010c00592270cda060400c809500de04c4008802f09ea182c9ce8c532715001e146800b0086006400b866d1cb20054001866b0002003c985800700ea012401b8045031205fc14b8009002604ac6cc80b6800f002c0218019002e19b472c8015017a19ac0008727000e4f9c0274007812a4dec017835d000e0c1a00cd40b232d005e005866d0086396400a80012362212c9ef830b00be007200ac8bf0072114a002c0030086002c830919b048a3afa001c66b0086002c72c8017002a00bc3368043030202f400286b5027a000c020801902d2125c425808c803319b435a813d030217040084005801602f400b8015005e15ec021800f0636096c00285c10be2014c6ee842900460064a0d4005802e096c00580150cda003c002813d02d2000c214831b0b2a008a002c00b017a003c000802f0cda010c18d872706161acc083802b00a610a400280230033065418340178086002c22a82170a02075472c4015802a002c3368043002e17c424e81690616396200bc00b008639640078001002a010c0c08309002e05b41468041050a08940ca80910319005e3368015061604f4000804303020d4c310828d035617bc17340158002)) (q (ReplayFast.packedGroup 2 0x2c0218e59000e19ac336800108aa085c22981d50c160032000c00b0086006400280bd000e18cc318866b000219b40c08009060e0a3400184931096003c441849106a1003e080824f1251000e00580bd000a010c0048307051a001c3198631000619ac000866d001e060418d8145094a008c00888830302) (ReplayFast.packedGroup 0 0x1b004e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28838 : (runProg 6 (evenMask 217) (s28838,get4 s28838 0) p28838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h20 h48 h68 h74 h84 h86 h88 h96 h104 h106 h108 h116 h118 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28838 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,Z7190,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4839,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1785,Z5700,Z1785,Z1785⟩,⟨(R u49 Z2610 49),(R Z6714 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,Z7306,(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),Z5012,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1928,(R Z5956 u68 68),Z1928,Z1928⟩,⟨(R u113 Z2947 113),(R (R Z6813 u68 68) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4172,(R Z7620 u116 116),(R u65 Z447 65)⟩,⟨Z1364,(R Z5156 u126 126),Z1364,Z1364⟩,⟨(R u106 Z2167 106),(R Z6148 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3175 u126 126),Z6913,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z682,(R Z4534 u96 96),(R (R Z7751 u104 104) u116 116),Z682⟩,⟨Z1503,(R Z5406 u86 86),Z1503,Z1503⟩,⟨(R u48 Z2352 48),(R Z6432 u108 108),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3420,(R Z7044 u74 74),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,Z7227,(R u65 Z32 65)⟩,⟨(R u20 Z927 20),Z4871,(R u20 Z927 20),(R u20 Z927 20)⟩,⟨Z1818,(R (R Z5752 u96 96) u126 126),Z1818,Z1818⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6735 u68 68) u74 74),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z269,Z4014,(R (R Z7378 u104 104) u108 108),Z269⟩,⟨Z1261,(R Z5035 u126 126),Z1261,Z1261⟩,⟨(R u118 Z1969 118),(R Z5992 u68 68),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3006,(R (R Z6836 u68 68) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u15 Z524 15),(R Z4292 u86 86),(R Z7660 u104 104),(R u15 Z524 15)⟩,⟨Z1398,(R (R Z5316 u86 86) u96 96),Z1398,Z1398⟩,⟨Z2204,Z6194,Z2204,Z2204⟩,⟨(R u127 Z3250 127),Z6940,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4585 u126 126),(R (R Z7847 u108 108) u116 116),(R Z719 u74 74)⟩,⟨Z1519,Z5515,Z1519,Z1519⟩,⟨(R u48 Z2466 48),Z6500,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3493,(R (R Z7079 u74 74) u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3764,Z7247,(R (R Z87 u68 68) u74 74)⟩,⟨(R u20 Z984 20),Z4919,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1834,Z5780,Z1834,Z1834⟩,⟨Z2806,(R Z6754 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z4074,(R Z7439 u108 108),(R u15 Z308 15)⟩,⟨Z1292,(R Z5082 u86 86),Z1292,Z1292⟩,⟨(R Z2025 u104 104),Z6036,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3063 127),(R (R (R Z6866 u68 68) u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z576,Z4376,(R Z7694 u116 116),Z576⟩,⟨(R u20 Z1414 20),(R (R Z5351 u86 86) u126 126),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2251,Z6230,Z2251,Z2251⟩,⟨(R u63 Z3269 63),Z6981,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4688,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),Z5553,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2525 113),(R Z6560 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3557,(R Z7119 u74 74),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3848,(R Z7274 u104 104),(R u20 Z149 20)⟩,⟨(R Z1072 u86 86),Z4969,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1896,(R Z5815 u126 126),Z1896,Z1896⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z6778 u68 68),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z360,(R Z4120 u126 126),Z7572,Z360⟩,⟨Z1318,Z5130,Z1318,Z1318⟩,⟨(R u48 Z2047 48),(R Z6090 u116 116),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6892 u74 74),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4464,(R Z7717 u104 104),(R u15 Z621 15)⟩,⟨Z1479,(R Z5374 u86 86),Z1479,Z1479⟩,⟨(R Z2318 u47 47),(R Z6282 u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3343,(R Z7004 u108 108),Z3343,Z3343⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4759,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1735,Z5612,Z1735,Z1735⟩,⟨Z2541,(R Z6632 u104 104),Z2541,Z2541⟩,⟨Z3619,(R (R Z7157 u74 74) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,Z7198,(R u65 Z19 65)⟩,⟨(R u20 Z875 20),(R Z4851 u96 96),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1789,(R Z5712 u96 96),Z1789,Z1789⟩,⟨(R u113 Z2635 113),(R Z6719 u68 68),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3951,Z7332,(R u65 Z238 65)⟩,⟨Z1181,Z5018,Z1181,Z1181⟩,⟨Z1935,(R Z5966 u68 68),Z1935,Z1935⟩,⟨(R u113 Z2956 113),(R Z6819 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z460,(R Z4188 u126 126),Z7633,Z460⟩,⟨Z1375,Z5162,Z1375,Z1375⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6158 u74 74) u116 116),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R Z3199 u54 54),Z6921,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z691,(R Z4548 u96 96),(R (R Z7777 u104 104) u108 108),Z691⟩,⟨Z1507,(R (R Z5417 u86 86) u126 126),Z1507,Z1507⟩,⟨(R u48 Z2363 48),Z6448,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3439,(R (R Z7048 u74 74) u108 108),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3729,Z7232,(R u1 Z37 1)⟩,⟨Z962,Z4877,Z962,Z962⟩,⟨Z1822,Z5758,Z1822,Z1822⟩,⟨(R u113 Z2738 113),(R (R Z6739 u68 68) u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z277,Z4032,(R Z7392 u116 116),Z277⟩,⟨Z1267,Z5049,Z1267,Z1267⟩,⟨Z1978,(R (R Z6002 u68 68) u104 104),Z1978,Z1978⟩,⟨(R u63 Z3019 63),(R (R Z6841 u68 68) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4310 u86 86) u126 126),(R (R Z7670 u104 104) u116 116),(R u79 Z543 79)⟩,⟨(R u20 Z1402 20),(R (R Z5326 u86 86) u126 126),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2214 u47 47),Z6202,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3254 127),Z6959,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4590,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1548 u86 86) u96 96) u126 126),(R Z5532 u96 96),(R (R (R Z1548 u86 86) u96 96) u126 126),(R (R (R Z1548 u86 86) u96 96) u126 126)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6516 u108 108),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3517,(R Z7098 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3774,(R Z7254 u116 116),(R u1 Z100 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4939 u86 86),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1838,(R Z5787 u126 126),Z1838,Z1838⟩,⟨(R u63 Z2826 63),(R (R Z6759 u68 68) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4084,Z7444,(R u15 Z318 15)⟩,⟨Z1296,(R (R Z5087 u86 86) u126 126),Z1296,Z1296⟩,⟨(R u48 Z2032 48),Z6052,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3085,(R Z6873 u68 68),Z3085,Z3085⟩⟩,⟨⟨Z585,Z4400,(R Z7700 u108 108),Z585⟩,⟨Z1436,(R Z5355 u86 86),Z1436,Z1436⟩,⟨(R u48 Z2261 48),Z6244,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3273 63),Z6986,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4735 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1631 u24 24),Z5563,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2529 113),Z6580,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3575,(R Z7127 u74 74),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3860,(R (R Z7284 u108 108) u116 116),(R u20 Z160 20)⟩,⟨Z1082,Z4977,Z1082,Z1082⟩,⟨Z1905,Z5826,Z1905,Z1905⟩,⟨(R (R Z2885 u24 24) u54 54),(R Z6783 u68 68),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R Z377 u24 24),Z4138,Z7584,(R Z377 u24 24)⟩,⟨Z1325,(R Z5138 u96 96),Z1325,Z1325⟩,⟨Z2053,(R Z6102 u74 74),Z2053,Z2053⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z6898 u74 74) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4480,(R Z7727 u116 116),(R u79 Z645 79)⟩,⟨Z1483,(R Z5380 u86 86),Z1483,Z1483⟩,⟨Z2328,Z6302,Z2328,Z2328⟩,⟨Z3370,(R Z7013 u116 116),Z3370,Z3370⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4788 u86 86) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1750,(R Z5653 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2549 49),(R (R Z6644 u104 104) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3635,(R (R Z7167 u74 74) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,Z7217,(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4860,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1799,(R Z5717 u96 96),Z1799,Z1799⟩,⟨(R u20 Z2662 20),(R (R Z6724 u68 68) u104 104),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨Z249,Z3990,(R Z7340 u116 116),Z249⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z5023,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z1948 u54 54),(R Z5978 u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2976,(R (R Z6826 u68 68) u116 116),Z2976,Z2976⟩⟩,⟨⟨(R Z483 u42 42),(R Z4266 u86 86),(R Z7638 u108 108),(R Z483 u42 42)⟩,⟨Z1388,Z5167,Z1388,Z1388⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6172,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 Z3233 63),(R Z6925 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z705,Z4556,(R (R Z7788 u108 108) u116 116),Z705⟩,⟨Z1511,Z5429,Z1511,Z1511⟩,⟨(R u106 Z2381 106),Z6460,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3458,(R Z7057 u74 74),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,Z7237,(R u1 Z41 1)⟩,⟨(R Z967 u84 84),Z4892,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1826,Z5763,Z1826,Z1826⟩,⟨(R u118 Z2782 118),(R (R Z6744 u68 68) u74 74),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨Z288,Z4052,Z7423,Z288⟩,⟨Z1283,(R Z5073 u86 86),Z1283,Z1283⟩,⟨Z1989,(R (R Z6012 u68 68) u108 108),Z1989,Z1989⟩,⟨(R u127 Z3045 127),(R (R Z6849 u68 68) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4330,(R Z7682 u116 116),(R u79 Z551 79)⟩,⟨Z1406,(R Z5330 u86 86),Z1406,Z1406⟩,⟨(R Z2237 u108 108),Z6210,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3258 127),(R Z6968 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4610,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1552 u86 86) u96 96) u126 126),Z5542,(R (R (R Z1552 u86 86) u96 96) u126 126),(R (R (R Z1552 u86 86) u96 96) u126 126)⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6532,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3528,(R (R Z7104 u74 74) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z113,Z3827,(R Z7262 u116 116),Z113⟩,⟨Z1025,(R Z4943 u86 86),Z1025,Z1025⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R Z5795 u126 126),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u127 Z2841 127),(R Z6764 u68 68),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4098,(R Z7465 u116 116),(R u79 Z334 79)⟩,⟨Z1303,Z5106,Z1303,Z1303⟩,⟨Z2037,Z6060,Z2037,Z2037⟩,⟨Z3091,(R (R Z6882 u68 68) u116 116),Z3091,Z3091⟩⟩,⟨⟨Z591,(R Z4420 u126 126),Z7706,Z591⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5363 u86 86) u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2300,Z6254,Z2300,Z2300⟩,⟨Z3317,Z6991,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),Z4743,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5584,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6592 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3594,(R Z7131 u74 74),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3866,(R Z7291 u116 116),(R u1 Z199 1)⟩,⟨(R (R Z1100 u24 24) u54 54),Z4989,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z1918,(R Z5862 u126 126),Z1918,Z1918⟩,⟨(R u49 Z2920 49),(R (R Z6788 u68 68) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z393 88),Z4152,Z7591,(R u88 Z393 88)⟩,⟨(R Z1335 u74 74),(R Z5146 u96 96),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R Z2107 u42 42),(R Z6112 u74 74),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3128 63),Z6905,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4508,(R Z7736 u108 108),(R u79 Z656 79)⟩,⟨Z1494,(R Z5385 u86 86),Z1494,Z1494⟩,⟨Z2342,Z6336,Z2342,Z2342⟩,⟨Z3392,(R Z7024 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4798 u86 86) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z1756 106),(R Z5661 u96 96),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6664 u116 116),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3642,Z7176,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,Z7221,(R u65 Z28 65)⟩,⟨(R Z915 u86 86),Z4866,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1813,(R Z5727 u96 96),Z1813,Z1813⟩,⟨(R u20 Z2667 20),(R Z6730 u68 68),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨Z261,(R Z4008 u96 96),Z7349,Z261⟩,⟨Z1238,(R Z5028 u126 126),Z1238,Z1238⟩,⟨Z1959,(R Z5985 u68 68),Z1959,Z1959⟩,⟨(R Z2991 u42 42),(R Z6831 u68 68),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4272 u86 86) u96 96),(R Z7645 u104 104),(R u15 Z513 15)⟩,⟨Z1393,Z5185,Z1393,Z1393⟩,⟨Z2192,Z6186,Z2192,Z2192⟩,⟨(R u63 Z3241 63),Z6931,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z712,Z4568,(R (R Z7826 u104 104) u108 108),Z712⟩,⟨Z1515,(R Z5472 u126 126),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6474 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3464,(R Z7070 u74 74),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R Z7241 u104 104),(R u1 Z45 1)⟩,⟨(R u20 Z974 20),Z4911,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1830,Z5774,Z1830,Z1830⟩,⟨(R u118 (R Z2802 u86 86) 118),(R Z6749 u68 68),(R u118 (R Z2802 u86 86) 118),(R u118 (R Z2802 u86 86) 118)⟩⟩,⟨⟨(R Z297 u86 86),Z4064,Z7433,(R Z297 u86 86)⟩,⟨Z1288,(R (R Z5077 u86 86) u96 96),Z1288,Z1288⟩,⟨(R Z2002 u47 47),(R Z6025 u68 68),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3056 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,Z4350,(R Z7690 u104 104),Z565⟩,⟨Z1410,(R (R Z5339 u86 86) u126 126),Z1410,Z1410⟩,⟨(R u48 Z2247 48),Z6218,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3265 63),Z6974,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4644,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5548,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3538,(R (R Z7113 u74 74) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R Z7269 u116 116),(R u65 Z129 65)⟩,⟨Z1048,(R Z4950 u86 86),Z1048,Z1048⟩,⟨Z1873,(R Z5806 u126 126),Z1873,Z1873⟩,⟨(R u127 Z2850 127),(R (R Z6772 u68 68) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4113,(R (R Z7480 u108 108) u116 116),(R u79 Z343 79)⟩,⟨Z1307,Z5118,Z1307,Z1307⟩,⟨(R u48 Z2041 48),Z6080,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3096,(R Z6888 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z4432,(R Z7712 u104 104),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1464,(R (R Z5368 u86 86) u96 96),Z1464,Z1464⟩,⟨Z2312,(R Z6268 u104 104),Z2312,Z2312⟩,⟨Z3323,Z6995,Z3323,Z3323⟩⟩,⟨⟨Z758,(R Z4752 u86 86),Z758,Z758⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5598 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6616,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3615,(R Z7151 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z218,Z3875,Z7299,Z218⟩,⟨Z1142,(R Z5002 u96 96),Z1142,Z1142⟩,⟨Z1923,Z5930,Z1923,Z1923⟩,⟨(R u49 Z2932 49),(R Z6808 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4156,Z7599,(R u1 Z415 1)⟩,⟨(R Z1340 u74 74),Z5151,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u106 Z2113 106),(R Z6132 u74 74),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3163 127),Z6909,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z671,(R Z4522 u96 96),Z7744,Z671⟩,⟨Z1499,(R Z5391 u86 86),Z1499,Z1499⟩,⟨Z2347,Z6408,Z2347,Z2347⟩,⟨Z3412,(R Z7037 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4824,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,(R Z5671 u126 126),Z1770,Z1770⟩,⟨(R u113 Z2577 113),(R Z6688 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3649,(R Z7183 u108 108),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3672,Z7191,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4848 u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1786,(R Z5708 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2632 113),(R Z6715 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,Z7320,(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z5013,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1929,(R (R Z5960 u68 68) u74 74),Z1929,Z1929⟩,⟨(R u113 Z2952 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4178,(R (R Z7624 u108 108) u116 116),(R u65 Z449 65)⟩,⟨Z1366,Z5157,Z1366,Z1366⟩,⟨(R u106 Z2168 106),(R (R Z6150 u74 74) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3184,(R Z6914 u116 116),Z3184,Z3184⟩⟩,⟨⟨Z688,(R Z4536 u96 96),(R Z7753 u104 104),Z688⟩,⟨Z1504,(R (R Z5407 u86 86) u126 126),Z1504,Z1504⟩,⟨Z2356,Z6436,Z2356,Z2356⟩,⟨Z3432,(R Z7045 u74 74),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,Z7228,(R u65 Z34 65)⟩,⟨Z936,Z4873,Z936,Z936⟩,⟨Z1819,Z5753,Z1819,Z1819⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6736 u68 68) u74 74),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z270,Z4018,(R Z7379 u104 104),Z270⟩,⟨Z1262,Z5042,Z1262,Z1262⟩,⟨(R u118 Z1970 118),(R Z5994 u68 68),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u106 Z3007 106),(R Z6838 u68 68),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4294 u86 86),(R Z7662 u108 108),(R u15 Z530 15)⟩,⟨(R u20 Z1399 20),(R Z5317 u86 86),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2210 u47 47),Z6196,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3251 127),(R Z6941 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4586 u126 126),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1520,(R Z5521 u96 96),Z1520,Z1520⟩,⟨(R u48 Z2467 48),Z6504,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3495,(R Z7081 u74 74),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3765,Z7248,Z88⟩,⟨(R u20 Z985 20),(R Z4920 u126 126),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1835,Z5781,Z1835,Z1835⟩,⟨(R u63 Z2814 63),(R Z6755 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4078 u96 96),Z7440,(R u15 Z309 15)⟩,⟨Z1293,(R Z5083 u86 86),Z1293,Z1293⟩,⟨(R Z2027 u104 104),Z6038,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3068,(R (R Z6868 u68 68) u104 104),Z3068,Z3068⟩⟩,⟨⟨Z579,(R Z4380 u96 96),Z7697,Z579⟩,⟨Z1423,(R (R Z5352 u86 86) u96 96),Z1423,Z1423⟩,⟨Z2252,Z6232,Z2252,Z2252⟩,⟨(R u63 (R u48 Z3270 48) 63),Z6982,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4692 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1628 u24 24),Z5554,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2526 113),Z6568,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3560,(R (R Z7121 u74 74) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3849,(R (R Z7275 u104 104) u116 116),(R u20 Z153 20)⟩,⟨(R Z1074 u86 86),Z4970,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1899,(R Z5816 u126 126),Z1899,Z1899⟩,⟨(R (R Z2882 u24 24) u54 54),(R Z6780 u68 68),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z366,(R Z4126 u86 86),(R Z7573 u108 108),Z366⟩,⟨Z1319,Z5135,Z1319,Z1319⟩,⟨(R u48 Z2048 48),(R Z6092 u116 116),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3119 u116 116),(R (R Z6894 u74 74) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4466 u126 126),(R Z7723 u108 108),(R u15 Z622 15)⟩,⟨Z1480,(R Z5376 u86 86),Z1480,Z1480⟩,⟨(R Z2319 u47 47),(R Z6284 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3352,(R Z7006 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z763 15),Z4760,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1736 u42 42),Z5614,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2543 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3620,(R (R Z7160 u74 74) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7199 u116 116),(R u65 Z20 65)⟩,⟨(R u20 Z876 20),(R Z4854 u96 96),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1796,(R Z5714 u96 96),Z1796,Z1796⟩,⟨(R u113 Z2636 113),(R Z6720 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3976,Z7333,(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),Z5019,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1937,(R Z5968 u68 68),Z1937,Z1937⟩,⟨(R u113 Z2958 113),(R (R Z6822 u68 68) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,(R Z4254 u86 86),Z7634,Z471⟩,⟨Z1376,Z5163,Z1376,Z1376⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R Z6160 u74 74) u116 116),(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨Z3200,Z6922,Z3200,Z3200⟩⟩,⟨⟨Z694,(R (R Z4550 u96 96) u126 126),(R Z7778 u104 104),Z694⟩,⟨Z1508,Z5418,Z1508,Z1508⟩,⟨(R u48 Z2364 48),Z6450,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3445,(R Z7052 u74 74),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R Z7233 u108 108),(R u1 Z38 1)⟩,⟨(R Z964 u84 84),Z4878,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1823,Z5759,Z1823,Z1823⟩,⟨(R u113 Z2743 113),(R (R Z6740 u68 68) u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z282,Z4044,Z7411,Z282⟩,⟨Z1268,(R Z5050 u126 126),Z1268,Z1268⟩,⟨Z1980,(R (R Z6004 u68 68) u104 104),Z1980,Z1980⟩,⟨(R u63 Z3024 63),(R (R Z6843 u68 68) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4322,(R Z7672 u104 104),(R u79 Z544 79)⟩,⟨(R u20 Z1403 20),(R Z5327 u86 86),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2229,Z6204,Z2229,Z2229⟩,⟨(R u127 Z3255 127),Z6960,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4592,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1549 u96 96) u126 126),(R Z5536 u96 96),(R (R Z1549 u96 96) u126 126),(R (R Z1549 u96 96) u126 126)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6518,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3521,(R Z7099 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3793,Z7257,(R u1 Z101 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4940 u86 86),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z5788 u126 126),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6760 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4086,(R Z7446 u104 104),(R u15 Z320 15)⟩,⟨Z1297,Z5103,Z1297,Z1297⟩,⟨Z2034,Z6054,Z2034,Z2034⟩,⟨Z3086,(R (R (R Z6875 u68 68) u108 108) u116 116),Z3086,Z3086⟩⟩,⟨⟨Z588,Z4404,Z7701,Z588⟩,⟨(R (R Z1441 u84 84) u96 96),(R Z5360 u86 86),(R (R Z1441 u84 84) u96 96),(R (R Z1441 u84 84) u96 96)⟩,⟨Z2262,Z6246,Z2262,Z2262⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6987 u108 108),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4740 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5564,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6584 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3578,(R Z7128 u74 74),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3861,(R Z7286 u108 108),(R u20 Z161 20)⟩,⟨Z1084,(R Z4978 u126 126),Z1084,Z1084⟩,⟨Z1906,Z5835,Z1906,Z1906⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z6784 u68 68),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R Z378 u24 24),Z4142,(R Z7585 u116 116),(R Z378 u24 24)⟩,⟨Z1327,(R Z5139 u96 96),Z1327,Z1327⟩,⟨Z2083,(R Z6104 u74 74),Z2083,Z2083⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6900 u74 74),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),Z4482,Z7729,(R u79 Z646 79)⟩,⟨Z1491,(R (R Z5381 u86 86) u126 126),Z1491,Z1491⟩,⟨Z2329,Z6306,Z2329,Z2329⟩,⟨Z3372,(R (R Z7017 u104 104) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4789 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1751,(R Z5654 u96 96),Z1751,Z1751⟩,⟨(R u49 Z2550 49),(R Z6652 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3637,(R (R Z7171 u74 74) u116 116),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,Z7218,(R u65 Z24 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4862,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1800,(R Z5720 u96 96),Z1800,Z1800⟩,⟨Z2664,(R (R Z6726 u68 68) u108 108),Z2664,Z2664⟩⟩,⟨⟨Z250,Z4000,Z7343,Z250⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z5024,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u118 Z1956 118),(R Z5980 u68 68),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z2978,(R Z6828 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4269 u86 86) u96 96),(R Z7640 u116 116),(R Z484 u42 42)⟩,⟨Z1389,Z5169,Z1389,Z1389⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z6174,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u63 Z3234 63),Z6926,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z706,Z4558,(R (R Z7798 u104 104) u108 108),Z706⟩,⟨Z1512,(R Z5432 u96 96),Z1512,Z1512⟩,⟨Z2383,(R Z6468 u104 104),Z2383,Z2383⟩,⟨Z3460,(R Z7059 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z7238,(R u1 Z42 1)⟩,⟨Z969,(R Z4897 u126 126),Z969,Z969⟩,⟨Z1827,Z5765,Z1827,Z1827⟩,⟨(R u118 Z2791 118),(R (R (R Z6745 u68 68) u74 74) u116 116),(R u118 Z2791 118),(R u118 Z2791 118)⟩⟩,⟨⟨Z291,(R Z4058 u86 86),Z7424,Z291⟩,⟨Z1285,(R Z5074 u86 86),Z1285,Z1285⟩,⟨Z1990,(R Z6016 u68 68),Z1990,Z1990⟩,⟨(R u127 Z3049 127),(R Z6850 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4332,(R Z7686 u116 116),(R u79 Z555 79)⟩,⟨Z1407,(R Z5331 u86 86),Z1407,Z1407⟩,⟨(R Z2238 u108 108),Z6212,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3259 127),Z6970,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4616,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5543,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z6536,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3531,(R Z7106 u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R Z7265 u104 104),(R u65 Z126 65)⟩,⟨Z1026,(R Z4944 u86 86),Z1026,Z1026⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z5802,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6767 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4100,(R Z7470 u104 104),(R u79 Z335 79)⟩,⟨Z1304,Z5113,Z1304,Z1304⟩,⟨(R u48 Z2038 48),Z6064,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3092,(R Z6884 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4422,(R Z7707 u108 108),(R (R Z612 u68 68) u74 74)⟩,⟨(R (R Z1446 u84 84) u96 96),(R (R Z5364 u86 86) u96 96),(R (R Z1446 u84 84) u96 96),(R (R Z1446 u84 84) u96 96)⟩,⟨Z2301,Z6256,Z2301,Z2301⟩,⟨Z3318,Z6992,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4745,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5586 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z6600,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3595,(R (R Z7134 u74 74) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,Z7294,(R u1 Z200 1)⟩,⟨(R (R Z1102 u24 24) u54 54),Z4992,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z1919,(R Z5874 u68 68),Z1919,Z1919⟩,⟨(R u49 Z2921 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4153,(R Z7594 u116 116),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1337 u74 74),(R (R Z5147 u96 96) u126 126),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R Z2108 u42 42),(R Z6120 u74 74),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3136 63),Z6906,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4510 u126 126),(R Z7738 u116 116),(R u79 Z657 79)⟩,⟨Z1495,(R Z5387 u86 86),Z1495,Z1495⟩,⟨Z2343,(R Z6338 u116 116),Z2343,Z2343⟩,⟨Z3395,(R Z7027 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z789 79),Z4816,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u106 Z1758 106),(R (R Z5662 u96 96) u126 126),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6672,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3644,Z7177,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3704,(R Z7222 u108 108),(R u65 Z29 65)⟩,⟨Z917,(R Z4867 u126 126),Z917,Z917⟩,⟨Z1814,(R Z5729 u96 96),Z1814,Z1814⟩,⟨Z2668,(R (R Z6731 u68 68) u74 74),Z2668,Z2668⟩⟩,⟨⟨Z262,Z4009,(R Z7350 u116 116),Z262⟩,⟨Z1257,Z5030,Z1257,Z1257⟩,⟨(R u118 Z1960 118),(R Z5986 u68 68),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u106 Z2994 106),(R (R Z6832 u68 68) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4276 u86 86),(R Z7647 u108 108),(R u15 Z517 15)⟩,⟨Z1394,(R Z5186 u126 126),Z1394,Z1394⟩,⟨Z2193,Z6188,Z2193,Z2193⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6935,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z713,Z4572,(R (R Z7827 u104 104) u116 116),Z713⟩,⟨Z1516,Z5478,Z1516,Z1516⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,(R Z7071 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R Z7243 u108 108),(R u65 Z67 65)⟩,⟨(R u20 Z978 20),Z4912,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1831,Z5776,Z1831,Z1831⟩,⟨(R (R u118 (R Z2803 u86 86) 118) u126 126),(R Z6751 u68 68),(R (R u118 (R Z2803 u86 86) 118) u126 126),(R (R u118 (R Z2803 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z298 u86 86),Z4068,Z7434,(R Z298 u86 86)⟩,⟨Z1289,(R Z5078 u86 86),Z1289,Z1289⟩,⟨Z2015,(R Z6028 u68 68),Z2015,Z2015⟩,⟨(R u127 Z3057 127),(R Z6862 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,Z4364,Z7691,Z567⟩,⟨(R u20 Z1411 20),(R (R Z5341 u86 86) u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u48 Z2248 48),Z6220,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3266 63),(R Z6975 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4676,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5549,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6552 u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3540,(R (R Z7115 u74 74) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,Z7271,(R u65 Z130 65)⟩,⟨Z1049,(R (R Z4951 u86 86) u126 126),Z1049,Z1049⟩,⟨Z1886,Z5808,Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R (R Z6774 u68 68) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4114,Z7568,(R u79 Z344 79)⟩,⟨Z1308,(R Z5127 u96 96),Z1308,Z1308⟩,⟨Z2043,(R Z6082 u108 108),Z2043,Z2043⟩,⟨Z3097,(R Z6889 u74 74),Z3097,Z3097⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4446,(R (R Z7713 u104 104) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1470,(R (R Z5371 u86 86) u96 96),Z1470,Z1470⟩,⟨Z2314,Z6272,Z2314,Z2314⟩,⟨Z3324,(R Z6996 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),Z4756,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1712,(R Z5606 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2538 113),(R Z6618 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3616,(R (R (R Z7153 u74 74) u104 104) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3876,(R Z7300 u104 104),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),(R Z5006 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1924,(R Z5934 u108 108),Z1924,Z1924⟩,⟨(R u113 Z2940 113),(R Z6809 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4158,(R Z7602 u116 116),(R u1 Z421 1)⟩,⟨Z1341,Z5152,Z1341,Z1341⟩,⟨(R u106 Z2115 106),(R Z6136 u74 74),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3164 127),(R Z6910 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z676,(R Z4524 u96 96),(R Z7745 u116 116),Z676⟩,⟨Z1500,(R Z5394 u86 86),Z1500,Z1500⟩,⟨Z2348,Z6416,Z2348,Z2348⟩,⟨Z3413,(R Z7040 u74 74),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4828,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1773,Z5677,Z1773,Z1773⟩,⟨Z2594,(R Z6692 u116 116),Z2594,Z2594⟩,⟨Z3651,Z7184,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R Z7195 u104 104),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4849 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1787,(R Z5709 u96 96),Z1787,Z1787⟩,⟨(R u113 Z2633 113),(R Z6716 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,Z7321,(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),Z5015,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1931,(R Z5962 u68 68),Z1931,Z1931⟩,⟨(R u113 Z2953 113),(R Z6817 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4184,Z7629,(R u65 Z450 65)⟩,⟨Z1369,Z5159,Z1369,Z1369⟩,⟨(R u106 Z2170 106),(R (R Z6152 u74 74) u108 108),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3196,Z6919,Z3196,Z3196⟩⟩,⟨⟨Z689,(R Z4542 u96 96),(R (R Z7760 u108 108) u116 116),Z689⟩,⟨Z1505,(R (R Z5411 u86 86) u126 126),Z1505,Z1505⟩,⟨Z2358,(R Z6438 u116 116),Z2358,Z2358⟩,⟨Z3434,(R (R Z7046 u74 74) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3724,Z7229,Z35⟩,⟨Z960,Z4874,Z960,Z960⟩,⟨Z1820,Z5755,Z1820,Z1820⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R Z6737 u68 68) u74 74),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z272,Z4020,(R (R Z7380 u104 104) u116 116),Z272⟩,⟨Z1264,Z5045,Z1264,Z1264⟩,⟨(R Z1972 u104 104),(R Z5996 u68 68),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3013 u126 126),(R Z6839 u68 68),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4306 u86 86),(R Z7664 u116 116),(R u15 Z531 15)⟩,⟨Z1400,(R Z5318 u86 86),Z1400,Z1400⟩,⟨(R Z2211 u47 47),Z6198,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3252 127),Z6942,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z721,(R Z4587 u126 126),Z721,Z721⟩,⟨Z1532,Z5530,Z1532,Z1532⟩,⟨(R u48 Z2468 48),Z6512,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3496,(R Z7095 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z7249,(R u1 Z91 1)⟩,⟨(R u20 Z986 20),(R Z4937 u86 86),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1836,(R Z5782 u126 126),Z1836,Z1836⟩,⟨(R u63 Z2815 63),(R Z6756 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4080 u96 96),(R Z7441 u116 116),(R u15 Z315 15)⟩,⟨Z1294,(R Z5085 u86 86),Z1294,Z1294⟩,⟨(R Z2028 u104 104),Z6040,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3071,(R (R Z6869 u68 68) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z580,Z4384,(R Z7698 u104 104),Z580⟩,⟨Z1424,(R Z5353 u86 86),Z1424,Z1424⟩,⟨(R u48 Z2259 48),Z6234,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u63 Z3271 63),Z6983,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4704,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1629,Z5557,Z1629,Z1629⟩,⟨(R u113 Z2527 113),Z6572,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3561,(R (R Z7123 u74 74) u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3854,(R Z7277 u104 104),(R u20 Z158 20)⟩,⟨Z1075,Z4973,Z1075,Z1075⟩,⟨Z1900,Z5823,Z1900,Z1900⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z6781 u68 68),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z368,Z4130,(R Z7575 u116 116),Z368⟩,⟨Z1321,Z5136,Z1321,Z1321⟩,⟨Z2049,Z6098,Z2049,Z2049⟩,⟨(R Z3120 u108 108),(R Z6895 u74 74),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4470 u96 96),(R (R Z7724 u108 108) u116 116),(R u15 Z634 15)⟩,⟨Z1481,(R Z5377 u86 86),Z1481,Z1481⟩,⟨Z2326,Z6290,Z2326,Z2326⟩,⟨Z3355,(R Z7009 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z764 15),(R Z4767 u126 126),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1737 u42 42),(R Z5616 u126 126),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2544 49),(R Z6640 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3632,(R (R Z7163 u74 74) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z7215,(R u65 Z21 65)⟩,⟨(R u20 Z877 20),(R (R Z4858 u96 96) u126 126),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1797,(R Z5715 u96 96),Z1797,Z1797⟩,⟨(R Z2645 u116 116),(R Z6721 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z244,Z3978,(R Z7336 u104 104),Z244⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5020 u126 126),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1939,(R Z5970 u68 68),Z1939,Z1939⟩,⟨Z2965,(R (R Z6824 u68 68) u108 108),Z2965,Z2965⟩⟩,⟨⟨(R Z481 u42 42),(R Z4258 u86 86),Z7635,(R Z481 u42 42)⟩,⟨Z1381,(R Z5164 u126 126),Z1381,Z1381⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6168 u74 74),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨(R Z3201 u54 54),Z6923,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z695,(R (R Z4552 u96 96) u126 126),(R (R Z7779 u104 104) u116 116),Z695⟩,⟨Z1509,Z5419,Z1509,Z1509⟩,⟨Z2368,Z6452,Z2368,Z2368⟩,⟨Z3452,(R Z7053 u74 74),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7234,(R u1 Z39 1)⟩,⟨(R Z965 u84 84),Z4881,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1824,(R Z5760 u126 126),Z1824,Z1824⟩,⟨(R u113 Z2744 113),(R (R (R Z6741 u68 68) u74 74) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z284,(R Z4048 u126 126),Z7417,Z284⟩,⟨Z1274,Z5054,Z1274,Z1274⟩,⟨Z1981,(R Z6008 u68 68),Z1981,Z1981⟩,⟨(R u63 Z3025 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4326 u96 96),(R (R Z7679 u108 108) u116 116),(R u79 Z545 79)⟩,⟨Z1404,(R Z5328 u86 86),Z1404,Z1404⟩,⟨Z2235,(R Z6206 u104 104),Z2235,Z2235⟩,⟨(R u127 Z3256 127),Z6962,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4600,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R (R Z1550 u86 86) u96 96) u126 126),(R Z5540 u96 96),(R (R (R Z1550 u86 86) u96 96) u126 126),(R (R (R Z1550 u86 86) u96 96) u126 126)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6520,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3524,(R (R Z7100 u74 74) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,(R Z7258 u104 104),(R u1 Z103 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R (R Z4941 u86 86) u96 96),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z5790,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),(R (R Z6761 u68 68) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4088,(R Z7448 u108 108),(R u79 Z328 79)⟩,⟨Z1298,(R Z5104 u96 96),Z1298,Z1298⟩,⟨(R u48 Z2035 48),Z6056,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3087,(R (R Z6877 u68 68) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z589,Z4414,(R Z7702 u116 116),Z589⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5361 u86 86),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R Z2266 u42 42),Z6248,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3295 127),Z6988,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4741,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5575,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),Z6588,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,(R Z7129 u74 74),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z163,Z3863,(R Z7287 u116 116),Z163⟩,⟨Z1093,(R Z4980 u96 96),Z1093,Z1093⟩,⟨Z1911,(R Z5836 u126 126),Z1911,Z1911⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z6785 u68 68),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4146 u96 96),Z7587,(R Z379 u24 24)⟩,⟨Z1329,(R Z5140 u96 96),Z1329,Z1329⟩,⟨Z2095,(R Z6106 u74 74),Z2095,Z2095⟩,⟨Z3124,Z6901,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),Z4492,(R Z7731 u116 116),(R u79 Z647 79)⟩,⟨Z1492,(R Z5382 u86 86),Z1492,Z1492⟩,⟨Z2338,Z6308,Z2338,Z2338⟩,⟨Z3378,(R Z7018 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4790 u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u106 Z1752 106),(R Z5655 u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2551 49),(R Z6656 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3639,Z7173,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z7219,(R u65 Z25 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4863,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1808,(R Z5722 u96 96),Z1808,Z1808⟩,⟨(R u20 Z2665 20),(R Z6727 u68 68),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z255,Z4002,(R Z7346 u104 104),Z255⟩,⟨Z1235,Z5026,Z1235,Z1235⟩,⟨Z1957,(R Z5982 u68 68),Z1957,Z1957⟩,⟨(R Z2989 u42 42),(R Z6829 u68 68),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4270 u86 86) u96 96),Z7642,(R Z485 u42 42)⟩,⟨Z1390,(R Z5171 u126 126),Z1390,Z1390⟩,⟨Z2189,Z6182,Z2189,Z2189⟩,⟨(R u63 Z3237 63),(R Z6927 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z707,Z4560,(R Z7799 u104 104),Z707⟩,⟨Z1513,Z5464,Z1513,Z1513⟩,⟨(R u106 Z2392 106),Z6472,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3462,(R Z7067 u74 74),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,Z7239,(R u1 Z43 1)⟩,⟨(R u20 Z972 20),(R Z4905 u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1828,Z5766,Z1828,Z1828⟩,⟨(R (R u118 Z2800 118) u126 126),(R (R Z6747 u68 68) u74 74),(R (R u118 Z2800 118) u126 126),(R (R u118 Z2800 118) u126 126)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4060 u86 86),(R Z7429 u108 108),(R Z294 u86 86)⟩,⟨Z1286,(R Z5075 u86 86),Z1286,Z1286⟩,⟨(R Z1999 u47 47),(R (R Z6018 u68 68) u116 116),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u127 Z3050 127),(R (R Z6851 u68 68) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4338,Z7688,(R u79 Z556 79)⟩,⟨(R u20 Z1408 20),(R Z5335 u86 86),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2240 u108 108),(R Z6214 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3261 127),Z6971,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4620 u126 126),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5545,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),Z6540,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3533,(R Z7107 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z7266,(R u65 Z127 65)⟩,⟨Z1027,(R Z4946 u86 86),Z1027,Z1027⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),Z5804,(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2847 127),(R Z6768 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4102,(R (R Z7471 u104 104) u116 116),(R u79 Z340 79)⟩,⟨Z1305,(R Z5114 u126 126),Z1305,Z1305⟩,⟨(R u48 Z2039 48),Z6068,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3094,(R Z6885 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R Z4426 u96 96),Z7708,(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨Z1447,(R (R Z5365 u86 86) u96 96),Z1447,Z1447⟩,⟨Z2303,Z6260,Z2303,Z2303⟩,⟨Z3320,Z6993,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),Z4749,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5587 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),(R Z6604 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3613,(R Z7136 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,Z7295,(R u1 Z201 1)⟩,⟨Z1129,Z4996,Z1129,Z1129⟩,⟨Z1920,Z5886,Z1920,Z1920⟩,⟨(R u49 Z2926 49),(R Z6792 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z406,Z4154,Z7596,Z406⟩,⟨(R Z1338 u74 74),Z5148,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨(R u106 Z2110 106),(R Z6124 u74 74),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3140 63),Z6907,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4516 u96 96),(R Z7741 u104 104),(R u79 Z658 79)⟩,⟨Z1496,(R Z5388 u86 86),Z1496,Z1496⟩,⟨Z2344,Z6348,Z2344,Z2344⟩,⟨Z3397,(R (R Z7028 u108 108) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),Z4817,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1761,Z5663,Z1761,Z1761⟩,⟨(R u113 Z2575 113),(R Z6676 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3645,Z7180,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3706,Z7223,(R u65 Z30 65)⟩,⟨(R u20 Z922 20),Z4868,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1815,(R (R Z5731 u96 96) u126 126),Z1815,Z1815⟩,⟨Z2700,(R (R Z6732 u68 68) u74 74),Z2700,Z2700⟩⟩,⟨⟨Z263,Z4010,Z7352,Z263⟩,⟨Z1259,Z5033,Z1259,Z1259⟩,⟨(R u118 Z1967 118),(R Z5988 u68 68),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2995,(R (R Z6834 u68 68) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z518 15),(R Z4282 u86 86),(R Z7649 u116 116),(R u15 Z518 15)⟩,⟨Z1395,Z5190,Z1395,Z1395⟩,⟨Z2197,Z6190,Z2197,Z2197⟩,⟨(R u127 Z3248 127),Z6937,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z717,Z4580,(R Z7829 u104 104),Z717⟩,⟨Z1517,Z5509,Z1517,Z1517⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6492,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3467,(R Z7072 u74 74),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z7244,(R u65 Z68 65)⟩,⟨(R u20 Z979 20),Z4915,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1832,Z5777,Z1832,Z1832⟩,⟨(R (R u118 (R Z2804 u86 86) 118) u126 126),(R Z6752 u68 68),(R (R u118 (R Z2804 u86 86) 118) u126 126),(R (R u118 (R Z2804 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z299 u86 86),Z4070,Z7436,(R Z299 u86 86)⟩,⟨Z1290,(R Z5079 u86 86),Z1290,Z1290⟩,⟨Z2016,(R Z6032 u74 74),Z2016,Z2016⟩,⟨(R u127 Z3061 127),(R (R (R Z6864 u68 68) u104 104) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z569,(R Z4366 u126 126),(R Z7692 u108 108),Z569⟩,⟨(R u20 Z1412 20),(R Z5342 u86 86),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u48 Z2249 48),(R Z6222 u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6977 u108 108),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4684,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5550 u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2522 49),Z6556,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3542,(R Z7117 u74 74),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3842,(R Z7272 u104 104),(R Z139 u68 68)⟩,⟨(R Z1070 u86 86),(R Z4955 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1893,Z5809,Z1893,Z1893⟩,⟨Z2859,(R Z6775 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z4116,Z7569,(R u79 Z346 79)⟩,⟨Z1315,Z5128,Z1315,Z1315⟩,⟨(R u48 Z2044 48),(R Z6084 u108 108),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3101,(R Z6890 u74 74),Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z4448,(R Z7714 u104 104),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨Z1471,(R (R (R Z5372 u86 86) u96 96) u126 126),Z1471,Z1471⟩,⟨(R Z2316 u47 47),(R Z6276 u108 108),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3325,Z6997,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z4757 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1733 u42 42),Z5608,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2539 113),(R Z6620 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3617,(R (R Z7154 u74 74) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,(R Z7302 u108 108),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),(R Z5010 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1925,(R Z5942 u116 116),Z1925,Z1925⟩,⟨(R u113 Z2943 113),(R (R Z6811 u68 68) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4168,(R (R Z7613 u104 104) u108 108),(R u1 Z424 1)⟩,⟨Z1343,Z5154,Z1343,Z1343⟩,⟨(R u106 Z2116 106),(R Z6140 u74 74),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3165 127),Z6911,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z677,(R Z4530 u96 96),(R (R Z7749 u104 104) u108 108),Z677⟩,⟨Z1501,(R Z5395 u86 86),Z1501,Z1501⟩,⟨(R u48 Z2350 48),Z6428,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3417,(R Z7041 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4829,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1782,(R Z5679 u126 126),Z1782,Z1782⟩,⟨(R u49 Z2597 49),(R Z6708 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3661,(R Z7185 u116 116),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R Z7197 u108 108),(R u1 Z18 1)⟩,⟨Z864,(R Z4850 u96 96),Z864,Z864⟩,⟨Z1788,(R Z5711 u96 96),Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R Z6718 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,Z7326,(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z5016,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1933,(R Z5964 u68 68),Z1933,Z1933⟩,⟨(R u113 Z2955 113),(R Z6818 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4186 u126 126),(R Z7631 u116 116),(R u65 Z452 65)⟩,⟨Z1371,Z5160,Z1371,Z1371⟩,⟨(R u106 Z2179 106),(R Z6156 u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3198 u54 54),Z6920,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z690,(R Z4544 u96 96),(R Z7767 u116 116),Z690⟩,⟨Z1506,(R Z5415 u86 86),Z1506,Z1506⟩,⟨(R u48 Z2362 48),(R Z6440 u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3437,(R Z7047 u74 74),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R Z7231 u104 104),(R u1 Z36 1)⟩,⟨Z961,(R Z4875 u126 126),Z961,Z961⟩,⟨Z1821,Z5756,Z1821,Z1821⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z6738 u68 68) u74 74),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z275,Z4028,(R (R Z7389 u108 108) u116 116),Z275⟩,⟨Z1265,(R Z5046 u126 126),Z1265,Z1265⟩,⟨Z1977,(R Z5998 u68 68),Z1977,Z1977⟩,⟨Z3018,(R Z6840 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z539 79),(R Z4308 u86 86),(R (R Z7668 u104 104) u108 108),(R u79 Z539 79)⟩,⟨Z1401,(R Z5325 u86 86),Z1401,Z1401⟩,⟨(R Z2212 u47 47),Z6200,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3253 127),(R Z6943 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z722 u74 74),(R Z4588 u126 126),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5531 u126 126),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u48 Z2469 48),(R Z6514 u108 108),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3510,(R Z7096 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,(R Z7250 u104 104),(R u1 Z92 1)⟩,⟨(R u20 Z990 20),(R Z4938 u86 86),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,Z5786,Z1837,Z1837⟩,⟨(R u63 Z2821 63),(R (R Z6757 u68 68) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4081,Z7443,(R u15 Z317 15)⟩,⟨Z1295,(R Z5086 u86 86),Z1295,Z1295⟩,⟨Z2029,Z6044,Z2029,Z2029⟩,⟨Z3083,(R (R Z6871 u68 68) u116 116),Z3083,Z3083⟩⟩,⟨⟨Z581,Z4388,Z7699,Z581⟩,⟨Z1430,(R Z5354 u86 86),Z1430,Z1430⟩,⟨(R u48 Z2260 48),Z6242,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6985 u104 104),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4732 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1630 u24 24),(R Z5558 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2528 113),(R Z6574 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3572,(R (R Z7125 u74 74) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z159,Z3858,(R Z7280 u116 116),Z159⟩,⟨Z1081,Z4976,Z1081,Z1081⟩,⟨Z1901,Z5825,Z1901,Z1901⟩,⟨(R Z2884 u24 24),(R Z6782 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),Z4136,(R Z7581 u104 104),(R Z374 u24 24)⟩,⟨Z1323,(R Z5137 u126 126),Z1323,Z1323⟩,⟨(R u48 Z2050 48),Z6100,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z6896 u74 74) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z643,(R Z4472 u96 96),(R Z7726 u108 108),Z643⟩,⟨Z1482,(R Z5379 u86 86),Z1482,Z1482⟩,⟨Z2327,Z6292,Z2327,Z2327⟩,⟨Z3359,Z7012,Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4787 u86 86),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u106 Z1749 106),Z5622,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2545 49),(R (R Z6642 u104 104) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3633,(R (R (R Z7164 u74 74) u108 108) u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,Z7216,(R u65 Z22 65)⟩,⟨Z889,Z4859,Z889,Z889⟩,⟨Z1798,(R (R Z5716 u96 96) u126 126),Z1798,Z1798⟩,⟨(R u20 Z2656 20),(R Z6722 u68 68),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨Z247,Z3980,(R Z7338 u108 108),Z247⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z5021,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1942,(R Z5972 u68 68),Z1942,Z1942⟩,⟨Z2966,(R Z6825 u68 68),Z2966,Z2966⟩⟩,⟨⟨(R Z482 u42 42),(R Z4262 u86 86),(R Z7636 u104 104),(R Z482 u42 42)⟩,⟨Z1382,Z5166,Z1382,Z1382⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z6170,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R Z3203 u54 54),Z6924,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z697,Z4554,(R Z7784 u116 116),Z697⟩,⟨Z1510,Z5422,Z1510,Z1510⟩,⟨(R u106 Z2379 106),Z6456,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3456,(R Z7055 u74 74),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R Z7235 u116 116),(R u1 Z40 1)⟩,⟨(R Z966 u84 84),(R Z4882 u126 126),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1825,Z5762,Z1825,Z1825⟩,⟨(R u113 Z2745 113),(R (R (R Z6743 u68 68) u74 74) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z286,Z4050,Z7422,Z286⟩,⟨Z1282,(R Z5056 u126 126),Z1282,Z1282⟩,⟨Z1983,(R (R Z6010 u68 68) u108 108),Z1983,Z1983⟩,⟨(R u63 Z3037 63),(R Z6847 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4328 u96 96),(R Z7681 u108 108),(R u79 Z550 79)⟩,⟨(R u20 Z1405 20),(R (R Z5329 u86 86) u96 96),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2236 u108 108),(R Z6208 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3257 127),Z6965,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4604,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1551 u86 86) u126 126),(R (R Z5541 u96 96) u126 126),(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6522 u116 116),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3525,(R Z7101 u74 74),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R Z7260 u108 108),(R u1 Z104 1)⟩,⟨Z1023,(R Z4942 u86 86),Z1023,Z1023⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5793,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2840 127),(R Z6763 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4092,(R Z7450 u116 116),(R u79 Z331 79)⟩,⟨Z1302,Z5105,Z1302,Z1302⟩,⟨Z2036,Z6058,Z2036,Z2036⟩,⟨Z3088,(R (R Z6878 u68 68) u116 116),Z3088,Z3088⟩⟩,⟨⟨Z590,Z4416,(R Z7705 u104 104),Z590⟩,⟨(R Z1443 u96 96),(R (R Z5362 u86 86) u126 126),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2295,Z6250,Z2295,Z2295⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R Z6989 u116 116),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R u79 Z752 79),Z4742,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5579,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R Z6590 u116 116),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3591,(R (R Z7130 u74 74) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z7289,Z194⟩,⟨(R (R Z1098 u24 24) u54 54),Z4981,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z1912,Z5855,Z1912,Z1912⟩,⟨Z2912,(R (R Z6786 u68 68) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z382 88),(R Z4148 u96 96),Z7588,(R u88 Z382 88)⟩,⟨Z1332,(R Z5145 u96 96),Z1332,Z1332⟩,⟨(R Z2105 u42 42),(R Z6108 u74 74),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3127 63),Z6904,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4494,(R Z7734 u104 104),(R u79 Z648 79)⟩,⟨Z1493,(R Z5384 u86 86),Z1493,Z1493⟩,⟨Z2341,(R Z6330 u108 108),Z2341,Z2341⟩,⟨Z3380,(R (R Z7019 u104 104) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z785 79),(R Z4791 u86 86),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 Z1753 106),(R Z5660 u96 96),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6660,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3641,Z7175,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3701,(R Z7220 u104 104),(R u65 Z27 65)⟩,⟨(R Z914 u84 84),Z4865,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1812,(R (R Z5724 u96 96) u126 126),Z1812,Z1812⟩,⟨(R u20 Z2666 20),(R (R Z6728 u68 68) u116 116),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z256,(R Z4006 u96 96),(R Z7348 u108 108),Z256⟩,⟨Z1236,Z5027,Z1236,Z1236⟩,⟨(R u118 Z1958 118),(R Z5984 u68 68),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2990 u42 42),(R Z6830 u68 68),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z512,(R (R Z4271 u86 86) u96 96),Z7644,Z512⟩,⟨Z1392,Z5178,Z1392,Z1392⟩,⟨Z2191,Z6184,Z2191,Z2191⟩,⟨(R u63 Z3240 63),(R Z6929 u116 116),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z711,Z4565,(R (R (R Z7824 u104 104) u108 108) u116 116),Z711⟩,⟨Z1514,Z5465,Z1514,Z1514⟩,⟨(R (R Z2398 u112 112) u126 126),(R Z6473 u108 108),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,⟨Z3463,(R Z7069 u74 74),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,Z7240,(R u1 Z44 1)⟩,⟨(R u20 Z973 20),(R Z4910 u96 96),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1829,(R Z5767 u126 126),Z1829,Z1829⟩,⟨(R (R u118 (R Z2801 u86 86) 118) u126 126),(R Z6748 u68 68),(R (R u118 (R Z2801 u86 86) 118) u126 126),(R (R u118 (R Z2801 u86 86) 118) u126 126)⟩⟩,⟨⟨(R Z296 u86 86),Z4062,(R Z7431 u116 116),(R Z296 u86 86)⟩,⟨Z1287,(R Z5076 u86 86),Z1287,Z1287⟩,⟨(R Z2001 u47 47),(R (R Z6020 u68 68) u116 116),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3051 127),(R Z6852 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4346,Z7689,(R u79 Z557 79)⟩,⟨(R u20 Z1409 20),(R Z5338 u86 86),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2241,(R Z6216 u108 108),Z2241,Z2241⟩,⟨(R u127 Z3263 127),Z6972,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4628,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5546,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2511 49),(R Z6544 u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3536,(R (R Z7111 u74 74) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R Z7267 u108 108),(R u65 Z128 65)⟩,⟨Z1046,(R Z4949 u86 86),Z1046,Z1046⟩,⟨Z1871,Z5805,Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6770 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4104,(R Z7476 u116 116),(R u79 Z341 79)⟩,⟨Z1306,Z5117,Z1306,Z1306⟩,⟨Z2040,(R Z6076 u104 104),Z2040,Z2040⟩,⟨Z3095,(R Z6886 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z4428 u96 96),(R Z7709 u116 116),(R (R Z614 u74 74) u108 108)⟩,⟨Z1452,(R (R Z5367 u86 86) u96 96),Z1452,Z1452⟩,⟨Z2304,Z6264,Z2304,Z2304⟩,⟨Z3321,(R Z6994 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),(R Z4750 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5596,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6612 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3614,(R (R Z7149 u74 74) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,Z7296,(R u1 Z213 1)⟩,⟨Z1141,Z5000,Z1141,Z1141⟩,⟨Z1922,Z5890,Z1922,Z1922⟩,⟨(R u49 Z2929 49),(R Z6807 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4155,Z7597,(R u1 Z414 1)⟩,⟨(R Z1339 u74 74),Z5149,(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨(R u106 Z2112 106),(R Z6128 u74 74),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3162 127),Z6908,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4520 u96 96),(R Z7743 u108 108),(R u79 Z660 79)⟩,⟨Z1497,(R (R Z5389 u86 86) u126 126),Z1497,Z1497⟩,⟨Z2345,Z6404,Z2345,Z2345⟩,⟨Z3399,(R Z7035 u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4818,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,Z5664,Z1765,Z1765⟩,⟨(R u113 Z2576 113),(R (R Z6680 u108 108) u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3647,(R Z7181 u104 104),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3716,Z7226,(R u65 Z31 65)⟩,⟨(R u20 Z924 20),Z4870,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1817,(R (R Z5751 u96 96) u126 126),Z1817,Z1817⟩,⟨(R u49 Z2719 49),(R (R Z6733 u68 68) u74 74),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z267,Z4012,Z7354,Z267⟩,⟨Z1260,Z5034,Z1260,Z1260⟩,⟨Z1968,(R Z5990 u68 68),Z1968,Z1968⟩,⟨(R u106 Z3005 106),(R Z6835 u68 68),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4290 u86 86),(R Z7655 u108 108),(R u15 Z519 15)⟩,⟨(R u20 Z1396 20),(R Z5192 u126 126),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2198,Z6192,Z2198,Z2198⟩,⟨(R u127 Z3249 127),(R Z6939 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4584,(R (R Z7831 u104 104) u116 116),(R Z718 u74 74)⟩,⟨Z1518,(R Z5510 u96 96),Z1518,Z1518⟩,⟨(R u48 Z2465 48),Z6496,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3488,(R (R Z7075 u74 74) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R Z7245 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z980 20),Z4916,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1833,(R Z5778 u126 126),Z1833,Z1833⟩,⟨(R (R u118 (R Z2805 u86 86) 118) u126 126),(R Z6753 u68 68),(R (R u118 (R Z2805 u86 86) 118) u126 126),(R (R u118 (R Z2805 u86 86) 118) u126 126)⟩⟩,⟨⟨Z300,Z4072,(R Z7437 u104 104),Z300⟩,⟨Z1291,(R Z5080 u86 86),Z1291,Z1291⟩,⟨(R Z2024 u104 104),Z6034,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z6865 u68 68) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z574,Z4374,Z7693,Z574⟩,⟨Z1413,(R Z5350 u86 86),Z1413,Z1413⟩,⟨Z2250,(R Z6224 u116 116),Z2250,Z2250⟩,⟨(R u63 Z3268 63),(R Z6979 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4686,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5551,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R Z6558 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3553,(R Z7118 u74 74),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3847,(R (R Z7273 u104 104) u108 108),(R u20 Z147 20)⟩,⟨(R Z1071 u86 86),(R Z4968 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1894,(R Z5810 u126 126),Z1894,Z1894⟩,⟨Z2865,(R (R Z6776 u68 68) u116 116),Z2865,Z2865⟩⟩,⟨⟨Z353,(R Z4118 u126 126),(R Z7571 u104 104),Z353⟩,⟨Z1316,Z5129,Z1316,Z1316⟩,⟨(R u48 Z2045 48),Z6088,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3110,(R Z6891 u74 74),Z3110,Z3110⟩⟩,⟨⟨Z618,Z4450,(R (R Z7715 u104 104) u116 116),Z618⟩,⟨Z1478,(R Z5373 u86 86),Z1478,Z1478⟩,⟨(R Z2317 u47 47),Z6280,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3327,(R Z6998 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z761 15),Z4758,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1734 u42 42),Z5611,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2540 113),Z6628,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3618,(R (R (R Z7155 u74 74) u104 104) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3879,(R Z7304 u116 116),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),(R (R Z5011 u96 96) u126 126),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1926,(R Z5954 u68 68),Z1926,Z1926⟩,⟨(R u113 Z2946 113),(R Z6812 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4170,(R Z7617 u104 104),(R u1 Z426 1)⟩,⟨Z1356,Z5155,Z1356,Z1356⟩,⟨Z2135,(R (R Z6144 u74 74) u104 104),Z2135,Z2135⟩,⟨(R u127 Z3166 127),(R Z6912 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z681,(R Z4532 u96 96),(R Z7750 u104 104),Z681⟩,⟨Z1502,(R (R Z5396 u86 86) u126 126),Z1502,Z1502⟩,⟨(R u48 Z2351 48),(R Z6430 u108 108),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3418,(R Z7042 u74 74),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4838 u96 96),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1783,Z5696,Z1783,Z1783⟩,⟨(R u49 Z2598 49),(R (R Z6713 u68 68) u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3663,Z7187,Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28838 ok28838)
