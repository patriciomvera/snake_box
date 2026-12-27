import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s21610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981880387217866798) (lf 90117) (lf 90117)) (node (lf 92484965266054652776169490) (lf 1080962874132037672) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825607806998102042) (lf 127550328922148) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 14020102025499227422780) (lf 1044926379995103270) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5301723147) (lf 1135014321366990912) (lf 5301723147) (lf 5301723147)) (node (lf 66524279136309) (lf 1117004869854494772) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925351) (lf 1099000918181838922) (lf 1925351) (lf 1925351)) (lf 3326221)) (node (node (lf 6107144219) (lf 1135043456478969976) (lf 6107144219) (lf 6107144219)) (node (lf 178127595175940) (lf 9298167925027583557696) (lf 178127595175940) (lf 178127595175940)) (node (lf 16846250187) (lf 127550328438796) (lf 16846250187) (lf 16846250187)) (lf 3211601)) (node (node (lf 1335331) (lf 9298167898639304491024) (lf 1335331) (lf 1335331)) (node (lf 131405532717255) (lf 9298239996915272777818) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549861) (lf 828753594659684388) (lf 16980549861) (lf 16980549861)) (lf 878307490117713936))) (node (node (node (lf 1335435) (lf 1008913530995081268) (lf 1335435) (lf 1335435)) (node (lf 31339638579237) (lf 1080973869248479272) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725987057693) (lf 1044940128051331110) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 8560199075189475590194) (lf 2105591) (lf 2105591))) (node (node (lf 2214731789) (lf 1135017068199903304) (lf 2214731789) (lf 2214731789)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 827429) (lf 74768132964360) (lf 827429) (lf 827429)) (lf 3326247)) (node (node (lf 51131384569869) (lf 112159850037264) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466154191170060422) (lf 8265105225299742343240) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584211023) (lf 127550328635404) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 25841275035655) (lf 8264952078723155656732) (lf 25841275035655) (lf 25841275035655)) (node (lf 7583899665) (lf 14965440524) (lf 7583899665) (lf 7583899665)) (node (lf 16577781975) (lf 97862440861732) (lf 16577781975) (lf 16577781975)) (lf 1135014318145765392))) (node (node (node (lf 4764917767) (lf 1116999922186387510) (lf 4764917767) (lf 4764917767)) (node (lf 64325524299813) (lf 7379508373079091216430) (lf 64325524299813) (lf 64325524299813)) (node (lf 16980353181) (lf 1004418177570586674) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 1044943972181000252) (lf 8658067569) (lf 8658067569))) (node (node (lf 29139004465171) (lf 1008919577168183374) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738222026781) (lf 8855301948771138011194) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781959) (lf 747672308961034248) (lf 16577781959) (lf 16577781959)) (lf 3424565)) (node (node (lf 516111) (lf 7379535378184181071888) (lf 516111) (lf 516111)) (node (lf 7047159881) (lf 1080977173957705806) (lf 7047159881) (lf 7047159881)) (node (lf 16175194345) (lf 1044926379994693652) (lf 16175194345) (lf 16175194345)) (lf 3408249)) (node (node (lf 31338833158153) (lf 9150449837458353291292) (lf 31338833158153) (lf 31338833158153)) (node (lf 16376365266) (lf 122606686879764) (lf 16376365266) (lf 16376365266)) (node (lf 141303956283625) (lf 909835981346619428) (lf 141303956283625) (lf 141303956283625)) (lf 1008895937198424092))) (node (node (node (lf 13490069641) (lf 900827140743299136) (lf 13490069641) (lf 13490069641)) (node (lf 93696104730989123407855654) (lf 918839889179967540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 140752589668572) (lf 12818513980) (lf 140752589668572) (lf 140752589668572)) (lf 17248952545)) (node (node (lf 12282159251) (lf 1008926174237950042) (lf 12282159251) (lf 12282159251)) (node (lf 1564847) (lf 918844288031850560) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 8560280116893024223240) (lf 136905372803301) (lf 136905372803301)) (lf 3547567)) (node (node (lf 1318945) (lf 981896878617214992) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 8265123242996786741326) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846315699) (lf 1044936275599491092) (lf 16846315699) (lf 16846315699)) (lf 3441023)) (node (node (lf 11142328850567594819598) (lf 8855364982673246896156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1108007568553951382) (lf 134148203995156) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 1044926379994726438) (lf 8255135803) (lf 8255135803)) (lf 123158389325864)))) (node (node (node (node (lf 155659) (lf 1080971124630487086) (lf 155659) (lf 155659)) (node (lf 102816619602099) (lf 1116992771199516712) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003542139083) (lf 801731999512805414) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050869) (lf 101160975794218) (lf 17249050869) (lf 17249050869))) (node (node (lf 9731956875) (lf 963880277192015907) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542185) (lf 9150512901047276126260) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990891) (lf 1044957723190165586) (lf 1990891) (lf 1990891)) (lf 3293461)) (node (node (lf 12550643867) (lf 6715317483540607893520) (lf 12550643867) (lf 12550643867)) (node (lf 12027736550504854519879) (lf 963882483865796680) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 2072811) (lf 91263491948556) (lf 2072811) (lf 2072811)) (lf 3277145)) (node (node (lf 417827) (lf 900805692213231644) (lf 417827) (lf 417827)) (node (lf 999912930287337614) (lf 122607492390962) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 2023543) (lf 990883183660941348) (lf 2023543) (lf 2023543)) (lf 927831143100301328))) (node (node (node (lf 7158066364012550996100) (lf 864791194952532022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538661834773) (lf 123158993305640) (lf 33538661834773) (lf 33538661834773)) (node (lf 16980353243) (lf 122607492284458) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 990893079265771576) (lf 2056439) (lf 2056439))) (node (node (lf 87970662170760) (lf 117661435715670) (lf 87970662170760) (lf 87970662170760)) (node (lf 33539064422427) (lf 9150449851752004452406) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892455) (lf 74769206771720) (lf 1892455) (lf 1892455)) (lf 3244331)) (node (node (lf 120957017759898) (lf 1116971880478474256) (lf 120957017759898) (lf 120957017759898)) (node (lf 5973286983) (lf 8855419050058031251528) (lf 5973286983) (lf 5973286983)) (node (lf 16175194319) (lf 101158828146708) (lf 16175194319) (lf 16175194319)) (lf 3285391)) (node (node (lf 127005338427527) (lf 918834390011133980) (lf 127005338427527) (lf 127005338427527)) (node (lf 63228026216531) (lf 122606686879756) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440295513) (lf 101159096746020) (lf 66528440295513) (lf 66528440295513)) (lf 878300893853155356))) (node (node (node (lf 13355786375) (lf 900827140340645946) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025331) (lf 918839888777314350) (lf 134702591025331) (lf 134702591025331)) (node (lf 794719) (lf 1004423675128807474) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 115454627168316) (lf 8658034785) (lf 8658034785))) (node (node (lf 1243022085866012676) (lf 1117005970372755534) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 68723570860061) (lf 8855337977568157040698) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908841) (lf 9002758780282980319240) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 1319055) (lf 7600923328666862616592) (lf 1319055) (lf 1319055)) (node (lf 13490503816) (lf 1135024767532761174) (lf 13490503816) (lf 13490503816)) (node (lf 7852679251) (lf 97860561813524) (lf 7852679251) (lf 7852679251)) (lf 3539321)) (node (node (lf 10920940896786378440712) (lf 8265042150715703230492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1999068) (lf 12818284564) (lf 1999068) (lf 1999068)) (node (lf 1153058410315284712) (lf 1044946171204288548) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1116999920441557020))) (node (node (node (lf 5033271307) (lf 927848738507571264) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669491) (lf 9298023803242437673012) (lf 135802102669491) (lf 135802102669491)) (node (lf 140752589668512) (lf 127558314950716) (lf 140752589668512) (lf 140752589668512)) (lf 3162371)) (node (node (lf 14429905047) (lf 1117012567442522202) (lf 14429905047) (lf 14429905047)) (node (lf 96718788228421268288241696) (lf 9298059838636526469184) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1117024664621465828) (lf 101158828015628) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3293509)) (node (node (lf 4362346513) (lf 1135019265948090384) (lf 4362346513) (lf 4362346513)) (node (lf 8634004080183119200394) (lf 9150666037728258162766) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867109) (lf 5906071572) (lf 68727597867109) (lf 68727597867109)) (lf 109964249595939)) (node (node (lf 1581231) (lf 9150566931048665137180) (lf 1581231) (lf 1581231)) (node (lf 66526963769431) (lf 14965620772) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980598971) (lf 8560090982201348735014) (lf 16980598971) (lf 16980598971)) (lf 810743601377476654)))) (node (node (node (node (lf 1204357) (lf 819754099167117364) (lf 1204357) (lf 1204357)) (node (lf 133603213631667) (lf 1135009369000722472) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 105014501015590) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 134148203708458) (lf 1056863) (lf 1056863))) (node (node (lf 11745222795) (lf 981894683016511560) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 9150566944242804670516) (lf 106115288719541) (lf 106115288719541)) (node (lf 1597603) (lf 127556167467096) (lf 1597603) (lf 1597603)) (lf 3359007)) (node (node (lf 12550627467) (lf 918820095554453520) (lf 12550627467) (lf 12550627467)) (node (lf 127007486189767) (lf 1117004871196672072) (lf 127007486189767) (lf 127007486189767)) (node (lf 2072817) (lf 1044926379994693644) (lf 2072817) (lf 2072817)) (lf 3490139)) (node (node (lf 55528894308389) (lf 1080949679992406044) (lf 55528894308389) (lf 55528894308389)) (node (lf 6510207049) (lf 1004393985495842824) (lf 6510207049) (lf 6510207049)) (node (lf 7986798647) (lf 4026875940) (lf 7986798647) (lf 7986798647)) (lf 981891930814890000))) (node (node (node (lf 73733) (lf 112163273752630) (lf 73733) (lf 73733)) (node (lf 64324987412501) (lf 1080977167783411752) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101305037) (lf 122610311200810) (lf 15101305037) (lf 15101305037)) (node (lf 2023663) (lf 909828285704781880) (lf 2023663) (lf 2023663))) (node (node (lf 5570224147) (lf 123158993854560) (lf 5570224147) (lf 5570224147)) (node (lf 94905178124558541550665754) (lf 9150485880549023481910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7986798631) (lf 747672307484622856) (lf 7986798631) (lf 7986798631)) (lf 3359023)) (node (node (lf 14765260957) (lf 918833289694183440) (lf 14765260957) (lf 14765260957)) (node (lf 7047028807) (lf 9150593976835685220424) (lf 7047028807) (lf 7047028807)) (node (lf 16040911055) (lf 115454224138260) (lf 16040911055) (lf 16040911055)) (lf 3457393)) (node (node (lf 1035927981061849222) (lf 8264979100320919928860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1522279352254488594) (lf 122608834625548) (lf 1522279352254488594) (lf 1522279352254488594)) (node (lf 70926621024345) (lf 1098979471933243428) (lf 70926621024345) (lf 70926621024345)) (lf 878307490923020316))) (node (node (node (lf 13355901063) (lf 963877535123947578) (lf 13355901063) (lf 13355901063)) (node (lf 16376045746) (lf 6863008549512073887796) (lf 16376045746) (lf 16376045746)) (node (lf 1843423) (lf 1099000916571226162) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 134148203937852) (lf 8657838145) (lf 8657838145))) (node (node (lf 3691175955) (lf 981902379597906006) (lf 3691175955) (lf 3691175955)) (node (lf 68723570810909) (lf 1080976073238118458) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642281) (lf 990866690986704904) (lf 66528037642281) (lf 66528037642281)) (lf 3506491)) (node (node (lf 1269903) (lf 918844284810625040) (lf 1269903) (lf 1269903)) (node (lf 58829979639883) (lf 1135026966556016730) (lf 58829979639883) (lf 58829979639883)) (node (lf 7718199347) (lf 1044932977064558612) (lf 7718199347) (lf 7718199347)) (lf 3391869)) (node (node (lf 10994736874783047434250) (lf 927853683893977116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 48934106587159) (lf 122609640030228) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 134148203937828) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 98966985670696))) (node (node (node (lf 111061010333835) (lf 981891934036115520) (lf 111061010333835) (lf 111061010333835)) (node (lf 7010591510958326464662) (lf 8265042163909842763828) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942183) (lf 122608834773062) (lf 942183) (lf 942183)) (lf 3285391)) (node (node (lf 12349341846) (lf 1117015863829921888) (lf 12349341846) (lf 12349341846)) (node (lf 17248559289) (lf 1008918479602712640) (lf 17248559289) (lf 17248559289)) (node (lf 1117024664621449416) (lf 91262015537164) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3260743)) (node (node (lf 10805813393) (lf 8855364976076177129488) (lf 10805813393) (lf 10805813393)) (node (lf 14765629642) (lf 9150566962934502342742) (lf 14765629642) (lf 14765629642)) (node (lf 16712114419) (lf 111056580591636) (lf 16712114419) (lf 16712114419)) (lf 89619861667856)) (node (node (lf 1581201) (lf 9150666010240467468316) (lf 1581201) (lf 1581201)) (node (lf 1549291054346977352) (lf 14965768228) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16846250171) (lf 8117396146029278461990) (lf 16846250171) (lf 16846250171)) (lf 878307492130979886)))) (node (node (node (node (lf 1204359) (lf 112162266964020) (lf 1204359) (lf 1204359)) (node (lf 8929061900174174208146) (lf 1135012667535654952) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1810525) (lf 1004418176765280294) (lf 1810525) (lf 1810525)) (node (lf 974943) (lf 97862440943666) (lf 974943) (lf 974943))) (node (node (lf 13892968591) (lf 1080973872671359048) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 9150666023434607001652) (lf 16711622839) (lf 16711622839)) (node (lf 860261) (lf 134148203995224) (lf 860261) (lf 860261)) (lf 3227941)) (node (node (lf 1286173) (lf 8855139796094808195088) (lf 1286173) (lf 1286173)) (node (lf 127008023109831) (lf 8265069196502723313736) (lf 127008023109831) (lf 127008023109831)) (node (lf 2072781) (lf 990893079265738764) (lf 2072781) (lf 2072781)) (lf 3408225)) (node (node (lf 88255274414891845003001860) (lf 6862999529118679597084) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6510206993) (lf 122604674023432) (lf 6510206993) (lf 6510206993)) (node (lf 16712130775) (lf 97860561813540) (lf 16712130775) (lf 16712130775)) (lf 1080971122617221136))) (node (node (node (lf 2483200005) (lf 1008913531129298998) (lf 2483200005) (lf 2483200005)) (node (lf 31339638464533) (lf 1080987063388209192) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890863261) (lf 122607492366386) (lf 123709890863261) (lf 123709890863261)) (node (lf 1958079) (lf 9003002001051137835064) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 136353133650040) (lf 12013756563) (lf 12013756563)) (node (lf 137451705688242) (lf 8265123229802647207990) (lf 137451705688242) (lf 137451705688242)) (node (lf 15638257863) (lf 990866690986508296) (lf 15638257863) (lf 15638257863)) (lf 3522863)) (node (node (lf 221207) (lf 9150395787665754980368) (lf 221207) (lf 221207)) (node (lf 598025) (lf 9298276015816687157320) (lf 598025) (lf 598025)) (node (lf 1974385) (lf 134148203511828) (lf 1974385) (lf 1974385)) (lf 3309941)) (node (node (lf 57727112241189) (lf 7379562406379015110684) (lf 57727112241189) (lf 57727112241189)) (node (lf 16309248211) (lf 127558314950668) (lf 16309248211) (lf 16309248211)) (node (lf 113643749955258445145505848) (lf 5906071588) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 963859940924637212))) (node (node (node (lf 9731907719) (lf 1080966176089964602) (lf 9731907719) (lf 9731907719)) (node (lf 31339772796951) (lf 7379535397975390371892) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 101161445818424) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 1044943972181147718) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237139) (lf 1080981571400237142) (lf 1237139) (lf 1237139)) (node (lf 516143) (lf 8265123232001670463546) (lf 516143) (lf 516143)) (node (lf 108807456308923179341512744) (lf 8560181037701221892104) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440961)) (node (node (lf 1826967) (lf 9150485859658302554128) (lf 1826967) (lf 1826967)) (node (lf 1486246157188947978) (lf 1117024662674407536) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 16443662515) (lf 909828284765110292) (lf 16443662515) (lf 16443662515)) (lf 3539325)) (node (node (lf 61026049810471) (lf 1080976071224852508) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426780905495) (lf 122610311200788) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615723) (lf 801731996492840998) (lf 8389615723) (lf 8389615723)) (lf 13691543592))) (node (node (node (lf 1206973497100812292) (lf 1080971125838446656) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653868811560468630) (lf 927853685504589876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 1099000917913403462) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 1269787) (lf 1117024659922944112) (lf 1269787) (lf 1269787)) (node (lf 1728707) (lf 8265069192104676802624) (lf 1728707) (lf 1728707)) (node (lf 1958123) (lf 108856349065228) (lf 1958123) (lf 1958123)) (lf 3293515)) (node (node (lf 1581217) (lf 8265123208911926280208) (lf 1581217) (lf 1581217)) (node (lf 5302214671) (lf 8855446081551400173658) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028021) (lf 127550328864788) (lf 139104933028021) (lf 139104933028021)) (lf 819744752043212816)) (node (node (lf 131954281660560) (lf 864790088797028392) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398278219) (lf 6376063012) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329235005) (lf 91265371176998) (lf 68727329235005) (lf 68727329235005)) (lf 112163273687086))))) (node (node (node (node (node (lf 155653) (lf 1008901984982138926) (lf 155653) (lf 155653)) (node (lf 92487031319406406334308386) (lf 864791188308672552) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510733439179) (lf 134155384815652) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498824769596) (lf 8560280133385698639910) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 3154239495) (lf 112163609141320) (lf 3154239495) (lf 3154239495)) (node (lf 35737953558569) (lf 1135019268364009524) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990887) (lf 122609640079442) (lf 1990887) (lf 1990887)) (lf 3490065)) (node (node (lf 6107389979) (lf 1135043458626453624) (lf 6107389979) (lf 6107389979)) (node (lf 21744091140) (lf 9298239982621621616704) (lf 21744091140) (lf 21744091140)) (node (lf 16980517099) (lf 91262283989004) (lf 16980517099) (lf 16980517099)) (lf 3162451)) (node (node (lf 303139) (lf 9298239956233342550032) (lf 303139) (lf 303139)) (node (lf 113813078204559) (lf 9150666047623862812768) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980549813) (lf 91263491948580) (lf 16980549813) (lf 16980549813)) (lf 900827137522073616))) (node (node (node (lf 1597579) (lf 1080962877555081268) (lf 1597579) (lf 1597579)) (node (lf 31339638579221) (lf 1117002666804314152) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101305051) (lf 1044957720237375526) (lf 15101305051) (lf 15101305051)) (node (lf 2105583) (lf 1044932977064869938) (lf 2105583) (lf 2105583))) (node (node (lf 10035172900632860393480) (lf 1135017070347386952) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1116998273120780468) (lf 918839889314185270) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1908965) (lf 74769206706184) (lf 1908965) (lf 1908965)) (lf 3424553)) (node (node (lf 85837127663781805736280084) (lf 927820693310341136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489704943750) (lf 8855401035659521736776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 91262015537172) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 56628003282983) (lf 8855247889082935050268) (lf 56628003282983) (lf 56628003282983)) (node (lf 7584096273) (lf 12818087948) (lf 7584096273) (lf 7584096273)) (node (lf 16577781943) (lf 990889780730806308) (lf 16577781943) (lf 16577781943)) (lf 89620666974236))) (node (node (node (lf 4765048839) (lf 1135007172595253302) (lf 4765048839) (lf 4765048839)) (node (lf 64325524299797) (lf 9150395804158429397038) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053652125) (lf 105015306551346) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067553) (lf 945866977925742652) (lf 8658067553) (lf 8658067553))) (node (node (lf 29139004465157) (lf 1008919579315667022) (lf 29139004465157) (lf 29139004465157)) (node (lf 68723839311931) (lf 9150449853951027707962) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781927) (lf 747672310840082440) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 86441664369572614215221262) (lf 9297996761853464100880) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5973286921) (lf 1117005970976735310) (lf 5973286921) (lf 5973286921)) (node (lf 1974505) (lf 101158828195860) (lf 1974505) (lf 1974505)) (lf 3424633)) (node (node (lf 57728185999397) (lf 9298023790048298139676) (lf 57728185999397) (lf 57728185999397)) (node (lf 1802450) (lf 14965620756) (lf 1802450) (lf 1802450)) (node (lf 141303956283577) (lf 108857557303332) (lf 141303956283577) (lf 141303956283577)) (lf 1008913529384468508))) (node (node (node (lf 900799099506311300) (lf 112163072270400) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 93696104730989123407855638) (lf 8265006135112823734324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709958095008) (lf 6376063036) (lf 123709958095008) (lf 123709958095008)) (lf 17248952513)) (node (node (lf 14429642899) (lf 1008926176385433690) (lf 14429642899) (lf 14429642899)) (node (lf 1581121) (lf 8265042170506912530496) (lf 1581121) (lf 1581121)) (node (lf 136904835899593) (lf 9003056017858387312648) (lf 136904835899593) (lf 136904835899593)) (lf 3178821)) (node (node (lf 2214830097) (lf 1008918476381487120) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 8855446074954330406990) (lf 129207314768011) (lf 129207314768011)) (node (lf 16309182643) (lf 1098979471933243412) (lf 16309182643) (lf 16309182643)) (lf 3473791)) (node (node (lf 11745419407) (lf 8043744272225569259548) (lf 11745419407) (lf 11745419407)) (node (lf 1108007568553853078) (lf 134155384815636) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 801731997163995174) (lf 16980599027) (lf 16980599027)) (lf 131952334995496)))) (node (node (node (node (lf 9518673074317735018500) (lf 1116988376039227438) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 133602945179827) (lf 864793387331960872) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139035) (lf 1004400584578973734) (lf 138003542139035) (lf 138003542139035)) (node (lf 17249050845) (lf 111055640952874) (lf 17249050845) (lf 17249050845))) (node (node (lf 9731956871) (lf 963880282359513160) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023605) (lf 8265105214304626065460) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925283) (lf 1098993770618060882) (lf 1925283) (lf 1925283)) (lf 3326229)) (node (node (lf 14698127515) (lf 6862891436130552741904) (lf 14698127515) (lf 14698127515)) (node (lf 12027736546106405347334) (lf 981896882375311432) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1925325) (lf 909818389160312844) (lf 1925325) (lf 1925325)) (lf 3359067)) (node (node (lf 1368227) (lf 112160655343644) (lf 1368227) (lf 1368227)) (node (lf 1071978770998050958) (lf 122610311200831) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147479) (lf 1044926379994693668) (lf 8121147479) (lf 8121147479)) (lf 927848735286345744))) (node (node (node (lf 872488965) (lf 878307492667850806) (lf 872488965) (lf 872488965)) (node (lf 64325524299827) (lf 131955086458920) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832853149) (lf 6375833642) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 1044936275599523896) (lf 2056431) (lf 2056431))) (node (node (lf 1204243) (lf 117661435977814) (lf 1204243) (lf 1204243)) (node (lf 67624059232299) (lf 918844287360761910) (lf 67624059232299) (lf 67624059232299)) (node (lf 7986815079) (lf 74770817384456) (lf 7986815079) (lf 7986815079)) (lf 3260715)) (node (node (lf 120957017759898) (lf 1134986279256391696) (lf 120957017759898) (lf 120957017759898)) (node (lf 7047028807) (lf 9150566955237920948296) (lf 7047028807) (lf 7047028807)) (node (lf 16175194287) (lf 4026826772) (lf 16175194287) (lf 16175194287)) (lf 3375473)) (node (node (lf 819750800901554310) (lf 7084387479601361141788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50033618214931) (lf 122607492284428) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077785) (lf 101160975794212) (lf 66528306077785) (lf 66528306077785)) (lf 819744752848519196))) (node (node (node (lf 11208351879) (lf 112162669617210) (lf 11208351879) (lf 11208351879)) (node (lf 12349513906) (lf 918844286823890990) (lf 12349513906) (lf 12349513906)) (node (lf 778331) (lf 1044940128856637490) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 1044950569250865212) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182836931262867980292) (lf 1135020366734786638) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35738221977629) (lf 9298059835337991585850) (lf 35738221977629) (lf 35738221977629)) (node (lf 62129454243881) (lf 801715506368626696) (lf 62129454243881) (lf 62129454243881)) (lf 3522871)) (node (node (lf 1564833) (lf 8265006115321614434320) (lf 1564833) (lf 1564833)) (node (lf 127556839325832) (lf 1008926176989413466) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852679219) (lf 891810587452260372) (lf 7852679219) (lf 7852679219)) (lf 3187075)) (node (node (lf 10920940896786378424328) (lf 8855337961075482624028) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1761367) (lf 14965768212) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360888) (lf 115454627168292) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1134996726765027356))) (node (node (node (lf 5033517067) (lf 963875884313002048) (lf 5033517067) (lf 5033517067)) (node (lf 135802102669479) (lf 918844287226544180) (lf 135802102669479) (lf 135802102669479)) (node (lf 843877) (lf 134155384815676) (lf 843877) (lf 843877)) (lf 3187075)) (node (node (lf 12416376969) (lf 1135026963804553306) (lf 12416376969) (lf 12416376969)) (node (lf 11806492703664705601568) (lf 927853686309896256) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1080992019110461640) (lf 4026695692) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342661)) (node (node (lf 6509830161) (lf 7896134284241535614992) (lf 6509830161) (lf 6509830161)) (node (lf 8634058123378647646346) (lf 9298239990318203011150) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 68727597867061) (lf 127550328635412) (lf 68727597867061) (lf 68727597867061)) (lf 123158389325859)) (node (node (lf 1433745) (lf 8855446047466539712540) (lf 1433745) (lf 1433745)) (node (lf 66526426882121) (lf 122607492284452) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 9002812839971183280166) (lf 16846315739) (lf 16846315739)) (lf 819750800632234030)))) (node (node (node (node (lf 1335429) (lf 837768497676632116) (lf 1335429) (lf 1335429)) (node (lf 6863008549520194945170) (lf 900825483422728232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9224371956933029675162) (lf 122606687060006) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007727) (lf 828760191998033970) (lf 1007727) (lf 1007727))) (node (node (lf 13892706443) (lf 1008916278633300040) (lf 13892706443) (lf 13892706443)) (node (lf 12416639157) (lf 8855446060660679245876) (lf 12416639157) (lf 12416639157)) (node (lf 8929278100447367282850) (lf 127550328922200) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408159)) (node (node (lf 14698111115) (lf 7600761199080276983824) (lf 14698111115) (lf 14698111115)) (node (lf 127008023060679) (lf 1135019269706186824) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974477) (lf 4026875916) (lf 1974477) (lf 1974477)) (lf 3539291)) (node (node (lf 10773132748219717271556) (lf 1116978477548240924) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7583948873) (lf 105012487749640) (lf 7583948873) (lf 7583948873)) (node (lf 7986667575) (lf 111055640805412) (lf 7986667575) (lf 7986667575)) (lf 1008895936393117712))) (node (node (node (lf 1409392645) (lf 963877534855512118) (lf 1409392645) (lf 1409392645)) (node (lf 33538930286629) (lf 1117005965339246632) (lf 33538930286629) (lf 33538930286629)) (node (lf 16980386013) (lf 127556167467050) (lf 16980386013) (lf 16980386013)) (node (lf 2023647) (lf 1044936275599753272) (lf 2023647) (lf 2023647))) (node (node (lf 5570453523) (lf 123158994116704) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550600218) (lf 1008918478931623990) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6912794663) (lf 828737101985251336) (lf 6912794663) (lf 6912794663)) (lf 3440943)) (node (node (lf 270363) (lf 7600869285471334072336) (lf 270363) (lf 270363)) (node (lf 57730333745223) (lf 9298167929425630068808) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911023) (lf 5905874964) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 8486322024707295297670) (lf 8855274910680699322396) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 115461539381260) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 108856349261860) (lf 66527500640313) (lf 66527500640313)) (lf 900827138327379996))) (node (node (node (lf 13356032135) (lf 981886984287633466) (lf 13356032135) (lf 13356032135)) (node (lf 16376070325) (lf 7084369478396991160372) (lf 16376070325) (lf 16376070325)) (node (lf 1827035) (lf 105015708975160) (lf 1827035) (lf 1827035)) (node (lf 17249050873) (lf 1044956066809086012) (lf 17249050873) (lf 17249050873))) (node (node (lf 3691175943) (lf 1008923975214694486) (lf 3691175943) (lf 3691175943)) (node (lf 532543) (lf 1117004870257147962) (lf 532543) (lf 532543)) (node (lf 62129453998121) (lf 1044909887320457224) (lf 62129453998121) (lf 62129453998121)) (lf 3350935)) (node (node (lf 1826971) (lf 7600959357463881646096) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 1080987069562355808) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577896691) (lf 1098976173398310932) (lf 16577896691) (lf 16577896691)) (lf 3416479)) (node (node (lf 10994736881380117200906) (lf 963882480913006620) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 65426915254343) (lf 12818513940) (lf 65426915254343) (lf 65426915254343)) (node (lf 1153058410180968632) (lf 1044956066809085988) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 102265520603176))) (node (node (node (lf 15944059559947) (lf 1008911880586788928) (lf 15944059559947) (lf 15944059559947)) (node (lf 9076653869361651925158) (lf 8855337974269622157364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942187) (lf 1004423676470984774) (lf 942187) (lf 942187)) (lf 3293443)) (node (node (lf 12349259912) (lf 1117015865977405536) (lf 12349259912) (lf 12349259912)) (node (lf 1153027620231119008) (lf 1080976073640771648) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960523) (lf 97859890610188) (lf 7449960523) (lf 7449960523)) (lf 3162443)) (node (node (lf 12953329821) (lf 9298086833846011674640) (lf 12953329821) (lf 12953329821)) (node (lf 1695823) (lf 9298140915524447191126) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 1044946171204288532) (lf 16980549875) (lf 16980549875)) (lf 783715955024183312)) (node (node (lf 1974465) (lf 9298239962830412316700) (lf 1974465) (lf 1974465)) (node (lf 1549304248486510664) (lf 122608834625572) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16846119099) (lf 8560118003799113007142) (lf 16846119099) (lf 16846119099)) (lf 900815593925050414)))) (node (node (node (node (lf 1335431) (lf 112163273736244) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 112163608395816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725987057755) (lf 105014501244966) (lf 68725987057755) (lf 68725987057755)) (node (lf 909407) (lf 990889780730888242) (lf 909407) (lf 909407))) (node (node (lf 1187857) (lf 1080973874818842696) (lf 1187857) (lf 1187857)) (node (lf 12953526453) (lf 9298239976024551850036) (lf 12953526453) (lf 12953526453)) (node (lf 7047258149) (lf 1044957723861254236) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 33537050976269) (lf 9297861653864642740240) (lf 33537050976269) (lf 33537050976269)) (node (lf 8486466157489772093634) (lf 8855365006862502707272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1135039063198040268) (lf 1044936275599491084) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3490145)) (node (node (lf 10773348927598900822020) (lf 7084360458003596869660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7583948817) (lf 1004423672310235144) (lf 7583948817) (lf 7583948817)) (node (lf 16712130743) (lf 891810587452260388) (lf 16712130743) (lf 16712130743)) (lf 1116982327450206224))) (node (node (node (lf 172037) (lf 1080963977066709046) (lf 172037) (lf 172037)) (node (lf 64325255864357) (lf 1117015860944044072) (lf 64325255864357) (lf 64325255864357)) (node (lf 139103322218653) (lf 1004411580500721714) (lf 139103322218653) (lf 139103322218653)) (node (lf 1827007) (lf 909835981346619452) (lf 1827007) (lf 1827007))) (node (node (lf 14161240211) (lf 138552156643452) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998078618) (lf 7379562422871689527354) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15638257831) (lf 1044909887320260616) (lf 15638257831) (lf 15638257831)) (lf 3162419)) (node (node (lf 221199) (lf 9297969740255699828752) (lf 221199) (lf 221199)) (node (lf 7047159881) (lf 963883583645859918) (lf 7047159881) (lf 7047159881)) (node (lf 1657395039200723048) (lf 801731996492808212) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3342709)) (node (node (lf 31338833174537) (lf 918839887569354780) (lf 31338833174537) (lf 31338833174537)) (node (lf 14698569875) (lf 134153237331980) (lf 14698569875) (lf 14698569875)) (node (lf 136905775554793) (lf 120952453562404) (lf 136905775554793) (lf 136905775554793)) (lf 963877533110681628))) (node (node (node (lf 13490004103) (lf 1116994973108994106) (lf 13490004103) (lf 13490004103)) (node (lf 65424633258023) (lf 8855274923874838855732) (lf 65424633258023) (lf 65424633258023)) (node (lf 6510321753) (lf 1044940129259290680) (lf 6510321753) (lf 6510321753)) (lf 17249018097)) (node (node (lf 1237127) (lf 1117010366271782998) (lf 1237127) (lf 1237127)) (node (lf 1581247) (lf 9298167921729048674362) (lf 1581247) (lf 1581247)) (node (lf 108807751456828358694338600) (lf 909801897425715208) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3473729)) (node (node (lf 1564815) (lf 9298059812248247402512) (lf 1564815) (lf 1564815)) (node (lf 120410416455883) (lf 8043744299713359953998) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880275) (lf 945857082320945172) (lf 16577880275) (lf 16577880275)) (lf 3359103)) (node (node (lf 61026049810447) (lf 1117004868243882012) (lf 61026049810447) (lf 61026049810447)) (node (lf 135804116164807) (lf 127556167467028) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 91263491981350) (lf 8389615707) (lf 8389615707)) (lf 113260637044776))) (node (node (node (lf 1206980094170578948) (lf 1116998271643877440) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1515577) (lf 981896881033134132) (lf 1515577) (lf 1515577)) (node (lf 1990885) (lf 1004418179181199434) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 1946378259) (lf 1117024662070427760) (lf 1946378259) (lf 1946378259)) (node (lf 21744091208) (lf 8043744292016778559552) (lf 21744091208) (lf 21744091208)) (node (lf 2056427) (lf 115454224138252) (lf 2056427) (lf 2056427)) (lf 3342667)) (node (node (lf 1843361) (lf 9150566924451595370512) (lf 1843361) (lf 1843361)) (node (lf 7449731143) (lf 9150593986731289870426) (lf 7449731143) (lf 7449731143)) (node (lf 16712114405) (lf 1099005860212703252) (lf 16712114405) (lf 16712114405)) (lf 878301992559493136)) (node (node (lf 1466419) (lf 900818886352863272) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 14965997604) (lf 67626072694859) (lf 67626072694859)) (node (lf 14020102025499227619420) (lf 990883183661121574) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 927837191689322542))))) (node (node (node (node (node (lf 90119) (lf 1008913530592428078) (lf 90119) (lf 90119)) (node (lf 92487031301390908245950482) (lf 900819985864507432) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139091) (lf 105014500868134) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599029) (lf 97860561813546) (lf 16980599029) (lf 16980599029))) (node (node (lf 5301723143) (lf 112163609403464) (lf 5301723143) (lf 5301723143)) (node (lf 66524816023607) (lf 8265069185507607035956) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 1004423677276291154) (lf 1892547) (lf 1892547)) (lf 3178773)) (node (node (lf 10537361555) (lf 702640709391581200) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 16175161549) (lf 801731996492808204) (lf 16175161549) (lf 16175161549)) (lf 3277139)) (node (node (lf 319523) (lf 837755296490520604) (lf 319523) (lf 319523)) (node (lf 131405532717199) (lf 9298240000213807661152) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443547829) (lf 909818389160312868) (lf 16443547829) (lf 16443547829)) (lf 112161125957648))) (node (node (node (lf 1335443) (lf 1135014320561684532) (lf 1335443) (lf 1335443)) (node (lf 64325255864371) (lf 1135017065582231592) (lf 64325255864371) (lf 64325255864371)) (node (lf 123709890977997) (lf 1098983323579875366) (lf 123709890977997) (lf 123709890977997)) (node (lf 2105567) (lf 9003056040948131495986) (lf 2105567) (lf 2105567))) (node (node (lf 9731956873) (lf 113263389204558) (lf 9731956873) (lf 9731956873)) (node (lf 1531963) (lf 7600923349557583544374) (lf 1531963) (lf 1531963)) (node (lf 16443580645) (lf 747672307484426248) (lf 16443580645) (lf 16443580645)) (lf 3457321)) (node (node (lf 85837127663781805736280076) (lf 1008885487810969616) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1646665) (lf 9298122893429356281928) (lf 1646665) (lf 1646665)) (node (lf 7449960495) (lf 2818867220) (lf 7449960495) (lf 7449960495)) (lf 3211625)) (node (node (lf 88859811120682653817520134) (lf 9150395794262824747036) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1513271053890682896) (lf 6375637004) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 16577650871) (lf 1044932977064558628) (lf 16577650871) (lf 16577650871)) (lf 783715955829489692))) (node (node (node (lf 9597689991) (lf 864793393975787578) (lf 9597689991) (lf 9597689991)) (node (lf 64324987297813) (lf 9297996778346138517550) (lf 64324987297813) (lf 64324987297813)) (node (lf 9298167940976811278492) (lf 122607492595762) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8658067521) (lf 111056580591676) (lf 8658067521) (lf 8658067521))) (node (node (lf 1243008891726479364) (lf 1080977171206242382) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 33539064504349) (lf 9298023806540972556346) (lf 33539064504349) (lf 33539064504349)) (node (lf 15503777959) (lf 8117315064743311228936) (lf 15503777959) (lf 15503777959)) (lf 3424567)) (node (node (lf 1319067) (lf 7379562399781945344016) (lf 1319067) (lf 1319067)) (node (lf 128106595147913) (lf 981902380201885782) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105585) (lf 4026875924) (lf 2105585) (lf 2105585)) (lf 3449251)) (node (node (lf 57727112224777) (lf 918844285615931420) (lf 57727112224777) (lf 57727112224777)) (node (lf 16376365266) (lf 105015306240020) (lf 16376365266) (lf 16376365266)) (node (lf 136905641238713) (lf 945866977925742628) (lf 136905641238713) (lf 136905641238713)) (lf 1080953531236483100))) (node (node (node (lf 1138699) (lf 112163273834560) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407757334) (lf 8855301945472603127860) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1153045214564941984) (lf 14965997628) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17248821441)) (node (node (lf 12282159239) (lf 1080983768276009050) (lf 12282159239) (lf 12282159239)) (node (lf 11806208975238779568160) (lf 8855337980866691924032) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 136905372803273) (lf 2416082956) (lf 136905372803273) (lf 136905372803273)) (lf 3195205)) (node (node (lf 4362346525) (lf 1080976070419546128) (lf 4362346525) (lf 4362346525)) (node (lf 8634058124478226456770) (lf 9150593980134220103758) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2007157) (lf 108856349261844) (lf 2007157) (lf 2007157)) (lf 3506559)) (node (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 9076798001593970114710) (lf 105014500835364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 7453286337776762372134) (lf 16980599019) (lf 16980599019)) (lf 136350381572136)))) (node (node (node (node (lf 1106053) (lf 1116999921649516590) (lf 1106053) (lf 1106053)) (node (lf 102816485367955) (lf 900822184887795752) (lf 102816485367955) (lf 102816485367955)) (node (lf 138003407855819) (lf 860288695038050342) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980549853) (lf 120952453562410) (lf 16980549853) (lf 16980549853))) (node (node (lf 11745239183) (lf 963880284506996808) (lf 11745239183) (lf 11745239183)) (node (lf 66524279119913) (lf 9150548929844295155764) (lf 66524279119913) (lf 66524279119913)) (node (lf 1990851) (lf 1099000918718709842) (lf 1990851) (lf 1990851)) (lf 3490077)) (node (node (lf 12550627475) (lf 7084252365015470014480) (lf 12550627475) (lf 12550627475)) (node (lf 12027736550504451858438) (lf 1008918480139583560) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1974501) (lf 91265370996748) (lf 1974501) (lf 1974501)) (lf 3391835)) (node (node (lf 1466531) (lf 981870486713860124) (lf 1466531) (lf 1466531)) (node (lf 1071978770998018190) (lf 122604673400840) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147447) (lf 1098969576328445988) (lf 8121147447) (lf 8121147447)) (lf 963877532305375248))) (node (node (node (lf 1409359877) (lf 900827140072210486) (lf 1409359877) (lf 1409359877)) (node (lf 29140480991253) (lf 136353133035560) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733389981) (lf 122608834625578) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 1098979471933276216) (lf 2056415) (lf 2056415))) (node (node (lf 3422724115) (lf 119860458971226) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 8265042165009354391606) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274567) (lf 74772696432648) (lf 7047274567) (lf 7047274567)) (lf 3309867)) (node (node (lf 120957017759898) (lf 7084360451406527102992) (lf 120957017759898) (lf 120957017759898)) (node (lf 4899528713) (lf 9298140907827865796680) (lf 4899528713) (lf 4899528713)) (node (lf 16040943823) (lf 108856349065236) (lf 16040943823) (lf 16040943823)) (lf 3408241)) (node (node (lf 1035927981531652258) (lf 7379535384781250838556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1522266157846519826) (lf 105015708942348) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 66528306077753) (lf 990893079265738788) (lf 66528306077753) (lf 66528306077753)) (lf 837759151358033948))) (node (node (node (lf 13355835527) (lf 112163273785402) (lf 13355835527) (lf 13355835527)) (node (lf 134152768102578) (lf 8855337970971087274030) (lf 134152768102578) (lf 134152768102578)) (node (lf 778327) (lf 1044957721042681906) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 120952453791804) (lf 8657969249) (lf 8657969249))) (node (node (lf 1243022086335799300) (lf 1135020368882270286) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 68723839311925) (lf 963882482926272570) (lf 68723839311925) (lf 68723839311925)) (node (lf 62129454227497) (lf 828737104132898824) (lf 62129454227497) (lf 62129454227497)) (lf 3359035)) (node (node (lf 1826977) (lf 8855301925681393827856) (lf 1826977) (lf 1826977)) (node (lf 15570903176) (lf 1080983771027472474) (lf 15570903176) (lf 15570903176)) (node (lf 7986896979) (lf 945853783786012692) (lf 7986896979) (lf 7986896979)) (lf 3219847)) (node (node (lf 32438747488267) (lf 9150485866255372320796) (lf 32438747488267) (lf 32438747488267)) (node (lf 48934106587207) (lf 122608834625556) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153058410315284664) (lf 1044950569250865188) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1135014318951071772))) (node (node (node (lf 13624270987) (lf 963877535526600768) (lf 13624270987) (lf 13624270987)) (node (lf 100617327796375) (lf 7600959377255090946100) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 1004418178912763974) (lf 876645) (lf 876645)) (lf 3219847)) (node (node (lf 12416458889) (lf 1080987066810892384) (lf 12416458889) (lf 12416458889)) (node (lf 11806492703664705568800) (lf 963882483328925760) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1117020816129425608) (lf 108856348934156) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3162439)) (node (node (lf 6510092321) (lf 8043708236831480463376) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 8265123247394833252438) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329300533) (lf 134148203708436) (lf 68727329300533) (lf 68727329300533)) (lf 734172510832263184)) (node (node (lf 1974447) (lf 9150593952646429409308) (lf 1974447) (lf 1974447)) (node (lf 66526963769417) (lf 105015708942372) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315707) (lf 828753594928267302) (lf 16846315707) (lf 16846315707)) (lf 837765199141748782)))) (node (node (node (node (lf 1597573) (lf 864790095440904244) (lf 1597573) (lf 1597573)) (node (lf 8929061901273753084066) (lf 112163071459368) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9224371956933029609626) (lf 1004411579695415334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007711) (lf 8560118010396182773810) (lf 1007711) (lf 1007711))) (node (node (lf 11745222791) (lf 1008916280780783688) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 9150593965840568942644) (lf 12953526455) (lf 12953526455)) (node (lf 1876069) (lf 127558314950744) (lf 1876069) (lf 1876069)) (lf 3490079)) (node (node (lf 14698373275) (lf 8043483056850111528976) (lf 14698373275) (lf 14698373275)) (node (lf 118210990497927) (lf 7896134315027861192776) (lf 118210990497927) (lf 118210990497927)) (node (lf 2072805) (lf 101159096745996) (lf 2072805) (lf 2072805)) (lf 3318163)) (node (node (lf 10773348927599102173218) (lf 1134992876326158364) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 5302198289) (lf 1004411577682149384) (lf 5302198289) (lf 5302198289)) (node (lf 16712130803) (lf 127550328487972) (lf 16712130803) (lf 16712130803)) (lf 1008913528579162128))) (node (node (node (lf 2483134469) (lf 981884785264377910) (lf 2483134469) (lf 2483134469)) (node (lf 33538930286613) (lf 1135020364117164072) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101304989) (lf 860288695843356722) (lf 15101304989) (lf 15101304989)) (node (lf 2023615) (lf 1098979471933505592) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 131955086876784) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109979) (lf 1117004869988712502) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040927463) (lf 74770817515528) (lf 16040927463) (lf 16040927463)) (lf 3457327)) (node (node (lf 270359) (lf 8264952072126085890064) (lf 270359) (lf 270359)) (node (lf 729161) (lf 9150666034429723279432) (lf 729161) (lf 729161)) (node (lf 16040714415) (lf 120952453365780) (lf 16040714415) (lf 16040714415)) (lf 3539313)) (node (node (lf 31338833174565) (lf 9150422815860589019164) (lf 31338833174565) (lf 31338833174565)) (node (lf 16309215443) (lf 6376062988) (lf 16309215443) (lf 16309215443)) (node (lf 113643749955258445950943288) (lf 111055640952868) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 112161126055964))) (node (node (node (lf 1122313) (lf 1008908582051905594) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 7379517383576880857140) (lf 1499191) (lf 1499191)) (node (lf 1827031) (lf 1004411580903374904) (lf 1827031) (lf 1827031)) (node (lf 17249050865) (lf 1098999263142838332) (lf 17249050865) (lf 17249050865))) (node (node (lf 5838659591) (lf 1008923977362178134) (lf 5838659591) (lf 5838659591)) (node (lf 516155) (lf 1135019268766662714) (lf 516155) (lf 516155)) (node (lf 66527500509225) (lf 1098953083654209544) (lf 66527500509225) (lf 66527500509225)) (lf 3375425)) (node (node (lf 1237135) (lf 8265042144118633463824) (lf 1237135) (lf 1237135)) (node (lf 1486237360290619402) (lf 1117015866581385312) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846332147) (lf 101159096746004) (lf 16846332147) (lf 16846332147)) (lf 3441021)) (node (node (lf 1433647) (lf 981896879422521372) (lf 1433647) (lf 1433647)) (node (lf 48934106488855) (lf 6376062996) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056315) (lf 1098999263142838308) (lf 2056315) (lf 2056315)) (lf 105564055535656))) (node (node (node (lf 15944059559941) (lf 1008913531800387648) (lf 15944059559941) (lf 15944059559941)) (node (lf 9076653869361651925142) (lf 9150485879449511854132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13060808272824844976162) (lf 1044943972181205062) (lf 13060808272824844976162) (lf 13060808272824844976162)) (lf 3318163)) (node (node (lf 101165808402568) (lf 1135030262339436640) (lf 101165808402568) (lf 101165808402568)) (node (lf 1630403) (lf 1117004870659801152) (lf 1630403) (lf 1630403)) (node (lf 8255266891) (lf 101158828146700) (lf 8255266891) (lf 8255266891)) (lf 3195211)) (node (node (lf 15100813469) (lf 8265105194513416765456) (lf 15100813469) (lf 15100813469)) (node (lf 5302214727) (lf 8855446079352376918102) (lf 5302214727) (lf 5302214727)) (node (lf 16443662517) (lf 115454627168276) (lf 16443662517) (lf 16443662517)) (lf 878297594512916496)) (node (node (lf 1974417) (lf 9298275991627431346204) (lf 1974417) (lf 1974417)) (node (lf 1549304248956297288) (lf 122609640030244) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 9298289549712696230074) (lf 909818389160493094) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 900827139535339566)))) (node (node (node (node (lf 1597575) (lf 963877534721294388) (lf 1597575) (lf 1597575)) (node (lf 1482805) (lf 927851479636181032) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 122606687289382) (lf 53332555816989) (lf 53332555816989)) (node (lf 115457138689183988937637950) (lf 1044932977064640562) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140973581) (lf 1117002669690388552) (lf 1140973581) (lf 1140973581)) (node (lf 136902151184565) (lf 9298276004821570879540) (lf 136902151184565) (lf 136902151184565)) (node (lf 958565) (lf 1099000919389798492) (lf 958565) (lf 958565)) (lf 3309861)) (node (node (lf 51129237020685) (lf 810727101253877776) (lf 51129237020685) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 9150512912042392404040) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1957999) (lf 108856349261836) (lf 1957999) (lf 1957999)) (lf 3514795)) (node (node (lf 1368103) (lf 7379508363183486566428) (lf 1368103) (lf 1368103)) (node (lf 7584096329) (lf 1044957718224109576) (lf 7584096329) (lf 7584096329)) (node (lf 16577880279) (lf 909824986230177828) (lf 16577880279) (lf 16577880279)) (lf 1116999919636250640))) (node (node (node (lf 303109) (lf 1080971125167358006) (lf 303109) (lf 303109)) (node (lf 64325255864341) (lf 1117024657037197352) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353229) (lf 1004413779524010034) (lf 16980353229) (lf 16980353229)) (node (lf 9445859000902036996286) (lf 945864778902454332) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161436819) (lf 138552156905596) (lf 14161436819) (lf 14161436819)) (node (lf 137451705688218) (lf 918839889582620730) (lf 137451705688218) (lf 137451705688218)) (node (lf 16040911047) (lf 1098953083654012936) (lf 16040911047) (lf 16040911047)) (lf 3227955)) (node (node (lf 188431) (lf 7379517363785671557136) (lf 188431) (lf 188431)) (node (lf 5973286921) (lf 981897982155374670) (lf 5973286921) (lf 5973286921)) (node (lf 16175194345) (lf 91263491948564) (lf 16175194345) (lf 16175194345)) (lf 3252619)) (node (node (lf 57728185999399) (lf 8265006121918684200988) (lf 57728185999399) (lf 57728185999399)) (node (lf 8929206034056095482002) (lf 14965571604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 127550328635428) (lf 136905775554745) (lf 136905775554745)) (lf 981874339434151964))) (node (node (node (lf 9731907717) (lf 1135009371618508858) (lf 9731907717) (lf 9731907717)) (node (lf 65424633258007) (lf 9297996781644673400884) (lf 65424633258007) (lf 65424633258007)) (node (lf 8657838169) (lf 1044936275599810616) (lf 8657838169) (lf 8657838169)) (lf 17249018081)) (node (node (lf 1499287) (lf 1117010368419266646) (lf 1499287) (lf 1499287)) (node (lf 1564859) (lf 9298239979323086733370) (lf 1564859) (lf 1564859)) (node (lf 136905372803303) (lf 945830694444744712) (lf 136905372803303) (lf 136905372803303)) (lf 3506497)) (node (node (lf 1826959) (lf 927853683088670736) (lf 1826959) (lf 1826959)) (node (lf 129206509478091) (lf 8265105228598277226574) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577880243) (lf 101160975794196) (lf 16577880243) (lf 16577880243)) (lf 3383707)) (node (node (lf 11142328850567594852390) (lf 1135019266753396764) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1108007568553951430) (lf 127558314950676) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 909818389160345638) (lf 8389615675) (lf 8389615675)) (lf 119857706909736))) (node (node (node (lf 1171471) (lf 1116999922857476160) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 1008918478797406260) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 1004423676739420234) (lf 1876163) (lf 1876163)) (lf 3244301)) (node (node (lf 1946378251) (lf 1135039058432458864) (lf 1946378251) (lf 1946378251)) (node (lf 21743861764) (lf 8265123235300205346880) (lf 21743861764) (lf 21743861764)) (node (lf 1925323) (lf 5905874956) (lf 1925323) (lf 1925323)) (lf 3359055)) (node (node (lf 15100813457) (lf 9298140877041540218896) (lf 15100813457) (lf 15100813457)) (node (lf 43435743043599) (lf 9298167939321234718810) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641205941) (lf 91262283989028) (lf 136905641205941) (lf 136905641205941)) (lf 837759150552727568)) (node (node (lf 32439284441139) (lf 963869282075574312) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357961242) (lf 122610311200804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025499227619388) (lf 1044926379994873894) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 927848737299611694))))) (node (node (node (node (node (lf 155655) (lf 1080959579020197934) (lf 155655) (lf 155655)) (node (lf 92487031319405306755432466) (lf 112162400288808) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733439131) (lf 860285396503117862) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599005) (lf 101159096746026) (lf 16980599005) (lf 16980599005))) (node (node (lf 5301985295) (lf 927851487487967304) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136297) (lf 8855364995867386429492) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892515) (lf 1044950575089516626) (lf 1892515) (lf 1892515)) (lf 3277077)) (node (node (lf 10537361547) (lf 6641530507245635469328) (lf 10537361547) (lf 10537361547)) (node (lf 47833655336967) (lf 927853686846767176) (lf 47833655336967) (lf 47833655336967)) (node (lf 1974507) (lf 828753594659684364) (lf 1974507) (lf 1974507)) (lf 3211609)) (node (node (lf 352291) (lf 864776894657396764) (lf 352291) (lf 352291)) (node (lf 1071978770998051014) (lf 122606687084582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9298276040563618513076) (lf 91265370996772) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 112163273441296))) (node (node (node (lf 1597587) (lf 837769597188259894) (lf 1597587) (lf 1597587)) (node (lf 33538661834789) (lf 113263388508200) (lf 33538661834789) (lf 33538661834789)) (node (lf 14832853197) (lf 1099000915765919782) (lf 14832853197) (lf 14832853197)) (node (lf 2105535) (lf 101160975827000) (lf 2105535) (lf 2105535))) (node (node (lf 10805715081) (lf 113263389466702) (lf 10805715081) (lf 10805715081)) (node (lf 33539064487979) (lf 8855301946572114755638) (lf 33539064487979) (lf 33539064487979)) (node (lf 2007269) (lf 1044909887320064008) (lf 2007269) (lf 2007269)) (lf 3162411)) (node (node (lf 10738704538) (lf 1080943082922639376) (lf 10738704538) (lf 10738704538)) (node (lf 598087) (lf 8265123239698251857992) (lf 598087) (lf 598087)) (node (lf 7449731119) (lf 97859890610196) (lf 7449731119) (lf 7449731119)) (lf 3309929)) (node (node (lf 127005875364007) (lf 9297969746852769595420) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 14965571596) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1098976173398310948) (lf 2039929) (lf 2039929)) (lf 810737553593761820))) (node (node (node (lf 11208302727) (lf 878307492936286266) (lf 11208302727) (lf 11208302727)) (node (lf 93091568025198314593222676) (lf 7379562416274619760686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1826911) (lf 990896933328093234) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 990902974870536252) (lf 8658034801) (lf 8658034801))) (node (node (lf 1243022086335799314) (lf 1080977173353726030) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 68723570860085) (lf 8265042167208377647162) (lf 68723570860085) (lf 68723570860085)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473719)) (node (node (lf 1319063) (lf 918839886764048400) (lf 1319063) (lf 1319063)) (node (lf 15570903238) (lf 1008923977966157910) (lf 15570903238) (lf 15570903238)) (node (lf 1990771) (lf 127550328487956) (lf 1990771) (lf 1990771)) (lf 3473785)) (node (node (lf 57728185999369) (lf 8043681221830785957916) (lf 57728185999369) (lf 57728185999369)) (node (lf 1999058) (lf 122607492284436) (lf 1999058) (lf 1999058)) (node (lf 141303956185273) (lf 111056580591652) (lf 141303956185273) (lf 141303956185273)) (lf 1080971123422527516))) (node (node (node (lf 2885787659) (lf 927847087293972544) (lf 2885787659) (lf 2885787659)) (node (lf 101717107957927) (lf 9150449850652492824628) (lf 101717107957927) (lf 101717107957927)) (node (lf 1153045214564941984) (lf 127556167467068) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 9482761497348356702400)) (node (node (lf 14429642887) (lf 1080983770423492698) (lf 14429642887) (lf 14429642887)) (node (lf 11806492703664705601592) (lf 9150485886046581620800) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9150666052579048063176) (lf 91262015406092) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260741)) (node (node (lf 6509830173) (lf 1117004867438575632) (lf 6509830173) (lf 6509830173)) (node (lf 8043708269824413548682) (lf 9298167932724164952142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727597867123) (lf 115454224334868) (lf 68727597867123) (lf 68727597867123)) (lf 3539327)) (node (node (lf 1071961176664227982) (lf 8855419025868775440412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332287348809) (lf 122606686879780) (lf 53332287348809) (lf 53332287348809)) (node (lf 16980599003) (lf 801731999043043366) (lf 16980599003) (lf 16980599003)) (lf 138549404860456)))) (node (node (node (node (lf 1138821) (lf 1135002774548742190) (lf 1138821) (lf 1138821)) (node (lf 133603213615283) (lf 112162668757032) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675210) (lf 1004403883113906214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 127550328635434) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 13892722831) (lf 981894680869027912) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023593) (lf 8265123228703135580212) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990819) (lf 122610311200856) (lf 1990819) (lf 1990819)) (lf 3522845)) (node (node (lf 14698111123) (lf 7379400270195359711248) (lf 14698111123) (lf 14698111123)) (node (lf 118211393167559) (lf 1080976074177642568) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980517069) (lf 990883183660941324) (lf 16980517069) (lf 16980517069)) (lf 3473755)) (node (node (lf 29139809902597) (lf 1008892084880736284) (lf 29139809902597) (lf 29139809902597)) (node (lf 8781650092016033906830) (lf 122604673466376) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896951) (lf 97859890659364) (lf 7986896951) (lf 7986896951)) (lf 981874338628845584))) (node (node (node (lf 2483101701) (lf 112162401181750) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 1008919572671741992) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103053766813) (lf 122609640030250) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 891813887195267128) (lf 2056383) (lf 2056383))) (node (node (lf 5570207763) (lf 119860459233370) (lf 5570207763) (lf 5570207763)) (node (lf 67623924949035) (lf 8855337975369133785142) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047274535) (lf 1044909887320129544) (lf 7047274535) (lf 7047274535)) (lf 3326251)) (node (node (lf 14765236378) (lf 7379508356586416799760) (lf 14765236378) (lf 14765236378)) (node (lf 5973286983) (lf 8855446071655795523656) (lf 5973286983) (lf 5973286983)) (node (lf 16040943791) (lf 111055640756244) (lf 16040943791) (lf 16040943791)) (lf 3441009)) (node (node (lf 1035923583015338118) (lf 918836589034422300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1522279351986053138) (lf 14965768204) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 66528305946681) (lf 1044936275599491108) (lf 66528305946681) (lf 66528305946681)) (lf 864780749122306076))) (node (node (node (lf 11208417415) (lf 927843788759089210) (lf 11208417415) (lf 11208417415)) (node (lf 134152768102578) (lf 1008918478394753070) (lf 134152768102578) (lf 134152768102578)) (node (lf 778319) (lf 1098983324385181746) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 127550328864828) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 981902377450422358) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 1008918479200059450) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642313) (lf 8560117987306438590472) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)) (node (node (lf 1269911) (lf 9298023783451228373008) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1117012568046501978) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 97862440861716) (lf 7986896947) (lf 7986896947)) (lf 3375485)) (node (node (lf 58827831894059) (lf 9298059818845317169180) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426915254355) (lf 122609103093780) (lf 65426915254355) (lf 65426915254355)) (node (lf 1121531563521933496) (lf 127550328864804) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 95668450738216))) (node (node (node (lf 13624369291) (lf 981890282822516800) (lf 13624369291) (lf 13624369291)) (node (lf 135801968418983) (lf 7896107282434980642868) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 108858027212870) (lf 942181) (lf 942181)) (lf 3227907)) (node (node (lf 10738647176) (lf 1080987068958376032) (lf 10738647176) (lf 10738647176)) (node (lf 12953526433) (lf 981896881838440512) (lf 12953526433) (lf 12953526433)) (node (lf 1117024664621465800) (lf 115454224007180) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3211591)) (node (node (lf 1319069) (lf 8265069165716397735952) (lf 1319069) (lf 1319069)) (node (lf 14832738507) (lf 8855419057754612645974) (lf 14832738507) (lf 14832738507)) (node (lf 13724918087124272316468) (lf 108857557303316) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 878287698908119056)) (node (node (lf 16174669969) (lf 9298167905236374257692) (lf 16174669969) (lf 16174669969)) (node (lf 12691900407449987498056) (lf 12818284580) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846250203) (lf 828753596807315494) (lf 16846250203) (lf 16846250203)) (lf 864786796906020910)))) (node (node (node (node (lf 1138823) (lf 900827139937992756) (lf 1138823) (lf 1138823)) (node (lf 8929043885775664726162) (lf 1116998268757737512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9224371956382669815962) (lf 945860936248999974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007679) (lf 9002839868166017318962) (lf 1007679) (lf 1007679))) (node (node (lf 13892706439) (lf 1080973869248479267) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184567) (lf 9298167918430513791028) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 134153237332056) (lf 7852597349) (lf 7852597349)) (lf 3178789)) (node (node (lf 8043618171440365453450) (lf 8264843985735028801552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 127007083520135) (lf 8043708267617806041160) (lf 127007083520135) (lf 127007083520135)) (node (lf 1876173) (lf 101160975794188) (lf 1876173) (lf 1876173)) (lf 3375457)) (node (node (lf 10773348921001831055364) (lf 918829991964557340) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7584096335) (lf 74773166751752) (lf 7584096335) (lf 7584096335)) (node (lf 16712130791) (lf 828760191729549348) (lf 16712130791) (lf 16712130791)) (lf 1080953530431176720))) (node (node (node (lf 106501) (lf 1008906383028650038) (lf 106501) (lf 106501)) (node (lf 64325524332597) (lf 1117012562409111592) (lf 64325524332597) (lf 64325524332597)) (node (lf 139103322218701) (lf 105015306321970) (lf 139103322218701) (lf 139103322218701)) (node (lf 1958111) (lf 8560280143281303289912) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 131955087138928) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454618) (lf 8043744286519220420662) (lf 104466155454618) (lf 104466155454618)) (node (lf 16577798375) (lf 74772696563720) (lf 16577798375) (lf 16577798375)) (lf 3506479)) (node (node (lf 778273) (lf 8855247882485865283600) (lf 778273) (lf 778273)) (node (lf 860233) (lf 9298239987019668127816) (lf 860233) (lf 860233)) (node (lf 8855513644349823500462) (lf 127550328438804) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3277173)) (node (node (lf 22542605918217) (lf 9297996768450533867548) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 122610311200780) (lf 14430134419) (lf 14430134419)) (node (lf 113643749955258445950812216) (lf 115454224334884) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 112163273539612))) (node (node (node (lf 40134926016521) (lf 1008913531397734458) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772796967) (lf 7084387492795500675124) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 1004418177973239864) (lf 1827023) (lf 1827023)) (node (lf 17249050849) (lf 1099005860212703292) (lf 17249050849) (lf 17249050849))) (node (node (lf 5838921751) (lf 1080981569252753494) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 8043744288718243676218) (lf 516151) (lf 516151)) (node (lf 108807751488355205487820872) (lf 891787498916200456) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408193)) (node (node (lf 1564823) (lf 8855337954478412857360) (lf 1564823) (lf 1564823)) (node (lf 1486246156383641610) (lf 1135030265090900064) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 16443662547) (lf 891813885987192852) (lf 16443662547) (lf 16443662547)) (lf 3506557)) (node (node (lf 25841409253391) (lf 1008918477186793500) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426915254295) (lf 14965997588) (lf 65426915254295) (lf 65426915254295)) (node (lf 8389615731) (lf 1099005860212703268) (lf 8389615731) (lf 8389615731)) (lf 109964249595944))) (node (node (node (lf 9887580933094851559428) (lf 1080969474624847936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 9298059832039456702516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892581) (lf 1044957722384859206) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 12349341832) (lf 1135030264486920288) (lf 12349341832) (lf 12349341832)) (node (lf 1663171) (lf 1135019269169315904) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 4026826764) (lf 7181262891) (lf 7181262891)) (lf 3244363)) (node (node (lf 1319057) (lf 8855401004873196158992) (lf 1319057) (lf 1319057)) (node (lf 7449731147) (lf 9150666042126304673878) (lf 7449731147) (lf 7449731147)) (node (lf 16980582645) (lf 120952453791764) (lf 16980582645) (lf 16980582645)) (lf 810737552788455440)) (node (node (lf 16174817425) (lf 819754091852234792) (lf 16174817425) (lf 16174817425)) (node (lf 1794139) (lf 12818513956) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 945847186716327974) (lf 2072701) (lf 2072701)) (lf 112161864310830)))) (node (node (node (node (lf 1204363) (lf 1008905283517022260) (lf 1204363) (lf 1204363)) (node (lf 33538930286643) (lf 1008916274136809512) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725718605853) (lf 1004423674323501094) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105595) (lf 1098976173398392882) (lf 2105595) (lf 2105595))) (node (node (lf 1140957193) (lf 1117002671837872200) (lf 1140957193) (lf 1140957193)) (node (lf 16711622837) (lf 9297996782744185028662) (lf 16711622837) (lf 16711622837)) (node (lf 7852564517) (lf 1099005867393450088) (lf 7852564517) (lf 7852564517)) (lf 3326245)) (node (node (lf 51131384569877) (lf 900799095143464976) (lf 51131384569877) (lf 51131384569877)) (node (lf 8486430125394151096454) (lf 8043744296414825070664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211047) (lf 115454224334860) (lf 7584211047) (lf 7584211047)) (lf 3228003)) (node (node (lf 30239724216359) (lf 918833290499489820) (lf 30239724216359) (lf 30239724216359)) (node (lf 6510157841) (lf 12817956876) (lf 6510157841) (lf 6510157841)) (node (lf 16577880247) (lf 945853783786012708) (lf 16577880247) (lf 16577880247)) (lf 1134996725959720976))) (node (node (node (lf 1114245) (lf 1116992774085738550) (lf 1114245) (lf 1114245)) (node (lf 33538661720085) (lf 1135043453861691432) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832738461) (lf 945860937054306354) (lf 14832738461) (lf 14832738461)) (node (lf 8658067577) (lf 990900775847247932) (lf 8658067577) (lf 8658067577))) (node (node (lf 945853788618670227) (lf 963883583041880142) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738222026805) (lf 8265006138411358617658) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040911015) (lf 6789149491433807593480) (lf 16040911015) (lf 16040911015)) (lf 3277107)) (node (node (lf 778263) (lf 7084387473004291375120) (lf 778263) (lf 778263)) (node (lf 7047028745) (lf 1008919579919646798) (lf 7047028745) (lf 7047028745)) (node (lf 1974511) (lf 91265370996756) (lf 1974511) (lf 1974511)) (lf 3375481)) (node (node (lf 57727112241161) (lf 8855301932278463594524) (lf 57727112241161) (lf 57727112241161)) (node (lf 16443482323) (lf 105014500835348) (lf 16443482323) (lf 16443482323)) (node (lf 136905775456441) (lf 134148203708452) (lf 136905775456441) (lf 136905775456441)) (lf 981891931620196380))) (node (node (node (lf 13490004101) (lf 900825489529700416) (lf 13490004101) (lf 13490004101)) (node (lf 93694038668630720082395158) (lf 7379562419573154644020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 106390194929471084095537184) (lf 122608834625596) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 17249018049)) (node (node (lf 1761431) (lf 1135024766928781398) (lf 1761431) (lf 1761431)) (node (lf 1564855) (lf 9298276008120105762874) (lf 1564855) (lf 1564855)) (node (lf 136904835915977) (lf 1044909887320686600) (lf 136904835915977) (lf 136904835915977)) (lf 3522881)) (node (node (lf 8191210140627507527822) (lf 963882480107700240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 120410282221707) (lf 8855401038958056620110) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846315731) (lf 990893079265738772) (lf 16846315731) (lf 16846315731)) (lf 3408255)) (node (node (lf 11142328850567594852366) (lf 8265069172313467502620) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999917328870719638) (lf 134153237331988) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332443) (lf 990883183660974118) (lf 8255332443) (lf 8255332443)) (lf 123156241842216))) (node (node (node (lf 3154255887) (lf 1135012670153392192) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813353) (lf 1080976072835465268) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876131) (lf 1044957722653294666) (lf 1876131) (lf 1876131)) (lf 3293453)) (node (node (lf 3959660571) (lf 1135039060579942512) (lf 3959660571) (lf 3959660571)) (node (lf 178127595175940) (lf 8855446067257749012544) (lf 178127595175940) (lf 178127595175940)) (node (lf 16040943819) (lf 120952453365772) (lf 16040943819) (lf 16040943819)) (lf 3490127)) (node (node (lf 15101075617) (lf 8855446040869469945872) (lf 15101075617) (lf 15101075617)) (node (lf 100949364644899552838074382) (lf 9150666044325327929434) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16712114357) (lf 801731996492808228) (lf 16712114357) (lf 16712114357)) (lf 864780748316999696)) (node (node (lf 32439284424723) (lf 1008905279020367912) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 127556167467044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 1098969576328626214) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963865988708352046))))))
set_option maxRecDepth 524288 in
private def p21610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19dc00546738ce6002a337c66f001519a6334800a85630b5415842b385aa0aca200c44b08010ff622583fc86ff113c1bf445f8892117a789c16d1e2517a616e85e888d3114423442f385b60bca775c18b1dd53b3e22a8ece9dcf0b747734ec98536153a748c6511d2106a627b8ec8812b02540d44ead8ac63ab2746c2d51d191c1616e870483cf0b840f3438f88ae0e3a207c453081d0db617b836c86cf0bdc1b3436585ee0d921c4c45707110e1e22b8386871b115c1c6427385be09ca13bc2df04ed09e616f827885730b7415c42b785ba0ada0d8c18b036106b60c581ac8367062c0d94213831a084a10bc18d042d0ef617c83bc8357062c0d5432185ea0c821f2c45507c90f8e22a83e287c311541f0427185be09c213ac2df04e9086e0c6821a842b063410a4219831a0862191c2f506450c7e17a831e86370bd418d431d85ea0c721b4c2f706d10dae17b836a87bb11541ee43df88aa0f7a504c5291411105e22984168827114c209441188a6104220ac453082938e617b8e3888c71144231446188a21182233c45108cd3c5617a8f1a9deb0a6478a449189223bd2736c4551cd904c60c681309cf30b7c73c4f2981ba03ba0d7c4c5035d1a4e34981429e4f02bc7814f25894a13a4791c4830b0d1a8e3a286a29df3037c77c80ee8d8b1d143624f218212049a39cc56f06021ba439c4f1f815a3c0a78ec04700a60d2a78dc053098a0c8a78cc095012200a278bc485003a3a8a78ac2df0b36037413a4f138892194422f446588661192788c0df1df53c3e0b282c11e1b03fc0914f0b822602240af468f8dc21a3a2f4c5e905713c2625d84ec9a1b34fc6fc811b1a193c1e16f80dd04e11d0e3a287429e0b12ec2744f0380760324780cebf06013bfe17c83c69dfb041c0934efb88aa168418983e29df311545548eeb0b420f8a77bc17b01e13bd6242801d03613bce228817b0cae119215dc2dd05751abe36986ae9de33ba47754eef843600a4776c11105793bae02381b09dd3130c25f863c840b06241024ee78bd20aea569caf513b60b0456942f38cb20bca772c17701e919e606e82768a9f0b6c0bc82f2896301fc0f041a58962153c12d8475034a19e439142bd85ba0af2771c2dd0bd20af2770c63f0ad617fa76fc49909b53b76299852f09253b6e1e683f29db3061c03381d288d319842344ed7867e12641804ed58d4e19ea769c6290c3e1742768c6410bfd3b3e06f83e09ccb13dc7328ec89d9b05140a780ee9d970b742aa855905713b260c3806b03a53b1e2ab83c28dd31c543744ec5828a053c07a4ec3815e00e41228e6f1d83399c06446898e2a1a22744c18d01b602d40d88483042d39ce08e8e731d123afe375868b8da61a2a75ec481090617d2554c4c5155118be25184bb0bc506a6317862b0352079a75dc2db0cca05fc1794eb98a460b6403f81de8e5b1d443a9872c9d6f19141744eb58d4e1a5a759c2f508ae11541914eaf8cca3aba2dfc5bf0b8e18f2036c1e700da02641b44eb1873601e235dc74b0d753abe228817f08d103de0bb808f015103ce079814701ed3ab605e83bc84c70b5c1314e9185a63a42755c03105fd3aa617a804d01320c8a0d7c18b00a607940d74ea787460e5c4ae4ea58daa1ac63ae86b08bcb052c0ad80a8827b163409e45e38bca178c2494ea3831606ba554c18b15513a8616d82f29d3f12942bb84e89d3b12942e284e89d3704041ff4e998a46067c0f0438b88ae02641c54e978a02124a74ac6dd0e371c7438d4e9385ae0a0c748c16d05d904f616b819f0a46078409e82649d1f03740bc829501e93a362f0810305613a2e22982dd0be618f2098c563017a085a097c12f028a04c2744c231015a032a740c49b033139f62598043061919d67408e33094a39f468b45d38d3a19d437483008b9f174c31085ce9d0b07140cb409f813e01e2740c4a71c6a36ac7428e80832b060c0ca4e87830600d40cd4e85848a3572740ce810d3a19d43748dab007a1254741c33706013a066d5803d030612540cd4e7f830609040cd4e7d9b5600d471a81831cfa39bc6ae4e7d892a39ee34e86750dd20c0a73cc5a501d209d273bc3371c6539d601b83028de71bcc3a586e29ce71274738c03b060539be24f8245033539b62d280e907c139ae0b3814308be1a443ae87169cd3032c733c69b0d0f1ca434345c182861c343a986928b7716ec2e0863c8e4b114423447058be20ae21c5c53507151bd622b8535071d1a8622b838a8cf319e435046ed8e961bca335c66b0dd91a9e3a586a68ddf1bbc37a46718ce21c12336c66d0e491afe33886be8ddf19b43774e6586ae1ab437cc6750df11af635e86a98e7a1aa2073c0e301ce00a2731c0db01b200a2554c05303612826229835b071505060a0813b0bba0acc3008a038d9a1d743a742eb85a60baa13fc27f051609f41448a0884ff280c554827f142d280e140828d140539760a3814f025938e6083810b06d5385e71c82411b59065e0c18196844b385c110ce5d044a36fc1108e1e9c2f385c11b821f0466369a730c6270c3e042415d4225844a08ec6cc4e5f87f222ba72ece5d1c2f385c11582411b2d385e6d882271c2d39766d48e13045e38b2650cb0d07462542016c39d07262cfa015c02d194200ac0178ce4994300b46548035194100b601680330072328a72dc16d05d1) (ReplayFast.packedGroup 6 0x3f067e08c07177e08b45f24fc185ba0b7c7e04fc382ae052c0774c21984217146124fc1842a15645df8c25048a2f927dfc2df05c23ef602381aa9f770b343a84fb985aa177438f4a599f72297c1618a589f730b1c1668aba96370b0c06b859303fa09f413187510d861b524aac6df0ebd254e58d895316320e6c4aa495387460e5c4a94b1b92ae2c6c1cc8b2e9f6f267453b82c914b13ed601e82fb1eca065a2aec5610ab93ece2ee86009f6315cc2c08edc9f5f05243504fad829e105a7d5c0df01dd3ea60b8812c9f4f0cec76f408b8cba1732044c089011600a278dc4350cba3c6a7d2c05d00b200a27d1c0ff0bba0ac27d0c5a304f10c5e18b84df068d3e7e32e87249f3b10840924b6989420c02544c2c915112c765b4839d072e2c727cdc58d04c9041607483e48177041409340b7817602dc0af4f99877611127cbc3b307b93cee0b78f3b01dd2da659a839116d13e5629a809907193c2e06b8f0a8d9f0e8c59842b385661b3c36b4f2f82da3cba278c96716aa0e8c5ac44ef89de11dc2784f9381ae164c0a186c904c53e461d983e09f1f129c2c34f8d87760f0a7c5c5db0c013e260ce81fb04f13d7606b8f5c9f0f1b347464f8581d20f8a7bac0df07c53d7622682d50b2607f413186cb0ebd3d6e1d9862908253d2617c82f708213cee21f8e5c9e17164c1314a9986b62a6254ec10f02bd2a6630f8623082a2a560a886a095231a3c0924a8981fe17747ae81249503037c73f4a7582a21052533c03705fe01e4521c6810dd5282633686e482ff05fc0978a81087e05fa21bc2dd1ee905fe21b8a0902fe3d2454a417f950205fc28c8a9c934b0e9c1e1417f950210dc0bf8a89072e3c2a0bfc9a502fe299c0b2843b0dba1b4c2108a091eb60dc2504ca81087a2a044d2817f14ce059454e843b0dae1cdc36e86d30c8a0b3c20c8427152204042ed85ff07fa24e62b283a7078d10de50484371272290c1d18ef3152910de5048939150210dc54a83a314873cec54c4a09953a2a0449c8a7514122a545218a990cc2118275cc35b08c611840a2861f0829290e1cd8a8914ea2694521841f15222a361ad837094870e6c5448a75134a05fc533816508761b5435886dd0da619141678f5b0716391c5218eb91ede17743ae4a7594122a542188a80941326940bf8a6702ca10ec36e86d30e360b4c22483a3073e0e642108f13153229d45448a81141214a47ad807d070e0c3c5468f831522109c1b84f838da604042ed814307a20ff20bfc1f102fe24e279dc50f150105fe0bf81f3153105fe1d18a95150205fc3328f3a9f0303740784f2b8cae3caa7bfc30f068d3df60848f7b82de049a0bac65702e93dce07f8f72820f041408380289ee70b247b94f79821604b27bbc59d0c793dd62f682bb0abb157431e46f98df21a422f8c5f1057911960bf865708c910ee167843a9ee717741594f718c8a3dbe1758f6d8c023dae39b86d69ed30ecc7674f678cae10dc7964f658d3e1baa7b1c5f3082d3d8628684929ebf037413a4f5d8c021a3e34787588207040c1ff4f5b869e0d6c3a28a909eb3011c751443b8c8a0baa0bac1750876119a7abc17b08c93d563308f389ea719847394f51821610527a7c4c5064110e621c817508c53d360a880a89e9710c47a4c17d08c53d1e080841f1e8b176c1ff4f438832118a7a0c175086a118a79fc06101ed3cf60b781288283177430081410e9e1ac40ef4f3b8862119a79cc43108c13cde31883e29e6b0594799c64f05d53cc60be87249e5f194417547358dbe1cd2796c17d08cd3cae0be84649e3705d42334f0b83ea2a6277cc52703c13bc625d8eea9ddf176c1fe40f582aa03d2739c17b0e4928262948a091ce61a82357c6e90d211a5635786949daf19cc3484ec389723ade25184e89d37050c3914e93893a1ce2744c4a31e093a0620c83c89cff0c3c1f14e7395220d3c3a2c5db0e8939be321842108bd39ae05e8563043139960c68eee9cb71124735476783163be233cc2df0cf106960c281a48ecb062c778406d85ee01b209ec2870279119622884648ec7114c785476180623b5a3aec06b1cc912c616c84b08ea70374744462f831618ba3a8c2d31d6d1d360c18ec28e9700ec739474588963a6a39ec0391cdd1cce24f8e7e8e3b060c74047158ca23a4a100c1890401064e0c1819285db0b4c17641df85b2077a0e9c18703a507460c381d084cb0b5c13241e185b20782130c2d704c1097e16b825e83bb0b640ee4199830606620cdc1830335081e0c4820684070624101471185a6396a174c2d305d10b9e16982e685cb0b4c17246e180760bf21ffc44b07fd1b7e37086de8d971b8436546b98dc21ae20a1c71d02851a3638e868c8dff1c7437f46d38e3a1c42341c71d0d05002e369800a8d3f1b4c34f46818da61a02339c7150ce519fe38a867e8e631ccc39846b58e661ad2352c7330d491b063a286c08e6f1d4c3a8470d8ea61c32367c7530d9d1c7e3ae871e8cef1d7433b470b8eba1c2a37ec75d0df91b363ae86cc8d871d7436147298e521cda384c7290e111bde39e86f68cfb1cf433e47078e9a1c1a380c74d0e0119a63a586688e071d2c381461d8ec618723afc7670c391d6e3af861c8e471d9430e47218ec2187238fc75b0c3911d638f84748d2b1c8c23a46918e4211d20a1c695028519de34881428017)) (q (ReplayFast.packedGroup 6 0x327e60a8739808e11ba235c5ab08d611c439c4c4d895a12bc235845508a6327c5ca8557189a0ef419d80ab1e05327e235833b1e4e313239cc03d0e71326e0ac814d01e1315661d8f1518152e5622a845718323c546364b9188aa115c5ca8f151721303e22a845718aa3c546074bb188aa115c5d84bc388aa115c5e14c9588aa115c7344ba1992a2e825c0cb8113e5325626c8bbc99130cec5048fa6973b1a047e44b81970210745c244d9806a021424d84d90dd63a0a26cc45309b2115c27e836d00ca1a1c01a868100f62e745ec4c7f84822d7a63bc37506cd2826504830098d3126c7424bcf89323a0a5e1c4af095a2e3e5f38f1517e51ce619d87388cdb05b432882ed1d2a3c4a26cc085179e01a426c8499006e0cac17f86e30dda0dd45e144d9979e00dc042849906062f345c7845708aa3c545e086e50cda1bac34086e30dda01a46268c6909b23ac45e1c35709ee2f0a634c1b917792e3e22a8457064a0cfc18e8049171d313622a8457095e12b45e08f1517992f7622a8457183a3c546384bb988aa115c6138f1518f12e760908bca96bf126c74349a583723b7a3a5c12100f51d0e375868100f51a1e1b78ec08d0b1d0c3904367808612cc185433d8aa20eba183c0491d6502165dc833d006e0d9c63f874b193601a45af845508a6269464482f91d5a31345ee8c95031202b408e80c50d0a1a1c33486e705fa02141838c76934b26943a5cbdd00662d7c1df8c89192a02bc1e68c77010a0bf4375868b018a046c634433d97ba327c22a8453093a32541e38eff066a3ab419e8fe11e050d9e5ce8c8906ce1d2c5ee436788aa114c22b836706ca007c24483bc8e972ee422a845305ee2e746448ead189a115c27e836f06da326c00f874b077a155c64f4b9d97722e745ee4fe58ab208625cec0af00663b041b78c9b023a031434386e705fa0c941938fe518ed0cf622a84531d5a31341188bdc810b115422b8325067a0c740248b9c8103020404286689fcf11542298f2c9fcb1154229845706360c74240801706d93f8e2c1860e9fc302b46264fdf9d7e03127b7c3f10e0f1c1c3724b5f82ba144c0ae81f50cf925ae0ac814d01dd19f622a895f08aa115c33e8399167519f62288455168d057633e845508ae2d7c2288b7502ba0e644bb415d88ae11545af845116ea05740a6839101520184591467d92d63f7a337c0790cfa19ba4b5c15d08aa053422b839707460e7458a8f6f12d53f7e0ae845108aa053422b8b5d16ea0e4c1cd8b2112ea3dbe03080a89e9f193c1734f4d82da19442ed841b059a3eec627cf6b0bfd2ebe39386e905f52e365d08bb900762e3424c83010dd61a7c5d78ba7047e313a796c2f91d592ec65d88f1517513b0622984571cf713f41b24b8d88aa115c192833f06562e345d88e6980920c72301c6430c0532462f981150579311e32285db1edd30fe0298f4e97cb196c2e844db867612642d981bd09b52f7e0a28f4c97931974796456f892e15ba5e2c4bb08dd2e8e25c831e8d7f179c207469b847e046c734819a88df099c0d8432384ce085a082c5a50209080618d832300920d320cac111056d064e0598227040e2f940cd4001800211bc0ca86970d4e1aec10040018406000435f869b03251aae01c82a7015a074c35586a70d7e1a5c103846f03350806101820108e600240e94689974606145ef8bc50d12089c1168bc8986f0cd419b8c908d1300f4250819b0d3a1ba41808689178a30dc19a8bd2986f02b40644bc5894200f45e28c37047e066c34e8689019a047c62383bf1faa30fa5efcbdf1775322e2508c4f807a066a5efcbdf178a09146274be58d761a5a5efc22f045a2f7a5ddc4a1007a2f925d6c6df0e912e7e32582ec8d5f12bc3574185974612840c24199807a39ec0cc4185973e2eb40c24bb38156322a5d6ca51007a06d411c81990d3a1a246068fd5176506165cf8a51007a30340c28bb3175a3f7c5dd82451d821cf27efc2dd05be156412482149d8302bc7604fdd83ea13aa7edce7b032d3f6617082db03f11bbe37783568bcb0b8416d85e503f13f5e08d89a69fab02bc0644c8b815e0b7416f8c0d04361564645469589ee1a540d44fd3893212845ff4fc38902146a528cfc314a1309601e8c249f873efc7e14fd18912161a7e7c6690cf601da2e9c03d0ba53f2e16e82df05c23f2c0d545d38ba606627e5c0190436120c0d64fc980ce01e27e0c4f706ad1bc624b82311f8119c633886f09f8b113c04381429f83152c2b74c1b898a014c0d94be586063f2c3754a5197ca294410e84a1007a066c34e86e905fe0cd460d4e678d3a19fc03d4c258ba6066a60bc0490641304603584f706b115be2d5856e981b0b7416f80bd0ac6086a603c4fd0a350006000800303a61af41034a5d858229724d3c06700f51a6633e869893370cf418049999336266416189a6980b00e40648e6703312da601e8b68977f154405983ae94a30b7416f8be514a2301c10a81310ab2305c5df874d184929465f28fc5181a304416f82dd14a20a9c6024c219f8e0a8a606cc0d17ca3f247e0849b093e30827e0cbbf1f9e2f9401c8fc101921a1c34d819a9f9f0b7416f80ab015a084c6034fcd893e152c39dc56f0e763f2e34f819a9f93055c0a580f0981b3f0416f82db02fe0a8c6068285050e27e27e3c6270c6a17227e2c22d177d) (q (ReplayFast.packedGroup 6 0x3e7244fc89f1fc33f847f483e91119227e44f88f29fd30fb47f0489f91ba0f9c44f4fe191aa0fac44a44ff89fe0da27e2c8610f660b2c40b4a27944e2482491c9250722248a607cbdd181d2dde7e28b7707ce2cd27e2c3ed07d22c8a7dfc3e901ae396a7d3c14f04e93e8e1e183c90aae161a7cece87078d3e4e0748e8704f13b9e0a28ee69407280c7d94f85819e09e2347c5db083e04043474e5b883a040472d4f51883e2bba789c201068d3c0e25a84ea9dbf120c24485368d1f048c3478ee08c1f160c30740e584ea09cc0728ea29db70ed41f04ec987720d6c2074ec18212082415d4eb9887e04ba759cfb90bba0b243a785fe9d630c3c71243af8a620eba756c565078d3a662498e9585f20bd41ee4e87831a0be42b184929d070ed47674e25876a0f726d0c3b51cd935ee20b814f07c9353e34781229a6f10bc7a84cd981d209e2513c459144d320e31186310b9114b62968c8319b2375a699c7370c05336611882451b491c4621082cf0e21183e220860e993f053c13c4c898e6e1d02641c52d1a6d0996362826498d303a413b4c5f828e0f8a62bc16518ab0b3c3a84c458e1a1b5a548c10115223e2a61cca87126e0e645494c2d924e248c611c3971249307e15084ee983b39ac13c405380a63a8a60ac2e918272eb42dc4c0f81d60f8a388cf131d2a1c42605c0b707792e8e1a2804917450196032807897bb012418f41938aa2064a355c2290d552f0e2268f928b5305a42d44bb980ce1d2a5d8c1671f392eae1498f808ecb3efc3b2406d85c201b24b8c4b512e11c061cf870089b712bc26d4ba985b23f125cac2d91d312e461648fa2971f10c4231443b82ca10ea39ec1830e791c463288710971319647644007800e308a5c3cb871712217416087ca97130b0c16787ac970f211443f82c90f5d289e51383991451266e24e899a96c7100c1b54a9d8b4a3e124bfc4b5096e18f2131c58d04c5254e4ae895292df0ce41938cd692bb25744b7839507422d8a4b7c95d12de0e4c4bf497189f2128c249495d873e0e741c88970911312f418f4763809a057a3b0c76112c60e5459f4761873e0e444ae471d8e3a0e7c1ce89648e3b258c1d08b528e030e8c58746e58dca353c1138d328dcb08fc1148da08b530b9475284b0895b0ce4256452d8a5a38941228d508a5b08bc1168d7a895b0cdc1938cd8800311ac5288c5b1866312c1538257000111ae52881b9036a316a1d7c52d09250e962128eb886f718ac350433d8ca61722186c1770ec63e942298a9c861305cc750430782ce048a182c45108a62c9c4e3842116590316122823117d503062648ba109320c1c195800700760c04375868b0d3e25ac0628fe70ab20c1405580af0ec22fd4060871d0386315c1338249042d0c1624c80071e0608740ac814d09590316183830509922e1c1a3832b093200ec18086e70e121bac34586e306123c0c19e8309060e060c11680c4861302ac3788888818b2e24381866b08d611542238453018a0e9462083cd1db60c2418683f1163e0ebc2d4837a874b0efc624811d17550cf6183830509922e1c1a3800712d6011c195849900760c0437287010dce1c24371870308a22fac056833d077e1bc45fe801108b6018c1fa8a1f013613441d24b8789320c1c1958b87188a02b4781822d17f52e1e183832b09323f9c6418bfb015e3c0c11f8c64895b12b4078433d845a2fd41e6833c911302bc0568c408ec30334062821d015602b43788c4117ea156410b823904ce315a30bc3fd0c2e19da39cc29501e11bc622a84530d37155c1de45df8ab2161a2d8cebf019515365fe811f17e10eb61d68beb047e30e21d6c22d04522fc2003cc1d09922e8439c84990de20c1c1998b8708d6114422a844708ae0c0437186eb0dce19ac381868b0e521c240038c1f0ec21a6c60c83cd075e0eb44448b1516420c342a6837b8bbe02040208333018a3b6c2d8810102ce050c1bd87228d37115422982f91d5a0efc34d476188aa114c05780ad18323cb460540078e720c1c199849906021bac34586e30cd61bc4235845108aa114c3b08b1f16420c3420e800701891d8639c83070666126418086eb0d16115422983cd18320be47568c0b015a2ea408e80c48e7300f45f346f1860e0c145e1469b98161bc461344ad8c5a054c023826708de120c15e8214860f0c1c22a8457171d0c1e1838b91005f00bc3b084ad0dd5136613382a2895b1a7c6344307895a317c2568bb117e60c1c24184c90936136439c803980721a6a39cc45508a602ac05783bd172912b622a84571e2a2f9c22a84c917423254192849900760c04375868b060e12142418453095a3ab41de8c55015608b406444ad89922e845ca80af08ae115478a849900762ec434d8c12860f0c1c5f984ad18aa1ce4607846b0936070c01e8bdd0b6632220ccc49b033112b61838c15008e056431981fb095a09d40d844ad860e30547758f5917e612b424d822d03aa30546168bb10072019c0cd86970d4e1aec0e8847317712f0e2648346895b13245d0446b899212a425784ad1d062e44183846b17411ce61838c9e88d712bc2568e83172211ac2548c15178608b411c8c550e72303a742c3bd078d3a0e02a896a98ab115422b8c5488d712b4257846b17b9313600c81b0977309541338c3b015a0812235c4ad095e31345dc846b1785) (ReplayFast.packedGroup 6 0x29d61c383890c5629d2208c40f082218ac54a4d7b822a3d8a649c427168d31fe6bd838698eb17ac2f7849298c714a43504c01864e31d25f0c08f07192ed62268449168d2e96318838107c90cc6198834118dd1c26227844b061e0ecc59e43ef866e0fbc01e803717490fbe5f0849707de0bfc375869f0e122ed25fcc53f0c791256227844b089a11245b6830f16c10fc6211904a86072f841f8849506060fbc5da849506060fbc01b82ff0dd61a7c384cbf918fe318a1f7c44d089216ac17d870707dd0fc65f08303094630046498b690dce1c24226844907e130062518c0099330cdc5eac33519250c0e24a833517f200f418186eb0d3e1cf45ea4be1993241545f0844d08923dbc3705059871a2d6a82bc5991d9d415619a8c98a0a71544102505180b23b92827c3a307362a127facff5161a0e64583504d85be166c31e4f618a0e3d827d7cfaf08c5412e0bd846289c3138426e8492a09316841f15047890211e4276473b893e1cea822c55f0ab618f2821c59d0c7a157c1f24c8999123b82820c5550aa618f2764c5eb1d913be60438ef8a0230b3c808503f8946139a81ec5970b2a124a7fbc5091fed40ee14f84eea0730a6433c50378b3240d61878e7f02aa0e322f1c4df09c6178a819c30f1f290086010836aa06316641f14f5d84fa3d72817c65d08c140b627e836ca057130431e502992fe139a811ca59204514b6268852ca04f05a458d5025899e280234dc18b03cd006e009801b00c50c761e4869b07850136026831ca0472ba415f8acaa043156410d501f80c60114024838ca03301240314c1398260bb280bc50106c90c2614d8308983b187c31485cc81d303a454e8e6d00a63072803c17905e53f0606e8278980b030404240cd82f63e7a063c4a1015e3012001c0cd0006031a7cec4b9068a13aa6d6c4a3090213ec2df84e8930b0b0c4c24a1985ea36b2505c98714320b245054abf858627ca4d8c9b1157d3e4e5bc8b85083e27aa55acb3315c60b3c4e445378a6e2ad276dc59d1db538962ce8e24933700c44cd4f838cba3cc269bc5e71a6d3a0e2ce8e8298d316946344053898a014a688c44b1f05110e221812e956b160c1294a07940e2ad46888af4956b0a0c1478ab49a230a1c5514ab19a222ac4143828f15412ac6558828315cd3a8e29e901e9c6f2cbc594841d139537c66f881c3037a361a6f8cdcf036a38026d6c4bd092534360de81c31b112b466f88e37037236b229bc1f50a6d283e0e488898d461b62307c60f131518de5798ad105822762307ca0f0582285229bc5370a62145427c860f04923e72307c58304a115e67c98e6c8a6f183c3118f310c6e18c4803901f0af232fc4448f75113e03ac65f863111123dd431c80a503d614dc186858315bf0f1c79682508c6f146431186371e6200b67e0802d07222d0231bc6231e620a4c8038519203e09ec3158cbf0c4618dc3b281f10c6215e428e901903d6405c7518a4b161a343456f819f155d405619b8e4e95bf05b456f48898092222256fcadf20171344680500780c232fa6fcce4f1bf206e46dc4fc1805a2d4a720c327066e39027b2c0471d253a8e80a89c48ba712842e94df39cae37fc0dc8dbe997f05dc80380ee997332e465f81c5036e380a25fc4bf03593406680900c9b0313446bc4d119426288c1428a04940f28b450a8285140d340639a900899c3402c5874cc580d63f0265cccc5197206e46704ca79a0206dc6884ca5994a06e46534cc79a0206fc6784cbf9ba606fc6c44cbb893a375a659cc8b1eca2da20ddc1bb197e32ec65881bd196532fe65f81c3036a331a65fccbf199d06ee6c081c7037607046c54d819be636040df8dae9be707140db8df29d2712fc7514cbf837232fa669c0311d2533068108cd3196a06e46605021a04236f40df8d82a04306dc0e28dfc8de71bcc1ab501f896a407625184ea9bdf33346d581b71bdd406e458839d116940665108a1d072e287a2bcc57906792d6626a84d316b137866f081bf038a35f26f0cd95036e378280bcaf315e20e74570501593b20e4c4e850138bc20ffa808c101083a0c1a807c375110d403632782ec9f6b12847da500b872e2c1a307c62b0c46183a804c64f0a753cce327853b0e6a3cca803c14702aa02a2802c4cf0a752b6e17a834893632b6c16182cf13612b6e56d82c113dd400e05e83c69a9f177407f8d4e9f23176c080841f07f9353e6a78600963b3e442224adf963a2e0c5b2839316610eee08783ba936b2b7c16182cf13692b7e4fa82c115bd400625385de9d333a0c74c494f9216253a158c14f02aa01c4731413984c604e41584fff82163cf27fec6d70e6e3eca49fc94f05a224b2485c90b121a0b2449f4a0394063dca4e1c2c5058e270a7fdc6b50d8d1a3e168868e9ea33d4457b490b85860b3c4854ff989f2146a709cd551c2608b46d44ff78a2a124a7fac76112a13e9e1048fa70575317e62f872492770e8c579490792760b3416789069277246c165893a9fe705142334e85884e3a12758c6311d620eba4d6c2c7135935ee31586311af514de243848b0a6d3fc632582e8957f26f455f82c916011c4638889dd1fdf0b0c4d747118e220b0456a4fed858626b21ddc3bb082d3fae2ac8216982b023c1c44b038c963052560c4bd063526fe58189bf05922b024dbc2bf05960b344db4fe98ab2)))) (q (q (ReplayFast.packedGroup 6 0x112c32e866116fe0ee459583a1169e3d2c4bd433186060dec33286570cba0cc40a585590c42159430a844b026e1844226838116e62bec5b8904b08320f6c1c2827b050a3d7c55b43db8896113416782c313c6398456b43858bfe3dac7f843818606052c2ab86211d9d0dee198814b0aae0c0c310844b089a11247678b6c8663052c2ab83030c46187c198835b06f6104c0a2814f08c611342248edb168d0dee181861f0c46052c2ab833106b6108c7418bb486630e1c58b86a08607052c7398a750606155c2a9833107020dec1f043818296155c2238961082d0cc60a583030aae29d4223841707020f72181c385066229d4739814b08920c0c25283e51efe109c586430394ea0e141ed83311ce6111c2248303084e22c21edc2f905ee0bd463f4303875e0c0c74b8c7509260d84350815b07b618f21c2c33114ea39cc0a5844b088e112447188e1077e0f741878319164e32641f283af09260e142cc9046870b0f840aa81570d42140431e433194ea39cc0a5844b088e11241c288e311c2100c198830f06320e0459384171d620f961f2814a866329d40a583310aae0f72198ce7314ea0e1422584490662100c47088e3075e0e340aa8b4b06ba31ba198c14b089611242528331068e2c9a201ce730892112c1c288e111c629d40a5841108063d8c1c38557075d100e53a8e831ce60e1420884490896238447183af08051046253814a880711241c28e73089629d41878b2706322384471814b0d42023c4bc83a116962de42538504870b29d41c283b308210f962528c98870b29d4739835b080605441c28f5b07c9100e1ad836114ea39cc0a58449115a100c3158555071a0c3c45882f70296112454a849288070d6c53a8e73029611241d98413029e2e941c6830f08062a562528c991619100e2018a75992639cc224844d11a623542258b6d029629d45ea8ec906b6129c1d78a951c492f567398bb49643129c28d4a75889611242268b6d17aa112c224844d16da29d425c831119322c82712cc7509260d8420a4c939ce61134224844b19262db22a7c2a10a9d30062cc8e7e87b718a41ed8b1687cb056c0aa84470c7a0f9417a83190296112445884a718e90f961f2840d070d22b6298831907190cc61988c008b3b0dbc0104417a082155c4564403871a0c6418786a106c20d6c17b814b088e1124201859d0926105c456c55302ae0f822cec4490b3a3d4c458440385ee155c201849308c222c22cec8b1116a220c79883a10f09105e63a863d0d4216741b084928773188c31090348607120c24383191d2d052e18183f102950c0e1e3841702960c0c226844905f222b41d988d307720ebc1c38403079122b617c8417115a052c181844d08920c3c18888d318ea0ee41d7849306c21a840a88c9308292d163118386821f043c01449759d06124a20bc44f089211345ae814b07660f041b1c427167d039e1d98e251f2e0f7c31485a1029e039c2498363082d22b6227844912ea2c645ad8449089e25d458c8b45097222b25a2c449089e25d458c8bdd172d25d60a58b45076625d274bc3af070e0e341b0815518df41242494b5b866a0c9c6374975829611342248b21176a0d6c4ba88ad0972305c5cb4975889a11244ba4b45829611342248b4516b62f561ad8b46972f0cd419c8b9696b7052c208844d08922d14649437b829e05541bd8416968b052c1ee8b450c6218ac1c08fad07c12d1606f83dd06320bd40a5830308920f84314859d162e1a841b08493112622b41ee831906060f842cc84ec962f05441c1841687bb0f7c1ee81550c620e320a5c14b078d25862258449089a2db43188ece892b11342258b4487df3db417440218042124a0a5c44b089a12540a583ef0e122dca1f7c4951d5e1134225814b15f60fbc30d813712c219845b78f4113c60b3c79949618896113479c8b448e13195c7ab414b82960c0c24a8961162e05ec5c78708962f05ec2348f9f09d20d1a4b0c88f0e4a188c1da8f1109061204227844b089a2d6c1de8311003e0dac1c3488f889e112c226814702923bec5ad83110a620e321dac4310791052e24a8303089e112c2269055029610c423084630c42188c32e8661028e0ed445684e70972412482c43b585f2113c225844d163e2c5c44783b507c61a8418c8f6e8297125482a844b0296188c32e866116160c0c227844b115a139c25c838d167922b61f78bd48297125482a82f90606112c223844d1e621c944b0814b20b614a482286a1071a2d1445683db06323a5c31e505b889e112c59e4961961625841d08b4ca0ab052423187250cc210c422590551616113c22583a1167a023c4b0505588962d3224ac2f90606113c225844d08922db45b088e1092a2c9c82a831920b6023c4bc83a116962de482e85058a0a124a82dc44b08922d2c227844b08922d8482d86a1089a2db482a831911c20be4181835d076a124a82ec44b089211341da8b6ca0b7112c224844d16da23842278b6105f20c0c82d50558892112c470844f16c211345b682f9060641541c6905b876a0eba82ac449089623842278b61089a2db4181815520920f8c318859d070e3ac6249835d16951256224844b11c2113c5b0844d16da0be418184951d620e340aa8b4b209239fc318859d070e3dbe1ae84929ec70e1c1c4863102aa0f924bac387182a14a44ba83a116e9) (q (ReplayFast.packedGroup 6 0xbe41f683e710fa415c4364b1f85ea0be458cc0df07bd16662cc8e94962f2bf4434887907361e0258ac2c91f652bf629a8afc9617211c2ed8d7b10e12bf617a82f701320e3a57dc529070d2be60858f488deb026437a4a5d85323e024dbc2cf0c35182e30d89b714b908ae11582410de508ae3058d390456349a305c2290486369a303c60b0c0e18f256ec36f0d412b665dd8dae95af13042d28c16958b0a547834abf822201c2506ca0d0272289255cc4c10b32305a55bc39115252a662108c55059e34cc36b457989f213ec31e4313862616942bc4a95847608cc7284a918a2e142c2494a038c12182c1e4457b8af60dbc1e449bf8c86108450149b3937e2a444d982cf15b92a461608abe951f11e47e84a3194620e6451c4a758c62188c2e84a539b9e16b46e844f38cbe13ca521c16b16352796170809100de057a4f1c2d11589277e01b82fe9357166c13c43bb877611124ccc2f506263684249497585ea0c4c4ba497b9b5e16ac6d8496186de301a0e8c03700ce01e433d86810d4e1bac0e888cf88da0bfa2d8c0ad0b6122b63068b20911f0a1c52945fb8bf61cb6396853a80073c04001478f8b4a33623a5c30f17c1003e00b800f00c51d1e241847b09cd1d0620490168e7708bc12082451a911bce379822d047e387a379cd6d044e354a34cc1550292017c077467d8b3640e2330c41f1521195e32f854e8c4f3b1c2c3461b933226dc4e189aa8c2b01a43a5403998c22fdc01c8c43044e2eea0c2c22f177500e601c8615192d00e60c284a10aca2f4c5d9803918c1186610e8bba8c2b2eec1228bd28c2311547bb45b788f6146a2bdc3c916c60f1a2abc14f05750ace1608f3501fe0aca27ac6491f7d0776291819f09ea077209cc2c702711416085842f025913d67fd826089e70a5c24ac59b0ba1117643288630051104e26881c8882302cc829440389fa0daa1f2d02d06e10f4e24c8cba870b00d40cd869900ed0e06251851b090211e4274437b890a11f42744341890e11fc274432d891611fc28d431b8b3609d218ac107024d0a06019811b00f505761648abc827f290c17e40a1980a0f22032cbfd17161144223845308ae2edc01a813f17360cb41408ba318e6128403283250602323c37586810636026c050809d02ba31f41b8806906ea19f403d8315167a2cfc1e983d509e613d4080845d1d3505765db8035065a0a0409f8b9b00ca0c946478cb308ae2e8c6398453205a007c1a08c85079a150c0ae43418de23f9c64e822f18910c6e7e48c3080cb2edc01a832d050204fc5cd8457174631cc2508bb708a6115c18d837b06021bac81683410d0201921bdcbb718fa01a41ba834100f219ec3768cc518610d0622884570136150c4a94331874628ba197c375065e0f3458a432d976e00d42508fda827f2edc6188067006a128409f809f9d561bac340809e827f0c9422a8457067e0cb4042813f18e50c6e22b8337064e0ce40428c7317462e6a18ac6f316d10a0604281b9180a32741408bd9048a1cec2d58c8e8503152c2a48c491fce321209cc28103fa177431f856b02721d3c2fe41398d861b3409c43038af615c4249414b85c214cc31e413f89720c6a09bc5571d9d039e073813f089e112c09b814b08622cf20a5d04b01cd04de1f880e7827e052c227844d08922d74208830313be039c1a08313062a2e8c227844b08922d8446188c118ea11345ae8615026e18441d9856501be3b3c2cc8b651d9a104c20c842901de03cc5b3817904f60cc457c43638b323da218ac411027e113c225844916c2230c460844d16ba039c1a0831318ea0c541d9834d00be043c1b18412821f044c08743418892113c09f834081cf113c224813f01ce0d061a08b1881cf112409f844f0822230c460844d16ba112c5b0834900be039a1a0c13f172e32645d18b5a860704fc227844b08922d842158449089e04fc2258fff16c104fe181862106823da409f4341827e0c0c1bd844d08920d045a3437b884e2a621a0c3f1027d0cc61678384827f04fc198834107ba12521a0c27b07b50cc6224844b06060dec1988b2707ca23842268b6d0b4e18847ba83191d32411c64c43318896112422683b916d904fe181844b089a11241988b6d027e0ee4593413f86f60d043a3873106620c0c0a585650c3618542258137027e18442248381200a2de21c0c6550cc62df41c08afc8683052c2b286190c2216dc1a085b48703187c39f87410e921b0c39b86df0bfa3eec16782c3151e279456c8e611d8207ec1318ab886630dec181861b089604dc22686610cca0e0457d8b6f06622c7c2678d0086630e040a584a7089a112c46788d106060cc43118495171e10c44478f6f1f5d0e06181866108960e0420183b91651100e181866106f6169c19283e516b6326418c84e687030c0c22583b907022c2c1eec43120950e0618186211d2a19941bd83310c46052c2b28619089604dc30883e50742133c2da87490dbe0e041768aee870310c47d7846306ba05240be88ad0f1e124a1bdc30307020f741bd438186060e0419886230896112447188e116f6196c81b8b79164e0f941d08b4b12f2023c4568f6f0d410f7613d838107b7037c77b437b86060dec1c0c44b089a11245b6865d16e10dee1bd83030c4e188c30f814b0896111c2248b7b206e16ec2e18b2718ba0d0462c437b8606) (ReplayFast.packedGroup 6 0xbe436e86d502860d441e88e3c83ef059c20c807f03ee0e4446683a316f223fa1c8c43d074622dc5bc88a686ef059c20c88c90e362bf43ce880d00fe07dc481843d117107de1698d11079d04960b382f505ee2c5c01181250cae2034464871b02f20b641bb807f03ee2d1475041f784f60a545e18840824b008c32b88dc803b2c7c20c8599087a007409281f700450df6030834883ef0e5c1cc837703ee195c47d43778cae1e72092c2f5024a23741cb839111b20f5c44641258ca20b4c0b3810108960bd417c80810a9e0dd471e83d107f60dda040c2cf0596240c412857f053e094a00ec10105ea23cc46a876b11ee176c2ab82d302ca0b3c2a783cf0d1a1b4c6888123024a0ff41be8033015e36cc04086e300390f3e36e843a86f3112c0a186930e461c3422f43778a9e0bd417c837506ee0de471e8143079e1c8a2cccb1f09da22ca2abc6570045153e17a82f705f238ec1e68e4289db0bd445583e7110a0e641a480610f0d12ce0b281010245124620c8f4d07aa1d543ac86c50dbe3c2c62b88d5086a1eea1eac5db0c8a17fa1d5c06909ee074a1d4c2f505f2367c1e68d9a86cf0bd417c8d4d079a352a1a8c70b089a0f341ea861684e33f54103cebf05f9071e05982a7040e1af40d4410582120ada00ac10505ea0054021c327066e396200ec4a11ce9005608283250086007423e8485002a3f740314183936e182a082c1c704e2123400e847d090a04147da8b690dd61a7c645818306a214642c38d69045a08e470c8e2708de17146fc418396d21bac34f818286a30d44728418399161234013847d06a239441b385871ad208b411c8e190306389a1b3c2f91c920bdc722860d1c9a1afc72f43518e7a35a2082c1c704e204141398bbb047e3ed41a8843d0f6e0b2c011865703e622e41bd8d81116d0d4611f8233003a11f424286e51dfe35742ef846f0b8a34fc0dc8d7884e70be41e141838532085a082c1c705ee060c0828b690dd61a7c645823f1ae1060e17c8b690dd61a7c645823f1ae904160e3827104e6041421f881a820b060c246802705ea0bdc17c8233047e10fc3728d5d1ade12845b48219042e1b8c3748d7b020a099c33588af115634fc1d484b306ce0d44348427385ee2be413983f906e222ba139cb690dd61a7c645823f1aed09c610e8cb3038f0bd417b8dc71b860dd40e38347110e30545bc838707121e0c44d862302920e8c3928894838f0bd46e182f71b8e0dd40e3809b19fa00dc03480790cf61a0437686eb119e0d5a0e3c2f51b860bdc6e38375038e229c3c5851305ea370c17b8dc706ea2d6c46180cd06f5071e17a82f715fa2de41c3862303f2153c1bd404385ea25bc02141c1841209cc13886290aad010e56d847d090a010c24881c1038e150c27541c7838e1f5c70081b71b9d071e3eb81c5037e361a0e0cadb0fae071c6618cdf037232da021cadb0fae070402181c719be070c65b41c785ee336c17a8cd715b611f424283aa8087010c1498ccc8383010c1498adb03821f5c17a82f71c6238bc6f78f1715fa403a0e0c7d708fa121417a82f70382071c6e38dc31b9e0eae2758b79201d010e56d8817091a009c1d58043042e1b946dc404395b60eac021881709da166414487d68b333a3c01144ed9b560be46e582f71b8e205c6dc87d709da0afc2cc83f9109113b623e8485162e008c78b82971b0e13b40df8dce8b33205c17182cd0cda3f14451817511290eae56d8043102e0eac3b48599044e1f5c0e285c11c9d1da656d804307563ed40e281c1036e170471982671c01170623e848509d613b40f688468b3311f42428fb5038a06dc7118de709d607b478b43ab891a009c10b83ab0fae06dc2488de68757205c113822d1ad10d4e218888480872b6c40b848d004e32dc021821706a5010e65b85c1199a12842cc8adb102e010c1a9cccb045a32b2021cadb05ea0be4082888d05ee336c66e8cd70ed2123401382670432330c152804310920eac18086e30cd619a41a983668b832b6c40b823919591666018803d196d0e3e29185210ff22bf445340238b8221d42cc838f1102009c00e8023002a1c6c4348b7108b91c6e17a82f7182917062cc838f1e5622022cccb1703f20e3c440801d002a009c011850f08b9117e1e783fc871f21941c787b105ee103e21f837087af13941a3438f90ca0e3c1ee8874871f103c1c7887d0c7e2d3c58b87f105b20bdc17c844902ce10841eb845f0e2e1c6c3918fb91615103e58b87f105ea0bdc28e8527070e21a21ebc3e9163e21b21c7c40f162e1fc416c8b7b10ea1124321816708421664436838f10e204042ed882b16563444430878110d2149c39183cf07ae17041fe478185ea0bdc60a83470f0213941d18878905716644368b170fe20b6472d80d71056211e2cd8f172071103e58b87f105ea0bdc03f808716e61e021c7cb7b10ea219417a82f705f235ec213840f1e9218ac0a8838f10d2211c164842105ea0bdc71f83751c8d2dee432865d1e712de617a82f715f52dce60a886896e3143c1cb8878962f07ac58b4b6f8e761bca5b6c26b0361212617b82f9109235ec4484b65998e07146534b63828a3a825b0cb6111e6193447d4b618c8e19244774b5d82e60bca58bc1e9162d2d6e1cc83a3118d1afe17b82f90d7d2d3e17a82f90b1a162c415810510d92c5e0f68b169657))) (q (ReplayFast.packedGroup 6 0xd8c175801305ef179c214841485d706342f982ba80270a8414f8299011e004c3b687af0f5a1e9c3e587ab204e1ee2009c08f05420bac04b80930a26004a175c16502c61dfa009c2a1053e0a640094273802a14a432d8299012e0a8414f808f0126056c0aa845706b60d841c180cd206209cc31e85970b2a1434288849319220bac458816700270094009881908ba22a442588bb163620ba17ac4210c0109ce00a8155070640c4066835b0a52196c04c8299012e06ac150829f04f6023c31485e70be6150c263850d18ea0bac13985650b910bae3b687c10f5e1eb43d387cb0f56290c3dc42739162218c0b38a99117508660aa80f083ef128c28d41ef8b3609da0e3c4d116050706627843a803b0b247864015802a007413941258aa2071a054c16f024e02360a780f081030fd4011c70705f9007617a808d024a008c05483e703ee10f445184271122176c21f87b3020202041e5889f05f2059c321801d03f63bd441680d7011a10645bc8887073218043c1875703de2ea43fa40a9810202a419a889481530704046c1f70102008c00e82f50152023410c834705d60d4422683cb03f6106444f8ef5087a10fc213883911ee1f0c47185930c82176c3ad873705ee0be6167855685ef190430042eb85a60b6458b88048433008c00e81fb07ce0bd417b839707460d1c4438c1505f102a60408023003a07ec20c82f505ee23bc1f483e711f6226c21e843f084e3bd447f87c711ce20f432181670202176c16b80d7069201843cc82eb16b502360408219011a201400e81fb01520bd417b8c1511860e4c1be889481530d4426482f505ee1e541cd88c307120e1c0aa863101521cac29d90090aae2d82054c07f06a21ac40f0819d04f220e45ca87e0811b020410c8afd118602341cd8794811b023423e848502ee02a403084ea86a3148429188c315fa201210cc1f7004600740fd821907460be632683e908320bd417b879d1dea10f421f84270ef61e843b7879105ae035c0b385db02020e5c3c582eb87120e1c03e851d06f10866225835083ef0204011844d003a07ec17c88b307d20f9c45c88851dea20c42c983d105ea07dc1eb88b683ef22cc45e864303f63bd4418838f03ee1114175816f103607f4790884c83ef106417b82f91af610ac42687b71d5a3aca040c08100460d4c1f58431019a22e2011cb1f0045070617a81258a860d1a040cf53090a0bd40668eb7068d009e14d824a8047008c46e88ab08620ddc44f402381021eec00e84190cae008c01388df086610f446a84ed03ed009e0fd82eb103a009c77a8832804f191416782f705f207f413e885118ae35ec36e86d711a21a3439b85db096608c42ff401d963e007401387bb010310fc4554027803a009c040843f088222f2040c7b7087a1f32013c01d0382020401387c3024a0fa43e44027803a070404085f7087e086477f88b90afe009c40d4081883202043e187b707d2109c3e487bf0cae176c011835582da3dc2040c41902de10fc21588b3115e3bfc09386430bb6159408485ff109a3e1c3a7402785d612340138081042e05bc52e42eb8afe3bfa10cc48d08fa169c1f488f702de049c77f814f0212161c078885705360b0c01141c1886210d43db412585f2195c01182cd0f5215fc1e340c985363aea00ec1c1003a0d541e7803707d60bf4375868b024a169c20c84310866108c45e88af0c7e040406441c1824a00741aa83eb03820bac08d84310866206c45e82cf1dfe0d9c01182491d7507061658eaf0045049600e835507d2049408083eb0b4e1064459843d11ee18fc0e083cf006e0bf4375868b0193176c246847d1dfe08642b285870bfe08743ab80c90da602bc1fe41c187d20fac2d382c905a20b3c42b882105d62c5c011811b100a3c5c14d87e103e60704477837b107213440cf8d4086ab007458f83551fc222ac1bbc5a705ea0d1c289837a86ab10c4455435188fa12147ee408186ce08fc1d4401d86a2007421884330102008c32b88b886a3007458f84310866108c45c88bd115e3bfc2b2857f1036195c0bd802314ba20c413e849084330bd417c8d65079a359a00ecb1f08320bdc17c801d043223544688d7b0852214446f85dd1722190c16486cd0e9e3bfc2b285fe8433007417a82f9024a0f9c10c83cf05d60d441e68cf9047e33b21a8ccfb047e33ba175c2f905d60f346598cfa85d70bd46598cf884330bac08d83e7091a009c17a82f705f20d541e683671a5a1284612821d059608cc10b821900460d446ab435587ce0d521acc24119650d5608d848d004e0bdc17c83671a6232cc10e82cb0466085c10c80231ab60d466bd829711d10bae1f382f505f2153c034803705fa1b8c376870306b20d5423982eb06ea38f2175c3cd076202bc6b2412591c6109c459401d963e106417a82f70202007409288f311aa230c57e880505b2195c011816506ee2de4477864f05d60d4403e838886ef0b3c47b843d1165049600e8b1f024a07de45f82f505ee07dc60a878c83ef0e8c5bc88d8824b2c7c080801d024a0f9c1bb81f707221ff444383fb0f16112e0308ada87f70e8c0f688c687232bf438d877507462de440441f785f207dc1c8808107a315dc1e3439187ce106417a82f7072201f41c4888706fa1e2a1e7c2f505f234741e68d1e87231944169816702020bac1a8c44b05ea) (q (ReplayFast.packedGroup 6 0x7540c5851303f2026c7e4807900d237722c9c015091e11fc24584870b390eae167811510de107c168801d031a0adc084852d0966153c0cf82a50316377c6c48d0f00ce00d42c986970d3a1a9c33f83ab1db21d14292870f0d6a12c403c45938316322c6c4454f90520b3c3d5452d8faa0b3c3d144ed853a007429684ed033e153a296c18d056e042415c85d50966045441488350a5a1eaa276c18b1b0606346f1829d0a9e13b42abc22d1a79153e0c682b702120ae42ea81150faa1f743d1852d82ca107c7b844ed853a0a9408a818d05720adc084818b1bb6051407c861f003a13b43d787bd0c8a0a0c17386dd0daa1b4c3588ef90a5a1d747a2452d8832106c23387c089db062c6c18ddb031a0ae42ea82a5053a13b46fd84ff10c60dbc6fa81a90a033ad464544ff82ca3dc2276c18d056e051415c861f022a1064210841f08ce238214ec1f1053913760fe8de2896706340c582b9056e18a464f44af828e3a82248c72d1f150f4620c841b1ef21f7214ec1f3095e1244247847f0cae0a7427083410b0e13743f387e50fa215ac25983d089bb11fc2478587031a139426e89010a5a23f2272c4e50eed137600e818d031608ac6f9856b0e76137441f44e58746208a270c18d03162b1226ec19f1b0512be33281f3095d12ce0c682c705a21f4c08287a2895f3ce4196449191ea1244257829d103d12be0c682c705a2215408287c089231f7c0c581f311da123432b88f1068213446fe448d8fbe00740c6818b033e2b1441b448585063c1c41b447d90521e3c435429d831a009a13ec18d053a09f222fc29308bb06340c58f0683830a7c43d401d803a07b40e0444d8c8a3ecc6238855022a238213ec57f04990706226827d003a070422f845d11820e6c3c9445f84fa00740e08797118a0e64476445d87460e5c3c4444d83d60072225d0090e6a3d3a1fdc169201909f61fd818b003a188c0f38149171e09f21fdcf3904f90f5e5b28ca519450ec60aa81e684fb00740f58785003a062c13e88b50a56079c0a4846884fb00740e0839b1149070604c85350d35048e0dc8d20803b007428987f6803b1fdc28c81c1100e0f5c3f7880f089a1e940b282cf07f61fa413e86dd0daa1a343668123100204543f68b9107aa00741d8880287ab08c41e8412387ae1fbc0b2827d0dae1cdc36e86d30d1a1b64362844b059e062c080841f0bb60f54770812307fa202c11883a70cfa415c3f58f0b0ffd0ec61eb87ef1e1e107c3fb8801074a1fec1cd83b10ee511360e0818d089a09ec225824d0fd1112e1eb844b0fdd1136407880707f61fa41eb87ef089a1fb41618f4f089a1fb42ee83d70fde0b0c32786d70e6e17f4300856b0832202c78d845d10050fee0e083cf831a09420e0c3d70fde0fec40781c1059e0b0c3d2844d0fd9070640383fb079e203c2b283d70fde193c0e087a5089a1fb42ee85fd0eb21b7c7a7818d04f6092a0e0c3fb101e15941eb87ef0382200423e83d483830f5c3f7880707f60f3c40785650c9e04543f685dd08be070223ec7590dbe10ea22fc1150fda17741eb87ef02ca193c169842110061fdc1d2857f0ff6202c227852108be1fac2c682850e3e1b5462a445f87ae1fbc169818d03161e3c3ff858b0e3e1b5462b827b1e0d0f3e407856507ae1fbc247818d08fe062c3f48587059a0f3c401865d1e361e940b2827d0daa1b5c366873707aa200408a84230fda119c5c881fd028e26ac3f543d5883e0f521e7c3d70fde203c3f482cd0aca05b41e787a5089a1fb42ee827d0dae1cdc768841908bb106c7ff880084fb0f5c3f782cd031a062c3a8827b04fa3c1c3f5444d831a04121e7c3d70fde203c3f4842107461dcc3fb83cf0fda04544008f4d08970a243e743cf82320f5c1e787ee87f714643fb43f5831a11fc2438e1d0a8613a21ebc1f103e61dcc40383a31d5e200a1e8c18d0de636fa175cdff1b7e06dc66a4115822a0baa00ec2cf0842059c00e9011060e1fb440080f905d50f3e3d283cf0796203a1e7cf67100607d44038397073a1fec79f87f28797059416085dd1ee10ec60be8f42875314bc0f343918c5218845b182ba871f14d427f4383802a15dc31485e306790df659989c9083e2c9a1bdc4af13490dde01d837686f3165c26343779fbe0c02009c35300250d9e3228c4f05cd0d4e0a48151024d006e19a896e802714a432d808f02b605540a484570026415c6009031208a0c641a8801b1f550d4600a8f6085f30adc2fa42f7859a2772139c4450639004e2888513019a09cc29480970126056c22b80130b7e139426e8321070e14041b54013802a033413981510a1a141c17b8629207a0af400942f7802a14a4049865b011e141c1b583870a1a0a6414f815b02aa05240a884570c7a0bdc2f682b7031a085c24980110622407c07742f78c7a17d482085c884e7144c00a827305f20bdc1a886290bde17ac270829f053217cc32d82a106a617221b0c2c914d10d4e13d80150aca14a404c80970356023c7b084c706220d4c0b1836113622c341b1c33520290d861b08363030629844e18abc86c70e7c80a83e712bd0d865708a9916250d4e4e28911073e275a1a8c01504e60be417b85290cb6025c049815b02aa05240a88457082a18f42898469077600a434c80ef15720e1a0b1c16702ca058c4a542f782a20bda17cc27302a2) (ReplayFast.packedGroup 6 0x148c3e0816d03a63dc207ec10b053a00740ea80fc8217042c14e886282170cb445d807903ea1f642a1810a8247048c67b410b8316212c08587850bba05a47a98f71034a22c2020c1930081091e23f848b03ea091a0c9c1a30325091e21c851a834707d47a5832c81f316247c2404180f203e4020412f90ba106c429410b825e22ea07cc0f90216144c200812f8586212a085c29d170e11fc245810a822b1f9c16187d281f30a745c3847f091603e40fa810b9d72146a081c10b085a3ea207cc01d03aa04540fc4041808201e414e80f910fe1ebc42288730206030e00e81d50832106c43788630216144c0614103853a21fc32185dd0faa00740ea818b1f661d5c369810310de042c2158dfb1b763ea40dc81f90a86394a07cc04101f21f2c47a816d0fce0074097840111fa148c23f818b11fa25847998df5037236d207cc29d0082191407d86d70e6e03e409d801d0316068c3e0816d0f6a144c3e2852303a73ccc26481a588b637e20d1c64501f61b5c39b80f902c31064097413b803a07543d187df07a21f640b880fd8a2607e207dc18d03160b9c797827b090a1f7a07cc645008201e4300829d003a07542ed85dd10a61eb4085884b0a2610b4061cfa903f1010603c829d003a060408c8b8701f201040b0813b01fe03f407d88450fa6215421d84210db21b5436086b109fe184c2ec85d703c2077c0cf81a30342074c41386ad0d52117422f867308ea09ec409818f0ada030c1234161853a01e408c8b8701f201040b086dd0eae06920b0c29d00f204645c380f90082058436686d50e9e069621d884510e617740c2c64305e90586369868d053a01e408c8b8701f2010400e81d508fe122c0c0818b02c21f54422887317223dcc2108bb1039a0c1c3a28461006602b443781f90a3621dc04d83971f92219c33d835b0cd206846fa41618d1a063421d86d70e6e058442a8421060e180c2b2825110261cec1ea8d9882c310ec36b87371722177432285fd079610840c58161103e07f42b588370cfa23c20b0c565079d010607c829d00f204645c3801d1ea6119c020832d030a107c0b08853108a21641d281650a463ccc427839b09a21df45e4885a830b00740ea847f0316121c6fd8dbb0372394c0fc8bc909d1058607f801d031a062c20f818510ee21bc32083a510ce021c159872b0d6205845ca847c82c3007404386410a460b640d28161171d0ace00e85230a760e6c268877f179221ea0d2c44f0dfa3ee433b83d906fd061620f80ff0bba0074322816508761b7436a86d70db61b3439b873117223dcc2fe8185033e07640eb82b3034a0e944724185831606146c142b38dfe191400e818d0316067c0ec81d7034a20ec462878f089e2ea41bf88d707b23ee20d2c01d0c8a0b640ea818d031614ec07384d11f7219dc0fc8589019e2f2413c883e808300743ea87d30fc619140b2843b0bba03fc29182b307961b7436a86d7039e107c37f86b10d9a1cdc3ec87dd17220e943ed844f010e2ea41bf8ef91e6617f47dc8041092e0692233cf53053a04645c3841908ce177425983cb0fa912ce20c829d003a11fc0c5832d084a258427f8df51b6a382c43b886f03b206e4236c6410921119e20c829d02322e1c42288591e6a1b74369874510a610944254461853a0456289886281f30a7403c8119170e217414e801d03aa045407c88f5080207e447e839d1e7e2282200c513117503e607c8115032607d407f829d10fe11fc24588fd1e6a1b74369851b074a404c4754193803a0a740ea8f5303f104563f388cb080223d408a879f073623f47aa88ba822b007414e887f1196100447a852702ca07d447e8f8312020a3c80540f9883203e4421811511ea107447588bb0326232c200c399072e1e7c0fa88fc83270d6c22d8e44822b06340c58463028e09e4310846081f30a7443f81650fce00740c5819f050637d417286d50d623be446580f9022a23ac20e817b11e903e607c88eb022b0d6c45d40f98832107423188f480f30a740c6811505720adc25985d50c3e03e40a28109032621fc3f3884311d61f2c141816500f2119c20083fe88cf1c4c36f8e91201a23d423488fc8803106420e846711e901e615281930fce12cc421834f003a067c14e818b0802376c6c18d0903523b5403c440183261f9c2598843031a0adc08487cb069e00740cf829d10fe062c16584011afa340c03c867f0d3a322a200c193053a063415b81090f960a943f384b310860d3c00e819f031606a427b806b0d5a19fc23680790802341203cc03500f222ea236c18b075733c408d8d2283270a740c682b7021213b429684b30a9e0eac3d7801d022a1ef40cf814501f20ae430f85d5054a064c1a7859308ce1f0420d8715188a3d120c9c18d0316064c6788d051a06342c27b806b08031aac67341938f5e0b3400e87bd031a062c2808595006a16646ee8de500ce3b64236852503260e1420084b10d721c4a2ccc03500d2399c6454595831635f40d48d848a031a9c34b86ad0cfe322c0c58d7d006e269a1d5c01d053a063415b810909da14b4259854f033e0ae42ea8115054a062c167886f083e0eac2c985011afa361467881a910c61ab433f803700f1140616885990a0216522ccc2cf05a2007401a88630a2601e443b867f0a46190434e8b5f0e6617ea2cac18b1a0606a46854079803a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c08183bd06820fd47258e0f1a4202cc0e680351f9d042e00e88291076148c2254103810600cc0c6818b0b3609e42208e5c81ff010400e80ff039a03ec04d807901060464019818d0316121c08a819f1bc6360c68481fd070a126c24f8dfd1d3e37fa07fc0fd01f6010403c80830066007416c818d0316376c7028c2b033e096c12b87d50fc63d3c01085230c9e1b5469b871f0bc21f7207ec1f101f703fc019808301fa2d740208079003a06340c587e30536208c08180fb1075040e27080fc81ff03f427080c3105e020c01980fd0cb2030c07f83091032010403c8083006600740c6818b03fa378c0cf83a3021503fe0208083006603f45ae8079003a06340c58771053613843bb877901f7067c26e407980f2008401980830a3207d40f8818d0bd205d4431884b057e206429b80d1116a22c41cb88a481a3023c3504021802a00cc0418519091e11fc24584871c7200842178fa880f301e40208033010603f432c830901fa03ec06887e301fe138441d40ff803a06340c581fd033e35fc11f8d3a81a303f4019808316ba03ec00e818d0316121c068877109c21de40fe819f1afe09046f58e9d1bd2134432b879a81a3020c01980fd02e6141407d844301a2138441740d1803a01fc019808316ba09ec0fe80ff020603443ec410b82ea1f7a068c1fd003a0b640c681810316067c5ca8c091bb235fc35986b7039e07341548191031e1b140a1826101a603442c8858f1dad040e00e807f0066020c5ae827b026a040c0cf8b951ff6097a081c6570fc903fe2c6810301ce03fa081c01d0bc20aac0ee87dc81ff1634323801d0a460b643af86cb0d7204f43ec40fb8066020c2218818810700740ea808300f203ec0fc408380663cac04140fd803a07540fc40fb80661194041c18d006617a404180fb01fa215409787c081fb03ec0f88083031a00cc2f480fd07461df43b682c517121dda07ec0fb00f2020c0c680330bd221643e282c5021503ee0818083031a00cc2f485190f6a0b04425408381fe020c0198519105d020e02080fd0276112407d8033003a0b640c6818b0282378c15681fd01061474291852703b605841718f2f0dba050c06b82591bda144400e81d50316208c46288d7053e1f8c0fc834111f21d2c6fe84d511310586019807910ee042e5c48822810706340c581411bc607f407d82af055a007407e813b08920b64041816103c21adc0be81430c92042c12c81f31bda070440a417d8d6e1ad40a1825d0c390586019801d00fe146443181f10f09020e0c6818b0282378c0ff80fb003a073407e816100fe020c0c58d830302342401a866e82c33cbc75281e0828300740cf8114827705b40b581670f5e07c43b6410b8ca21924326887711f209f441140ff81fa00cc0858519031a00cc2f4884b01fe1ed2085c4e10206042c79786d50ca21124061818b01f600740eb818d1bc6076c01985e905b2212c157871f0b123f02085c4e1006600740ea811502161124270818d031600cc00e82d903ea1464431816d1e5e1b740a180cf04f2166c1a08cc1203601844414115806614643ec410b8a2207e207cc449003a0b640c6818b0ca23cbc36e86d5028603e438f40fb81f607cc07d810b0fbe1f8c0f883a30ee1042e07d818d006617a408588550f820454097c2c51712207a08ac18b091a376a085c0fb031a00cc2f481f1021621641d1877c821700cc00e818d0316195c5c484e106821394085819f03fa3762085c83f021620ec2688e0e82171eac162881081f703ec081c0c310c503ee02080fb0582030c3da40fd818622c207dcd91031a38140c58ddb08fe121c03c80c30fb206d40dc8e071c1e13a474e8d130b4e384401a822f1f99030e28c803280f314440194041831a00cc2f48519109500ce0208079053a00740c080fd00661f543f387d3022a19140fa85dd0fc6148c07d843b02ca030c36a86d71e66039c3668fb90e6e12ac2fe8497032503ee3f3829d0faa068c3ef813b06a9030e20f83ca806703f4085804100f20a740618119170e03ec0fa801d0302040c42288770bba03fc291864100660fdc20f81611f16050426684cb09a21d5c3a784f710f61b4c3668f8307fa2e444398551072e11d437b8cc48067026c437812f10e610840b389bf1a9e2a246088033173a1bea097c17d084a118a081c103025e05f40d288591e860f2a0d2c43b0dae1cdc36a86cd02ca191400e81810a463ccc26684cb09a206941e5841f032506967c1885a832717745c88f730bfa152c27b86f9182104be21d86d70e6e1b5436681650c8a00740c0885511da11342ee8b911ee6148c799841f0bfa152c27b8c11099a132c37c410388761b5c39b864505ea10842ed85dd10b2214c1cb875d084e383207dc29d00f2030c08c8b8701fa00740c5887f02ca07d447e85231e6613242698cc100c22282061c10b00820d3c061840f0f95030e0858079053a030c75c8b868187042c07e8041069e01e414e81930206091c061884510a621542ed816d025e3dc2061c10303ea030c2648371083205843228ffd01f5058600e887710de148c23640c38bba040c0fa81a50186074c0b08f708187007443b887310de217c29186410186134c24841d3803a19140b680fb11da224c36d852309a61cc480441a5831601846604193853a07d400e818b0f5e1eb43e281a30bba) (ReplayFast.packedGroup 6 0x4ac6174085853a08bc0628bfb010a300c10380af01962e3408d8bf0810b00ec0428bcf0dce1ca406282ab0add0a760628bba8503000c032845308ae04ec64042318dc208be4b5845508ae0c9419383351cd231c2103c085000601941df8c0517ea03140dc85d283c32d0c4b3839916a907760fa80da83af120c23d84ea833329c41f48a6e82b312e41a44107893a041a004c0090501053605680ca82573f9c61440c5818a04ac0a6823f174105360a680c5180a021409581b918ca054e19d8fb4825703140428bf117422fec01d833b09320c043758681174e3f5c5f440c5829a000c0328c9b043a03141d6860d03b9031622b896b1746326c062812b177a2f5c5e68bd1178e0ca401e84a106021b8c33582b302a62f020a6c14d180631ac11f8be2829b05345f882451795054e0238bc4829b09041218bbc818b000c03283a7077e0312095c12b0452089c5de412b83f60eb45e540ab866602aa08acf1d0361041e1188f1e81570f341598671177d000e0018c9a81433cb46364003800618b431d86251d02075c0ce8c0508aa115c78a80a1094a1714782834903da3d62050c003033a106405083c9094a17147844087897613aa003c5431d6d000e0038be7000625ac7408bfb010e021464a8bf30652126417d86e30cd60acc5fa86f101562ef420c854d06ed021e003800312d632545f98bfb06523a0422884550b8a0454043841908aa114c277831d0022006403181070a1e08ba003ce81000e02142e280030183150c27740078006001c195833f067607845cc40079d020b9c06040038006169c15f8085000e0c940a68ba1083204ac1e18fe707590536042837b0e4e1ba45b4412b864a081c7f3815880070afc0038087000614640f98085083211440a6815308a62e8409581990372153414e82e9083627ac26889ec85d327d426889f2853b279c26889e8833310642288453033215344ca898f083626320ccc3251f69056620c8beb0a9a126417d803b0b61000e15f8007010a0c9420c8159043a2e840cc81b90a9a126401d800283333a0415f8ba1043a0214192841903321bc430c80ab0a9a12641bb41998332081a0acc41902b21154319845305460a7413c42e783723ed2103c32508322ef45fa854d015e032e01d820701950afe192841908aa114c18e80ab05ce2ef401d86e10dd61a2c15f821d0a9a032a173c619057f021c74085c50832129428c862685670f3473e422f88a2114c1be8305083a106c4e740c588a611540628f2d045e2f42158c3ed07d22c92155c5490a960aac5fa42af88aa114c61e8f2d18f50aae7f38bea8553246c48a841b122d0a7679683c284eb133c269899284bb09744e74261893239c20f0cc9518e104b661e83751875021e2298087025a0784288827504c104b620c814d02a604b20f0c087083205340a98453025609f2043c41908a205340a98087159e0a740a98ee2810f11441548a7d08ae2cfc0438963055611542288b47055229f4043896305622d542c584531696178416a8457167e111c29382af03e62bc415f81690516192c4aa82e8810f11442298b4b0bc2115c59f8455168e056431981f503d607c45a98a4f15e228a42908087057e193c1448f5d1e9e2acc36a86b10d9a07847c48e8c8563114422b8b3f05620aae52781ed05550ac62288457167e0aa453e8527055e07cc5788a29057e0a242d4819d033e19f455942af88a2115c156cb3f05570e6c5a942a9883205340a982a9053b04ac14e42a98c5a18947f1429d88a2114c148c27d16ae2d2c20f89d684fb09f44ee841b13a909f620e842116a108be646824517e903160628be3177a08bc5e340c5818a31441168c0284eb0e5c4ec841d16990986228845308ae2cf459f841d13a103fe23580fe84bf294463381b917dd09767f689b884b70a441c88fa704ea187c25742598cbe12bc18d42478a8a2fe210cc053153907fe648821a83bb12942e285de83b7162c1f58b0283b305bc0468f3c82e30524392405180a21d8a094c4e309be04f2083c171087e041c094412782de3b1409341d7833a3ba425d8c0483a736fc1188d98839f025c01441cd8736308a0e0c4bd2055005600a8a90834b00547fb41a3802a0c0a087c015021d068600a8314820f00540834193802a40f20c8c0150561063e00a83ae830f00541864183802a25c20c0c0151f6105f600a8fa4811300540444175802a3b720b9c0151cc9058600a862e828300547314029802a00a209ec015092504ee1b78e7a825f157c20283bc822b045444e889307d2222a08ac11507da0f9c46d411591e20fac469410b82920862081c6210e4903fe5288bff037a2fb207ecd070372346a020c47b008103ee1718182811f023c56e40f988aa105a06dc7611fe9030e25083d28167036c8284083884e3b2203cc01503aa007478c40779d0a0f22020c4831fd100ce0c38694804b0afc4e140218066144406187d90066020c07d80211a6e03fc04d804100f2046400e848f031a00940c580b31bb6378c6c18d09039a00d403b867b0d7603e43c783bd1bee155c20840f9818603fc41740b3818603fc417807901663644020818d1b320abc156801d03ae076404180c301fa00cc0ba8863116205b407c40b3803a068404180fb0066008469b80ff01fa026c02080790232123c0c680250302062c0da81b90216)) (q (ReplayFast.packedGroup 6 0x15dc59044cd9dbe08ba265c4271f19124648e8a01074627fa156c4910559130e1df83e48977286c515839d145112de5478b2089233a9c4b28399168100b60168490896730e48278933072e24d2257ce69182e14c406844ab889e0e8c1cb89071291127e53f8931074629f224ec4771f8511662e1845884e33cdc138449788f207da1d6c2df07591056659897a87231114087841500e20e4223cc48108f213aa249cbbb007700dc01d42ad855a258a248cce1161901de1e383c900ee0ef421481f6891f0b3c55d427584ea27c426a89908663278448c839913d507366168a31185a0734198448d831e0e32245ca2b12420e8c514448594362c442688b0e88fb276426889da88eb12242db447187920f1c21183bc88db2b4c31b84d10c1d11ae235823f044e3542235ce1d045a35aa233cdc919663724710822d1ae511662de829d034507fe1e38251017a07fc1de43d388b20f4a018c3390061068601081a080d70c9c03541078c42041a0b0c4fb02c101962b1806488cb15640ff404189120102107c5ed041d0f6632383d8852f059c7374259852e096215ac561056904ae0ce812a88c30b3c27f445f89fa15ea22ec16715310c4e1898a9c85af0b5c27a40e98b4a03a2103c4f9040d0dde4a3837715e1115e5138a2888ab292450a819f1545114e73c81a71d0d114611f82411ac5113e2278451059a0b3c4d0445194c60b444de444f93de2c041658a96889b111420383c6889702e4056442f885e26c2107c20f0571112606f84491ee910be388842e889318d41384447888e282c16782c11421111e4ca8985130d0fbe32283ee888718fc2b585b486bf0d7c599436186c2295a012c02513c510962128ece88830974167843985822b2a21bca13148e067c550442f957a26ec1648af6863b0f0c05b831c825f04bc1e4442d933a297c1678a7686f710141e3418b86f602ba083c18b0c520d5408344258c520dea1becbbb1b710a26144828f02fd06ee02981ba837b32cc65a41b7836e36a46c181bd1b7906de21281c3036a37f2089ca51172606dc5f7410d822604340be412b94a204aa10cc2190f1d0bd61be82f5139e1074596442b822605f2212cded037238aa0e2cdbb19a20714729440b8906044c2058029021a3af215ac2b50172086a089c113022217d220bc4991412135a1c2c2090709010e19a804287fb286c1fe8a4a881f2c242078b1084e309c4824813c86db12641b6403b807633921efc3351ced038e07183de81fb03f467a44118a563d92207c3e9161909fe16e80ac80a309fc0284401816e0f1a1bac177075d048e0918d0886db2ebc26b406f80de043c1b6406b89ee01ac1ba86ef18ed0ff60cf8aaa8277286c5258ae1161a072455540e585be04f41aa813b01c90146028817f051e223a097c12f078d0fde1aa8f5e87eb052407843df876e0f7a1f3c6470b710f66324863f17090f561178231078d0f4e5c084210836279a1e8c6310c4617321e7c1930b910f361178f8e86bf2b1c556835f14e10f2e557813916690eee0018320875f013c0d543ad86aa02ba1c8c3bb00510e161498f5e86ff13ec2f6813c86f718442d0813c86ef0e64575435f82722cc218fc1c1063d0d562d1859f027900760ea801d0a6614bc0d18c82869f16f42e180ae867f0cfc1a78e570b5e393a1a7c5ad0b6639421a0c1930b950cfe7168e2b0b56389a199c4c316d90cbe0ce8a51027609bc14e813c8657083401442459c5a09146aa43298aea094a18dc609045d0c561338c1a847b08f46df41b3825606ca186cbe50b9e129c0c941ef83de09dc25b84e6833306640bf430b83460212184c32f1b650c1e09d8216860b0bec1828393156d0c1617d8a87073a2a12181c5411e050bb650782ec8507247c1cc8a1c83930a0c0cf81c8860340bc277419983320fb41f58a8a8113022401483bd021e0d7c03842fb94e629b41cb8a7085eb108420d89c685d3248c1ca839f145d0afe251896081eb052407a42b385be037405641d396de074c69541c983922224748425b8412096a04fc0df01e1013e027804b015900c6018809e81c33e8407083bc82c305840fb42af822202b2142c6310982034418f405184fe27dc0bf828513f1000e00180508383000c0e042478006091a155c00313c90a7600185788503000c303414b8006052a138c0032085095600190288463000c822422f80064102103c0031b590816001904c82bf000c4bf413b8006157205bc003016d04b600184368257000c774410780061d92062c0030b7502be001863c815b000c0af40a180064114605408583261732032c4830ab600167ac82788007000c14e8bbc8007031401d8003045e09c2001c0a1000601940028687020d0016050822f015e32347f38c51000a1b8c3704005815a028422b896b010a2e8c63c8375045e031433586bb0dda31dc0028c2702560812057c45712d602145d1822f000601941df8c6d06ea08c4371866b0dda0014057812d188100162398471000904b6056845712d602145d18c6d045e031433586bb18ee081460c812b84aa3bc2083c00300ca0a041df8c7a814324e424e822f00760c0437186ed08ae25ac0428ba3000601942298107014102be376845712d602145d1800300ca114c0fd80a1827602bc22a8453055e33140968375014100161ab80050615041e1178106815f) (q (ReplayFast.packedGroup 6 0x5fc242855d07da24d41d08a928013015401181eb03e2029c0528fbd01d6018402e8059034200ec10e829f2076011412484a70b0615d409d86670042142c00a800907ca258421385f5196602045f781c10a9d020621b854d1b150026659814d156a14dc2498008808b008412883c720060104606821b055e05f201dc02303e2029c02e8059034201840f58fbd00aa09ec15180450aca17142e1857705d2020401d84e304be286a01dc061014e017402c81a103e215dc1748571014a008401d80148103297c538899d08ba29da01dc5770ae2129c2d3806100760efc4b09057095e30541bc863904e2052c1c28db7061202aa01dc3c3026200ec0a583851b76116c04040458b4a0f2452f8a5513f629c452081c905f61324641808f14d5008e011829b03f203b407580cb049215d409f83f3055a07e401084a702ea011209fcaa90412163a022c02107e6079c0a880450122254c09bc05f0052132c26180be81970a6c0fc8251008207fc3b383f3055a07e41f98021002a3c444a9400985fa1bac34081370236002406541379a4a2ee469a4023804606140c4813680d300ec03d82fd0dd61a0409f8cf70a3601a209fc03b05fa1bac34085a9045204fc08f8da280f701ec0a5418985c207a415185c309c504de0c284a7004600840fc8fbd05b60bc432b84711f460f0c284860502620a2c09b815f03820d1c28e840f070906162d28023093d058e1e483c7093a0e047cc844d088a0d1c01480ad0766024c1004095840e07da011c50b0a2e146407680eb0042026421f842706de0f641df80230546400427f8f8f1e4a07a477585471d9602540b18db51b3234ac6c18d911b7a098424c818909ee1aba0b1ccb3029711ac17385ac812b02540a5817f092212ac26884f508cd052e01d82fd0dd61a040a5813f0b6233920a5c2c505a20eac5228a11033e2a7a04accb300f711ac11f82268047008413d85a70542064c2e285c3034607e400e84a902960b841c5852d0baa02544a982a50716075420c805f04120f940fd8331004636d467b8d911b7a07443ae839b06d9008e01e8fb500f637e40b18081004613e41f781850eaa1b147858aa5072e2a9a1ecc02101d603b428c85170a1602641b7842704f60f1c2d2813105560b6c17881e90cae3ef428e805f00b60f641f284e9000d14765398a71074624ba1ecc0550a3210fc1b782ab0cae05fc16d850b0a2e017c02d83e509220f646fc8df3196616ac6de43d9868e14641ec8021095613442598311002a0f5428e853b0e5e1a8c65981ca87cb008415c82b708160dfa155c1f902470e2c259409987923e8c1b883c30b8616f40d182a103f20b84155814b081a0f9404c8f9506320c7203dc03d1f6a2da43758681024601a64d3807b00d2382a2d8c9a700f601a46c945a99a5e16a4672403b807a00ea173c22d05ce378a2d6cd3d05ce34aa09fc23f045233cc09f8d8e8b53185469a4227844e0b9c69d44e38b7a138a2d2c3c70262074a09fc13f134d168e31486310c6a062a2cfcf9515520fca2cec1d309b2166e1f98952871f0fcc55486f48277101c09d406d89fa01b4155838e8a3736ec695811d19ed12ae4d18a9b0592296a1c2c6e51b7237e47da433189f212cc25582d1066108267788aa9068d005e10483850c520ae2001c51b002e0064001444f86aa19e2216c44f073e10b2096c59b18a5045e09681168b372fb41138c34885b241c49f890c85d3155c216428385d20a0a2ccc5430a0e0c32195ceed06560ae22c0c1ed00a50a2e2b9858102790a261448a1313f60a2c511459594520e7c490452b9f6a36a2225c9b50a55110648f8a1d07362882138c44b042d04de06f818b04e218c409b8a1884831104120459382f2198c75042838506287a2c8c9fd02fe0fa44ff43bb89720eea2c7cf9512a50a261448ae7051a297a2c4ccb31b5515ee0af813c87e714d41f9457986720cdc66f43f38132079a08bc5f10279008e01183f28007045c001456f883e25e22b6c4b909d502e605c82bc88832a546dc82371ba109161228da8848336ac71382411c6910de22084368a9b111c4d9854d09a214ae2958ac305922c122abc55715d20b444dc40ab88ce37146c28d9d01563702296c5c3045e14b22b5c1e504f1157e5898ae1059e27122aecbbb1b9d156e56a8af7058227722abc2cd0596273a28dc51b0641154652c902314ed153e720806a8a9b111c4d984d11369152e4a3854987362baa27cc4f90a9226041cd8b668a930e5c1d189728a8318ac0f343a989023bac1d4453799fe116c67e406b996636cc6c88d8300d636d2297c1b91ca50bde17b8a61133e0b3c541452d8bea0d3a115c0410435074e11581d285ef0bdc57b82d113750bde16582f68a5726d44e045278c46079a0a6ccf71b3234ac0a68dba8a373af40e0450f8c1218141d645059642199c14e435d86220d7409e43bd87920ef41e34501836a3ed227fc4771e4513e64c18b8507322daa27acda51b2a04946e6444b816a112a276ca05141a288a24ac65d092913a675e815e89cf35846d7822d1c29053608e814c89cb069c1bc44e3853a135a13fcfeb0ab202e405a827f042912160bf848513f61344539448589aa4092203c48516b228ac2678a2c877b101c1de4471915a18345474433879210cc23a847089c3069c00a44dd89463a8c7ce8be089af) (ReplayFast.packedGroup 6 0x25e302860904a9019609d8064812b1834779408f9a4e34ac6988d25024a34ba03cc4831e5a0382036cc3f1cda306a012c389070e025c74940059d963e3a001c005011e000c036813f004901b603c806d0862197404a8f311fb101ae7db806b135a273a035c2d1058a2b2a012c0250006023c0028eaf069a3d041748043016e09240358705086222b2021c25d0086029c24740b7811e00940018eaf000a0d347a082e92096108c0bd8fab15bd02ae57582cf13a1029e15282c904b9020e5728b37059e272a022cb3905a22732012c003011e00140128045010502667c783dd08e9020e001800507ba020c10e8009069a033420340839d5e03340bd8f290545011603c8431012900960898098803732cc0a64009996636f2001c0090cae000a004c00500120c9401280cb003500960048005027d00260028cbf00110076041861b01f60092004c1f9008a008400280030bca0074004808f012a3cec14f83f3066101160028cbf000a008400185e5003a002410385c503f20fcc4a981290a8e169c0fc83f3039a0bac022821d19a606f2022c3f309660a642d24009840e171c25185c5010e0d240948053035e00241878231016e0f0200ec005011e000c14f8299197e0d340fc801d008a15447be82e8808b07e40228aa903c60e344a9408381f60d8430d408182620f0a032c9dd058e26ba004caa913323c52001c005000632fc055806505360022032c0050bca029c03281eb17be0dd2032c0a7155202040558517007e07a4088403f8b1e07e2004c59b03f1000e05584ef0102142c28b808f000a00840538eb9001213fc7c785531d963a6415182db05de07c417881e901d206b40418003095a01941b7803e8013020405584ef014e145c00280f703e207a409f800882b30e7c1ce8926827f0cd42bc400981de147408883d700123302032c37106b60192088c021155206b40d58483009604fa07bc2a3014f001465f80a681df247c50f83a31441029e14a80810a16145c0558021022207e2040c0ab01ed00fe01f80ee80cb13bc28e82f51972019451282d1131100260618081014e08fc1218008810302046f040a7814e32bc0dc8ca882770b441628ad48127024c0e7408f8e12023c09d413f891a254a047c0210a12145409f86530a3200141c18349011e195c65f81f902970fcc156413f8e1202ac09dc51901ef001401680f7020502ae00280aa82071c740814123871a024c201411192a60d541f98f95034e3a6461f410d8c46131a077c19101dd040e6508b0e81d30b6c0f484cc8197128c2b6404587e6011205bc4b91d52128c0f28f15011e1a841b7816081570d347618348814f33241ac8cb081333ed45f7408f955206bc1d6408180ce00c203cd02f00db3adc0ac84ee80d70ae415b861f1fe501960e28fb51b7501166608440808710e4574403b81be0f84310803a80473f2c011403b8c5218c40c54023835a0ebc15a812a801332f46eb81bf1b1900160048005094e03b43848023086a0efc2188961093a3a740668471043a0a4c0648eeb0e4a1884767804300c212bc01d404383f20e3c7898bdd0077010c2af806a804700240768462800b002407580ed0e120f1c1e48431093a11d40028293019207fc12883b70046029402240239dd603b40fc83f30046040c607402380be016c0b980790a810016004806d0076008c002806480470f242188709093a108c1e380ed001e07e422f8081011e074c1c58022811f0a6426c82691e5a0fcc60740819f3e0a8a036c009079210c41e380ed01d6017c02d8061007607e4040829900da074c1e4843103f20b84392862104f2078c20084332066008a036c021200613647358079005201b455f408180760024032c0cd054500ee7578008804724c453f839b14f100260048023000b0a4c16f802103d6029c05280eb0532061c03284a70076183454785df09fe0d54002403b894e0b7c313831d140600ec54e406585660b7c20083c702fa019408880e90779008e004829305be008401184a701d60a6414a81f901022a3c2ef8667079a0d542b54081894e14240c0850e8047002414a81f905320a4c011800f0b3a117c09140238792002414a80ed053203ac16f802100be016c0d08023066607940d382810cce058c1ea801480470f241e382df0102058c28a85090852008a040c5170a16109c011c31306aa3cb413c40098042002419280eb01da008c14d829f207602040528059008a010c61b84a70b0615d4333808f180e0a14282408f815a016402e850b002a286426081c1011e102c1e1408180120c94011903b053e0a6c0fc80810492129c2c185750cce010c010817505c2012455483f303ce2f74734831f02a2120421283b305f102060118009064a0a6c0fc800f08be0e3c4ae4023801203b40758021004602040f880a5054617142e185bd0ae215dc0218c3708b2061c056829d038212f4086852c811f02b405b842b015d02060048023004202040fc82a30312142c2bb85c5094e03b407583250086026455483bf07e6415c7344081864a008416d82f10cae307c021803b09fe3e3c7418c16807715cc30281c10349008e004832501da03ac2d283c9004607c4052805d00b20a8c0d0803b09ba0c1201dc3250042320c0218fc71572061c19e8445011e0c12011c009064a1694007845f055600241928657183e)))) (q (q (ReplayFast.packedGroup 6 0xa0203bc0d901e101c60e0832080df0a4465c406984ea26244e684d113950186243847f09d50176010818680b3018465f805902ee01740d0406180ca01840aa80a51dc9018603281771f0201940f88cbf00ba00840bb81f500c203c40ab80d901be050403485750b0a160c037821b049501be55f8c9112c20c72034c12f049e3bb4115406180ca05dc04f8cbf00c20174010806500d205dc07880d9016607d40c884fd00de135c2b8808906de0f0a037c5cf03ae01da034c021197e0174032817701e2050406c806100a207d427780690b4a3fac0ca81271c26139c0dd851908d901a6277848515b101960fa800280b730fc0f383f3158101065688dd3036a380a014cb2f16ea0fac5c1401f8c420432004c18d07ed00160028009003b144c0014009800a00240f98002803737ec2978dba8013001400f84a7008214442838543004200742ba813d1e22092414f821d1ea609ec192834d068e03b402f805b062213040d0800905ba324415b83e502a20c72004c5110012006c22589b1085e0fa45668b490592274a004c5430a220efc01484570012097c24c824719661d040478f271b6d00a622589b102b610bc1f4839901562d2200ec0410a7e14442a2801f000a00741e682df054500760208005003e151428885070a7e150c7a985390042068c78884a9053215c4192834d068e0c5c02a80ed00be03ac1048311034201941e18081003a0b74014401d8b4e007422b825f069e14b4206806906da0022032c1a10b4e159413d802108321114648810f003a085422b825f069e02b41bb85d500fa0d9c4b4816905ca1b7434180a3006e105c541807b1b7901060018004803f001401080030a1a141c2a1801f04a20a4c1a3804112ea07fa00fc0050006141c28680210a8a150c1e7853f0a2207b415180f702c2007a014cc91056e0544050401f875a0f3c7d1834707aa0f1c029813d080a01e2003c0fb13bd00160108005003e144c079824b0652017c02d800703f205e475080f11756187c06c8106800f03cc28b810b000e05d410481e6803f0014010825304960ca42bf858300ca07b428381f30a863d4c1a88f1101e6016c02f8253094e092c054821d064a00841a380530622113c00f819101e205140a48071005208345038589010a07844d8815b07320fa459d401f86d239ec00f846480cb03cc02f84a700422c8424e8ff9180e058c0c880f1029205e40fc8667075206340f340078a2e142c090820b09c1001601080650a32145c002800702f203cc7d180f100be0dbc0c84007800a019428b850b0042197c0c985d109be0c2a002c0650a2e142c2898325004207e4037800501e6017c00383c9076a0f1c048836f012605f2003c0071d1212d408581e6800b145c28585130a320c94792900109fe001475c83f7022a00740288084812308941fb817f00a210540c24085836e14aa037c0650a2607e428b850b00420214079805f00b602fc2b881a3025205d47698371068e13141ae844f03ce01bc05c8155012204da05fc0f300b6017c28b850b077e0dbc0c880f1028a05240388029017e156400a812902ea0d1c26281e6810b0194066851303f2145c2e780f31f3a3e540b9406580ca02140f98657200e12da042c065094e0084042854503da1444283853f0a863d4c2cc900109fe3e3c1e680e501f200e407f8051025a1642042c065004207e409284b70c0a182404a8085034a04ac0a540858c1207e41708084824b01942bb8065094e0084603816300ca07e42538c07024902f62a1830c810b02f41174065804201942a2850d0a22141c0f985430682049c054808502fd05be0c4816f046e08cc6ea408585ee0cfa032c065004206fc28485150ca602120dfc3c900ca00842e78c1d057e03cc05481630216017c02d8390837b36ec1168e1a8377001400e41af81fa3a620cfc53309c906360c6832e831f114c6344185848216220bec25302e7049c259412184160d5413b81750761047e08e8121023e33a205cc2170172085208ecd551c52047468a40bb9276251a032c003017601920b7cdbb04763952093c127030a05bc11e8d2a82df08dc11a8d38824f09142288db1048634a205dc02102de049c77e80bb00be016c01440fd8c42168a07dc0370e8501960b980fb03d205f4278849f033e0e04001849d09160a340c78f5901fa06dc0328c91088a2b4413e812113ad067e07d8003200d063e0dd834a820f0cac10d40fb82e6000c08382ad044a03ec333849d04a607e41f982e10a6a063c6268306831f0b84112866704de02bc1e4837b0889041e0b9818e81f707e40b9800301e61454284825305c2063c11282ad0a6a0fcc3a9810701e20a040a28ee301f5063e0018253093d062670b8e28830f0dfc15e4185847208cc11d8d6c830308840bf41739d5e1c241c0817b08ea000c1a6805f02e605f6001825282e70084078815502ae03740a08271044a065400e833f02fd058e77b80f300be06420b0c313153a0c5410c415b929e242c4a182c1123505362a58af282773d444dd413182b618e4350412587160ab2089c3110a620e1a05ec5350559024e2b180bd012502de05b851c822310b417440258716014c01240938126063c35040fb9cd60f1207bc2df184103a6191848308dd0386049838c816f02dc49b839f152502de1d0839d1269029e19b833919c5) (q (ReplayFast.packedGroup 6 0x8e41118d98804f009c19a8044804f02a4013404580b205e432b859309de07a40038ebb011a047407f8df100b5009e2c98ebb0cae0114013800709de393c05c81c31b71009e0bc8ebb0cae027c013819900d6019c093402782f201dc08e80270652029410d404582f23a8402280770c3e023408e802706520af410d40a582f23a8430f808d0579011632b9007008a05e42c98ebb200e016405b8059013e029416889c9121e0e8c4e540a5944a2ccc14682b1000d0116022817e80bf017c4ac406b82f23a843108f5f0b26195c277900701e602340a980a900d604540db8eeb09fe0392033c179023a042c13f405f8d9e2cd2003cd171c12019c6d5805f1c66126c7138035014a046c00340a587be017e02f8ccd00b219d42a18f9d1b5638bc2508327000a345c7048e2709de019c32b81210b12001c08c8556812303344a9406182f63eaa01fc1e51ec900d604b8ce91a86019c6948035007e358424d8d5500c2024400380db1966043c37182c506de1a9c0d48d58812300fc0488d6080c300fc6b0806101230cec6ae4061821a02fc69480a51aa900fe02c8005007e150c0818061060100fe02c80050a26032c2778657019a00fa02fc05501e500e605681f51222262c048805f13a6162c05780b3137600e400289c4816707cc05640af815a017c4e9809107d20512056c05f13a602444ec80af07d60fa44e289d70e12277475789bb2096106421180ad0bb62752057c0910b4e262c23e89d901c2017c4e9858b07ce1d2436f80b3137602bc48883a31d5e275a057c9d901c2024402f89d30b16169c4c5847d07ce1d2436f80af016703841fd80b281c3038c07089a881c70244143898a81c3038408e89ba81c3038c048405f80be271402c891101c20e7c0a240e180be0382057c1f1137502460928091015e2762048c1f512220494048839f138904964ed80cd13ad02b602c891102ae0164488816905c6017c4e9858b0bee0b4c323817b01c6403436a86d7020a1cdc2918521132e27440568ee1133e2eac2cf40ad85ee02b400b859e81c327144ec80590742244202fc05f01c1038e147898a81c305641a4405f80b22444010805f024a2744540830f0c62038c070415980b22444187812513a1055e1d189d6824b0dcc04d8125073205167a989d6811f150c002808e811b051404641538c3e0aea08ec17901ba1ce207bc2a901ee25f420e898081cf039c08e414b81ce1c820a1c0e7028505260738676820b039c38f404f809e06c2062c551020a0ba2047c0c5011e00840c140c5865a12740a4408f811e181406241498306129481f813d09f603120a0c3a1128d048e09184b0807305a401c408f8042023a09bc0d1182e2bea092c91113a20e6c4ec400180020492047c001011d01c6000807080f3000403c40618002018201dc001007504c600083ba825f000418e412d8002062a095c00107a904a600083cc81ff00041d7404f8002013a077c001048d03a60008230818f000411740c58002031205cc05900b703bc02d8925074228e2049c17b14b9011e2a281f5000a141c2898e73005a3dec1a98e3918c500b60ee802c806301644a3402f812e13ba00cc0311ad634ac00c802f1955006600080311ad634ac24d8ceb1a8a019c010833714ce3ed465981210136070c0dc821d000a355469e80110006007408f804701d2151420885810032074c1e6822f00261232018cceb0a86128c0018d551a8a34ac03384a1006232ac02c8f9d000a359404383270a0234f201ec233043e08d4693403989aa02e201bc09314a636aa000c129000200dc00181f5000a007452882df05c230dc1fe403781fe2fb462d815300710006094827b01fe3f4c01b8c6717fe00f40cb86970d7600040948c6717fe08cc13d80ff181a321c0638bda800308cc619827b14a2312c0008257054e11cc101403782523f4c3448a51006e00e426d833b141104a62a180591fb104960af85d081b72da417f84991b5d006602c80191ea6036a091c2650d65048628c80be810b1684042411f8a1a000a08bc021022d047634285b4822b13b44fd41138a5207d400280da81cb0cfc072410f823e047468c811b1abd04360f981f11d5e040a07dcae307462b92021c15b13620e7c02140d18a621a840aa83f501f614c406886a105420e2c00981f881f714c43508155029203c407d85310d4205441c38319098203440898131090611dc0448011000600747bd8247025e15140f9858704e6087474580ad06fa041e19a840e81f714c4350814901a20e2c2348eaf03f1016e0ac80ee809b30fc1f9804d00b503e61e98f9281ef10842b740ed80b207e204bc0590009023e253808f012d03ae02f84ea81cb093c0c040d99fca049a03ec6290c4204ac03e40ad815a156c05fc51100b2001438481028173192c1478c128167016448840af80b20e8c48840ad815a3fbc4dd40ad859e0572055c1231cf502965898ae1059a32ca051c059068a4062038c18b00e1028632585b480832b446868040812725ec2d985af1bad023e32a84a50c0a140c29e831b0af5018e031808e812307d4002408f861e0ee40b8838c80c70c3c311863118bd0066587895107362c1a008c0110032018a044c5110005021618c83e281030c640d7407d84d606b203dc3b3052101e6057826b03650186277847900c2128c75184970326) (ReplayFast.packedGroup 6 0x4e010802d0006129c02585590a32177c7698a75040a13cc00a800918d2007c02680ec8013069c0764005805a000c01380ed000a00b403f40058012004c02580210a2e142c001867d01660014029819f0029002600180270042146428b850b005a199c04280af007e002400240858006009c01680ed00ff167c03340138006094c016800300fe07640108519010a004c0b74085805a02da03fc003004e00841b7802d01da0e2c0334021805a008203ec0fb01090166044807e807b016403e402180b200f2004c0210011009602c802480bf016402f401380b2004a038c05900e102ce01080b2811f0164047401180b2004205cc059017502de02c80b6816301640a640af8042113a056c05902b502ae01083f6802b008400a40a380b224b2050c059125d027e02c8920813b0164482409b80b225ca048c05912d9021602c8944810701644ad408180b225da03fc059129901ee02c895e80eb016448a407380b224c2037c059125501ae02c891880cb0164484405b80b2260a023c059129500a602c89128047016448d401d80b225a2002c059000a011a00dc3dd1625002e014800b14e6009c14d8028801700a40bc805b005207a4032806f00d638dc4e5800b00462cdc168865701ca2cd4277828d1c520bc400e801a80b7016c0378b2f00d6272c0b380651c6e00a40058b2900e62cdc1688657166a06f434740739dce008a02dc06500de01ac71b89cb0052002c56482c501ca016c0fd81fd155e096459a828d052a38a202dc02900ca01bc03589cb15920b140f8895703d2293403f82d51652040459781671d1a1b440a180cf161e05e402d8519166d01ae065802880b700a407882a1052a0f2a014c05900de040c28c8029166e016c0378b2f00ca2ca420d8ae502da311a02dcae500160b0c56481091e7900a60378b2f00ca2ca459b841b15ca05b4014400b80b201bc081806f165e255c0b5806b166e10640328b29087e002c57280298106311a005c06f00d62cdc4ab843f139601945948b2f02d6190c0f48a4d001601fc330806b13962cdc1648ac905a229cc12d8aaf00de2cbc0328b2902f2016c14d8b35013e0b5c591400b80d62cdc4ab843f1396027403a807300de2cbc1cc895302d60084526800b052e01ec32b802880f7037c74180850029002e16c8065165210fc4e5810100de2cbc0358b370c86106444b87170e321ac438581490e6e3d1c7c880b1074e002c06a80d316462abc58c8ecf15ae3a3a005c00b162a1bec3ae83570a4a077a035c06b087a01bc3808b2e80df0f745874065961e0f740358065165d01ae02c895680cb026c037870080b7195c0414047805a000c03540199b7a000c7158363003232ca022c24d067e038a01dc0d90069003e55880dd04f63bdc02c800f007603ec4a2404181ba3bda01dc03b00b2003c02f828f00b500ee01d828f07ba286a01dc3dd162100b604b800f8a8a39cc29f80030a26003c032802c801f025c001800f0076010409b80f518c5010673480f280773d4c2a180470a8a14fc04b85070a1a000c02981f50042144c28880df007603f4074807b163a0d4402083190505003e2a2853f0a0e144c2868021001e00ec096840d01020d92007c0970a0e1434001805303ea00842278f530a8a14fc05e81f30a2614440018045025203cc125800f002211941b5404584a601440938199000d00f60028102806b011401e8035047e08a46cb4009834e002203ec93d12b224bc4a0813912b501e626784d3014901be21380ac8097000c252804b01e612e4051854301d5012e04b804a80cb042c1c6404b80061294181810b071a030402c85430121012600180f2808716340508bad173d00960b481651231008e00182f2801b036c7c883f9188d000e0068002803b099c011400d9ea60194002801d001a01ba009c0ad0171003603281030a86019408185070a2200b408f802103e6011c025800f001a004c02181111922083c20180d10279003603281030a22044c016901f001a003c0f685450a0e047c012804900f20dac149829908123e8a025c0650096040a037c0e1015d012e2a1806f0a8a012a037c5131ea600b2025c5131ce614a42a281ed0a22011c0f98059015e012c0888cc1004a01f42c0804901de02ac14c8409081a04a41e2404b80b202bc14980491982010c648844500dd01260d5804b0091014e0298aa9187e063c73640e580b200140728a3900b2249c1cf8a2081cb0f7451540e38b9e05fa070c1f50975036e21d8c451e8d032e0f98f4100b23ae408140b388f602ca000c597000102fe14781c680532ddc01440b981ee0bd41d080f8816712242ac83f6815f165450d40ad951a254a052c0af147602943328f391459029605680af147602cc38480a4816702bc7a08a3a815b28b405680af80b224a41cf8005144502b67aa8a3a814b28fc50b8993147a029404b8a23072628cc51683a5146e0b3c0b2841f188d029651e8a3b074601644944019847208cc00c408995ca0e7c57f407182822bca035c02703f1012602984bf0719004e0db8097003a37e40db802100d60294009802d00b2040c2948545025615142948049023e0224283804706a21114038840901a1004e0168021023e000c28385290a8a0e342248013020d02967a9800280d70d8c6fc801b08b6412c586406780b2254a022c0191c26))) (q (ReplayFast.packedGroup 5 0x25c015802d0012013a01ad021006900ae1ee802a8037169c00d4035849600d40064053824e094c00640219da6012c60e400d800a0f74039800507ba00347578020801b1c245418f4100720b8c17b843b0dba1b4c0b4800d07e229ea00dc4d500a5002e005801b1665002e04183a30015014e03c8050805b00b403e400b805a002a012c02d0049014601680e4809f00b402c404d805a01a2023c02d01010116016806a808300b402d403f805a278201ec02d16d500de01480910bb61182018c3db000900ae01583f1006e2bb401f8af50b1600ac7a98af30062010401e8aa3140e167c06b8a4908aa148c091403d805600f457b8aef0bb63d0409d8a151ea62bcc01f8af509a200dc576858b02f6037477b8bab04f6008417b8c89088501060158f53016100fe066802a807b1c240154037805600dc5708f5300e100de01580311ea6018c2a48af2805f06741f9402b95e200b405c40218042299405183a314c60f7453040219ea6298c05183a3005a299200ac02d1159001e10e800680273abc002c09700060014079400987420e740234007812e0024003802d0026000c11280b6800f001c009802d0006025c00a808b0b2e407200ac007005a00ba003c0970006009c00f80130012000c11280130006173c0bf8097000e0014757802d002a002c52f8289014205a402a900d0db21a8c1cd8a6d07e6067420989fa802b000c1ef80130006173c04b8007000a3abc0208050800f025c00980c30006173c004802d03d200ac112804502fe121401b819b0d3a1ba400381210189001e2e780a7095a013473c8051000e266c66740138006004c04b80268027004c28c80950041004e0168015012e129c2c387470aaa004c004803f000a0ae4016813f00160d7c1d1803c807f00b404c8015809600b40768015005a004c04b807e802b000c53a8ed3007e197400080c7002900fe0668020803f00b40764013805a000c009802108ea12dc04784948027002400184a70a1602aa004c04f007e002400982170906000c0bd801e809f025c00480130006085c00282131d8a11ec241805c807f002400982170ac2084c01f809708f6120c00180051d8a017201fc02d1d5e05ec07682bd02a2149c392401f9dd63b140274013800602d404b80f300063bdc0024009812e00240bd801304da000c07840138006007c00986210cf1007e0bd800880271c94004c013004200b400185170012021c0f78c69029e051c0aa813101820f441c680668013008428c85170a16004c002802d0006173c00f803f0cce00240c680151d0e0794108806d095a154419f805e807f0014747401f8006008428b850b015d) (q (ReplayFast.packedGroup 4 0x36ba00acda9000f001c5dd400182f6094c32e80930afa023403b802114ea00ac00081168027004c00180308027000c0098009002e0294002817b1e820c94060808d0216005419281b7187e390200ac709136a014c64885f1025e10c400a40198192003200bc013000a3d0419280c1003e0074012802d002e0e8404e4017805a0c940608005003a006c00c8009051e007c012864b05a6006c7a0870900460b0c166800d074202b400b8c9100ca01d42c685db006a04d409980330b6a039c39f85210d8600a40178f9a8067176c2c685650ad217e42b3825103f6098c36486c70d8a1b4c352814b1dde0ffc0e5851f0e9a00cc6a340358b1a0024147864b05a60bb48068043033a1b542fc83f3020a148401b40239e821c241d08022805b0c940608005003e007401280090c96006c3848165005a0b3c01a828f05da06741c983a107e6026a01ac009059600341678f410e1201bc223839b002e167c51a402d864a030400d8018804b0024325801b1e821c240288025051e0bb40ce8035072a0fcc01f802d007900d67a0870900820114016c2cf00310076004801b000a3d043848055003a01440128057051e010402282cf00c2076c023401d800a0e8400483dd00aa3d0438480610686007404f803900f60b3c0b2858b017d00ae01a80528013) (ReplayFast.packedGroup 2 0x92025c00080050022000c010808d057a006a002c013012e03040008003004e02a400b8009000e0054165804c8003001400180970e1200647a0800900a6012c0008013001e002c0038015059e0132000c0010019006e10e803a802f08741444007800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21610 : (runProg 6 (evenMask 217) (s21610,get4 s21610 0) p21610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h34 h38 h40 h74 h76 h84 h86 h88 h98 h104 h106 h108 h118
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u82 := (R u118 (R u88 (R u86 Z1115 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s21610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4350,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1256,(R Z5232 u84 84),Z1256,Z1256⟩,⟨Z2321,(R Z6223 u82 82),Z2321,Z2321⟩,⟨(R Z3201 u54 54),(R Z7389 u108 108),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u15 Z315 15),Z4552,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1398,(R Z5557 u38 38),Z1398,Z1398⟩,⟨(R u113 Z2530 113),Z6628,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3380⟩,⟨⟨(R u15 Z622 15),Z4730,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u42 42),Z5749,(R (R u34 (R Z1736 u33 33) 34) u42 42),(R (R u34 (R Z1736 u33 33) 34) u42 42)⟩,⟨(R u113 Z2743 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3690⟩,⟨⟨Z811,Z4900,Z811,Z811⟩,⟨Z2015,Z5867,Z2015,Z2015⟩,⟨(R u106 Z3008 106),(R Z7176 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4408,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1290,(R Z5274 u84 84),Z1290,Z1290⟩,⟨Z2364,Z6282,Z2364,Z2364⟩,⟨(R u127 Z3249 127),Z7609,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u40 Z368 40),Z4586,(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u76 Z1439 76),Z5598,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z6713 u70 70) u74 74),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,Z3506⟩,⟨⟨Z691,(R (R Z4775 u38 38) u84 84),Z691,Z691⟩,⟨Z1815,Z5775,Z1815,Z1815⟩,⟨(R u63 Z2814 63),(R (R Z6989 u70 70) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨Z923,Z5111,Z923,Z923⟩,⟨(R u40 Z2049 40),(R (R Z6032 u70 70) u74 74),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3061 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4048⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4464,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1306,Z5421,Z1306,Z1306⟩,⟨(R u106 Z2393 106),Z6428,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3266 63),(R Z7702 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z465,Z4634,Z465,Z465⟩,⟨Z1503,Z5660,Z1503,Z1503⟩,⟨(R u113 Z2634 113),(R Z6768 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3566⟩,⟨⟨(R u15 Z738 15),Z4839,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u40 Z1835 40),(R Z5793 u38 38),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u88 Z2892 88),(R Z7065 u74 74),(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3859⟩,⟨⟨Z984,Z5146,Z984,Z984⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z6108 u74 74),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z3108,(R Z7257 u82 82),Z3108,Z3108⟩,Z4174⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4516,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1363,(R Z5533 u38 38),Z1363,Z1363⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6514 u94 94) u108 108),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z550 79),Z4694,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5708 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,Z6878,Z2684,Z2684⟩,Z3620⟩,⟨⟨Z758,(R Z4871 u38 38),Z758,Z758⟩,⟨Z1911,Z5828,Z1911,Z1911⟩,⟨(R u113 Z2956 113),(R Z7115 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3883⟩,⟨⟨(R Z1154 u24 24),Z5169,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2238 u108 108),(R Z6167 u74 74),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7304 u85 85),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4240 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4360,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1262,(R Z5245 u84 84),Z1262,Z1262⟩,⟨Z2329,Z6243,Z2329,Z2329⟩,⟨(R u118 Z3214 118),(R (R Z7429 u85 85) u108 108),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z328 79),Z4565,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1405,Z5564,Z1405,Z1405⟩,⟨(R u113 Z2534 113),Z6664,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3418⟩,⟨⟨(R u79 Z647 79),Z4755,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1786 u33 33),(R Z5755 u38 38),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R (R Z6921 u70 70) u94 94),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5063 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2025 u104 104),Z5902,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3018,(R Z7184 u82 82),Z3018,Z3018⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4426,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1294,(R (R Z5281 u38 38) u84 84),Z1294,Z1294⟩,⟨(R u106 Z2380 106),(R Z6300 u85 85),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),(R Z7639 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4598 u38 38),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1455,Z5606,Z1455,Z1455⟩,⟨Z2594,(R (R Z6731 u74 74) u82 82),Z2594,Z2594⟩,Z3521⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R Z4782 u84 84),(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u34 Z1820 34),Z5780,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u127 Z2840 127),(R (R Z7041 u74 74) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3823⟩,⟨⟨Z962,(R Z5118 u38 38),Z962,Z962⟩,⟨Z2095,(R Z6040 u70 70),Z2095,Z2095⟩,⟨Z3079,(R (R Z7227 u82 82) u94 94),Z3079,Z3079⟩,Z4136⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4476,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1318,(R Z5455 u38 38),Z1318,Z1318⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6436,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),(R (R Z7718 u94 94) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4644,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1510,Z5669,Z1510,Z1510⟩,⟨Z2647,Z6778,Z2647,Z2647⟩,Z3578⟩,⟨⟨(R u79 Z744 79),Z4851,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5806 u38 38),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2920 49),(R (R Z7096 u74 74) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3864⟩,⟨⟨(R Z995 u24 24),Z5153,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R Z6126 u74 74) u94 94),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2188 u74 74) u98 98) 106) u108 108)⟩,⟨(R Z3118 u108 108),(R Z7269 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4524,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1371,Z5541,Z1371,Z1371⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6524 u94 94),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3317⟩,⟨⟨(R u79 Z557 79),Z4704,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1629,Z5716,Z1629,Z1629⟩,⟨(R Z2695 u84 84),(R (R Z6889 u70 70) u74 74),(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3639⟩,⟨⟨(R u15 Z766 15),(R Z4875 u38 38),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1920,Z5835,Z1920,Z1920⟩,⟨Z2976,(R (R (R Z7123 u74 74) u94 94) u108 108),Z2976,Z2976⟩,Z3934⟩,⟨⟨(R u88 (R u86 Z1210 86) 88),Z5185,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2248,(R (R Z6176 u82 82) u85 85),Z2248,Z2248⟩,⟨(R u127 Z3154 127),Z7329,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4370,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1274,(R Z5257 u84 84),Z1274,Z1274⟩,⟨Z2343,(R Z6250 u94 94),Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R (R Z7443 u85 85) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4572,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1421,Z5579,Z1421,Z1421⟩,⟨(R u113 Z2539 113),(R Z6678 u108 108),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3460⟩,⟨⟨(R u79 Z658 79),(R Z4759 u38 38),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1797,(R Z5759 u38 38),Z1797,Z1797⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6929 u70 70),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3739⟩,⟨⟨Z879,(R Z5070 u84 84),Z879,Z879⟩,⟨(R u40 Z2035 40),Z5968,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u63 Z3036 63),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4032⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R Z4436 u38 38),(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1298,(R Z5289 u84 84),Z1298,Z1298⟩,⟨(R u106 Z2385 106),(R Z6336 u85 85),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3257 127),(R Z7662 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4606 u38 38),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1470,Z5615,Z1470,Z1470⟩,⟨(R u49 Z2609 49),(R Z6748 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3536⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R Z4817 u38 38),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u40 Z1824 40),Z5784,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u127 Z2849 127),(R (R Z7047 u74 74) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3829⟩,⟨⟨(R Z967 u84 84),Z5134,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2108 u33 33) u42 42),(R Z6068 u70 70),(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,⟨Z3088,(R Z7237 u82 82),Z3088,Z3088⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4492,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),Z5509,(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6448,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),(R (R Z7726 u94 94) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4676,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1519,(R Z5677 u38 38),Z1519,Z1519⟩,⟨Z2665,(R Z6835 u94 94),Z2665,Z2665⟩,Z3595⟩,⟨⟨(R u79 Z748 79),(R Z4859 u38 38),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1885,(R Z5810 u38 38),Z1885,Z1885⟩,⟨(R u49 Z2932 49),(R Z7104 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3874⟩,⟨⟨(R Z1046 u22 22),(R Z5157 u38 38),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2193,(R Z6148 u74 74),Z2193,Z2193⟩,⟨(R Z3122 u108 108),(R (R Z7286 u82 82) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R Z4198 u84 84)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4536,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1388,Z5547,Z1388,Z1388⟩,⟨(R u49 Z2515 49),(R Z6584 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3324⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4714,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u88 Z1650 88),(R Z5721 u38 38),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2699 u84 84),(R (R Z6901 u70 70) u82 82),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3647⟩,⟨⟨(R u79 Z786 79),Z4880,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),Z5855,(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨(R u106 Z2994 106),(R (R Z7147 u74 74) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩,(R Z3982 u84 84)⟩,⟨⟨(R u88 (R u86 Z1222 86) 88),Z5190,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6192 u82 82) u94 94),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3165 127),Z7339,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4386 u38 38),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1286,(R Z5267 u84 84),Z1286,Z1286⟩,⟨Z2348,Z6272,Z2348,Z2348⟩,⟨(R u63 Z3242 63),(R (R Z7583 u94 94) u108 108),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4578,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u76 Z1430 76),Z5584,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 (R u34 Z2544 34) 49),(R Z6687 u108 108),(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,Z3491⟩,⟨⟨Z671,Z4765,Z671,Z671⟩,⟨Z1808,Z5764,Z1808,Z1808⟩,⟨(R u118 (R u86 Z2799 86) 118),(R Z6978 u70 70),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩,Z3759⟩,⟨⟨Z888,Z5103,Z888,Z888⟩,⟨(R u40 Z2039 40),(R Z6012 u108 108),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3050 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4040⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4456,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1302,(R Z5307 u84 84),Z1302,Z1302⟩,⟨Z2389,(R Z6408 u94 94),Z2389,Z2389⟩,⟨(R u127 Z3261 127),Z7684,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4616 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1495 u85 85) u94 94),Z5643,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u113 Z2623 113),(R Z6760 u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3543⟩,⟨⟨(R u15 Z731 15),Z4824,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 (R u34 Z1831 34) 40),Z5788,(R u40 (R u34 Z1831 34) 40),(R u40 (R u34 Z1831 34) 40)⟩,⟨Z2859,(R (R Z7052 u74 74) u82 82),Z2859,Z2859⟩,Z3848⟩,⟨⟨Z974,Z5138,Z974,Z974⟩,⟨(R u106 Z2115 106),(R Z6092 u70 70),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3096,(R (R (R Z7243 u82 82) u94 94) u108 108),Z3096,Z3096⟩,Z4166⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4502,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1344,Z5522,Z1344,Z1344⟩,⟨Z2454,(R Z6475 u108 108),Z2454,Z2454⟩,⟨(R u127 Z3294 127),(R Z7788 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4684,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5698,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2670,Z6853,Z2670,Z2670⟩,Z3616⟩,⟨⟨(R u79 Z753 79),Z4866,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z5814 u38 38),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u113 Z2947 113),(R Z7110 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3879⟩,⟨⟨Z1142,(R Z5162 u38 38),Z1142,Z1142⟩,⟨Z2209,(R Z6156 u74 74),Z2209,Z2209⟩,⟨(R u63 Z3126 63),(R Z7294 u85 85),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4218 u38 38) u84 84)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4544,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1393,(R Z5551 u38 38),Z1393,Z1393⟩,⟨(R u113 Z2526 113),Z6600,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3328⟩,⟨⟨Z618,Z4722,Z618,Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5728,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6908 u70 70) u82 82),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3668⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4894,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u40 Z1981 40),Z5863,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z3004,(R (R Z7164 u74 74) u108 108),Z3004,Z3004⟩,Z3998⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z5224 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2300,(R (R Z6215 u82 82) u108 108),Z2300,Z2300⟩,⟨Z3196,(R (R Z7348 u94 94) u108 108),Z3196,Z3196⟩,(R Z4336 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4354,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1257,(R Z5236 u84 84),Z1257,Z1257⟩,⟨Z2326,(R Z6232 u82 82),Z2326,Z2326⟩,⟨(R Z3203 u54 54),Z7392,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4554 u38 38),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1399,(R Z5558 u38 38),Z1399,Z1399⟩,⟨(R u113 Z2531 113),(R Z6656 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3397⟩,⟨⟨(R u15 Z634 15),Z4732,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),Z5751,(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1737 u33 33) 34) u38 38) u42 42)⟩,⟨(R u118 Z2781 118),(R (R Z6917 u70 70) u85 85),(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3697⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4902,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2016,Z5869,Z2016,Z2016⟩,⟨(R u106 Z3010 106),(R (R Z7177 u82 82) u94 94),(R u106 Z3010 106),(R u106 Z3010 106)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4410,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1291,(R Z5275 u84 84),Z1291,Z1291⟩,⟨(R u106 Z2375 106),Z6284,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3250 127),(R Z7624 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4588,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1442 u84 84),(R Z5599 u38 38),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R Z6714 u70 70) u82 82),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3510⟩,⟨⟨Z694,(R Z4776 u84 84),Z694,Z694⟩,⟨Z1817,Z5776,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R (R Z7037 u74 74) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨Z924,Z5112,Z924,Z924⟩,⟨(R u40 Z2050 40),(R (R Z6034 u70 70) u82 82),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3062 127),(R Z7223 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4466,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1307,Z5429,Z1307,Z1307⟩,⟨Z2394,(R Z6430 u108 108),Z2394,Z2394⟩,⟨(R u63 Z3267 63),(R Z7706 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z476,Z4636,Z476,Z476⟩,⟨Z1504,Z5661,Z1504,Z1504⟩,⟨(R u113 Z2635 113),(R Z6774 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨(R u15 Z741 15),Z4848,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1836 40),(R Z5794 u38 38),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u118 (R u88 Z2898 88) 118),(R (R Z7070 u74 74) u85 85),(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩,Z3860⟩,⟨⟨Z985,Z5147,Z985,Z985⟩,⟨(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R Z6112 u74 74) u85 85),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2184 u74 74) u98 98) 106) u108 108)⟩,⟨Z3110,(R (R Z7260 u82 82) u108 108),Z3110,Z3110⟩,Z4176⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4518 u38 38),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1364,Z5538,Z1364,Z1364⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6515 u94 94) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z551 79),Z4696,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1606,Z5713,Z1606,Z1606⟩,⟨Z2687,Z6882,Z2687,Z2687⟩,Z3632⟩,⟨⟨(R u15 Z760 15),(R Z4872 u38 38),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,Z5832,Z1917,Z1917⟩,⟨(R u113 Z2958 113),(R Z7117 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3884⟩,⟨⟨(R u88 Z1161 88),Z5178,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2240 u108 108),(R Z6168 u74 74),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7321 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4242 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z4362,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z1265,(R Z5247 u84 84),Z1265,Z1265⟩,⟨Z2331,Z6244,Z2331,Z2331⟩,⟨(R u118 Z3217 118),(R (R Z7436 u85 85) u94 94),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4566,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1407,Z5573,Z1407,Z1407⟩,⟨(R u113 Z2536 113),Z6670,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3420⟩,⟨⟨(R u79 Z648 79),Z4756,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1788 u33 33),(R Z5756 u38 38),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u118 (R u86 Z2789 86) 118),(R Z6924 u70 70),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5064 u38 38) u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2027 u104 104),Z5938,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7185 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4428,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1295,(R (R Z5282 u38 38) u84 84),Z1295,Z1295⟩,⟨(R u106 Z2381 106),(R (R Z6307 u85 85) u94 94),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),(R Z7640 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z406,(R Z4600 u38 38),Z406,Z406⟩,⟨Z1456,(R Z5608 u38 38),Z1456,Z1456⟩,⟨(R u49 Z2596 49),(R (R Z6737 u74 74) u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3522⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R Z4783 u84 84),(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R u34 Z1821 34),Z5781,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u127 Z2841 127),(R (R (R Z7042 u74 74) u82 82) u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3826⟩,⟨⟨(R Z964 u84 84),Z5127,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2096,(R Z6052 u70 70),Z2096,Z2096⟩,⟨Z3085,(R (R Z7233 u82 82) u108 108),Z3085,Z3085⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4478 u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R Z5464 u38 38),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6438,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7720 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4646,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1512,Z5671,Z1512,Z1512⟩,⟨Z2654,(R Z6813 u108 108),Z2654,Z2654⟩,Z3579⟩,⟨⟨(R u79 Z745 79),Z4855,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5807 u38 38),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u49 Z2921 49),(R Z7098 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩,⟨⟨(R Z996 u24 24),Z5154,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2189,(R (R Z6128 u74 74) u94 94),Z2189,Z2189⟩,⟨Z3119,(R (R Z7278 u82 82) u108 108),Z3119,Z3119⟩,Z4186⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4530,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1376,(R Z5542 u38 38),Z1376,Z1376⟩,⟨(R u49 Z2509 49),(R Z6532 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3318⟩,⟨⟨(R u76 Z599 76),Z4706,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1630 u24 24),(R Z5717 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2696 u84 84),(R (R (R Z6890 u70 70) u74 74) u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3641⟩,⟨⟨(R u15 Z767 15),Z4877,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1922,Z5836,Z1922,Z1922⟩,⟨Z2978,(R (R Z7125 u74 74) u94 94),Z2978,Z2978⟩,Z3958⟩,⟨⟨(R u88 (R u86 Z1211 86) 88),Z5187,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2250,(R Z6184 u82 82),Z2250,Z2250⟩,⟨(R u127 Z3162 127),Z7331,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4374,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1282,(R Z5258 u84 84),Z1282,Z1282⟩,⟨Z2344,(R Z6252 u94 94),Z2344,Z2344⟩,⟨(R u63 Z3238 63),(R Z7567 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4574,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u76 Z1423 76),Z5581,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 Z2540 113),(R Z6679 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3462⟩,⟨⟨(R u79 Z659 79),Z4760,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1799,(R Z5760 u38 38),Z1799,Z1799⟩,⟨(R u118 (R u86 Z2795 86) 118),(R (R (R Z6935 u70 70) u85 85) u94 94),(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,Z3741⟩,⟨⟨(R Z885 u22 22),(R Z5071 u84 84),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u40 Z2036 40),(R Z5986 u94 94),(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u63 Z3037 63),(R (R Z7194 u82 82) u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4034⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4448,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1299,(R Z5290 u84 84),Z1299,Z1299⟩,⟨(R u106 Z2386 106),(R Z6338 u85 85),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3258 127),(R Z7679 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4608 u38 38),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1471,(R Z5621 u38 38),Z1471,Z1471⟩,⟨(R u49 Z2610 49),(R Z6752 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3539⟩,⟨⟨(R u15 Z726 15),Z4818,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1826,Z5785,Z1826,Z1826⟩,⟨(R u127 Z2850 127),(R (R (R Z7048 u74 74) u82 82) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩,⟨⟨Z969,Z5135,Z969,Z969⟩,⟨(R u106 Z2110 106),(R Z6078 u70 70),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3091,(R (R Z7239 u82 82) u94 94),Z3091,Z3091⟩,Z4152⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4494,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z5510,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6450 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7727 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4678,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5678 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2666,(R Z6836 u94 94),Z2666,Z2666⟩,Z3613⟩,⟨⟨(R u79 Z750 79),Z4860,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,(R Z5811 u38 38),Z1886,Z1886⟩,⟨(R u113 Z2940 113),(R Z7106 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3875⟩,⟨⟨(R Z1048 u22 22),(R Z5159 u38 38),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2197,(R (R Z6150 u74 74) u108 108),Z2197,Z2197⟩,⟨(R Z3123 u108 108),(R Z7287 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R Z4206 u84 84)⟩⟩,⟨⟨⟨Z249,Z4538,Z249,Z249⟩,⟨Z1389,Z5548,Z1389,Z1389⟩,⟨(R u49 Z2518 49),Z6588,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3325⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z4716,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R Z1655 u94 94),(R Z5722 u38 38),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2712 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3661⟩,⟨⟨(R u79 Z787 79),Z4882,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1977,Z5856,Z1977,Z1977⟩,⟨(R u106 Z2997 106),(R Z7149 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3990⟩,⟨⟨(R u88 (R u86 Z1223 86) 88),Z5191,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z6200 u82 82),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3166 127),Z7340,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4388 u38 38),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1287,(R (R Z5268 u38 38) u84 84),Z1287,Z1287⟩,⟨Z2351,(R Z6274 u108 108),Z2351,Z2351⟩,⟨(R u63 Z3244 63),(R Z7584 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z353,Z4580,Z353,Z353⟩,⟨(R u76 Z1432 76),Z5585,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2545 49),Z6692,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3493⟩,⟨⟨Z688,Z4767,Z688,Z688⟩,⟨Z1812,Z5765,Z1812,Z1812⟩,⟨(R u118 Z2800 118),(R Z6979 u70 70),(R u118 Z2800 118),(R u118 Z2800 118)⟩,Z3762⟩,⟨⟨(R Z889 u22 22),Z5104,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 Z2040 40),Z6016,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3051 127),(R Z7218 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4042⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4458,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1303,(R Z5308 u84 84),Z1303,Z1303⟩,⟨Z2390,Z6416,Z2390,Z2390⟩,⟨(R u127 Z3262 127),(R Z7697 u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4618 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1496 u94 94),Z5653,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2624 113),(R Z6761 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3553⟩,⟨⟨(R u15 Z732 15),Z4825,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u34 Z1832 34),(R Z5790 u38 38),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7055 u74 74),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3849⟩,⟨⟨Z978,(R Z5139 u38 38),Z978,Z978⟩,⟨(R u106 Z2116 106),(R Z6098 u70 70),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3099,(R (R Z7244 u82 82) u94 94),Z3099,Z3099⟩,Z4168⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4506,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1356,Z5529,Z1356,Z1356⟩,⟨(R u40 Z2465 40),Z6482,(R u40 Z2465 40),(R u40 Z2465 40)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4686,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5704,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2671,(R Z6858 u108 108),Z2671,Z2671⟩,Z3617⟩,⟨⟨(R u79 Z754 79),Z4867,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1899,Z5823,Z1899,Z1899⟩,⟨(R u113 Z2952 113),(R Z7112 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3880⟩,⟨⟨Z1145,(R Z5163 u38 38),Z1145,Z1145⟩,⟨Z2229,(R Z6158 u74 74),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R (R Z7296 u85 85) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),Z4546,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1394,(R Z5554 u38 38),Z1394,Z1394⟩,⟨(R u113 Z2527 113),Z6608,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3372⟩,⟨⟨(R u15 Z619 15),Z4724,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),Z5738,(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1733 u33 33) 34) u38 38) u42 42)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R Z6911 u70 70) u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3670⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4896,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u40 Z1983 40),Z5864,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u106 Z3005 106),(R Z7171 u74 74),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z4000⟩,⟨⟨Z1235,(R Z5225 u84 84),Z1235,Z1235⟩,⟨Z2312,(R (R Z6216 u82 82) u108 108),Z2312,Z2312⟩,⟨(R Z3198 u54 54),(R Z7349 u94 94),(R Z3198 u54 54),(R Z3198 u54 54)⟩,Z4338⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4356,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1259,(R Z5237 u84 84),Z1259,Z1259⟩,⟨Z2327,(R Z6234 u85 85),Z2327,Z2327⟩,⟨(R u118 Z3208 118),(R (R Z7412 u85 85) u94 94),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4556 u38 38),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1401,Z5562,Z1401,Z1401⟩,⟨(R u113 Z2532 113),Z6660,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3412⟩,⟨⟨(R u79 Z645 79),(R Z4751 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u118 Z2782 118),(R Z6919 u70 70),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3703⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5061 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2019,Z5870,Z2019,Z2019⟩,⟨(R u106 Z3011 106),(R Z7180 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z4014 u38 38)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4420,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1292,(R Z5276 u84 84),Z1292,Z1292⟩,⟨Z2376,Z6290,Z2376,Z2376⟩,⟨(R u127 Z3251 127),Z7631,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4590 u38 38),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1447,Z5600,Z1447,Z1447⟩,⟨(R u113 Z2569 113),(R Z6715 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3512⟩,⟨⟨Z695,(R Z4780 u84 84),Z695,Z695⟩,⟨Z1818,Z5778,Z1818,Z1818⟩,⟨(R u63 Z2821 63),(R (R (R Z7038 u74 74) u82 82) u85 85),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3794⟩,⟨⟨Z941,Z5113,Z941,Z941⟩,⟨(R u40 (R Z2056 u38 38) 40),(R (R Z6035 u70 70) u82 82),(R u40 (R Z2056 u38 38) 40),(R u40 (R Z2056 u38 38) 40)⟩,⟨(R u127 Z3063 127),(R Z7224 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4130⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4470,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1308,Z5453,Z1308,Z1308⟩,⟨Z2398,(R Z6432 u108 108),Z2398,Z2398⟩,⟨(R u63 Z3268 63),(R (R Z7707 u94 94) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4638,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1506,Z5662,Z1506,Z1506⟩,⟨(R u113 Z2636 113),Z6775,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3575⟩,⟨⟨(R u79 Z742 79),Z4849,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1854,(R Z5802 u38 38),Z1854,Z1854⟩,⟨(R u118 (R u88 Z2900 88) 118),(R (R (R Z7071 u74 74) u85 85) u94 94),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩,Z3861⟩,⟨⟨Z986,(R Z5148 u38 38),Z986,Z986⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),(R Z6118 u74 74),(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3112,(R Z7266 u82 82),Z3112,Z3112⟩,Z4178⟩⟩,⟨⟨⟨Z194,(R Z4520 u38 38),Z194,Z194⟩,⟨Z1366,Z5539,Z1366,Z1366⟩,⟨(R Z2503 u108 108),(R (R Z6516 u94 94) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z555 79),Z4698,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1627 u24 24),Z5714,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2690,(R (R (R Z6884 u70 70) u74 74) u82 82),Z2690,Z2690⟩,Z3633⟩,⟨⟨(R u15 Z761 15),(R Z4873 u38 38),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1918,Z5833,Z1918,Z1918⟩,⟨Z2965,(R (R Z7119 u74 74) u94 94),Z2965,Z2965⟩,Z3885⟩,⟨⟨(R u88 Z1162 88),Z5183,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2241,(R Z6170 u82 82),Z2241,Z2241⟩,⟨(R u127 Z3152 127),Z7324,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4246 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4364,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1267,(R Z5248 u84 84),Z1267,Z1267⟩,⟨Z2338,Z6246,Z2338,Z2338⟩,⟨(R u118 Z3220 118),(R (R Z7440 u85 85) u94 94),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4568,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1409,Z5575,Z1409,Z1409⟩,⟨(R u113 Z2537 113),Z6672,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3456⟩,⟨⟨(R u79 Z656 79),Z4757,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1789 u33 33),(R Z5757 u38 38),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u118 (R u86 Z2792 86) 118),(R (R Z6927 u70 70) u108 108),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5068 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2028 u104 104),(R Z5956 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3025 63),(R Z7187 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4432,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1296,(R (R Z5283 u38 38) u84 84),Z1296,Z1296⟩,⟨Z2383,(R Z6316 u85 85),Z2383,Z2383⟩,⟨(R u127 Z3255 127),(R Z7642 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4602 u38 38),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,Z5613,Z1464,Z1464⟩,⟨(R u49 Z2597 49),(R (R Z6743 u74 74) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3524⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4815,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u34 Z1822 34),Z5782,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u127 Z2846 127),(R (R Z7044 u74 74) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3827⟩,⟨⟨(R Z965 u84 84),Z5128,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2105 u33 33) u42 42),(R Z6054 u70 70),(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,⟨Z3086,(R Z7234 u82 82),Z3086,Z3086⟩,Z4142⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4480 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5470,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6440,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7723 u94 94) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4648,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1513,(R Z5674 u38 38),Z1513,Z1513⟩,⟨Z2660,(R Z6824 u108 108),Z2660,Z2660⟩,Z3589⟩,⟨⟨(R u79 Z746 79),Z4856,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5808 u38 38),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2926 49),(R Z7101 u74 74),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3868⟩,⟨⟨Z1037,Z5155,Z1037,Z1037⟩,⟨Z2191,(R Z6136 u74 74),Z2191,Z2191⟩,⟨(R Z3120 u108 108),(R Z7280 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4532,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1381,Z5543,Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z6580,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3320⟩,⟨⟨(R u76 Z608 76),Z4710,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1631 u24 24),(R Z5719 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2697 u84 84),(R (R Z6892 u70 70) u74 74),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3642⟩,⟨⟨(R u15 Z768 15),Z4878,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,Z5853,Z1923,Z1923⟩,⟨Z2983,(R (R Z7127 u74 74) u94 94),Z2983,Z2983⟩,Z3978⟩,⟨⟨(R u88 (R u86 Z1212 86) 88),Z5188,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2259,(R Z6186 u82 82),Z2259,Z2259⟩,⟨(R u127 Z3163 127),(R Z7332 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4378,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1283,(R (R Z5259 u38 38) u84 84),Z1283,Z1283⟩,⟨Z2345,Z6260,Z2345,Z2345⟩,⟨(R u63 Z3239 63),Z7575,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4576,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u76 Z1426 76),Z5582,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2541,(R Z6680 u108 108),Z2541,Z2541⟩,Z3465⟩,⟨⟨(R u79 Z660 79),Z4763,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1800,Z5762,Z1800,Z1800⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z6971 u70 70) u94 94),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3756⟩,⟨⟨(R Z886 u22 22),(R Z5072 u84 84),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u40 Z2037 40),Z5996,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u127 Z3045 127),(R (R Z7199 u82 82) u85 85),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4036⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4450,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1300,(R Z5291 u84 84),Z1300,Z1300⟩,⟨(R u106 Z2387 106),Z6402,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3259 127),(R Z7681 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4610 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1492,(R Z5623 u38 38),Z1492,Z1492⟩,⟨(R u113 Z2621 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3540⟩,⟨⟨(R u15 Z727 15),Z4822,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 (R u34 Z1829 34) 40),Z5786,(R u40 (R u34 Z1829 34) 40),(R u40 (R u34 Z1829 34) 40)⟩,⟨(R u127 Z2852 127),(R (R Z7049 u74 74) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3832⟩,⟨⟨Z972,Z5136,Z972,Z972⟩,⟨(R u106 Z2112 106),(R (R Z6083 u70 70) u108 108),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3093,(R (R Z7240 u82 82) u94 94),Z3093,Z3093⟩,(R Z4154 u38 38)⟩⟩,⟨⟨⟨Z141,Z4498,Z141,Z141⟩,⟨Z1341,Z5511,Z1341,Z1341⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6460,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7729 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4680,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5679 u38 38),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2667,(R Z6838 u94 94),Z2667,Z2667⟩,Z3614⟩,⟨⟨(R u79 Z751 79),Z4864,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z5812 u38 38),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z7107 u74 74) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3876⟩,⟨⟨Z1129,(R Z5160 u38 38),Z1129,Z1129⟩,⟨Z2198,(R (R Z6151 u74 74) u108 108),Z2198,Z2198⟩,⟨Z3124,(R Z7289 u82 82),Z3124,Z3124⟩,(R Z4210 u84 84)⟩⟩,⟨⟨⟨Z258,Z4540,Z258,Z258⟩,⟨Z1390,Z5549,Z1390,Z1390⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6591,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,Z3326⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z4718,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5723 u38 38),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2717 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3663⟩,⟨⟨(R u79 Z788 79),Z4890,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1978 40),Z5857,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u106 Z3001 106),(R (R Z7158 u74 74) u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3992⟩,⟨⟨(R u88 (R u86 Z1224 86) 88),Z5192,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z6212 u82 82),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨Z3175,(R Z7345 u94 94),Z3175,Z3175⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4400,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1288,(R Z5269 u84 84),Z1288,Z1288⟩,⟨Z2352,(R Z6276 u108 108),Z2352,Z2352⟩,⟨(R u63 Z3247 63),(R Z7585 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4582,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1433,Z5586,Z1433,Z1433⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6700,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,Z3495⟩,⟨⟨Z689,(R Z4770 u84 84),Z689,Z689⟩,⟨Z1813,Z5766,Z1813,Z1813⟩,⟨Z2806,(R (R Z6983 u70 70) u94 94),Z2806,Z2806⟩,Z3763⟩,⟨⟨Z917,Z5105,Z917,Z917⟩,⟨(R u40 Z2047 40),Z6020,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3056 127),(R Z7219 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4044⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4460,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1304,(R Z5310 u84 84),Z1304,Z1304⟩,⟨(R u106 Z2391 106),Z6420,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3263 127),(R Z7699 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4620 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5654 u38 38),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u113 Z2632 113),(R Z6763 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3557⟩,⟨⟨(R u15 Z735 15),Z4828,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u34 Z1833 34),(R Z5791 u38 38),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u118 Z2886 118),(R (R Z7057 u74 74) u94 94),(R u118 Z2886 118),(R u118 Z2886 118)⟩,Z3854⟩,⟨⟨Z979,Z5144,Z979,Z979⟩,⟨Z2135,(R (R Z6104 u74 74) u82 82),Z2135,Z2135⟩,⟨Z3101,(R (R Z7245 u82 82) u94 94),Z3101,Z3101⟩,Z4170⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4510,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1357,Z5531,Z1357,Z1357⟩,⟨(R u40 Z2471 40),Z6483,(R u40 Z2471 40),(R u40 Z2471 40)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4688,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5706,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2678,(R Z6869 u108 108),Z2678,Z2678⟩,Z3618⟩,⟨⟨(R u79 Z755 79),(R Z4868 u38 38),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1900,Z5824,Z1900,Z1900⟩,⟨(R u113 Z2953 113),(R (R Z7113 u74 74) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3881⟩,⟨⟨(R Z1151 u24 24),(R Z5164 u38 38),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2236 u108 108),(R Z6160 u74 74),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7299 u85 85),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4234 u84 84)⟩⟩,⟨⟨⟨Z300,Z4548,Z300,Z300⟩,⟨Z1395,(R Z5555 u38 38),Z1395,Z1395⟩,⟨(R u113 Z2528 113),Z6616,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3375⟩,⟨⟨(R u15 Z620 15),Z4726,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),Z5743,(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42),(R (R (R u34 (R Z1734 u33 33) 34) u38 38) u42 42)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R (R (R Z6912 u70 70) u82 82) u108 108),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3680⟩,⟨⟨(R u79 Z793 79),Z4897,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1990,Z5865,Z1990,Z1990⟩,⟨Z3006,(R (R Z7173 u82 82) u85 85),Z3006,Z3006⟩,Z4002⟩,⟨⟨Z1236,(R Z5229 u84 84),Z1236,Z1236⟩,⟨Z2318,(R Z6220 u82 82),Z2318,Z2318⟩,⟨(R Z3199 u54 54),(R Z7350 u94 94),(R Z3199 u54 54),(R Z3199 u54 54)⟩,Z4340⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4358,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1260,(R (R Z5238 u38 38) u84 84),Z1260,Z1260⟩,⟨Z2328,Z6242,Z2328,Z2328⟩,⟨(R u118 Z3211 118),(R (R Z7423 u85 85) u94 94),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4560,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1403,Z5563,Z1403,Z1403⟩,⟨(R u113 Z2533 113),Z6662,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3417⟩,⟨⟨(R u79 Z646 79),Z4754,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1774,(R Z5753 u38 38),Z1774,Z1774⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6920 u70 70),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3726⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5062 u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2024 u104 104),Z5890,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3013,(R (R Z7183 u82 82) u108 108),Z3013,Z3013⟩,(R Z4016 u38 38)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1293,(R (R Z5277 u38 38) u84 84),Z1293,Z1293⟩,⟨(R u106 Z2379 106),Z6292,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3252 127),(R (R Z7638 u94 94) u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4592 u38 38),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1452,Z5605,Z1452,Z1452⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6728 u70 70),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3517⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),(R Z4781 u84 84),(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u40 (R u34 Z1819 34) 40),Z5779,(R u40 (R u34 Z1819 34) 40),(R u40 (R u34 Z1819 34) 40)⟩,⟨(R u63 Z2826 63),(R (R Z7040 u74 74) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩,⟨⟨Z961,Z5114,Z961,Z961⟩,⟨Z2083,(R (R Z6036 u70 70) u82 82),Z2083,Z2083⟩,⟨Z3071,(R Z7226 u82 82),Z3071,Z3071⟩,Z4134⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4472,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1314,Z5454,Z1314,Z1314⟩,⟨Z2401,Z6434,Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7708 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4640,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1507,Z5668,Z1507,Z1507⟩,⟨Z2645,Z6776,Z2645,Z2645⟩,Z3577⟩,⟨⟨(R u79 Z743 79),(R Z4850 u38 38),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5803 u38 38),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2912,(R (R Z7079 u74 74) u85 85),Z2912,Z2912⟩,Z3862⟩,⟨⟨Z990,Z5152,Z990,Z990⟩,⟨(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R Z6120 u74 74),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108),(R (R u106 (R (R Z2186 u74 74) u98 98) 106) u108 108)⟩,⟨Z3115,(R (R Z7267 u82 82) u108 108),Z3115,Z3115⟩,Z4180⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4522,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1369,Z5540,Z1369,Z1369⟩,⟨(R Z2504 u104 104),(R Z6522 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3316⟩,⟨⟨(R u79 Z556 79),Z4700,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1628 u24 24),Z5715,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2694,(R (R Z6885 u70 70) u74 74),Z2694,Z2694⟩,Z3637⟩,⟨⟨(R u15 Z762 15),(R Z4874 u38 38),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1919,Z5834,Z1919,Z1919⟩,⟨Z2966,(R (R Z7122 u74 74) u94 94),Z2966,Z2966⟩,Z3886⟩,⟨⟨(R Z1181 u85 85),Z5184,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2247,(R Z6172 u82 82),Z2247,Z2247⟩,⟨(R u127 Z3153 127),(R Z7327 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4250 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4366,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1268,(R (R Z5249 u38 38) u84 84),Z1268,Z1268⟩,⟨Z2342,Z6248,Z2342,Z2342⟩,⟨(R Z3226 u94 94),(R (R Z7441 u85 85) u94 94),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z335 79),Z4570,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1412,Z5577,Z1412,Z1412⟩,⟨(R u113 Z2538 113),(R Z6676 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3458⟩,⟨⟨(R u79 Z657 79),Z4758,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1796,(R Z5758 u38 38),Z1796,Z1796⟩,⟨(R u118 Z2793 118),(R Z6928 u70 70),(R u118 Z2793 118),(R u118 Z2793 118)⟩,Z3738⟩,⟨⟨Z878,(R Z5069 u84 84),Z878,Z878⟩,⟨Z2029,(R Z5960 u74 74),Z2029,Z2029⟩,⟨(R u63 Z3031 63),(R (R Z7189 u82 82) u85 85),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4434 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1297,(R Z5288 u84 84),Z1297,Z1297⟩,⟨Z2384,(R Z6328 u85 85),Z2384,Z2384⟩,⟨(R u127 Z3256 127),(R Z7655 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4604 u38 38),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1465,Z5614,Z1465,Z1465⟩,⟨(R u49 Z2598 49),(R Z6745 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3525⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),Z4816,(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u40 Z1823 40),Z5783,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u127 Z2847 127),(R (R Z7045 u74 74) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3828⟩,⟨⟨(R Z966 u84 84),(R Z5129 u38 38),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2107 u33 33) u42 42),(R (R Z6060 u70 70) u94 94),(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3087,(R Z7235 u82 82),Z3087,Z3087⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4482,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5477 u38 38),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6446,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7724 u94 94) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,Z4674,Z512,Z512⟩,⟨Z1516,(R Z5676 u38 38),Z1516,Z1516⟩,⟨Z2664,Z6826,Z2664,Z2664⟩,Z3591⟩,⟨⟨(R u79 Z747 79),Z4858,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z5809 u38 38),Z1871,Z1871⟩,⟨(R u49 Z2927 49),(R (R Z7102 u74 74) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3873⟩,⟨⟨Z1038,Z5156,Z1038,Z1038⟩,⟨Z2192,(R Z6140 u74 74),Z2192,Z2192⟩,⟨(R Z3121 u108 108),(R (R Z7284 u82 82) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4194 u84 84)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4534,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1382,Z5545,Z1382,Z1382⟩,⟨(R u49 Z2511 49),(R Z6583 u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3321⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4712,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u88 Z1649 88),(R Z5720 u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R Z2698 u84 84),(R (R Z6895 u70 70) u74 74),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3644⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4879,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u118 Z1958 118),Z5854,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2989 u42 42),(R (R Z7140 u74 74) u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3980⟩,⟨⟨(R u88 Z1218 88),Z5189,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2263 u42 42),(R (R Z6190 u82 82) u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7338 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4384,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1285,(R Z5266 u84 84),Z1285,Z1285⟩,⟨Z2347,Z6270,Z2347,Z2347⟩,⟨(R u63 Z3240 63),Z7577,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4577,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1427,Z5583,Z1427,Z1427⟩,⟨(R u49 Z2543 49),(R Z6686 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3488⟩,⟨⟨Z669,Z4764,Z669,Z669⟩,⟨Z1801,Z5763,Z1801,Z1801⟩,⟨(R u118 (R u86 Z2798 86) 118),(R (R Z6977 u70 70) u108 108),(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,Z3758⟩,⟨⟨(R Z887 u22 22),(R Z5093 u38 38),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u40 Z2038 40),(R Z6011 u108 108),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3049 127),(R Z7215 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4454,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1301,(R Z5305 u84 84),Z1301,Z1301⟩,⟨Z2388,(R Z6406 u94 94),Z2388,Z2388⟩,⟨(R u127 Z3260 127),Z7682,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4612 u38 38),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5638,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u113 Z2622 113),(R (R Z6759 u82 82) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3542⟩,⟨⟨(R u15 Z730 15),Z4823,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u40 (R u34 Z1830 34) 40),Z5787,(R u40 (R u34 Z1830 34) 40),(R u40 (R u34 Z1830 34) 40)⟩,⟨Z2855,(R (R Z7050 u74 74) u82 82),Z2855,Z2855⟩,Z3847⟩,⟨⟨Z973,Z5137,Z973,Z973⟩,⟨(R u106 Z2113 106),(R Z6088 u70 70),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3094,(R (R Z7242 u82 82) u94 94),Z3094,Z3094⟩,(R Z4156 u38 38)⟩⟩,⟨⟨⟨Z160,Z4500,Z160,Z160⟩,⟨Z1343,Z5521,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6472,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7731 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4682,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5693,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2668,(R Z6851 u108 108),Z2668,Z2668⟩,Z3615⟩,⟨⟨(R u79 Z752 79),Z4865,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z5813 u38 38),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2946 113),(R Z7109 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3878⟩,⟨⟨Z1141,(R Z5161 u38 38),Z1141,Z1141⟩,⟨Z2199,(R (R Z6152 u74 74) u108 108),Z2199,Z2199⟩,⟨(R u63 Z3125 63),(R Z7291 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4216 u84 84)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4542,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,Z5550,Z1392,Z1392⟩,⟨(R u113 Z2525 113),Z6592,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z4720,(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5724 u38 38),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3665⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4891,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u40 Z1980 40),Z5860,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u106 Z3003 106),(R (R Z7163 u74 74) u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3994⟩,⟨⟨(R u88 Z1228 88),(R Z5222 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2295,(R (R Z6214 u82 82) u108 108),Z2295,Z2295⟩,⟨Z3177,(R Z7347 u94 94),Z3177,Z3177⟩,(R Z4334 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4406,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1289,(R Z5273 u84 84),Z1289,Z1289⟩,⟨Z2358,Z6280,Z2358,Z2358⟩,⟨(R u127 Z3248 127),(R Z7587 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u40 Z366 40),Z4584,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u76 Z1436 76),Z5597,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2550 49),Z6708,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3496⟩,⟨⟨Z690,(R Z4774 u84 84),Z690,Z690⟩,⟨Z1814,Z5774,Z1814,Z1814⟩,⟨(R u63 Z2811 63),(R (R Z6986 u70 70) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3769⟩,⟨⟨Z922,(R Z5106 u38 38),Z922,Z922⟩,⟨(R u40 Z2048 40),(R (R Z6030 u70 70) u74 74),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3057 127),(R Z7221 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4046⟩⟩,⟨⟨⟨(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98),Z4462,(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98),(R (R (R (R Z87 u70 70) u74 74) u82 82) u98 98)⟩,⟨Z1305,(R Z5312 u84 84),Z1305,Z1305⟩,⟨(R u106 Z2392 106),Z6426,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u63 Z3265 63),(R Z7701 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z455 u74 74),Z4628,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1501,Z5659,Z1501,Z1501⟩,⟨(R u113 Z2633 113),Z6767,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3559⟩,⟨⟨(R u15 Z737 15),Z4838,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u34 Z1834 34),(R Z5792 u38 38),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R (R Z7063 u74 74) u108 108),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩,Z3858⟩,⟨⟨Z980,Z5145,Z980,Z980⟩,⟨(R u106 Z2168 106),(R Z6106 u74 74),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3106,(R (R Z7247 u82 82) u94 94),Z3106,Z3106⟩,Z4172⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4514,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1362,Z5532,Z1362,Z1362⟩,⟨Z2477,(R Z6500 u94 94),Z2477,Z2477⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4692,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5707,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2681,(R Z6875 u108 108),Z2681,Z2681⟩,Z3619⟩,⟨⟨(R u79 Z757 79),(R Z4870 u38 38),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1906,Z5825,Z1906,Z1906⟩,⟨(R u113 Z2955 113),(R Z7114 u74 74),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3882⟩,⟨⟨(R Z1153 u24 24),Z5168,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2237 u108 108),(R Z6166 u74 74),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3136 63),(R Z7303 u85 85),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4238 u84 84)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4550,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1396,(R Z5556 u38 38),Z1396,Z1396⟩,⟨(R u113 Z2529 113),Z6620,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3378⟩,⟨⟨(R u15 Z621 15),Z4728,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),Z5747,(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨(R u113 Z2738 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3686⟩,⟨⟨(R u79 Z794 79),Z4898,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2003,Z5866,Z2003,Z2003⟩,⟨(R u106 Z3007 106),(R Z7175 u82 82),(R u106 Z3007 106),(R u106 Z3007 106)⟩,Z4006⟩,⟨⟨Z1247,(R Z5231 u84 84),Z1247,Z1247⟩,⟨Z2319,(R Z6222 u82 82),Z2319,Z2319⟩,⟨Z3200,(R Z7352 u94 94),Z3200,Z3200⟩,Z4346⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21610 ok21610)
