import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s30586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 7969939296925250109496) (lf 57349)) (node (lf 1035923583015338118) (lf 1008926169741606936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7315628107) (lf 122610042732580) (lf 7315628107) (lf 7315628107)) (node (lf 1990771) (lf 1062926485121630220) (lf 1990771) (lf 1990771))) (node (node (lf 900799099506311300) (lf 819750800632234030) (lf 13288407110) (lf 900799099506311300)) (node (lf 100617462112403) (lf 8855401024664405458996) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215151174) (lf 122609640030268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980598971) (lf 972858889278554132) (lf 16980598971) (lf 16980598971))) (node (node (lf 5570224147) (lf 981897979403911246) (lf 5570224147) (lf 5570224147)) (node (lf 3825655833) (lf 8265105225299742343240) (lf 3825655833) (lf 3825655833)) (node (lf 15101305051) (lf 630578717038575624) (lf 15101305051) (lf 15101305051)) (node (lf 2105537) (lf 6979813412) (lf 2105537) (lf 2105537))) (node (node (lf 14832279693) (lf 9298023783451228373008) (lf 14832279693) (lf 14832279693)) (node (lf 125357748953282) (lf 1004400582834143244) (lf 125357748953282) (lf 125357748953282)) (node (lf 7047274567) (lf 9127297032) (lf 7047274567) (lf 7047274567)) (node (lf 3326269) (lf 129753513033766) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1204363) (lf 3359103) (lf 972888576092618812) (lf 1204363)) (node (lf 58827831894059) (lf 864786791604420654) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813078204559) (lf 12819152934) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329415253) (lf 9002920912068589207564) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476885643) (lf 864790088998453300) (lf 118761349382226) (lf 11476885643)) (node (lf 33538661834789) (lf 963870381587464246) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287348821) (lf 1099000917779185732) (lf 53332287348821) (lf 53332287348821)) (node (lf 139105067245805) (lf 8707773011286746021908) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182836929063844724740) (lf 1008926176385433690) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124557991190806554) (lf 1008926169741606996) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 106390194929471084095537184) (lf 7969660047360073564168) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440913) (lf 972888576092618788) (lf 3440913) (lf 3440913))) (node (node (lf 778255) (lf 1080959575597105176) (lf 778255) (lf 778255)) (node (lf 118210990497927) (lf 105012756545548) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 111059801817096) (lf 7315742795) (lf 7315742795)) (node (lf 3260743) (lf 882798992432857130) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630814725) (lf 864770297789153296) (lf 134148204068924) (lf 4630814725)) (node (lf 15839084684) (lf 6863008549512073887796) (lf 15839084684) (lf 15839084684)) (node (lf 102158438002440724053245970) (lf 105014769811498) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896951) (lf 1098955282677825548) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973579) (lf 1080963977066709046) (lf 972892975212986450) (lf 1140973579)) (node (lf 101716973740181) (lf 963872580610719802) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384969) (lf 1099000918181838922) (lf 14564384969) (lf 14564384969)) (node (lf 1007727) (lf 1062930883168501780) (lf 1007727) (lf 1007727))) (node (node (lf 14429642887) (lf 1008885487810838544) (lf 14429642887) (lf 14429642887)) (node (lf 1423205656064114740) (lf 105012487553032) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1892581) (lf 74773770305544) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1098997064119549988) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 864793387331960856) (lf 1318945) (lf 1318945)) (node (lf 57730333745221) (lf 909832138022010900) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 9002983960264349253640) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293523) (lf 107764085456946) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355835527) (lf 105557411520536) (lf 134153572876356) (lf 13355835527)) (node (lf 1974447) (lf 8855301945472603127860) (lf 1974447) (lf 1974447)) (node (lf 64327135158341) (lf 122607895019576) (lf 64327135158341) (lf 64327135158341)) (node (lf 17248985273) (lf 9002758786880050085908) (lf 17248985273) (lf 17248985273))) (node (node (lf 10035172900632860393480) (lf 981891934036115520) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 1008911876090396736) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191345281055680184474) (lf 16376389748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958111) (lf 11945787428) (lf 1958111) (lf 1958111))) (node (node (lf 6107389979) (lf 8264952072126085890064) (lf 6107389979) (lf 6107389979)) (node (lf 12953526433) (lf 945860934235734024) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 93467615510536) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 972868784883204134) (lf 3522863) (lf 3522863))) (node (node (lf 417827) (lf 981894675969933336) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 122607894986788) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 909804095509135372) (lf 16175194319) (lf 16175194319)) (node (lf 3473761) (lf 990893079265771576) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155655) (lf 3277173) (lf 9003002001051137835064) (lf 155655)) (node (lf 2617548809) (lf 6862999539014284247086) (lf 2617548809) (lf 2617548809)) (node (lf 6241689613) (lf 6980100132) (lf 6241689613) (lf 6241689613)) (node (lf 7718199347) (lf 107761535320076) (lf 7718199347) (lf 7718199347))) (node (node (lf 109960827576452) (lf 900815593925050414) (lf 115462277578826) (lf 109960827576452)) (node (lf 102816619585683) (lf 9298167918430513791028) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038389123694614) (lf 1004411581708681284) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250171) (lf 7453367392674450538516) (lf 16846250171) (lf 16846250171))) (node (node (lf 10403094675) (lf 1080977173353726030) (lf 10403094675) (lf 10403094675)) (node (lf 4362543129) (lf 8855446071655795523656) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 7453115184498247565320) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 909834881834975268) (lf 3187075) (lf 3187075))) (node (node (lf 120957017735308) (lf 9298059812248247402512) (lf 120957017735308) (lf 120957017735308)) (node (lf 125357547602052) (lf 122604942229516) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911047) (lf 1098953083654209544) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 8117540261217354580006) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 107215269134371) (lf 14764703804) (lf 1597587)) (node (lf 10994736881380117200906) (lf 8855337970971087274030) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 999912930287337614) (lf 1004421475300212774) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727329169461) (lf 9396092940) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 1008905283517022260) (lf 134154512400466) (lf 1155085)) (node (lf 64324987412517) (lf 1135007169977679926) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348761) (lf 1004418178912763974) (lf 53332287348761) (lf 53332287348761)) (node (lf 141304224719069) (lf 9932963860) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12147925139) (lf 1080987068958376032) (lf 12147925139) (lf 12147925139)) (node (lf 138001260044443) (lf 1135030259721961556) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890961569) (lf 9002677715489687502856) (lf 123709890961569) (lf 123709890961569)) (node (lf 3178773) (lf 14093533220) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 864790088797028376) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 1098983321835044876) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 118756383326216) (lf 16846266603) (lf 16846266603)) (node (lf 3490121) (lf 8117540263416377835562) (lf 3490121) (lf 3490121)))) (node (node (node (lf 10000375941) (lf 107212048072720) (lf 9002902928456405270596) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 8043600170231632674868) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1089990970954113218) (lf 122607492366386) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023655) (lf 9932406804) (lf 2023655) (lf 2023655))) (node (node (lf 5301985295) (lf 900827140340645946) (lf 9003002015344788996178) (lf 5301985295)) (node (lf 101167217918100) (lf 1135009369000935482) (lf 101167217918100) (lf 101167217918100)) (node (lf 51133398278219) (lf 14496292952) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 91263491948580) (lf 2105595) (lf 2105595))) (node (node (lf 31337759285257) (lf 6715398548333900709904) (lf 31337759285257) (lf 31337759285257)) (node (lf 516151) (lf 860285394489851912) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 6567788562548890320904) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 129749620686884) (lf 3260709) (lf 3260709))) (node (node (lf 4362346513) (lf 1008908577555300376) (lf 4362346513) (lf 4362346513)) (node (lf 12101532535098123534344) (lf 14966489108) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175177957) (lf 1062924286098735112) (lf 16175177957) (lf 16175177957)) (node (lf 3490135) (lf 118759201898546) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 109964249595928) (lf 9002956971651933814852) (lf 7305658333200028598407)) (node (lf 1974417) (lf 7896107282434980642868) (lf 1974417) (lf 1974417)) (node (lf 64327672078421) (lf 12819300408) (lf 64327672078421) (lf 64327672078421)) (node (lf 140753999134904) (lf 7748434233061047418900) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1224996691971784712) (lf 1080969474624847936) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 100617327796375) (lf 9298122889031309770816) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1062972121699680338) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 1098976173398310948) (lf 8658067569) (lf 8658067569))) (node (node (lf 1794203) (lf 819734302656217104) (lf 1794203) (lf 1794203)) (node (lf 565315) (lf 105012488110088) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 7969795155348894924808) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 1098969576328626214) (lf 3309875) (lf 3309875))) (node (node (lf 3557072901) (lf 963883575726948376) (lf 3557072901) (lf 3557072901)) (node (lf 6107521035) (lf 122608700391460) (lf 6107521035) (lf 6107521035)) (node (lf 16040911055) (lf 1062926485121433612) (lf 16040911055) (lf 16040911055)) (node (lf 3162467) (lf 7305793459875714990136) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 945863679390810172) (lf 1138821)) (node (lf 7046750217) (lf 8043591159733843034158) (lf 7046750217) (lf 7046750217)) (node (lf 1495245658788495372) (lf 134155384815652) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 16443662515) (lf 8707745985290935238668) (lf 16443662515) (lf 16443662515))) (node (node (lf 2885787659) (lf 981880387217866798) (lf 129755928952906) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 7379562420672666271798) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311441649815) (lf 14966882372) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 8117450179329202356244) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 123151745450051) (lf 14161207443) (lf 14161207443)) (node (lf 12953526453) (lf 1008919572671791182) (lf 12953526453) (lf 12953526453)) (node (lf 1843423) (lf 630578721601978376) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 990899676335603748) (lf 3326211) (lf 3326211))) (node (node (lf 270359) (lf 1134986279256752144) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 909832137485139980) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15503777959) (lf 7748515291257270468616) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 990883184466690086) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 878297594512916496) (lf 1098993765584617532) (lf 1409359877)) (node (lf 12550758539) (lf 981880382318870574) (lf 12550758539) (lf 12550758539)) (node (lf 1728595) (lf 860288695306485802) (lf 1728595) (lf 1728595)) (node (lf 112434676543674628493180980) (lf 9002956940865608237068) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 9731940491) (lf 837769597188259894) (lf 134154915053656) (lf 9731940491)) (node (lf 64325524332597) (lf 9298239977124063477814) (lf 64325524332597) (lf 64325524332597)) (node (lf 48933972287513) (lf 1099000917913403462) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153060609606975724) (lf 945837292588253204) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3691192343) (lf 819734300642705424) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998013082) (lf 9298167937122211463254) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1153045214564941984) (lf 74770817515528) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375385) (lf 15838576676) (lf 3375385) (lf 3375385))) (node (node (lf 1269903) (lf 1008905279020367896) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 1004393986301149204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 134149546344456) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 828760194950823986) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1105927) (lf 95668450738200) (lf 909834883848290372) (lf 1105927)) (node (lf 11745419407) (lf 837768492375031860) (lf 11745419407) (lf 11745419407)) (node (lf 8929206034056095482002) (lf 12819251250) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1098959680723779604) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222795) (lf 900827140743299136) (lf 1062968266563846232) (lf 11745222795)) (node (lf 1499191) (lf 8265042170506912530496) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 14967079004) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 972868784883023908) (lf 2105535) (lf 2105535))) (node (node (lf 84626873552489231146975240) (lf 8855220860888101011472) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 882810539452432392) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 7305658325498614562824) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 93469628776486) (lf 3162411) (lf 3162411))) (node (node (lf 1581217) (lf 105558753935384) (lf 1581217) (lf 1581217)) (node (lf 119310502125705) (lf 1062972117538930708) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 6567707499954620760076) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 7969939293626715226162) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1140924421) (lf 117660831105048) (lf 9002983993249698086980) (lf 1140924421)) (node (lf 32439284441139) (lf 9298059832039456702516) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610133) (lf 105015709335608) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753864687800) (lf 9002812830075578630164) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 9731940489) (lf 109964249694280) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 8855446067257749012544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241869909) (lf 1062968272133914712) (lf 6241869909) (lf 6241869909)) (node (lf 8657969217) (lf 972878680487821348) (lf 8657969217) (lf 8657969217))) (node (node (lf 14698111115) (lf 837748701165731856) (lf 14698111115) (lf 14698111115)) (node (lf 1614019) (lf 1098983321566609416) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 828737102253850632) (lf 7852564549) (lf 7852564549)) (node (lf 3473719) (lf 882796793409601574) (lf 3473719) (lf 3473719))) (node (node (lf 3691372583) (lf 119852807913496) (lf 3691372583) (lf 3691372583)) (node (lf 1053962173398212802) (lf 122609103093796) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 801717703512834060) (lf 1974385) (lf 1974385)) (node (lf 3342691) (lf 891813888269008952) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1062957271447273532) (lf 1138823)) (node (lf 7046897673) (lf 819750795330633774) (lf 7046897673) (lf 7046897673)) (node (lf 12322920488879339946054) (lf 122606687060006) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16846315699) (lf 111060070252556) (lf 16846315699) (lf 16846315699))) (node (node (lf 11476770955) (lf 1080971124630487086) (lf 8707836091368343273546) (lf 11476770955)) (node (lf 33538930286643) (lf 900819986669961270) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061571222) (lf 107764958167108) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419804) (lf 108861583835156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 981902379597906006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487963) (lf 981902372551442516) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843297) (lf 666607515668217864) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 13288128548) (lf 3244301) (lf 3244301))) (node (node (lf 221199) (lf 810743593928343576) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 1004418175020449804) (lf 118211393167559) (lf 118211393167559)) (node (lf 7584161893) (lf 9002893888271801679880) (lf 7584161893) (lf 7584161893)) (node (lf 3293509) (lf 9003074048749571244070) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483134469) (lf 878301992559493136) (lf 120953259130940) (lf 2483134469)) (node (lf 1400973) (lf 8855401021365870575662) (lf 1400973) (lf 1400973)) (node (lf 50033618214931) (lf 11409285162) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980549861) (lf 9002983962463372509196) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940485) (lf 963877534855512118) (lf 15838576744) (lf 9731940485)) (node (lf 33538661720085) (lf 900822185693216826) (lf 33538661720085) (lf 33538661720085)) (node (lf 12691792317210438565912) (lf 972888583004946506) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153060609204256988) (lf 8707836061681529323540) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5838921751) (lf 927820693310210064) (lf 5838921751) (lf 5838921751)) (node (lf 68723570860085) (lf 860264503768612872) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 9127100424) (lf 876647) (lf 876647)) (node (lf 3522841) (lf 1098993765584617508) (lf 3522841) (lf 3522841))) (node (node (lf 1564823) (lf 900819985864507416) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 1004403881905946644) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 9002956938666584981512) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 972875381952970802) (lf 3539279) (lf 3539279)))) (node (node (node (lf 10134560903) (lf 100066497314840) (lf 118760409858116) (lf 10134560903)) (node (lf 131403384971431) (lf 864790090139303988) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972369429) (lf 1004421476105519154) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577896665) (lf 7748380189865518874644) (lf 16577896665) (lf 16577896665))) (node (node (lf 13892968591) (lf 107215269298240) (lf 1099008059235991656) (lf 13892968591)) (node (lf 93696104730989123407855638) (lf 8265069192104676802624) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733373595) (lf 15838576735) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 11408850980) (lf 2056383) (lf 2056383))) (node (node (lf 84628054252200188107210760) (lf 7084360451406527102992) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11806492703664705601592) (lf 909832137216704520) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 747672311913824264) (lf 1990851) (lf 1990851)) (node (lf 3359023) (lf 7231952430489609371686) (lf 3359023) (lf 3359023))) (node (node (lf 1335331) (lf 1080969471201902616) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 105015306240036) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584210991) (lf 747674506507878412) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 9003001997752602951730) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899151881) (lf 131954482479128) (lf 1062957271447568452) (lf 4899151881)) (node (lf 92487031319406406334308386) (lf 981883680853753908) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135043605) (lf 122608834625596) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 882786895388966932) (lf 8255135803) (lf 8255135803))) (node (node (lf 1204243) (lf 1080973874818842696) (lf 1204243) (lf 1204243)) (node (lf 3825655861) (lf 981894675970031688) (lf 3825655861) (lf 3825655861)) (node (lf 68725987057749) (lf 134153237332072) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050849) (lf 107756703416356) (lf 17249050849) (lf 17249050849))) (node (node (lf 14832328845) (lf 864770298930003984) (lf 14832328845) (lf 14832328845)) (node (lf 1613893) (lf 122604942032908) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 7969822176946659196936) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 111061815083046) (lf 3391803) (lf 3391803))) (node (node (lf 127005338427527) (lf 981902372551442456) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 115461539381284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200706664) (lf 882782497342455820) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3375473) (lf 120958627840056) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 972878681561825336) (lf 90117)) (node (lf 1035927981061849222) (lf 1080987063388209176) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241738765) (lf 120959097602084) (lf 6241738765) (lf 6241738765)) (node (lf 7986913395) (lf 1098955282677465100) (lf 7986913395) (lf 7986913395))) (node (node (lf 900799099506311300) (lf 837765199141748782) (lf 129755660517446) (lf 900799099506311300)) (node (lf 133602945179827) (lf 8265123228703135580212) (lf 133602945179827) (lf 133602945179827)) (node (lf 103366625961301253300994070) (lf 122610042732604) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846315739) (lf 990873288056471572) (lf 16846315739) (lf 16846315739))) (node (node (lf 5570256915) (lf 1008919577168183374) (lf 5570256915) (lf 5570256915)) (node (lf 4362543157) (lf 8855401035659521736776) (lf 4362543157) (lf 4362543157)) (node (lf 16980353243) (lf 6124949611188743929864) (lf 16980353243) (lf 16980353243)) (node (lf 17248952545) (lf 129749620326436) (lf 17248952545) (lf 17248952545))) (node (node (lf 87971266199692) (lf 900799095949033488) (lf 87971266199692) (lf 87971266199692)) (node (lf 109964384813188) (lf 860288693293219852) (lf 109964384813188) (lf 109964384813188)) (node (lf 7047274535) (lf 972852292208787464) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 134151559610406) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3383707) (lf 990902974870536252) (lf 1335435)) (node (lf 10994520702000933650442) (lf 8043645202929371578414) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 131405532717199) (lf 11140849702) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415221) (lf 115458116829196) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 13624369291) (lf 900827139937992756) (lf 120960372670546) (lf 13624369291)) (node (lf 33538661834773) (lf 981884780365381686) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106603593) (lf 1004413780866187334) (lf 48934106603593) (lf 48934106603593)) (node (lf 139105067245789) (lf 115458653700116) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83418980840614172431630340) (lf 1080983768276009050) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 1080983764853276756) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 8117233999950018412552) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3457297) (lf 990902974870536228) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 1135002771930857496) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 122604942589964) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 7969903241739952013320) (lf 7315742763) (lf 7315742763)) (node (lf 3293511) (lf 115460130095146) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9463472261) (lf 878307490117713936) (lf 108864805060676) (lf 9463472261)) (node (lf 1433647) (lf 7084369478396991160372) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1062972119015325738) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 9003074034455920082956) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973575) (lf 1080971125167358006) (lf 9002984000946279481426) (lf 1140973575)) (node (lf 134702591025331) (lf 981886979388637242) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101272265) (lf 14094426194) (lf 15101272265) (lf 15101272265)) (node (lf 974959) (lf 1098959680724336660) (lf 974959) (lf 974959))) (node (node (lf 14429905047) (lf 1080943082922508304) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656265465908) (lf 122604673597448) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 1925349) (lf 1062924286098178056) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 120953259130916) (lf 3178789) (lf 3178789))) (node (node (lf 2214797329) (lf 900822184887795736) (lf 2214797329) (lf 2214797329)) (node (lf 48933166948361) (lf 1004413777510744084) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177963) (lf 990866691792273416) (lf 16175177963) (lf 16175177963)) (node (lf 3342675) (lf 7969876243231931924530) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11208417415) (lf 105564055535640) (lf 7969939303522319876164) (lf 11208417415)) (node (lf 16174669969) (lf 9298023803242437673012) (lf 16174669969) (lf 16174669969)) (node (lf 46734814781461) (lf 882810542673657912) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443449529) (lf 93468420816916) (lf 16443449529) (lf 16443449529))) (node (node (lf 10035172900632860393480) (lf 1008911880586788928) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 1080969471202066496) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 1004421478253002834) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958079) (lf 972875381952888868) (lf 1958079) (lf 1958079))) (node (node (lf 1269907) (lf 8855247882485865283600) (lf 1269907) (lf 1269907)) (node (lf 17248559289) (lf 1004418174752014344) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 8117333079141820743688) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 990883183661121574) (lf 3162419) (lf 3162419))) (node (node (lf 1368227) (lf 1008916274136809496) (lf 1368227) (lf 1368227)) (node (lf 6107553867) (lf 12818284580) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 9395535884) (lf 16175194287) (lf 16175194287)) (node (lf 3490145) (lf 101162049568824) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3309941) (lf 9003074058645175894072) (lf 155659)) (node (lf 7046750245) (lf 7084360467899201519662) (lf 7046750245) (lf 7046750245)) (node (lf 7315431437) (lf 129755190755364) (lf 7315431437) (lf 7315431437)) (node (lf 16577896691) (lf 7969876222341210996748) (lf 16577896691) (lf 16577896691))) (node (node (lf 1138699) (lf 900827139535339566) (lf 118760812511306) (lf 1138699)) (node (lf 133603213631667) (lf 9298239976024551850036) (lf 133603213631667) (lf 133603213631667)) (node (lf 119311441748167) (lf 1004413780731969604) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 107762072190996) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013707411) (lf 117660831105108) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719541) (lf 9298167929425630068808) (lf 106115288719541) (lf 106115288719541)) (node (lf 778331) (lf 76974940848136) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 13153894436) (lf 3219847) (lf 3219847))) (node (node (lf 120956615032972) (lf 963849490866536464) (lf 120956615032972) (lf 120956615032972)) (node (lf 1630279) (lf 882810539720867852) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 7305793433487435923464) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 972868785957175334) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7158066364012550996100) (lf 109964249595939) (lf 852028) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 927837186387722286) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998050958) (lf 91266445205542) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781798452) (lf 129751768203276) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140957195) (lf 1008913530995081268) (lf 120960775323736) (lf 1140957195)) (node (lf 64324987412501) (lf 8855401025763917086774) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106505241) (lf 1004421477447696454) (lf 48934106505241) (lf 48934106505241)) (node (lf 141304224653533) (lf 134150351650836) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12147925125) (lf 1135030264486920288) (lf 12147925125) (lf 12147925125)) (node (lf 855786745484361882) (lf 1135039055815114836) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564942040) (lf 747672307484622856) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277077) (lf 14496235556) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 900818886352863256) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 1099000914021089292) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 120955406614536) (lf 15906726091) (lf 15906726091)) (node (lf 3539273) (lf 1098971775352242218) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13221601413) (lf 963877532305375248) (lf 111063828348996) (lf 13221601413)) (node (lf 11745452199) (lf 8264961099116549947444) (lf 11745452199) (lf 11745452199)) (node (lf 981902380672499858) (lf 882810542271004722) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023639) (lf 945837291111481364) (lf 2023639) (lf 2023639))) (node (node (lf 9731956875) (lf 107214866645050) (lf 1098993765584797778) (lf 9731956875)) (node (lf 134152768102578) (lf 9298167921729048674362) (lf 134152768102578) (lf 134152768102578)) (node (lf 50033349713947) (lf 14967046232) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105591) (lf 882796790993436708) (lf 2105591) (lf 2105591))) (node (node (lf 48929945329673) (lf 7379481334988652527632) (lf 48929945329673) (lf 48929945329673)) (node (lf 516143) (lf 860288693024784392) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 6789149491433807593480) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 134148204068900) (lf 3309861) (lf 3309861))) (node (node (lf 6509830161) (lf 1135009369000722456) (lf 6509830161) (lf 6509830161)) (node (lf 12101532535098123517960) (lf 1004423673115541524) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16980517101) (lf 1098953083654569992) (lf 16980517101) (lf 16980517101)) (node (lf 3211609) (lf 11946229810) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1122313) (lf 113262784528408) (lf 8117540277710028996676) (lf 1122313)) (node (lf 16174817425) (lf 8043681235024925491252) (lf 16174817425) (lf 16174817425)) (node (lf 51133264076821) (lf 12348809272) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153056760913395896) (lf 7969795161945964691476) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1224996691971768328) (lf 1080971125838446656) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 7010591510958326464662) (lf 8265123235300205346880) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817045) (lf 1098993770618060882) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 101159096746020) (lf 8658067553) (lf 8658067553))) (node (node (lf 12550627475) (lf 8855256889685120040976) (lf 12550627475) (lf 12550627475)) (node (lf 581699) (lf 74773770788872) (lf 581699) (lf 581699)) (node (lf 7852630117) (lf 8117369107938839773192) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 107763280150566) (lf 3326259) (lf 3326259))) (node (node (lf 6778429477) (lf 1008919572671741976) (lf 6778429477) (lf 6778429477)) (node (lf 50033081278475) (lf 108864469516324) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 91268860657676) (lf 16040911023) (lf 16040911023)) (node (lf 3195235) (lf 107764488110136) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 972885277557686332) (lf 1204357)) (node (lf 3825508361) (lf 8264952088618760306734) (lf 3825508361) (lf 3825508361)) (node (lf 1495254456089526284) (lf 801731999512805414) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 16577880275) (lf 9002893890470824935436) (lf 16577880275) (lf 16577880275))) (node (node (lf 5033517067) (lf 1008901984982138926) (lf 7969939306820854759498) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 864791189650931766) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 118211661586583) (lf 1004418178778546244) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 882786897804951572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 123158389325908) (lf 12013756563) (lf 12013756563)) (node (lf 105565532897460) (lf 1080977167783460942) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827035) (lf 8707493781512778776584) (lf 1827035) (lf 1827035)) (node (lf 3482023) (lf 107759119400996) (lf 3482023) (lf 3482023))) (node (node (lf 270351) (lf 8855401004873196158992) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 9396019212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 7969876220142187741192) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178821) (lf 8707854085975643488294) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 810737552788455440) (lf 990910671452045372) (lf 2483101701)) (node (lf 15772115115) (lf 1008901980485746734) (lf 15772115115) (lf 15772115115)) (node (lf 50033618231379) (lf 882810541734133802) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101521842143284) (lf 8117540246923703418892) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 9731940491) (lf 864791194952532022) (lf 14764802140) (lf 9731940491)) (node (lf 31339638464533) (lf 7379562422871689527354) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287234073) (lf 13557555274) (lf 53332287234073) (lf 53332287234073)) (node (lf 1153060609606975708) (lf 9002956945263654748180) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5838675991) (lf 837748699420622864) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 9298239994716249522262) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564909216) (lf 882780298319003656) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424537) (lf 16375513124) (lf 3424537) (lf 3424537))) (node (node (lf 1564827) (lf 1080962874132037656) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 860280997248581652) (lf 1646665) (lf 1646665)) (node (lf 16846250187) (lf 7969939270536971042824) (lf 16846250187) (lf 16846250187)) (node (lf 3408207) (lf 9002839868166017318962) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4764803079) (lf 107214061027352) (lf 8707773037675025088580) (lf 4764803079)) (node (lf 16040452263) (lf 8264979113515059462196) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076883) (lf 11946156082) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781975) (lf 6567788569145960087572) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706443) (lf 927847081589604387) (lf 1098997064119681112) (lf 13892706443)) (node (lf 31339772796967) (lf 8855337980866691924032) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 1564776) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056439) (lf 990883183660941348) (lf 2056439) (lf 2056439))) (node (node (lf 84628054144109948558278664) (lf 9297942718657935556624) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564847) (lf 1004410478170505224) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 91268592222216) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 7453286337776762372134) (lf 3244331) (lf 3244331))) (node (node (lf 1843361) (lf 963875879145439256) (lf 1843361) (lf 1843361)) (node (lf 119310502109321) (lf 1099000914557960212) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584211051) (lf 7231790286609372577804) (lf 7584211051) (lf 7584211051)) (node (lf 3391835) (lf 9002956961756329164850) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1677860873) (lf 119859854393368) (lf 990899677141106756) (lf 1677860873)) (node (lf 32439150206995) (lf 927840484922605620) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672045637) (lf 1062954527768805432) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056315) (lf 7231952420594004721684) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 963880284506996808) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 9298167925027583557696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 1062972122370768988) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657838145) (lf 990893079265738788) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698373275) (lf 8264979093723850162192) (lf 14698373275) (lf 14698373275)) (node (lf 1630403) (lf 1099000913752653832) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 7231952413996934955016) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 8707745999584586399782) (lf 3506487) (lf 3506487))) (node (node (lf 56628540203047) (lf 123151745450008) (lf 56628540203047) (lf 56628540203047)) (node (lf 981897982089117834) (lf 1564708) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792662171752) (lf 97865930522636) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3211625) (lf 111063023042616) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1098986069003108412) (lf 1204359)) (node (lf 1333122668064718856) (lf 9297978763947629002798) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12322920488879339945998) (lf 1004410480183771174) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 7969903243938975268876) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624254603) (lf 1135002774548742190) (lf 8707854105766852788298) (lf 13624254603)) (node (lf 31339638579237) (lf 7896107283534492270646) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061472918) (lf 1062957277017636932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658419772) (lf 7969903248337021779988) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220629) (lf 1008923977362178134) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 1008923970718318676) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555800609) (lf 7231790284410349322248) (lf 53332555800609) (lf 53332555800609)) (node (lf 3293453) (lf 972886377069330468) (lf 3293453) (lf 3293453))) (node (node (lf 188431) (lf 837765192095219736) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 972882532268441612) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584161865) (lf 108860778528776) (lf 7584161865) (lf 7584161865)) (node (lf 3342661) (lf 882798990016872490) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630618117) (lf 837759150552727568) (lf 1062970465587003452) (lf 4630618117)) (node (lf 1941675) (lf 8855446057362144362542) (lf 1941675) (lf 1941675)) (node (lf 63228026183699) (lf 945860936517435434) (lf 63228026183699) (lf 63228026183699)) (node (lf 16980549813) (lf 990868890815528972) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187981) (lf 981884785264377910) (lf 16375513192) (lf 1187981)) (node (lf 64325524299813) (lf 7896107285733515526202) (lf 64325524299813) (lf 64325524299813)) (node (lf 12691760790363645214744) (lf 1004423676739420234) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1056887) (lf 9002983966861419020308) (lf 1056887) (lf 1056887))) (node (node (lf 12282159251) (lf 79170474541072) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311925) (lf 1004379691844468744) (lf 68723839311925) (lf 68723839311925)) (node (lf 942183) (lf 945830694041714696) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 990910671452045348) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 100061195714584) (lf 1826967) (lf 1826967)) (node (lf 57730333745223) (lf 122605479100436) (lf 57730333745223) (lf 57730333745223)) (node (lf 68727060930661) (lf 8117540244724680163336) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162451) (lf 990889780730888242) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208302727) (lf 107214597963800) (lf 120959433146436) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 7896071253637961613364) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995625029) (lf 105015306682418) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577896633) (lf 7969741118750436147220) (lf 16577896633) (lf 16577896633))) (node (node (lf 7600842263877932630150) (lf 963875884313002048) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407757334) (lf 9298086860234290741312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 15839518828) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 1062942977795899428) (lf 2023663) (lf 2023663))) (node (node (lf 84628054252200188107194376) (lf 7379508356586416799760) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 96718788228421268288241696) (lf 12818907144) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 8707610875103090622472) (lf 1990819) (lf 1990819)) (node (lf 3440943) (lf 101166210285606) (lf 3440943) (lf 3440943))) (node (node (lf 303139) (lf 1135012667535654936) (lf 303139) (lf 303139)) (node (lf 972888033719779464) (lf 122607492284452) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449731119) (lf 828739301008506892) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 1098976173398753330) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110510650499207) (lf 138551552344088) (lf 1098986069003403332) (lf 110510650499207)) (node (lf 92487031301390908245950482) (lf 1008905279020630068) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 1564732) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 909808493555843092) (lf 16980599027) (lf 16980599027))) (node (node (lf 3422724115) (lf 1135017070347386952) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813337) (lf 1008916274136907848) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389402717) (lf 1099008064269221996) (lf 8389402717) (lf 8389402717)) (node (lf 17249050817) (lf 491556) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805747853) (lf 8043645186436697161744) (lf 10805747853) (lf 10805747853)) (node (lf 5704851525) (lf 1004393985764278284) (lf 5704851525) (lf 5704851525)) (node (lf 16443547845) (lf 8117396129536604045320) (lf 16443547845) (lf 16443547845)) (node (lf 3178813) (lf 118758396592166) (lf 3178813) (lf 3178813))) (node (node (lf 127005875298439) (lf 1008923970718318616) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241738821) (lf 115455096930340) (lf 6241738821) (lf 6241738821)) (node (lf 16175194349) (lf 9395732492) (lf 16175194349) (lf 16175194349)) (node (lf 3408241) (lf 12348883000) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3539313) (lf 990893080071340088) (lf 155653)) (node (lf 8486322024707295297670) (lf 1135030259721961496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480589) (lf 122610311200804) (lf 7315480589) (lf 7315480589)) (node (lf 7852679251) (lf 7305793435686459179020) (lf 7852679251) (lf 7852679251))) (node (node (lf 109960357789828) (lf 864786796906020910) (lf 972886378143219782) (lf 109960357789828)) (node (lf 102816485367955) (lf 8855419039062914973748) (lf 102816485367955) (lf 102816485367955)) (node (lf 103367511432038939215151126) (lf 12818645052) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 81370840268820) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570453523) (lf 1008919579315667022) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542169) (lf 9298122893429356281928) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 7231754255613330292744) (lf 16980386013) (lf 16980386013)) (node (lf 17248821441) (lf 134148203708452) (lf 17248821441) (lf 17248821441))) (node (node (lf 990879889287708812) (lf 8265042144118633463824) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1026930679425286276) (lf 1004403881369075724) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798663) (lf 990866690986704904) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 7969939287029645459494) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3506559) (lf 14093533244) (lf 1597579)) (node (lf 10994736881380318601250) (lf 8265006131814288850990) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532684431) (lf 14966636582) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329300565) (lf 118756651761676) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 13624500363) (lf 927848737702264884) (lf 14093713490) (lf 13624500363)) (node (lf 64325524299827) (lf 1008906378532257846) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106603545) (lf 13288333382) (lf 48934106603545) (lf 48934106603545)) (node (lf 139105067180253) (lf 118757188632596) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10182981059645083369476) (lf 1080983770423492698) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 138001260109995) (lf 1135026961187029076) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450662432) (lf 666607518621007880) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3490065) (lf 111057654333476) (lf 3490065) (lf 3490065))) (node (node (lf 1319067) (lf 819754091852234776) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 1062954524816015372) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 8707773004689676255240) (lf 7181262891) (lf 7181262891)) (node (lf 3424585) (lf 118758665027626) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10000343173) (lf 900827137522073616) (lf 7969885260326791331908) (lf 10000343173)) (node (lf 11142112669538808283150) (lf 7379517383576880857140) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020456222074355730) (lf 1098983323848310826) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 747678904554389524) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 864793393975787578) (lf 990907373722501202) (lf 3154255887)) (node (lf 134702322573461) (lf 1008908577555513402) (lf 134702322573461) (lf 134702322573461)) (node (lf 123159866687688) (lf 14093639762) (lf 123159866687688) (lf 123159866687688)) (node (lf 909407) (lf 9003074038853966594068) (lf 909407) (lf 909407))) (node (node (lf 963870385950048390) (lf 1134986279256260624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532543) (lf 1004393985495842824) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1098953083654012936) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 1062970465587003428) (lf 3195173) (lf 3195173))) (node (node (lf 4362346521) (lf 102260219002904) (lf 4362346521) (lf 4362346521)) (node (lf 57729259970569) (lf 12819005460) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484331) (lf 8707854069482969071624) (lf 16980484331) (lf 16980484331)) (node (lf 3359063) (lf 882803390479368242) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13355901063) (lf 105557613084696) (lf 8117513256112264724548) (lf 13355901063)) (node (lf 1581201) (lf 7600959377255090946100) (lf 1581201) (lf 1581201)) (node (lf 64327135158293) (lf 1004411580903374904) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248755897) (lf 7231925398996240449556) (lf 17248755897) (lf 17248755897))) (node (node (lf 1224988445433233416) (lf 1008913531800387648) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 1135012667535818816) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 990907379560972370) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 990889780730806308) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269899) (lf 9297969740255699828752) (lf 1269899) (lf 1269899)) (node (lf 1153027620231119008) (lf 972882532000006152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 801715504489578504) (lf 7852597349) (lf 7852597349)) (node (lf 3227955) (lf 91266444918822) (lf 3227955) (lf 3227955))) (node (node (lf 1400995) (lf 1080973869248479256) (lf 1400995) (lf 1400995)) (node (lf 7181295691) (lf 14965768228) (lf 7181295691) (lf 7181295691)) (node (lf 16040943823) (lf 972854491231846412) (lf 16040943823) (lf 16040943823)) (node (lf 3514795) (lf 1062950674377441336) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342709) (lf 909834881834975292) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 7379508373079091216430) (lf 3825524745) (lf 3825524745)) (node (lf 7315628045) (lf 129757338239012) (lf 7315628045) (lf 7315628045)) (node (lf 16846332147) (lf 8117450174931155845132) (lf 16846332147) (lf 16846332147))) (node (node (lf 1006739467) (lf 95668451049518) (lf 120959835799626) (lf 1006739467)) (node (lf 6863008549520194945170) (lf 7379535399074901999670) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415315) (lf 13154902084) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 7748515297854340235284) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161191059) (lf 119859854393428) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 9298239987019668127816) (lf 12416639157) (lf 12416639157)) (node (lf 778327) (lf 7969624018563054534664) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 945863679390810148) (lf 3285391) (lf 3285391))) (node (node (lf 120957017686156) (lf 1008885487811330064) (lf 120957017686156) (lf 120957017686156)) (node (lf 47834058006599) (lf 1004410478438940684) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 7453367386077380771848) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 8707836071577133973542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1089541) (lf 107212047581200) (lf 15838576700) (lf 1089541)) (node (lf 11745452171) (lf 8855364992568851546158) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998018190) (lf 1062972118746890278) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936101522781667380) (lf 134149814779916) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1140957189) (lf 1080962877555081268) (lf 14496366680) (lf 1140957189)) (node (lf 33538930286629) (lf 8855446061760190873654) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287332425) (lf 108864469794886) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664527069) (lf 7969939277134040809492) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 98966046916740) (lf 783705503086870544) (lf 98966046916740) (lf 98966046916740)) (node (lf 1126004372998078634) (lf 8265123247394833252438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1013431976714764448) (lf 765686706262540296) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293461) (lf 14764703780) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 98961684070424) (lf 1826977) (lf 1826977)) (node (lf 8486430125394151096454) (lf 105013292859412) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 9127657480) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 828760191998033970) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221666949) (lf 1008913528579162128) (lf 7969903274725300846660) (lf 13221666949)) (node (lf 11745452175) (lf 7084387492795500675124) (lf 11745452175) (lf 11745452175)) (node (lf 1089988771729391762) (lf 1004410480989077554) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023607) (lf 972858889278357524) (lf 2023607) (lf 2023607))) (node (node (lf 9731956871) (lf 1008908582051905594) (lf 8707854113463434182744) (lf 9731956871)) (node (lf 134152566751380) (lf 900825484228100160) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357961290) (lf 14765514844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2105583) (lf 909818389160312868) (lf 2105583) (lf 2105583))) (node (node (lf 48932092846101) (lf 783705505637187600) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581247) (lf 105012487749640) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 747672308961034248) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 1099008059235991588) (lf 3326245) (lf 3326245))) (node (node (lf 6510092321) (lf 900825483422728216) (lf 6510092321) (lf 6510092321)) (node (lf 119310502125765) (lf 105013293416468) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980484325) (lf 666609713080860684) (lf 16980484325) (lf 16980484325)) (node (lf 3277145) (lf 129754318340146) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1140924423) (lf 13086916632) (lf 972885278631592004) (lf 1140924423)) (node (lf 131954281660560) (lf 8265042163909842763828) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610181) (lf 14966784056) (lf 64327403610181) (lf 64327403610181)) (node (lf 135256306548920) (lf 801722104512135188) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 9731956877) (lf 1135014321366990912) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925158) (lf 8855419045659984740416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321755) (lf 1099000918718709842) (lf 6510321755) (lf 6510321755)) (node (lf 8658067521) (lf 882806686598234148) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111123) (lf 7084387473004291375120) (lf 14698111123) (lf 14698111123)) (node (lf 614467) (lf 1062954524547579912) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 801715507442368520) (lf 7315693637) (lf 7315693637)) (node (lf 3359031) (lf 7748515307749944885286) (lf 3359031) (lf 3359031))) (node (node (lf 10773348927598900822020) (lf 1080977167783411736) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 122608834625572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 7969741114352389636108) (lf 16040714415) (lf 16040714415)) (node (lf 3260771) (lf 7748515317645549535288) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 990899676335603772) (lf 1335429)) (node (lf 7046897701) (lf 8855247898978539700270) (lf 7046897701) (lf 7046897701)) (node (lf 1495254456089477132) (lf 1004400584578973734) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 9597722763) (lf 1008913530592428078) (lf 8117540281008563880010) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 8265006136212335362102) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571270) (lf 1004421477313478724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 8707745989688981749780) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 131954482479188) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1135020364117213262) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 666607514057605128) (lf 1827031) (lf 1827031)) (node (lf 3383707) (lf 1062957271447273508) (lf 3383707) (lf 3383707))) (node (node (lf 778273) (lf 9298167898639304491024) (lf 778273) (lf 778273)) (node (lf 98531217821732469624815622) (lf 14966423564) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7584161895) (lf 8117450172732132589576) (lf 7584161895) (lf 7584161895)) (node (lf 3195205) (lf 1062940778773151782) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 878300893047848976) (lf 118754235842620) (lf 4630585349)) (node (lf 15771984011) (lf 1080959575597416494) (lf 15771984011) (lf 15771984011)) (node (lf 63228026200147) (lf 1004410480452206634) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980549875) (lf 972854492306014220) (lf 16980549875) (lf 16980549875))) (node (node (lf 1155211) (lf 900827140072210486) (lf 129757136912476) (lf 1155211)) (node (lf 64325255864357) (lf 864793388674187322) (lf 64325255864357) (lf 64325255864357)) (node (lf 12691792317210438565960) (lf 13556768842) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1153060609606910172) (lf 8117540251321749930004) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 3691175955) (lf 864770297587499024) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026805) (lf 9298167939321234718810) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 891787497707962376) (lf 843877) (lf 843877)) (node (lf 3473689) (lf 972892974139195428) (lf 3473689) (lf 3473689))) (node (node (lf 1826971) (lf 1135006070465789976) (lf 1826971) (lf 1826971)) (node (lf 48933166964805) (lf 1004396185324437524) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250155) (lf 8117513223126915891208) (lf 16846250155) (lf 16846250155)) (node (lf 3457359) (lf 882803388063383602) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4765048839) (lf 98966985670680) (lf 9002920942854914785348) (lf 4765048839)) (node (lf 16040452239) (lf 7379562419573154644020) (lf 16040452239) (lf 16040452239)) (node (lf 48933972369477) (lf 14966734898) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781943) (lf 7231871355800711905300) (lf 16577781943) (lf 16577781943))) (node (node (lf 11745222791) (lf 927848738507571264) (lf 1062970465587101788) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 9298059838636526469184) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 138003542139091) (lf 852063) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056431) (lf 1062940778772611108) (lf 2056431) (lf 2056431))) (node (node (lf 84628054252200188107210772) (lf 6715425569931664982032) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 891817738707189768) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 7969741112153366380552) (lf 1925315) (lf 1925315)) (node (lf 3309867) (lf 97867675353126) (lf 3309867) (lf 3309867))) (node (node (lf 15100813457) (lf 981890277923356696) (lf 15100813457) (lf 15100813457)) (node (lf 118760746303684) (lf 122606686879780) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211047) (lf 81373255860236) (lf 7584211047) (lf 7584211047)) (node (lf 3490139) (lf 8117540267814424346674) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852274697) (lf 123156241842200) (lf 8707854102468317904964) (lf 40133852274697)) (node (lf 63225878470707) (lf 8043708256622689763380) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995510293) (lf 1099000916973879352) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 101165002326036) (lf 8389615707) (lf 8389615707))) (node (node (lf 10805715081) (lf 981894683016511560) (lf 10805715081) (lf 10805715081)) (node (lf 1515577) (lf 9298239982621621616704) (lf 1515577) (lf 1515577)) (node (lf 8389369947) (lf 1098999268176199772) (lf 8389369947) (lf 8389369947)) (node (lf 2105597) (lf 1062950674377408548) (lf 2105597) (lf 2105597))) (node (node (lf 10403094669) (lf 7379562399781945344016) (lf 10403094669) (lf 10403094669)) (node (lf 1663171) (lf 1004384090159480844) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 7305739390291907379208) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 9002893904764476096550) (lf 3522871) (lf 3522871))) (node (node (lf 100617059360903) (lf 131948912214040) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 778276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200723052) (lf 101164465455116) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260781) (lf 115461069619256) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 13288128572) (lf 1335431)) (node (lf 1400875) (lf 837765193840148526) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 1004411579695415334) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 8117477196528920117260) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 819754099167117364) (lf 1062960569982451786) (lf 11476787339)) (node (lf 31339638579221) (lf 8855337975369133785142) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798001593970114710) (lf 1062972120760156228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658288700) (lf 8117477200926966628372) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46730922074131) (lf 1080981571400237142) (lf 46730922074131) (lf 46730922074131)) (node (lf 94905178124558541550665754) (lf 1080981565829988436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12987084341976450695256) (lf 81372987424776) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326221) (lf 108858631045156) (lf 3326221) (lf 3326221))) (node (node (lf 516119) (lf 95663149137944) (lf 516119) (lf 516119)) (node (lf 113812943986823) (lf 1004421473555382284) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282160193960349040712) (lf 7969885227341442498568) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162439) (lf 107763548586026) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483200005) (lf 864770297587589136) (lf 1098999263142838332) (lf 2483200005)) (node (lf 15906201741) (lf 9298167915131978907694) (lf 15906201741) (lf 15906201741)) (node (lf 102158438020456222141603906) (lf 972882534281707562) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443547829) (lf 8707854071681992327180) (lf 16443547829) (lf 16443547829))) (node (node (lf 1155205) (lf 1008906383028650038) (lf 134156257230956) (lf 1155205)) (node (lf 64325524299797) (lf 8855337977568157040698) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709622509769) (lf 111063493050442) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056879) (lf 8707854076080038838292) (lf 1056879) (lf 1056879))) (node (node (lf 14429642899) (lf 963849490866044944) (lf 14429642899) (lf 14429642899)) (node (lf 1423172670715281460) (lf 860268901815189512) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 942187) (lf 972852292208590856) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 118754235842596) (lf 3473695) (lf 3473695))) (node (node (lf 1564815) (lf 1008906378532012056) (lf 1564815) (lf 1564815)) (node (lf 48933166964745) (lf 882810540257738772) (lf 48933166964745) (lf 48933166964745)) (node (lf 8389533805) (lf 972852293282758664) (lf 8389533805) (lf 8389533805)) (node (lf 3195219) (lf 97863514685490) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355786375) (lf 102265520603160) (lf 13154189380) (lf 13355786375)) (node (lf 1581231) (lf 8043645206227906461748) (lf 1581231) (lf 1581231)) (node (lf 64327672045651) (lf 1062972119552196658) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577667257) (lf 747678908983590932) (lf 16577667257) (lf 16577667257))) (node (node (lf 1187857) (lf 963877535526600768) (lf 1187857) (lf 1187857)) (node (lf 93696104730988573316399126) (lf 963875879145603136) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138003407855771) (lf 16376127604) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023647) (lf 828760191729549348) (lf 2023647) (lf 2023647))) (node (node (lf 1269787) (lf 810727103401459728) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 9127583752) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1597603) (lf 9002758780282980319240) (lf 1597603) (lf 1597603)) (node (lf 3457327) (lf 882796790993616934) (lf 3457327) (lf 3457327))) (node (node (lf 319523) (lf 109956800512024) (lf 319523) (lf 319523)) (node (lf 118760746303624) (lf 105015708942372) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175194347) (lf 76969840771084) (lf 16175194347) (lf 16175194347)) (node (lf 3408225) (lf 882806686598266936) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110510650499205) (lf 810743601377476654) (lf 9003074065242245660740) (lf 110510650499205)) (node (lf 92487031319405306755432466) (lf 1080962874132299828) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 778300) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 9932603412) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570207763) (lf 113262784577614) (lf 5570207763) (lf 5570207763)) (node (lf 4362543159) (lf 1080973869248577608) (lf 4362543159) (lf 4362543159)) (node (lf 8389369941) (lf 1099008066416705644) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 118753161871396) (lf 2105585) (lf 2105585))) (node (node (lf 14832378005) (lf 8265006115321614434320) (lf 14832378005) (lf 14832378005)) (node (lf 97926681115941660810297348) (lf 860280996711710732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 134156258156740) (lf 828737105206640648) (lf 134156258156740) (lf 134156258156740)) (node (lf 3244349) (lf 120957419880486) (lf 3244349) (lf 3244349))) (node (node (lf 819750800901554310) (lf 1080981565829988376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7315480645) (lf 122609640030244) (lf 7315480645) (lf 7315480645)) (node (lf 17248952557) (lf 972854491232043020) (lf 17248952557) (lf 17248952557)) (node (lf 3441009) (lf 129754720993336) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 286725) (lf 3178869) (lf 8707854095871248138296) (lf 286725)) (node (lf 3825524773) (lf 1135039055815114776) (lf 3825524773) (lf 3825524773)) (node (lf 7315628101) (lf 12818645028) (lf 7315628101) (lf 7315628101)) (node (lf 7852679219) (lf 7453367388276404027404) (lf 7852679219) (lf 7852679219))) (node (node (lf 109960827576454) (lf 878307492130979886) (lf 1098987168515031110) (lf 109960827576454)) (node (lf 133603213615283) (lf 8855446060660679245876) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038939215052822) (lf 134155384815676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 1098959680723976212) (lf 16846250203) (lf 16846250203))) (node (node (lf 10134659219) (lf 1080977171206242382) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 8855419050058031251528) (lf 3825639449) (lf 3825639449)) (node (lf 138553499295962) (lf 7305541231908302716936) (lf 138553499295962) (lf 138553499295962)) (node (lf 3162371) (lf 891820483057057828) (lf 3162371) (lf 3162371))) (node (node (lf 120957017735316) (lf 8855337954478412857360) (lf 120957017735316) (lf 120957017735316)) (node (lf 1026930679425286276) (lf 105012756185100) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 74773770502152) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 9002956955159259398182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3539327) (lf 14496235580) (lf 1335443)) (node (lf 10994736874783047434250) (lf 900815588623450158) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998051014) (lf 1004418176765280294) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329300533) (lf 120955675049996) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 7453250302387237781643) (lf 107214463991860) (lf 129756465823826) (lf 7453250302387237781643)) (node (lf 29140480991253) (lf 1080963973643927606) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 14966898758) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224719085) (lf 120956211920916) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182981059645284720644) (lf 1080987066810892384) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 138001260109979) (lf 1080987063388209236) (lf 138001260109979) (lf 138001260109979)) (node (lf 141302345474265) (lf 8707529810309797806088) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522833) (lf 1062960569982205988) (lf 3522833) (lf 3522833))) (node (node (lf 1319063) (lf 837768490630152216) (lf 1319063) (lf 1319063)) (node (lf 127008023044231) (lf 1062972117002059788) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040960235) (lf 115457848393736) (lf 16040960235) (lf 16040960235)) (node (lf 3457353) (lf 11409358890) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13221568645) (lf 927848735286345744) (lf 8117459212916736180292) (lf 13221568645)) (node (lf 11142328850567594852366) (lf 819754093865517108) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 1004403883919212594) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023667) (lf 882786895388770324) (lf 2023667) (lf 2023667))) (node (node (lf 5301739535) (lf 878307492936286266) (lf 8707854110164899299410) (lf 5301739535)) (node (lf 134702591025301) (lf 1080966172667183162) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 14966997074) (lf 1794139) (lf 1794139)) (node (lf 115457138689183988937637950) (lf 801731996492808228) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 48929945346069) (lf 6641611572038928285712) (lf 48929945346069) (lf 48929945346069)) (node (lf 516155) (lf 860280996443275272) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 6272640657369000624136) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 1098999263142838308) (lf 3227941) (lf 3227941))) (node (node (lf 6509830169) (lf 963872580610506776) (lf 6509830169) (lf 6509830169)) (node (lf 57730333745161) (lf 9932890132) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104396091621) (lf 9003001974662858768392) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424599) (lf 909824988243640370) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 107215269134360) (lf 945863680867319876) (lf 13356032135)) (node (lf 1974465) (lf 900818887158333492) (lf 1974465) (lf 1974465)) (node (lf 51133264076869) (lf 909832140437930040) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753999134936) (lf 97866467393556) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1224996691971784716) (lf 1080969471201902627) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 8265105220901695832128) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 115461539561554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 97863514603556) (lf 2105473) (lf 2105473))) (node (node (lf 1532059) (lf 7084369458605781860368) (lf 1532059) (lf 1532059)) (node (lf 1597507) (lf 990896930509520904) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 97865662087176) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 1062940778772791334) (lf 3277107) (lf 3277107))) (node (node (lf 1466531) (lf 1135017065582231576) (lf 1466531) (lf 1466531)) (node (lf 7181393995) (lf 107764957872164) (lf 7181393995) (lf 7181393995)) (node (lf 16040943791) (lf 76972793561100) (lf 16040943791) (lf 16040943791)) (node (lf 3539297) (lf 1098979471933276216) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 13153894460) (lf 1106053)) (node (lf 7046897703) (lf 810743596075876398) (lf 7046897703) (lf 7046897703)) (node (lf 1495254456089526340) (lf 134153237332004) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16443662547) (lf 882782499758440460) (lf 16443662547) (lf 16443662547))) (node (node (lf 1812045835) (lf 107214061338670) (lf 13556842570) (lf 1812045835)) (node (lf 8929061901273753084066) (lf 837769591886659638) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441748119) (lf 13154115652) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 7969876226739257507860) (lf 2072701) (lf 2072701))) (node (node (lf 12013723795) (lf 123151745450019) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 963883575726997582) (lf 12953526455) (lf 12953526455)) (node (lf 778319) (lf 8117197971152999383048) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 972885277557686308) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 1080943082922999824) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 1004411577950584844) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 9002983976757023670310) (lf 3522881) (lf 3522881)))) (node (node (node (lf 872488965) (lf 783715955024183312) (lf 16375513148) (lf 872488965)) (node (lf 15772016811) (lf 963865983540953134) (lf 15772016811) (lf 15772016811)) (node (lf 8781650092016033906830) (lf 1099000915765919782) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724904574675183108148) (lf 7969939272735994298380) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1206973497100812292) (lf 1080971125033140276) (lf 129756868477016) (lf 1206973497100812292)) (node (lf 33538930286613) (lf 9298167919530025418806) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287332377) (lf 1062972120894373958) (lf 53332287332377) (lf 53332287332377)) (node (lf 9445872513900345131228) (lf 8117513229723985657876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237015) (lf 810727101253746704) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078618) (lf 8855446079352376918102) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9445746397716005191840) (lf 801715503818375176) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326229) (lf 852004) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 981883680853491736) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 122605478903828) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 129751499767816) (lf 16040943819) (lf 16040943819)) (node (lf 3391821) (lf 101167015591986) (lf 3391821) (lf 3391821)))) (node (node (node (lf 882786900221427845) (lf 1080971122617221136) (lf 8117477227315245695044) (lf 882786900221427845)) (node (lf 16040452267) (lf 7379535397975390371892) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 1004411580500721714) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 81370840072212) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892722831) (lf 1080966176089964602) (lf 9003002018643323879512) (lf 13892722831)) (node (lf 134152768102548) (lf 8043681241621995257920) (lf 134152768102548) (lf 134152768102548)) (node (lf 104576584825608357357961242) (lf 14764728412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105567) (lf 11140382756) (lf 2105567) (lf 2105567))) (node (node (lf 48932092846089) (lf 8264925050528321617936) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564859) (lf 122604673794056) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 7231871349203642138632) (lf 1892547) (lf 1892547)) (node (lf 3424553) (lf 6567806593440074252326) (lf 3424553) (lf 3424553))) (node (node (lf 1319057) (lf 927847081589604376) (lf 1319057) (lf 1319057)) (node (lf 110514274869385) (lf 1062954525352886292) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135039063399416036) (lf 6124985642184786214924) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293529) (lf 134152364916786) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1677795335) (lf 117658683621400) (lf 8707836088069808390212) (lf 1677795335)) (node (lf 1466419) (lf 8855337974269622157364) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 1004418177973239864) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753998905528) (lf 8707664924895688933396) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 9731956873) (lf 927851487487967304) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 9298140903429819285568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 118760074444888) (lf 68725987057755) (lf 68725987057755)) (node (lf 8657969249) (lf 12348489764) (lf 8657969249) (lf 8657969249))) (node (node (lf 12550627467) (lf 7379535378184181071888) (lf 12550627467) (lf 12550627467)) (node (lf 680003) (lf 1062972116733624328) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 9002812823478508863496) (lf 7315693605) (lf 7315693605)) (node (lf 3424567) (lf 8117450189224807006246) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 117653516222488) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 111063492804644) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 747674510937079820) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3309923) (lf 882806689014251576) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 107759119401020) (lf 1597573)) (node (lf 7046733833) (lf 9297969756748374245422) (lf 7046733833) (lf 7046733833)) (node (lf 1695823) (lf 1004403883113906214) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 891789699013197836) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403029131) (lf 1080959579020197934) (lf 972888577166475338) (lf 10403029131)) (node (lf 1482805) (lf 8855301946572114755638) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 1004423676336767044) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68726792364093) (lf 9002893894868871446548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 138551552344148) (lf 14161436819) (lf 14161436819)) (node (lf 33539064487979) (lf 8265105228598277226574) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 6124985639985762959368) (lf 1827023) (lf 1827023)) (node (lf 3178765) (lf 1098986069003108388) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 9298239956233342550032) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 945860934504169484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047274569) (lf 8707745983091911983112) (lf 7047274569) (lf 7047274569)) (node (lf 3260741) (lf 1098969576328986662) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409392645) (lf 819744752043212816) (lf 1098997064119550012) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 1135002771931168814) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 50033483997203) (lf 1004411579963850794) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662517) (lf 8707836057283482812428) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731940485) (lf 107214598209590) (lf 134155183489116) (lf 9731940485)) (node (lf 64325255864341) (lf 8265006138411358617658) (lf 64325255864341) (lf 64325255864341)) (node (lf 103971162662587912732344344) (lf 14966931530) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1139548161054703836) (lf 972858890352525332) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3691175943) (lf 900799095143333904) (lf 3691175943) (lf 3691175943)) (node (lf 68723839311931) (lf 9298240000213807661152) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 909801896485879816) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 990907372917112868) (lf 3490073) (lf 3490073))) (node (node (lf 1237135) (lf 864791188308672536) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 860285395295158292) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 945830695518486536) (lf 15772246187) (lf 15772246187)) (node (lf 3490127) (lf 11945869362) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9597689991) (lf 107214463729688) (lf 115461874925636) (lf 9597689991)) (node (lf 96218744414351) (lf 7600923348458071916596) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610195) (lf 1004418177570586674) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577650871) (lf 91269397528596) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706439) (lf 105558753935395) (lf 1098999263142936668) (lf 13892706439)) (node (lf 93696104730989123407855654) (lf 8043708263219759530048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138003542139083) (lf 1826920) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056415) (lf 1098969576328445988) (lf 2056415) (lf 2056415))) (node (node (lf 84628054252196339615170568) (lf 6862999522521609830416) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806208975238779568160) (lf 1004411577682149384) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 8117315064743311228936) (lf 1925283) (lf 1925283)) (node (lf 3326251) (lf 801732000116785190) (lf 3326251) (lf 3326251))) (node (node (lf 15101075617) (lf 1008911876090232856) (lf 15101075617) (lf 15101075617)) (node (lf 972888033719779464) (lf 105014769303588) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211023) (lf 666609717644263436) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 9002983983354093436978) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4899086345) (lf 123158389325848) (lf 9003002007648207601732) (lf 4899086345)) (node (lf 92484965266054652776169490) (lf 963869282075836468) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327672045589) (lf 107764957872188) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 7748461254658811691028) (lf 8389615675) (lf 8389615675))) (node (node (lf 720655664502898824) (lf 1008916280780783688) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558581) (lf 963880277192114248) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 129755190755432) (lf 6510321749) (lf 6510321749)) (node (lf 17249050865) (lf 1098979471933243428) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832328853) (lf 7600923328666862616592) (lf 14832328853) (lf 14832328853)) (node (lf 1728707) (lf 105012755988492) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 101164197019656) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 108862791794726) (lf 3359035) (lf 3359035))) (node (node (lf 127005875364007) (lf 138546787287064) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 1826852) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1657395039200723048) (lf 8707691942095406694412) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3285391) (lf 118759604551736) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 13556596796) (lf 1597575)) (node (lf 32438747488267) (lf 8264979110216524578862) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717255) (lf 1004413778718703654) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 8707773006888699510796) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 864790088797028387) (lf 9003074068540780544074) (lf 13624270987)) (node (lf 64325255864371) (lf 9298059833138968330294) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777753) (lf 1098986074036666436) (lf 1777753) (lf 1777753)) (node (lf 114852675792889672121417788) (lf 909808495569223700) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801155093) (lf 1008926174237950042) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550600218) (lf 1135024762163740756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517664) (lf 7748299118475156291592) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375377) (lf 13556596772) (lf 3375377) (lf 3375377))) (node (node (lf 778263) (lf 1008901980485435416) (lf 778263) (lf 778263)) (node (lf 127008023060679) (lf 990896930777956364) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 9002902895471056437256) (lf 1925227) (lf 1925227)) (node (lf 3211591) (lf 7969876238833885413418) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630683653) (lf 864780748316999696) (lf 129749620686908) (lf 4630683653)) (node (lf 1941645) (lf 9298239972726016966702) (lf 1941645) (lf 1941645)) (node (lf 102157552558725185994768402) (lf 990896932791222314) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980596) (lf 1062926485121990668) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 1008913531129298998) (lf 8117540285406610391122) (lf 1171471)) (node (lf 64324987297813) (lf 9298059835337991585850) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101272279) (lf 1098989372571549770) (lf 15101272279) (lf 15101272279)) (node (lf 1007735) (lf 9003001981259928535060) (lf 1007735) (lf 1007735))) (node (node (lf 12282159239) (lf 981863889643962384) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126696767540) (lf 1004384089891045384) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 106994141370981130044981282) (lf 990866690986508296) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1062968266563715108) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 1080963973643681816) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259986953) (lf 1004411578487455764) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314408036) (lf 8707836055084459556872) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 1098976173398392882) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 107214866432024) (lf 129755526299716) (lf 11208351879)) (node (lf 1433745) (lf 8265006135112823734324) (lf 1433745) (lf 1433745)) (node (lf 51132995624981) (lf 1099000916571226162) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248985305) (lf 8707610881700160389140) (lf 17248985305) (lf 17248985305))) (node (node (lf 9346855575561) (lf 981890282822516800) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107957927) (lf 981890277923520576) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675210) (lf 16375513183) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023615) (lf 97860561813540) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 7896017190651223769104) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705568800) (lf 14966390792) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 6567806576947399835656) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 11140562982) (lf 3506479) (lf 3506479))) (node (node (lf 352291) (lf 963880277192015896) (lf 352291) (lf 352291)) (node (lf 118760746287240) (lf 101161445556260) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175194343) (lf 882782497342259212) (lf 16175194343) (lf 16175194343)) (node (lf 3440993) (lf 12348522552) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79174032212100) (lf 878300895061114926) (lf 118760544075846) (lf 79174032212100)) (node (lf 102816619602099) (lf 1135006070466052148) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003847) (lf 1826876) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599003) (lf 945837291111677972) (lf 16980599003) (lf 16980599003))) (node (node (lf 3422740499) (lf 963883583041880142) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558553) (lf 1135017065582329928) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218715) (lf 5460866824533992112136) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105569) (lf 120952453562404) (lf 2105569) (lf 2105569))) (node (node (lf 14832377997) (lf 8855301925681393827856) (lf 14832377997) (lf 14832377997)) (node (lf 125907571875973) (lf 860285394758287372) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 882780298319200264) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 11140923430) (lf 3277117) (lf 3277117))) (node (node (lf 1035927981531652258) (lf 1135024762163740696) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5033730061) (lf 118760074313764) (lf 5033730061) (lf 5033730061)) (node (lf 140753663541484) (lf 990868890009960460) (lf 140753663541484) (lf 140753663541484)) (node (lf 3457393) (lf 134152767569976) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p30586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe228f0c5c10b8e157a044c1710111477e0338591076147760f386810cf60a52068c0d501a200aa1bec36906f9476e2a7801f22ad476628486f30a413ba60b78ee8a34747342ff4ead9d5a115c238846d1d193ab6756846508c23a3a756cead08f2418a548ca910612468a8ebc67f0a061aca548c9cd06022a42226c37708993db68eb8e5908f23db28ebc46508c239528eac46520c9474e23c846520cd46f60e691bca3a3058433c8433099d473e340832c8a4b14242924387808e0e1a8e6c5df0bba157a8e5c0bb0315472602d91c7808a01fa710c3fd081638828e2ce9720e2116483451c39d7e41dc23190c8a3830da401f81230e5e0df2226c61b089946fe0b280b503053e1e37b85cb0d6139867308f8708c63dd2676cbd319da118c65050319d0e40c4231901a889b045c22651bd8a121bcc290913706b946ee2a7801f04050cbe1a7832e8eaf1e0c3ab51b9821a113a8dbc017003e01fa8dad1ad236146ce00d807ea363016c10151af8a26145422451ad8b1e162c372427b83c209ea8d5c45908c6364a8d4c377021a11328d3c681065d0d9637d8364a34b0ddc22651a393720bf44e650fd808a02123acd0fd0eb14216062824886630d3c1985045869e1a041984e3d82ce062270ec5eb0bce157a25dc47d097538460ef8091045114ce38185329c1b383483683bf208938361e283b92109381e7038e111c1a0ff471e4e119c0e38741fd8e109c3f0f142b3837c9c3b1004703ce1f1c3a101c70351a18da61b24337519f8dd21a7283ac40307fe41d26e3c1df012608a23ccc7d90f311cb63ec872c8e5f1e6c3c1872e9b6b36d46e384611b29467620384091a25466e2a5854d0d1946662a185450d1943ae2c890eaa32f1b6436a86d303ee0bcc0db825a83f31b6436a81f904b546561a6870503ae0d928c9c7050a6146462ec834b018a091a3fdc6e90cea16f427a869f0bea206440d87faa31f1bb41ad518d8a121bbc29146b9816a1ae402f802aa31715ac0199122a31315bc2d181df012207b411391878ea21d0a8c2c60708e203ec091827b23071d8c3945181a2b61bd4372517f86e6145c28a83b0a2f31c148bc517d829611c4091517b8126089a3b1c8130ec545e628881d70a6545de06780f6a2eb45d482f8571217945d62b5856d20c145ce2af86350b9d45c608b845085b30d2416c5133868a44ca8b7c37300c203641d8420183c6019c1298200a2db0b7c875516b894212a44fb5169a0b2102c712516781360fca8b2c16902ca0fca8b1c51521e600ac0b181bea2c3208c3ac515f835606f407b515da1fa1ec28adc67d0cf6157a8acc5af0bdd455e0f18200a2ab026c1fa50eb83c643aa8a5d15520be452c8255155a2aa0ffc1fe8e2aa2ab42442058e18a2a7363c8a8cdaf07fa36828a7c34d06c9453633f85030d69452e20283fd1c1145262ec85f6a28f17640f882488857145c06c842aa28b026c1fb51438a061ada8a0cd8f227f36bc2058d0aa27b44f482f84091c5544f6203840d1c1144ee71390b50816416a89cc509039a44cc29191378f1a1f8e3f287e2a26b0d2417e9133839a0d7a898c34903e21764124819b05b544be33c8161063944b6289834f0d161b921c2c04d0709063630d81170521062e0c581a5031944ae155847901f60492894c58700aa0e52893c0a10aa2153c2a5823702d600aa338c6810dc919b633886cb0cd91abe37b86aea24b1c243c941ed83b600e40f6512383b6448615d81eca23f0aec88ec6930c61446e32b814305dd44660ed81eca22f00640088082a22b00940088386a22715642a28388a22318643458292a21f119407e8124a21b15cc15f81eca217195c0a184988e5704943a487f70e5544260258384811319fc27140878112003c04351078a2214ca882c3750b6e02941fa51038212041c0df51018ec6204c403442b8bda10aa871c5170bda10ba1c1c37107051ae60ba817b016a06fc08390e28d6f1adc36486b8a1c7078c015817502f6438a7dfc1e7058a3efa87fc51708551e8e3ec87a2a1fb208c3fc47ad90261eb23cec37107111c26384879c8f7f042c096476586e21d923a8c8130ea1001e00380030b46089a386c70d0f7d1fce2c083928e171c2c3f947678e1a1d9a3cfc70b0f3d43ee1b883868ecb15ec1c447538eca203c3a950f9838e1424039852321ef03ac87ac7e10e47200439150f3827a050401550f1827e04ec01550ef8cfe05a427150ed818a03a2875c06704051c563bb8823102d0d761a2835c8e271764377850b018a072c29187db0fc21c5438987d10e461ffc26880e7080a17d2874c09d049a08da873c2c102160a4281dc4071b553efe085861105213ece0d381af03113eb60b2816907ed3bde36886cf02ee05f40df4edf835206c40c44e019dbe3804204903a9dbf102c2038dfe9dbb0edc1e283c11b390a2e0f1854d05160812701cedd1dbe3bda6f8d0e71be20a641568ee09be33edc14d8efa9bbb37c46ee82a91c053b7e76f8f0505363efa774c6d10d9208c41984edd9dba0ac414c82ad1dd13b7e14f82b51dbd3bde7d68edd9dee0a9415d8edc9def3bdc1508fb29f5b3bac7d682a91fcd439e7d78eef05423f7a872c05f21c7018c0df50e180960e2286fc45508ce3aba86ed0dd21be00bc0198dcca1bf437468a803919fd43760188037007a340286dc1cd06b5) (ReplayFast.packedGroup 6 0x1ffc39187db22c203142ec9149102a084407447038e0614c293dc37b209549e62bd90faa4ef1bb493ac35d24e71a7c938c7f70f0d49be08d8150a4db01d4074526b839a488a934d2190be9499e0e580750966499629291f702b1498e0258382a4c31ccc390525f8e9a1e6a92ec075096603ac92dd0f50a4949668b0871ea4af19e41f184d0a4ab48540ac5253a1e20bc2928c68b09cd493e2e4855ea43f175c90f524d818e10741df85f6a4970d7491280e6a49320142fa524782c219e418f524582c21342921c05b22ad47468e88522a483178c2ff523f8af20e0291ec13302b148ee0b484e4a473175c20d523788ca415a91ac591075d48ce0d880f6a46319d4268522f842e36ba916c7a9103948ae0b9868b09c917e61cc84288be717e435e85f2a4531bc41ae52278a0214c2912c7250f19485e2829216a4471bcc1ae9221a26e148a90fc0c7083548763ff85f6900b1e3c402521b83aa14c290cd2110a49485e0e98530a42b1cdc3c652138a4648463f18802a41f1ec438f520d84ca021a905c59b229148262ed8248a40f03a48b985f6a40b19d4267520387fe3c2a8f6c52123a31a7c8e2c7f70fb946d68ff9193a1ea03a28c7c1d3220d461602b8059037d45f6387873ea1ef43dc8ff517b81ce17d48b9c727100944f62f0842ca27715c47b651398bc217fa89ac399093544ae06380e8a247045c30d8292a23f1ccc0ac46b980921ae2886c57722e51c4e2768712a1db078c8da50db83c24612842cead238941d6018917c9c3f15cc88f4827868a44e2412d13d2275208e1a791ec9043142c8e8481b880a41d240cc0351c3d20561a59084902714448c94811868a463a407c5a522f51fce1b587f2901300f488648018ae6448a3f2c6f322691f6601f912a84ef078413b435f868a0d7a123c34b048d08960ef82248453077c114422783be089a1f6c36d07d91f560e490ec8a471424291438f86d60e3a1cac36b07290b6e1a482da84930d2c12442458696091216ec34905b90b5e1a482d685ab0d2416a422383be088a13ec1e104f909e60f082788f230d1486d435b868a0d6a1acc34506b10d5e1a2835688830dbc220439186d60e421c9c36b07250e5e1b58396887b0dbc21e444586de111221fc36f087d134628584d08837143c20d44cd8a16133239dc7910e751e3e3c8878e8eeb1e443ba47618f221d8239cc7910e711c9e3c8872683471f940d147b78fca1eda3d4c7e50fa91c963f287248f071f943d447378fca1cda006c78300191e063c187808e9b1e0c3a6471d8f061c723b5c7830ed51c3e3ec870e8f9f1f643e7471b8fb21c6a3e0c7d90f811ffe40087fe8f6b20043da47a790021e9a3aec8010eb91f1e40887c68f4b20443d247f7903620623e9c81b0fa51ebe40d87ae8ef3206c3bc47ed90461fb2388c8230e211f4641187d08f8b208c3e247b190461ec23bbc8230eed1db6411876c8fe31fdc40447cd8fee1f323bfc7f70efd1df6407877c8e33203c38c47cb902a1f2a3f4c8130fd11c1e40987068f77204c3dd46c7904e1b1a3f7c8250d8d1fb641086c68a7f1fb429f47eb8fd614fa3f4c7e90a7d1d063f8853e8e7f1fbc29f41a38e7e068a39ec73d03451cee3a081a28e231cec0d1400d8e220032387c70f00191c1e383800ca243076c2b59120a40301343ce4321868e0c8218ec34706390c7e1a3831e899f142c26744818a1a1202242c50d0909122628684888907143424144878a1a121a20cc50f08311076287841c88870dbc22145218a12148228ec5090a39147e284851ea1bf11bc86f438986e20e22044c513011147660e691d8a39f0d3c8e7438786e20e1a299c5110a650d961a68364a363078c8d850e186e243828d3c34f234d46e61bb91b8a2db16448b651ff83964632899c6f32265371e2d28dc683f303540fc516586ea45928b3c37522cd45c630d9170a28b0dd48a251fd8ade07b2888c1e7222144be1a3912ea2ab0dd48aa512986d644a2889c04b22250e161b88384a2130dc488450ef8a0643ba12dc35304b510be28b842ea3bf0dd487044df8a26137a1c0c37107010fe61ba83f887e70dd41f943f186ea0fc2873c1e721cd10a628b8428884f145c213442d8a2e10b2176c35105d90bc61a882f085e70d44179444986ee1122199c34f06650cb61a7832c86570d3c195420383c6080a0ffc1e303fd08160f18204a1d30794874428d83ce0a32148c1e7052111461bb845088970ddc22541fd83c607f21d7c373075d127628a849c8937145424d44998a2a1262175c35105d50bbe1a882ee852b079c14a428f83ce0a3a149c1e7052508de0f2823687630dcc1d843ad86e60eb21d4c37307510eae1b983aa87eb0dd41fa43f786ea0fda227c377089d125628a8494892f145424b452f8a2214ba273c51309cd138e28984e289c3144c27044e58a2613927d6c3751f5914b6288852c8a57144429545318a2214c28ddc37323bd46be1bb91ae8abb15748dd510b8a2a442a0c6c1e70319446e1a8911aa3f701343b251f982aa47de3ef873390221cca8fad0eb07b508062c88200a3e713e48de51f1807e0df28f7c1250e5e0df23a7c8110e9d1f263f287c88edf20443b75101a20209ea8f6c22b065547ae0b381829edb18bc1be8799101539867b68e60a3d3060c8f3c1690a0d4796396880aa3c7163c33443898af2)) (q (ReplayFast.packedGroup 6 0xee410b8bcd14d2198c6388c0b04763102534c1b90dbe126c1ed8cef14d211f494f8ce69817302c6424c77a712085c6564c0b869e0d441a68317149a290417f89a6949f4e245f18a4f27492f8e9a28b68949f1fcc9d19389069e0d441a983b7042a4eac0fe81ff268a2d2c00c854b0cc608dc1ed8b47062e293a3f9cc99042e1fca14cc29718160a645f38c4b054231da14cc297268e4ebc14b8c0b17b20a645ee93a9175a0a8c5f153a98aee4e245f593451682014c01a8c07076e16040dc86df0cc6126c5ff93a90d5a300c233837d0f261c241ca847d253e2fe214cc29917c54ebe14b93a305424eaa9d4c35106a64ea431f53ad801e006c09653aba68a321410b8b4ca747302c62d8217268a2d2267bc34f06a20d4c9d581fc8fd70d3c1a883530fd6334c67b93a32757006c14a93a98a9a07fa9d1c35106a607f267bc35106a62f640fe805b042e2d22605c34f06a20d4c5b6c28f051a15345b3c01b04092d861a78351193e4dac62547eb8fd6326467b8b6108162e825b0cb6107fa32f204cc099046d2d869c486e3037a0d441a981ff0a9610b48aa4b598a9615fc8aa841707251fae60587eb0fe74d145a847eb8fd64d145b647eb87fa2d649cf87eb0b464e8a3f5c3fd16b21fac30487f296b34d145ac47f386a20d4c0fe81ff268a00642a58b6107ee134c2038b668fd70ff41b493a703c21fac3cf8051a7120d441a981fd03fe4d1402880190a962d545ac83f5076e105c3f953a7a7120d441a9857f0b02081402d8b54a74b4d145aa53a3a68a2d1a9d0d3451681302e0f09389069e0d441a9821703fa07fc5f38beb1816014400c854b0a9a15fc1b483c5046e2f5c2d183fd17de0fd420b87f30f3e1fac3048bf906a20d4c203840b18062ddc269809b089e0fdc00d854b04094e7e1a78353273b16dc0528236a71730841a88353271615040ff539b8b461fa29ccc0130f394e5e2a583f4a7174e2c6105075a3ca41d29bdc56505564dea9cac44127271c343d053918de613b4413538f8a1e03240d1537b8c0e4dea9c6c6090fd14e2e1a883530f3a003c0fe538986a20d4c2c8806704094e1e2d59144a70b15a402084550782497c88c53838b020e3a9c0c4d322894dfe02e83aea6fb011c3ce537b88e218ba9bcc57b21c14dde36886df0cd14dd6232862ea6e70d3c1a89371822e186c14a536f8b56173a9b6c7490fe218aa001c003000a08a43a9827ca6d718441475369862e4d9e2d18e108e331c643a353658c1e1ab431f53638af60e1a9b0c609020a11029afc04526bb0434096535b87a60e1a9acc351069a29144d582ff14a94d5e31793558fe21d229a9c62f26a320349a7c74d22314d3630791b8a6970d449a4c34d06254d1e36883510dbe0d341898668a68b0d441a9934380b607f29a0c5d90be94cfe19d8810a67b0d1c33b87ec95672acc52a8337149d2ace19c833b15654cee3b68784a6731bc4925c1c92495185630c8614a66f19dc34f53359cea3ffc15f8eeea667075429952dfa5be0f6a945c0c925154cc60cc84d0a65f05cc34584e2a65b071c03a9298a657032c066802aa6531bfc2955327a44a0d7a992c6770639204e0eb8812a6471bac2778522a64313b498fc3e321194c760ea9106a637072c29253198c8a04e416d53178aea0df2140d0f100560a04177531582861272932c1c724c94c4e0e38158a09f058c0c141159c0e206c827840b2135044608a8111037d38de84c8e3707fe41ba988d1f702a14c3e0e2833b0dda0c141ad530d8dda19d427a9274a6170d3c0b381bea577035c2f092baa613059c198530780ea4a8a982c4f9095e46f2981c5ed01b210b2970c13925c14c060a281bea5ff013409647798ef21e1a97ec67924894bee0b391a6a5f31ba40e584f925254bde87a80e6a08b059c82252f584560cc239ec73d01cd051e0e5850901d21c7c39187110fc2051c29252f380ea0562978c6750d3d4bbe39b8772a5db1b4c32886572352138a975c04501011ed63da87e0a5d309c489746c782721b1a973c10b05191dd60a1849a8d8f14341a3864504e20b643ba86c6a3a31bac8e852e586ee0dd427052e382ce061a970c64505b14b7e03580e8a41f483c074471d8e3a1e6a96ec70f0ea94b660c58edf03124b6407b470383a61c0a96dc05d21f94b66022807b25494b5e022812ca5ab0e2c21452d380960e22968c68904660cc2944c34f25114b3e022918500554b3681b8e8108f2404a965c0452593461403f52c7808e0e0a962c7330f120d7a961c39d08514b0602292bfa20604b295ec1690a02062295dc39d08594ae66d68d390416354a95bc4bd08914ad63e987dca5671ea426852b183864abe03980e8a55b17c4136525fa4be0df2955c5bd22f5485e37c9216a5530f8421552a780d60f62822c22b20891d662ec91470eb217d2952c16302ca00aa951c13102b14a860b48188a53f183c8d451738b3601dc2f9917301d54a760df82e904b51cf6391873c8f671f4c3d952078b3601dc9035261a4c203a294dc16720894a6629291f702b51c4e0b086790e254a5e36586d30d694a5611b8240a52749f48ff52918d021ad2947c64f0dc94a361f1928b8bb6106a944c685065e185630a86e4848f176c123528783a238f2942c78d0fc61492941c68906614a063a19118a2f703142ec917aa4ff0314073527d8fc2) (ReplayFast.packedGroup 6 0x2f9e345817306612f8e376867524e92f66033923497af1bf433746718dee19c25e7d18304f92f360d2923285170b7c14582908887049422187bb0e512f1616f828c97831bf43338bbd8db617fa5d9c4c30a652ea633f84de8e570ae43959118974b16ac1fa4b9183b620225b0c5b707ed1fce0258047009a15ec2bc87f3172211946d88b9108ca3ccc5c88465042e150486c8f4b1c82372c5b0800f04123e5c8ab8243049646247d54b9197223aa25cfc36f0206023c3834b91972234725cbc50716a305a42734a418c9613123f9ca410fe62d445c8c2171c912dfe1548e6696a3349c68a8d2919fe18145a891fd0e921fc470f8d1896a30aec68c47f38ac200b40078b7f16a21fcc69c4b519722085c2b08ee105562e5c4058b509723150410b821904222e4477a8b871da92e4610882190ac22e6c5c8854104063b225cdc2bd16aa202c5cbc72d221d2e4676482df1dd52e1e16f820297071a043584b7f9b62085c7994b7d85be0a42520cea9148242ea5b0c2b9208129062b08f2f0fe718140ed82bf26ae20223bec65726290d0688c83410e8f1df43a342d3807200cc6824277846205bc1954223820a0a8413e8a41223107ce5bf81f3052e0a6c9a58b8283e72e1c2ba804122321d0c3a8876303e609dc3f982d3058e198c5cd846708aa2e7c5cb860f1412088a169cb6100a109de02883171b8e2e4413b82d31706198c5cd846708aa2e7c5cb8a8f8c1e134c8dc427784f209dc29e800b045107ce020857522321d0c1b48051069e0d445be831703e62a3c16382d317052df65be87f307fa08ec5d24ba18aea2da6020911894831d8c3a14127824e31ea504c6ad04eb15dc31f41f380a207741a7835106a6291c5288a0f04ea07ca093cbf300a2049c2d6c20b1741088e1fe8ba4824f2fcc3178127177a00f462582a1047e326c2b791190e861d443b18b6901f6014418b85a3148209da093c12705920b3462880410aea0a5c88c87430ec61d442d68a09044608e45d94223862e2ea411282230a7a2ede005827c97530c5c11f8bcf0b462ea4114800b04ed2ea60f88050941301042ba829722321d0c3b1875100a203ec504831704ee09f429e8a4183e20892504c23908de2f022d6c2970aea01042d6911901f60a5c39545ad80a20d3c1a8835314822ecc18b8a8f03e22872093c34f0b5a049c5db82a114a20c5c5d441278aea01041a781ab03660d3415c8a5114b20cdc88c8a7f0e96061c05d85050e5a1e644ae8a7b024e0df40e486f324b916b6628805114122ea4231847908ea11bc10385ad178a0ff45e645ad8b5a311461d8c3f0aee4d925e6ccfb18e6198c6784bc5978a4e7c65f8cb90cc6319a5e2cc4518622f063318c3c97532ecc520d39f0b5a2f041fe8bce94130a84028834f06a20d4c18b8a0903e229025b2c23f0d691fd63f887f48ef709f43b1877a8c5f18bc5f94b41900e18aa317c26f00a218bc2ba857316812d861038b828c5f18bc5b2937300a207745e28ce716c2014467c8ba9175b081c6384b61857e2d844044ba9869e0d445b8c61105860a3a5b0c60508ca4d5a5a0cb61193e0b0c5a04b69847230ca5aac4650c0a4472317c051069e0d4497382c10c5e2d061038c6283e707cc11087e88c5f0d441a792e7052e01049a88351069e4b9c14b8b410c023efc9b98b5526e60d447df8b69069e4b9c14b8b410aa6180436c81b30c5e06042718cf5228a0fec65f4b6996d21184239818119c92da6675845b030233d25b2c20b00a12d565cb8ba908c218ba5a8c6050c5d2d3602180f1010116b61a783530b5a02625a5c353069a09b25a4c14d02452cf618b800296732ce401a802f17152ce65a8803b16711fce5be939f17211fae1a9834d22be09b23d1c60f23490a662a9823683c31e8c39f4051a71601440f085690ace2f9a0f0cc990aea301a028d38b18421fac14c81e100a24d149c48cad19322da41dc805300820d441a981fd03fe33dc00c854b0afe316c1a78353046e310488c8c850e860c5c3a887091b8e0e4c65e841707e90146610938b03c21fcc3f5829900a22cf25a3c54b0b9d2cf610a8217268a2d2a028cc21271601449c4834f06a20d4c9a281fd03fe33dc00c854b046e2eb410b8b7116aa2d245a38663058e0edc5b283db167a2d34237831715712eb6610934527162eb2028d34500a22eb610b8b5080a301041b481db069e0d441a9821703fa07fc9a28cf7274e00642a58b49046e181c5a391190e861c243f485a500a12d061a78351072b042c14a41e18fe62f9c9c48beb180e0d441a98bcd268a2d040fe81ff19ee006400d854b0a9a2f641a78353046e2f5c0f08053076e16041b48bad0f261c241c98395082e11ec1fa91a517de2fe42d2938c975b0da440c8be3181e0b1c3318bad08de2ffa5f1c47308c211e46018bf9175a113c269818117de0ffc5bb4bcd980e2f7410c93a094d3134c22447f38fd61fcc14c8be7268e4e245f58c07076e29a49a293a90cc62d045d68bff07b6052c4d54a698fd61fcc14c9389268a2fac5f38c07076e2f741ec93588fe71fcc9a34a4f801e04b23f9c7f3149e1fac14c938914d232b410b9389274929a653483b707722f8a534d3a314d22f8c10a934526962d2a534c0fb042e084c6388bcd238211bc5344bcd829629a63318cee949f1fac14c93890fe64e8c527806b18ee))) (q (q (ReplayFast.packedGroup 6 0x30846704b498a2a144c5a4939908952d265a28b6308ca32fc5b94b45842e2fda29dc2bd0a751da6288851518311ca665385170a2a46ec612453981fa11645a441ed80b63032001c57f0b0616040018769168a32645ea81ed16ae14e20f6c57f0b0616043b48b45193207b464c872896af0a8463c459785be0a4400d8b868a73145428b8c1483db14e4001858117aa0ab463c40038b02160c2bf8003185207b46448597183a2d5c3b48b4496af0f4c0238cb08ed3085c5ea45978a2a145c1e683a88a771a5465641ed8b02160c3b4853b08f2118c0f68c968a772d5c2c08583000630a429d8663192d14ee3b4803f0a6a14ec2cb47698b02160c0018c2916ae14d429d8bc917aa30cc331804117a2325c23085978b2e3db2001c6dd093e1b3c00186668e53307402d8b86800716042c1800303db30845e84003982e144428a81ed000629ec2548a768007000c60b872917aa160c2c0821716891ca65ab85810b0614ec2bf8c7b183a46c402d8b8705a2313c5ea810504f61da43968bed007a048a0f6c003182e2d5c2c085830a6a14ec2bf82c705862f545d8803d01fa07b409187290ec6085c5a28c7b183a313c60791b083db00f40a58b4518f61cac63c400399120f0460b8b570b02160c60f81ad00062e3c5ba81ec983f14d407e803f23dd305e2c08583182e325c6108c1f17a211546444c178b02160c22b8471182e2f4260fc5810b0630845e88459035a4de45c74c1798662f2260acc4f237630525e8c5150a2e309c8dd8ca896af2f542c18581042a14e25a2c5150a2e2d5c8dd8b4496eb144c28b83fd22ce307a29cc5150a2e31948dd8c1680072dd45e881ad19ae15fc2c1858117aa325c5c78003183a45fc02e8c2c8007335c28a8517237608f42c08c4f0552144c9c38c1f0a7614e461b809318f20c5c11480030ea21d0c4004b8f8a2a145c5c74c4385821efa616c20b042e2d125bacbc90582042c0d68c0516ea4bfc5c64c058582042c5f8c04902592f5628a851717a92f465e481ad0a262f445bc938723f632145f88be907f63012606c0f100fd2f465e48bd123f632425e8cbc9035a335c5ba820b042e2f446124beda3f62f225e8cb5f01e247225e2c2df051d29d62bc910887cf144c28b83e707ca29d25dac5130a2e459a5b7c3bb076e32523cac1cb21ed167e0ef8563273506b60d68c03035a2f1460681ad19ae1e545da8bed17a207b42cf8c3319d107b628a85170b0616040f6459f8a26145c0ed856916de310c2cf83f096df024401c8717042e082c5b78c2d239203740574c4386de1d443f48e110c12181418a8c5d19ce33f261ec2df03f92fb60d68bc58816318c6484bb5835a31cc3ca8bb518e6310c63985130a2e0fc42a19201081630d23cacc0303591c2e2ce8794835b06b466d8405196d1b5e02291b3025907b665791bb185906b638581ad03da31dc5f641ed986614442898c3d18ee07b466083ff194107b66778cd70ad2076c36b8c771916324c6448c4d06da182415481ed0e861fa42d2823b18691b5e63b8cd70dae06d4618810b178608ec1988bed03b615a45e2874319de322c6508c93191230d41b686050b4a1fa260cc3b309892f160f68c19042a082c14b8c75178a30ba677c3ff196d30660f6821504160a5c15d828d18c20b7c60c4bed97d20ffc5f84bd58b0616045ea91bb17d92f0e30882c514112efe0e686f306be44dc8ec443b8e0e10ec3f441ad835a06d405481828e172f0c3854bb18a2a145c2c18581176246ec5df4ca38a2214542624bc39786100c65b4c1f8a2a145c2c18581183e46ec6514ceb818e072c655d25b01d1322628a85170b06160460d91bb191130a628a8517185246ec6554cbb808a32c602d8084992f145428b8c2f237632c25e5c10b05252f0e65d8bcb18ee2f0a5e5c40519e52f0e1ff8c968e172f2c2018bc283db15a40f6459d8e161672673c61102160b141494ce585be3efa65fd379035a06d48fd8182997b12bc5874cb980aa161c1c944418c121102656c6050c62443a64fc133038e12a43758c9ba3f2148264cc05d22fd31ee28a851718f532162888513187931ee02e83cf075531de2bc920098e7144c28b8c71814a16dc1fc4c678c220a4a631c5130a2e0fcc1f880110a861e72618c5150a2630c262dc1230c6347943184c4b8c2218fa123c0c9048d311625b87cb0f29310607e860522f92e8e5d1835e981748442fb4bf98de20d625d1d21d0f152dee938869c96eb302c5ba83791746145428b8b790416085c5bd8b3b00b646ec0228b9d87aa02125bacb751746302c5ce846f007e2fe42b3837d0f361d345c48b7916d30ae45b44c3f85be0c4a605cc0b174530f63568506986714542898c3a9843183c8d74c0b97f2159c28a851318162e14610829716f201046198b75058e0b045d58b810c0e3db42308b99187704342254c3397122de40208c3305862eac23c837d0f361d344004c338236198c1664c2198422cec10b8b7898432de40208b7918162e145c48bf90ace14542898c2116ea0ae43318bab08f23db4302860717322e04618c37722e130866058b8517122fe42b3804516f2198c5d5812d057604345cc860508c23db2607c2d104f5302e10a8b78971f2e3c8dd8b7a9807144c28b8bff8b560fc25fcc5150a2e0ecc1e283b716762e3c5f7c05d07552fae37c85050a55) (ReplayFast.packedGroup 6 0x6c06d51839f4e0f147ce517f82860bca8b8c139090943de36686db21ed451e187866896ff2dfc7998e4905563b8288ec6ef24c9443e37790eea2031bac27c8520a1ef130c33343cb86f60f2a87ac13d089d43be098926489bf139426f816d234943b690a8c0ea1b71bbc2924aeb89e22baa706c6ef0a3934667068d189e0f0f141df8f06a13f34e478583c51e5d42762548b1c9e133c246d7507da2060512679c6f319e5410608981be9f571a5c3499008872f161c1cb4f7782e605ac2274f6d82860bc2793c4bf0cdd020600d80808f070f2c3c188029e4712cc98d4f09a0be0ee484140e3a1ea038a76ec1a70935390e84e8e3f07fe41e2720d0d11c6a102c83647d38fa61e1a708c111089d056e13792e082af056c0c881569bd3018c1014de1a2460bca6cfcf151bd20ffc7934d8b80b2127265fccbf1e4e3c541fd8f449a4f019c8ab4cf180c633c2555c13302622aaa68ccdbd1dba364a67fcd9f1b960edc6cc4cfd80ca12441d74cfb802200640424cf98cc615f267ac05b00b20bca679c4b324c933c6172820299df101420d4ced8752307a674d1f90a490e36322838d090d338e08f81549983042c1484cbf997e3c442008f08997f0ff42038f22995f059c1974cad84b217ba654cca91e1210146ef4ca988160ff46f04ca7a0fa427c1ff8e429947073c0c14ca1807e11e4303913a993301741d64c978a8a150416f8b8700360a5235cc1e30d712dd63768b74992b119465642238c12088a317c1c7253107ce31781f28a77117c29d4b55857a2d52395c0390e552e6e2b58b9a992712cc9964c8b83864c1a644d34521d9313e15590da983311b46274c179832305a220c567088114fe155853e8ce30d3c3384c8586964e3a641c0c9251932060b0925698f7072493f4c798396488a639c34b228d0b4e02082d298df074c913481983a64af21b4c3691031203e0ef880e8f231bcc3c84c65819e44f262ec51321dd160e2c085831eed2d4e2328b5298b302442d1822698af0f0c237837c989f15c41e1837c989b134c1fb4c49839e4b6261bc05d07a243f23bac6570ee91ed61158be6883b148c3da841c986b05a42714c2f80ca0eaa616c589075930a603081be984f30945858b2909622812612cc2515fe12bc4f34c25895a12cc4fb4c1f983e309460c83bf20b9309660b8d8e983f307c60b8d8a983f30648214c1d861a07fa60dc3b71e312dfe5bf82a7057e3f3a5bfcb7f1d5530661e283b92101305e6d683b71b352eb61608186971701441058bac83e707cc5c54c158c2a0a4a607c1c502a921c60f183730b22456a437c86f10e2157a600cc01080e0ff48114c01a02a10048064bfd9a7a35a41508d8297db16dc052850307ed2fa62eb80c70f1a1e2c39287b70ffe49340744bd58bca157a413c6f3104d2f4606385d7083914be0eb87050a5d2ec605184d907ed2e7637a8666973313b48ff4b7589ea19d4978930d103a063c9594b6f83a2453a5b4c44b0a8a4e625a9c03d057e32b25a4c60704f511061db91f0800732fc0018b490e520e2c1ea8bc9184a32ec5a28b5e80072d4c5a4872916de30945b48b9d088230c4308800301f203f45fe821518de0b7c25dc2c30521000e61880030ace00fc1be87970f9a1ca48e08b75057212ec6404b7589762ff2220c72916922e745b48b5300062dbc2b3803f06fa1e5c3e68b75238211040018729054e2ec25bac0f916ea2e625d8cc210976315a220c72916922e745a9800316de159c01f837d0f261eec5ed80fb184211025cecb6900062d4c2b38b490e522dbc5ce8c5901f647041538c00973b2da45a9800316921ca45b785671862338c60080fd23820ae46414441854e2ff423e8440973303f407d8c56971f03ec15391c096eb1454289860f08a12da66128b6916921ca41c585150a262dd4307845100262e1602d8b9c96eb2d245ba8ce301fa2d4c01f80030ace2d24600872b19052dd60018b490e522dbc1c583d50a2214545c24b6980062d243948b6f0716144428a83db16d22dd45c2caf709522bea5bacb4919952da65a4872907160f6c0018b6f13b92d4e5a98c2119252d4e5a987291692325423e800316de145457b872907160f525a9c1ad171a2fa461281ed042e2d4a5a4cb4916c732fc6484b498e52159c1db8b4916c62da410a8be516f206b401b800301fa0abc8f74b698cc62f845a48b85035a00dc2b3800316c603f43958c6096c72d2439483b70ace30845cc81ad006e000c1be879b0e9a06b42b38c2117fa2da46404b498e520de4612838b194607b41ec480990122f6c15c8c4890130a9c1518be483db010c0f6476780020df229fc0fb0c0e44049bd43e783b620248c3880e8007000c6108b6307ce11bc2318ce30cc6085463743e796923242001cb630ad2076c5a4872906d6000c28a85130a2e0f9c60d8ca1057e1194649837722e2112c8d78c4d01f2008400d854d0c02154c1fc8c8b042e2d4c8d882d122ae09ec3b3853f0496169461a43e796c615a40ed8b4902361ca41b580030a2a144c28b847919da30bc1bb9171089646bc62f80f90042006c2a686010aa60a9c1fc8cc107ce09ec168820287cf1d9c29f82cd07cd2d8e5a48b6317d211e46084b6396c630845fe4b639692118c5f44b5787b213125a4cb490a8a46bc2bd8cc708ca33825a4cb4926b6332c2388459198e)) (q (ReplayFast.packedGroup 6 0x26f618482fd1379506e37786eb15e9506623c925ea82f166c2f94c578062315a5a9c57316a52d562b58b54973700dc5cd416f846205ba656c5b1195915b62ba856c983300d460c525d8dfe4972143c685050d46be33f91ae9edb195c7b64d278b22349a21dc36f08751d661a58758a53b0d4c94e4d8b80ba362aa0ad415042a083c76854159e7a081c7c554139ff63d6c1058eeea8233ff49dfcdf508163faa370c6e1277d42568358e3307fe4252a07cf7f040e3cbaa06c4091be91b8613486e09f2b004c00d80848dc31b5436686e11f29502e9ac8240a813086c3a78788a80f16bc1f8503f841638a27b3cf671e06082c81f52d9a5b2442aa02d40520860eec82e540587820ed484053f7a0b2102471253f5802a007404253cb84163b0a9e1cf2b1ef6082c85653079c4a422c1ff90588dc31b8436d93d6a13b0e643ba4f61a10a3ab423784551d653b4e84e8b268f0740d47b0820b1df91b8631d86e10daa1b3428286b28dc309949fa86d50d9a1acca00825f246a13a43708cfb1da6127c2d385b905ea01ac2e8850307ee4f2c9ee93c3260e50142cd93f70f0550161bd8ae2a7872efc9e1859b280738a41ff908ea7971b5436686b309d216e42e893caa7ff3d7c9ff8efaa803011c1c453ff841640aa9fec579070d4fee90a8356a4eb162420f8c98a46b016c9f2500d87f63862761d0cb08c63b0a7cdcf9b201a0f9c73c46e18c764fd407a80ef00fa01ec36a86cd04be1acc93a86e1058246fc91a416f82de0cc2980c46108f24c049fcc20b1d613c0672a820b23a641ea728d3011e023942980c46108f2392a7aecf5d1df2082c80b46e18dc61b84166910309820c340bb9300a7c341ec1058f749cab391c72a820b1d254f767858f919ed6082c82e4f6f9ede3c4410590729da703c49fa4d579aae3b4c10b82091f214f2e9f093dd27ee2b449e58dc2a7ef071c90953f5a77e0c3412f93f3a5724fc62c581fea13b42744fa93ef894227f284ec4af21394d9654a830113ad484e37792130be9370e6e193c69f2b18ec3584cad8b1632b26adcd5b1f2a3d241048dc89ab74d946a1820b1ab54d9610b8ed4a6b74d949ad53ed9b8648a2688c07902b1341e68383b71a21421e1e283b9210d370e40293c4811302245d24db988e6116c6dc4d579aae34fc1058dc29bdf379c1048dee9a07340c1058d109bb3379c1088dd89da73d0c1088ed2a4bf2e842ba804124bd4fae2b88f4a9d9b3c941088ecc9dab3b541088f48a7d30b3c16f82cc8adb15b42b38f48a7cf15a42b7857520f14f962c591569ecb3cc41fe8f1e9a533d9468d8d1f08c234a27b2cf6508f2118c6dc4f659b3211946c84f0188c63ce2764cf131d9608446994d4d9d92361c698820b1a993b267b28f0104223b227b2c209042e3d929f1cf0d1c8e119478b53e193c6209c4e64b01960212944f153df9b52085c79553dd95a6209c5844d53a7b608346a98d38841b08341098ecea7b73fec7ad82111aed4f662f2914526e54ae69cd92b89aa7081c6a953d78c762e729cdd39b0422085c767539b9e5e08247bf5183a30635828acc41f22b148d60f3939a985b30b491a801b089d4f5601f8479227518ae302862aa74b186c9d253d3807a346a9e8c6d50d9a1ad29e7c6e30dc24f36088844aa46b1b6c2c4923526a14f2e0e681c513c54f260e681c510e9384637186e11c213abe75784611d214f1e378835ea78b1bc42fa53c386f62c9a9e0ce0d242348442f9478395a22b84578837b0f0617ca942d2852265385e1dc8e16a4d31bbc93453bf8d9a1b6c9dec63b0cd14eee0d381b701ed4ee61b9837107ad4ede1159308a7331ebc3ee505387fe3fca703c4fb0a45206e37186e10b6208dc9cc809d037d04567038115103610342049052a76b16f499b53b38a0248ea3b8c75d0ee14ec615c8eaaa75f169c2e753ab839a14929d4c5cd0abd4e9e3fb8698a7374e6c01553a5822e113a76ecedd220d0e5e02a8396a7471b5436686b0a743448c88541499b5205247fb539f8252060a13bc27f04ed4e6e37186e1021e41029ccc0a126b149d61b99274a71f3f3c1508f32a0433bec7db82a9205d37f66fe902107fe404a9c6c13105a94e2e2c483b0a71316f48e84a4d94b6293452e882114b14dee3088290a4eb0dd493a9373819e10a29b2d36507820f1c6bf5365a02e0f0c6c3535ba06a404c1e28d82a6b316c411b53579b5241641e290ac8293052475253518b120ea22f7c5410bdd2a6e099813115354876919921c8bdf150c2f7534b95ce4c6454a52758a9e49d29a3c5af07e9025e04b8095037d4cb6007801101b54c5603083aca61f09c4970530786f6274296cc143244e0bca549c13115254af61f19090a56701640a24287850e32ba94cd29926314a7e0f89318a5334bbc9894c9b8dd6326a946c54d0aa617ba93fc2ef05da04fc8ab52758aaa17ba938c5bd0d314976261931c9937071c257811f09f2326a92bd1f70a4149360f181e705d92f562f48bd4a46b126424a8141075948ce1bb83730929489e0f383770c36157a911c2bd1e81488678e83b91e254876879849aa3df01cc8f751f18dd647c28fcc0db037d47c627d851ca1eb126c87a8494a0ff46942734c81a15a41641db907e8f6732043d98c829d8b18a476251ef8dd649928f2c6f3038a13ec910930ea35f140c91d51878042) (q (ReplayFast.packedGroup 6 0x3ffc79982ad205d136e37284db28e954ce35586a50dc954c631e866caa5f416485884791d4954b6755846321514cde19b9336aa571bd4262866eaa531634325937eaa4f135434645a78b4e16a4372441d8192176c20e51f9812e47e296cc39f0cae4b62a92c60f0c7d0f9e8588ea521163cac1f38fa4aa4740a4a90d00f081237eaa8fc64d2a3b1bd4337551b8c7a15f2a8cc1812651545e09482cc9fe70ff47f955158dfe463aa89cf0f1e6a118c7264b2f895e2cbaa88c13d293d4f9e307844e9e2b1b6c366866e87df034c1f7456da7ce15b478a85631e25543e31a86390abd538638094e0a59b276c19c89c09d0f4b34a878e7908da3a1aa87c46f08e2406aa86cc4f1f9538e637d8b829c633a5c2348e909c5f38c471784611c71542ea668e28aa13422c1ff8e2493a326ec4e84bb7862e2edc11443ef87de43faa83c6ad29595416891911aaa07497403f47f387061fcc1c055019df6084c6c04a4d8fa2293298ec6ff097e4c7290cc59b0dde12cc90c517f8cae45faa7fc4d3274953f62d984d707ed51d6a31844e8f4351d43d043f189ae0fc2a7dc60f29f3134c2275225a44a0392a7bc2ff1b8553d62a185530c7d53ce17f92a2a9e34de40c154ef89ee2a229b4d36905421d443a191fca51f145494754ed8c2a0a52a38c5450b9d4ad612891568e574bec19786850c7d110e07e872b057214dc221473b808a51c2072c0e5032603aa1a4c34902621cea907c1af065d134627683e309a12f46063920f17a1134629192b509a153ae2619178a9d34aa420953b58dd24ed2a73c5410a9a18fa4ddc25d1375538e3808b6ea42348448ff49bb933a538c4fb826504ce24ec4fa80c50dd216f43ac89bb29571c04a5554e3a9c6099449d54e384ce07441b2825d29c60c3c4dd515da2ba320aa71c1d113ea1bec4ce81f1018a1764124875f0fc6538c4f894e582d2140c8a6823f0311538e4fa8b99242e27ca92cc1f1018a176440a925901d109e6303831704f15386187864d0cdd537e2598524981717643778c0b2635537626a8448a9ab535471654dba74a1df2a6cc3d3258d535e0ab92c5838a4b12600cc01205909ee082827aa407480c78f54d5a0c2102c85e54cda99a4172a69c5ab07ed07ce0f98b76a0fb41f40df4cb387fe32ca829cdf520a63faaa68c1e504814d369d2934d0595533e2058ef4a7d7159c9f554cd881642e2a65c40b1e6138c622a846d1c611c6601c91190e3202baa64d0af211610147124b7587c62dd2a63c5550a8e173aa62c5ab0481530e3ba8d271ed941061a8813b2082530632682eea97f4a940c1547f869e0d44160828c9fa707140e489409ce30064a3f4e699fa639c42308e689fa711e42318fd2a97b15e49b754bb83a2061a89bd31b226e4f1aa5cc16903a614040c354b789e62082a5ac3530bd61b92a59c1cf017606220b8c501265105b60b8816ca8f3010ca3c54b186ba1a6aa57c3cd294552b62bb85cea9570c3c5b75273873249caa54c1730d160cba1aec81f0f1e0d72a53c64b098244d29bec3d526fa0f72a52c1a70305528e2bd8380a9170dd42bb948aa8a71b34365945282db05b401554a18c961252939c497092a06dc36d842ca2ef073c8bb435ba4e60d6a011c0230abd527e3258498a93b1bfc98e549b884e10a436d81b7093949460b99250a9331a0c343855ea92f178487f5495819e10b2a49c0a307ed524624584d3189a154c224548f8496349aa46c25f1a4d522e2d5855e900317ec37245a5807220021f6c50f0a16024c2d283eca9131bf42ff54878dfa52163258666a9070f4c043531588424c52a40c3cf070551fe008807ea8fb142c2868605087951ee02e8b4ca8f3026c01554778f9a1e829c1c50f0a1a4e0aa3ac7cd096d51ce285850d01fa10faa38c10d005551be029839084f7182413d45bf8d2615ac2df546d8c6a18e45ea546986a21934372524f8b86493aa33c6f128792d860528b60a443019ca3450e5a1ca0812783d4671e0e4882a35c9ab00e6256aa34c5910759519e6a08d33076e34d2a32c07900ee24ba9a9c65309353a862b993529d2b3af474a83fb1d41518e30b86130dc93cde22e8f0c8e2b118479b460d8e2a1a72305c60d0c161b92344d1450d1216dc1985461825204ac068520981924822a2fc6f1250b0734942545d8c92191c2af545b83920bfc9628c8aa89b0c24a2653a98b8a4ea2a2cc38b2605515e380831116dd478637e91e10c8e18d433454558bae17d2a27c1c9289d514e1cc9135036e10b2a28c1c900e6513e99380e8a89b01cc98992152265486690c9148a5e7070c979544ba42a4f1aa24c6bb06bd511e33f867b0da613045ce863921ea0e7c8ad54458df60c449de531b8dde4c6aa21c2f52329008e01183f6a88318d45ce543f8c96126a318c5710fb2181c318543d8bb2031490343f98b560fe2a1dc3a926a250e62c686e4a8632acca1850cb88b611cc865543788ea3aeaa1ac06107552ad619c833b156950ce0e4835ca8632b5419a8abea85f183c2244ec39d8641ea924c5d7249150b63088294a8570ea41d7806121fd50a60d481b10176328c9cf812b2655509e026838287e316cc1f854258daa1b242ff4de182861dd48858d271bc1508e31d86b6a517091c94587b70ebd000e0018cd6a8431bfc88352498de249241ac541fa3ce328aa0ec5790b9d) (ReplayFast.packedGroup 6 0x1f049dc88a317fa4ee41b983770efa23cc1ba8da31b663674415855900520d9c16f82931aaa0c5402a8def087210cc1be87930e121c1c1f58cb890530ddc6d993b9114615640148373053635a414882930efa0c544798def086623c23e0c035008234f23d9c37506ee0fec22d90928e7f44941be46d98de2211c41685d7038a2e8a312c37106ea364c6d183fd07fe36fc11f8d0c8c07071418493c68b0b0dc41bb8ead20e211fe75d84632185107636986b087cb13b43d9402587ca009420dc37306ea4dca012c02511da0ddc20d8c5d11c1106e23f88d511ca009447687b9110e13b41f187b3118e4a6c10e928a87cb1ee4136841d108611fc47281cb07ca13a401288ed0dee1ee444385590052172c2c288e119061ecc3d888c70fb61a0428f86b10c764bec46c82910c9a106a2c2c02511fa23b2265c49f1ec111fe012921711d90f9601288ed175223841f2921711c911160e580e6804b009446888e509d213bc5b2441d89962352012c8d111ca1bac01288430396148c3f087230f72221c062884901d1009601282690b7a23aa20dc49f094248cc46e402591a2239493d88eb004a1cf447083e586ea132c99088d4804b23443478025098e141a081c1cb02034bdc291402591c223641ba837716a21b5446888e524f623ac46587b9110e20a41b9842711aa009408081cb04d2210a080c0c90bb613ec375850906960d9c1b883770a4610743ed87dd0f621fb43fb841b0b0a1a641f286030c4a1cfc3e0810120ae0ffc711410188fe111408081030e2100963dc888706ea0ddc5a886d506e6109c46a80c911b21b6492888c7004a155411b81690a26234447284fb0dd61424465834b003e02a40bf81810176210c8fc81cb025e148c8e887db0fba1c443d7831b082a3e8c2318e62a4f72344472868f06e20dd42f8933909d249eca63949b8176452a99cc5f111a22394347873d11c213bca6390b4a57b1764909527b8f72221c2ec88430396484a468c91711c2074c46c927b099623541f18bb311a149ee46c891711c21a3c1b9837506ee23aca6385bd257a2354a4d88dd0866429a465c37506ee19dc46544cb86e60dd426547b984be1ee2468c37106ea49ec46844ff89fe2ea2972c4c514821272922c2e7040548e609991bd895249926f7c37506ee232492888f49bb3376410b8deea2f70dcc1bb8131026622fc3be891aa1c7356c6ab86971a990d960e88364a19f0ff484647b984ba1ee2863c31123292ea61ba83771751426e2eb9268a08f130473dc64b24652d9639e88e08f7309843dc49178a021cf2433c64b097e48ca3dcc8b711aa23ac2eb8843018e0dc41b991b70f7223b43748867240e0f6446847b98f7223f447047b99086212447588b711aa031c1f192390f721c9c07488678386219a47ec375235d22de2f688b69197231c33a925111c122de1b9837501b210ba447c1af034e061a424c84300e6219a3bcd0bf20d61184867473d82d24b92268d0731b2a0efc82344cb8bc2109a11ec23d0362132c4898169121a0dcc1ba8429264223f2265c0bb047a02a40b388cb0362212440988d90996485c3818917122a0cdc99c44cb86e60dd406280c71cf508f611e89130996204c46c44cba5ca2434268823d12261de445b89170dda21b40e28345225e02a4285837506ee13d4a5988490e0624542de917b218e426c44784cb07c61cf447e85ed21c522de38194c68ef308f490b8912847b1de445384d1116e2d94465863b253608f435b4b658ef2229c5b2945711b12d96972890d09da1bcc972890d0cf205841a3886d204622dc0e3912f09a2142c8de85210fb61f44388924521c61b345b250238952408c325890aa25f0dcc1bb8131026644ba8dec67902c20d1c0e3850b06e60ddc36986d5204614843ed87d1248a438c388812f0266127448550e386e60dd405f842f07c623f2811c49f095248cc48548b78ef2229c43692e5121a15641b9891709de22dc465945711b20cdc8de849f0952242c32590f4975b036487148b7922e1de445384d1204605ec45b88d904720cc419586c9175a2dba45bc917116e21b2811c86d2976236445bd2e5121a13bc184882689a31de445392e5121a3ecc0c58189023607440e9886d11b2244c26888cb2046245c277953b05ea0bfc45b953d84fe5302a9dc37306ee327c4858497093e2efa811d1a70d020b146ffc6f50d6513460c481d312264b94486837106ea54ec268891709de37fc80a83ff204513460c481d31226074446c86f3039e21243bc88a703823b7c97284d1121954ee0c481d31226074446c86f3039e21243bc88a703823b7c972890d066e245c268c63b09a144be45b877d1215134633c816106e60dd435b85cb122a13443898e7b91fa438c4474779852e1de448b8029002e39ec19d88d903a244ba73dc2970052005c73d891303a644be09681869cf7156414b85470ef218fc48b92e5121a13bc81e84ef052e00a400b837506ee3bfc15f812d1cf51e4615d8ee28ef30a5c972890d0ab200a400b953b116e0a4497d88cb04e221b409682fb030e07440e988d912260cd43c88779225d54ee14b94ab11b20dcc1bb877d121600a400b886d025a061c09981cf03a621244898e838952513273dce7b1d06132473f553982c604a40c355378c2e11220c2d263284e06126cfc5bd242532a66548d9eaa6b))))) (q (q (q (ReplayFast.packedGroup 6 0xddc48292090eb61ccc3b793191236192c24e8877025e07140ac47e590ae0dcc45a884518ca098c477888b0192176c0f882490eb645843b7878526321f94479886711ed1f5601287d504d621123eac0250f72007c2a7820306e2005c1b9826b1072020c41881f11aa235641db8d4e871b1f5447c8367109e22ac46183eb10ae1d4c43c81311132009467981c512520564433841b0e62247448487c5071922661b38265109d1f561b3884f1156230c1f588570ea6411c92e891d10f224a4322813926261cc4399876d0f121f5416d436781ba46dc1b347d583e222643f287b886cf33a406e801f1156005c041836711ba22d21b3c017003e037404183eb1156153c10188571b2623e41b38d4b03e2098444543678ea6005c00f80dd01060d9c2a782030ab200a433187d50f720094445831103e20a444518d5d1a560aa46a447d58ea6037442b87d5039223dc433886911e623c454d81590c8a1cc43e2891711fa23d26c9c017003e037404188dc9afb215c3a98bfc87d701ac67483ea924b13dc41343eb922a0fac03588dc922b364c6d18868915f1bf433348ab9156005c186830f004a0dcc1bb877d10ae1d4c00f8915010a0d9c3318925038a367448e88af11f204cc03c81591afa4fea6cec017003e02141b883731b3a307c4514d9d84d200940e288570ea60dc41b98d9d0f121ccc6c9815902ae04cc4798f07057e33fa6cec025038a215c8998357267e367403c8d7c9b3b23dc47d85050e0535f61b883731e0e0aec67f4925802e007c48a808506e20dcc60f8868922b24541b88373124a0f625fec6f32509249613491b6922b22ac1878025061a0dcc1bb877d0ea621e448e88af0266038c42b875309862454494811f21da44ca455c8570ea622ac5fe8d7d1b3a130c48a8929177e13a4275873d1249367643c8857003e0dc400b837311f2021403c8d751ae535f613491b710be36746be80791b4701dc4164d9d90d235f46c9c07900e621126bec8571aed33ce42b8cf29aeb35d41db8d7c9aab0ee41e28ff097fb2ff40124d0d8c8a23f242bc37310ae0ecc00b801f010a0dc460f4ca78766236600f8371002e0dcc46c4c838bb245749e248dd86e20dcc60f47d5908a07243a986f30a4a320c3f088ef0e4622dc3ea888a817f072c3a9837306ea1bbc98d87e119061c8c43580bf01d1215e42b8ca710d2217e1b88373236e0f6242bcca710ae216c17e88c890af329c42b925d10d1215e464864d194e0bd43a9841b10ee2374181826310ae476c65c855d10da21ec686885e91bb329c3a9887710d621e437981cd0bae436c3ed87e122c21ffc2fb820f24122372686c33723e533a61b8837307b132e637a93bc97fb1c043dc8bfc9957069c8a74ca785ea0c24a7180249907031c6554bfda29e069c8ed8ba98c9a0bc25d1c6811f0d2d968398e0f08064142495d337238a4762486cca71c4241542028e1291ff07149e348fd886645c2476c37106ee415c23c90a891d73aac2308e8a91cb0ddc75148e1838e33a246ec25f10a523660428c1e91ab04cc60748d18396464a465c86b026623fa3d9c0c7018a1eca464c2650049231e0d2833091571d4c07148a7a74e1f72452c26b1099221e17c929e90931164832484788a63a3213ec60904f920a6376944e8f67241445b88948ea71ecc41487b30ea6211c43484a310d9211e25284ab11e11d4e24f875287af0dc41b9933307ad1ece3d9849f1cf51ece3d9891b1216127c2ac85470aaa153c43784b111e61d4e92e87528f67242c2ac85470aaa153c3d94843838601cc92c48299052244c811886c9053128425288768f6712bc43740bf817e10a23a9c37106e60f5e8db83d68d3b19d4376869c836b06d43724585858e04b228fc64d05d909f6082831704fa1d4c6e3423d82ce0caa071c0e307660d9c00f80170109038e42180e321561cf411e84ed09ee243211ec73d047a4ca449584f5124108f639e8beb124213c411e40e3908602a43d9836700d613a40c08847017620d441480e311562fac2c288a681c7072c071851e9053031c41488a5116e21fa423c84303023cac3d9855906e20dd481382b910563a3c74d83fd14123ae22c2c5590a8e18fc2c2484386e20dd4983482b85760ae475d46259c6e1894415904c8f8342543e0904d0806382a414c0c5019220d420d88a48f6720a414b83751e56497c3d9950910860604855484386ee42842318ea48c4b0ff4312482b880a382a414c37120b11f061fd84091c3518962058e1a86cf0dc41b98d1906cd157613f82ed05d61b4c907436786ce1574264cda909923e2c1048f3c8993085c1088ed086cf18941b3830d1fee084c79543eb84d223e21b3c37106ce364c7878371042e41b21b3d3b9114615640148367099222d41488ee304e2232477e8ee3054a0fac7a044c9a7720d9c45184c927720c1c43444c99de20ddc79a83751e42228c77e8829066a1f042648dee90530c3c01247c191460cec5df88fb17d623da1b3d3b906ce228c3e088290542085c81a47c1a7720d9c3e082170426082480182df1f1520a64148029002e04b23e0c5590052005c14887c1025a20a61bb8fd11cd6118c47847c191460a841549037116a228c13888c90ab200a414883ea887313bc64f43eb8ab2151c97d863e86cf4ee4451855900520d9c1488bfc86cf34f44148d790aea) (ReplayFast.packedGroup 6 0x20c2081c0eb015202ec41f80c50205211618482fd10b11f5e25f85328ec31d843eb42238c122cf4111483983a24a8241ac5b901520902418c5cf048120be0398874905b0c340f381e30a3d207e6f5903f1bc52046200840d1c3103ae075825f0f651f963f281e32826078ca0747e583c6504c10782151d9d1f5647188630952236a3dcc0c7289d1ece00e81e3002a01fc95c429d9dc23bbc14e8e488ea70734909473d897e2faa36cc1c9278d1a6e6ec8d031a0118be37f85308ab316f46ad4555866e50ca106c30928a103ae317820d112603ac2748702841b03ac274862f09f613b444d88910dee172c33f86b481d71554441862f0ab22214134882f03921a6c44986d90152156444281c90de6148c3f0872303c6209c10680ea8db318bc2ac888529a216e42e5889b066e1a7e33b92768d37074c2ac88850a9200543818505111a1e7444d83370d362ecc444469b86f6403a317c69f0c5e485c449462f8ab2221434d862f0db2209a37cd03d1dfe0aa47dd462f83ce18ba36cc69b0d3e223427b84f11126224437c91d68d3f1a6c0f3869f0c5f0bd43178559110a0c14428469f9136155444186770ab2221419b88970de216f4428888d038a20443c387f709fa1a7a34dc559110a1b6444d869b066e1554441469b912e1b6444d861f0ab222143788555110616f433b869b103e1e3c5fc8559110a079c0f182f510a20bfc28f88808db31b642ac826c8db31b640f280bb04821ab48e591fb2a451b662ac888503ce07948e78883066a18ec43e455984ca156400e81e3002a01fc6a642ed861e079c0f182ed05d61b2c655455990a21b642ac830f110115662aa88830e7a21f400e801504ca01fc417807303ce078c13885591a92082c6b6473d86221b6636c945710f91b662aa888306720d9444d462f859621f22b8c1c300e605422acc82f03ce007400a885100fe01cc697455583ce079411e454f9ed23c141048d888a8f3fdc2a3845508b239ca2a3d0011cee11bc7f644ff838e12bc29244cb861e3db2263c8af0cda1934189447f89162f6220dc0170dfa468a1ebc4a911a90e3632c865f0dc90dde36d86cd0ccd0dd6324859286e73ab484284cb08fd0d66536882714a9038e3768b7b06b102fe68c80e3017e0ed46cd42638de6513a0aec2a91d41038e6c780bf877a0f0c821408388da115c832402588d2119c2299068803f007c6bf83bf202d007e1dc83b71b0d005e012801f002e038c3a9826310ae329c47b886703aa23cc4348133038a4f1c3c4873302aa056408d806b017600a65e68182804b098c00f86f101c6215c01288b70052211447780c7122a513a014c025116e098c00f86f1002e215c014884d120a07245f493c68053009445b801f04c6215c014859b0db100a63a9886704c6007c378885703924f1c3c48be90e66232c979886a804b007c1aa92ad04c5007e4648025002e038c00f8311232a245443b917b017d007e0718029194e228a00bc0e310ae007c00b815d1afa1ee4012808323b60dcc18893da86e735f43dc815d01c600a41318753114620d443f859b181505766be88c881c7038c1b98d7d0049038e1b980250ea6038c261826310ae21dc8bd81c506ea213420d8905278e1e243c68733181e046c05d825f112a32140ae8ca286eb0dcc012875301c6130c43b81c522f6098c42b93c70f121ccc039815886e7099442f43718de2535a1b3c57106f902fe13188570ea602fc88e884c817f098c42b87530386056439a87330e461f7c07490db0f6500a6653875301c60a5c0148017071a04b405f836706e2242a1b3c0bf002e1d4c071838d06ce13fc0148297025a130c099837312260dc608f885706e20ddc7518e750cc623aa1b9c0bf0ea60f5c27482630a8e47dc70640bf8ea6038c1c6836709fe130c263826306e20dcc43b83d900d602fc1ba882c8a8f1d4c071838d06ce13fc42b837106e64a9c98944ff898a0a5c13185f10ab200a42a3801709fe04b443488f111f618fca63811f0b7a3b121b3c38d0ea6038c14b8029002e0ddc1b384c311e623d4478812d10d2047c2198ea286cf0e3414b8029002e0d9c48d8921122604b443b811f086623921b3c38d0ea6038c14b88570ab200a42a3855506e2153c00b837306ee131409683d900d60d9c436886f10e610cc4728ff50cc623b21f5c20325710f5e1c6873d07ad0e363a980e304c6215c1b983770efa130443388b511e223dc43481310dde0e321ebc75301c60a5c2ac80290a8e15542a7801707d6130c09683d71236242c437891909d6047c75343d7802e00a414b875301c604b4261837106e60f5c489886d254e0d9a1ebc26310ae1d4c3178433124221cc37783d68c5f0dc41bb9057214611d475143eb86ee23cc47a88f1086613c4851437590e621b414b82630be215642a3837106ea0ddc05d8c5d0c7e531c43d862912190f5e099838d823e23821b3c2630dde215c3a992650c5e047c897426b877e3fa2131c36707d622ac42b8753071a1f5482382630f7200941eb826b1072212c418882d027207c494c43d7914a130c1eb4263a08e0dcc42f8c6504c649743f288bf112a07c442747e590ae1d4c0e691330f121ccc3b787e5117248f442d47e590ae15642a385550a9e1f94437929f10a51f9642b875325451f561c6836707d622ac3ea88d90fc9213e42b875306e6)) (q (ReplayFast.packedGroup 6 0x2de2404c26f101222e245dc459116f0eec45b48b9977622cc66881ad03022e2217bc93105ee24d214fc29f19ae083c001429f852e22f414f810b25ae22ec15a821316e50a7e14f88b918bd22f645e8c11056e2eba45ec2b3056a2f4a45dcc1105622f92157c2af11762ee41568bba91770acc15c8c60855f2f845d782af17c922e615a8bda853f0a7c14d8c10916f11f4318939326c122d618383031399088e18b82228c6311f489442ab855618c2459c8b3196e0fec64888b5116632dc20192d3172922ce60188b2916b22cc66d8401196d22ce289851722ce318c4598c9d081a2e32459c40708122e9a458c3830702003c2a083ac915b13ec41348ab8db61b342f485e5113619aa2c2cb8b0b0922a63759266914b19148b848a38e0232aca6048018bfa200244ec0432591226e31e86370abd22665f382948247048c09e8496912f13ec27a8a82912b1ba42de93409127192c33548919d6a437c748488d89f649aa445c065185105ce0b9868b265e1134197488989f64632442d38707ee16cc35a488381ae00aa440c19b02b121fe2748826816f02dc651487d817a21ee05a875a90f33ddc8d348779a4e10ac910464f839646d2091c4950eea193c14840018002002409148758cfe1ac2439c6e90b7a4bc2437c6db0d9a19a2436c11f060a129409990ed06ad21ae27d8d9e90d301349ae48678b1250e2208c4112732147200bc0172a1d218e00b93a88e77005c39d485f802e51e242ec017293105b600b816c90b7005ca5f4859802e4a9242bc0172851215600b944690a7005c8f04851802e5172427c01728c1213600b92529097005ca364845802e493a41fc01717a920ee00b8c48906f005c9954281802e0a02419c0171c3920c600b92ce905f005c8e646b9802e1ae2416c01723011f9600b910c8fab005c8b147b3802e456a3b8c01721e11d6e00b90f28057005c015455f802e157a39ec33925d11c4e2578ce28df7140429746bd82661bcc8de44518c2e13542284643807a0576303815c804f009c00a812c8c831784a4445db841642e22c2c051180e083c5ee455b8bf617f40dac1b303691556376892a8aa31ba495543ef8dda1552041c46901050f963769336869701142c2431b838e537a13cc2a504f10c660e3921885db073489b42eb8392519a16bc30d2a79088637993aa843f185ca6e41eb8aea4faa0f4c1cd1fa50796323944083b31bcca0d41a38bca0fba0c8c10b28fd034600b824301d6034209ad3d9292904560b1939e820737140a58ebc8047008c41840c9831606247d6811523f61ada011c7b3242e040c01191af026a02ec0f282410b7209a413281e7239e03240d180cf0ba21b843f282f50322233c4748335115906466e188e30322237a0d1c0eb120e240c48085d9032313b490940c983ce07943d991cf01d6176c06481910346238c641891e834703ac0f381e30dde484c3ac84e909da3ecc46f88bb1b860bd4175419181d6233c49383e51245033e06790fe8047005c3d9855b0a92155c2a88fad004604de28194b2826b040c3d98265242e2132081c1d9032204dc3d981350dee03ac0f281e9043e22cc0f885cb0482453446f850b02c2068c46d81030e7a238a081c0a901d603140e584ed01ce040c38f86bd22c220520d1c0eb03e207ac06287b3069604e498c87730346072c90b88e2843f079c0f1917f03d2064446d850d03d603ac0ec80c5026e1ecc1a5801d002a218c03f81c300e604cc10f87110e62056424f8beb0fa9087e0f381e506360c646af41eb90c60bd40f381e30602147c45941e983ce078c0f482f50a3e21120f4c1d901d603140f4826300d6212a0f4c1d9039203ac06287b3026a07940f481eb03e2172c12080a910a6087c41780e0843f072438f872322c21e2c40a86bd06bd07ae3d99217117907a609b833510a620b445441d9832204dc075883f066a20cc0ec81f1105a20da0ecc1e703c6076418b8f5483b3078c0f28f50826f04d413381e703ca1ecc8e7883b026a23143d981e703ca473c0ec87230f1607a4899813683d3079c0f182f505fa147c45841d983ca1ecc07585cb048202a463d419184ce04d209bd217119904d6428813501d6079c0f287b3239e20ec06288cf05da22c4639875f0e4a4ac442e413590a2515c428884f026a04dca5588c0826f03ac0f3801d03c6005409b413590a2213c07581e7003a078c00a813505da20dc09bc27103e23b1c7ab821700fe352209ac851109e1ecc37d81d129ca04d409b81c32956216209bc7b30df60744a728135003a079400a94ab026e01fc42c82a1062e01cc69641378f661bec0e894e5026a03ac062836505ea079c00e8015295601fc42c88bb00e61c4c0748d2f117a1c8415c8beb0e66127c0ab4135802e03ac062855b0aa215242ab80230f660d9417a8271032209c4075834b03ce07640f181e503e231cc6098f4f1d8e3d4c3ad875f0442087c18d81eb03d20db43b781a305ae04dc09a86430c8245f20c8c0eb018a1ecc1b282f5032207c4639877105a9213e0758833018a22b43d9885106ca0bd4176884f1139214e90b87b290a303ac121826c909f31cc3ad876f01d607c406e801d002a01fc42a884f062e4e32427c0eb03c607940f880731a8d21369e488e3038e218a418c1e327fd1ece41887b29097078c95c48318a92155c0f282690176) (ReplayFast.packedGroup 6 0x311e0b48c4689ab13542834d7d9a4e0f626bdcd271aa535e61848bfc9ae3073c077807b00fa2cea6b6c129025600aa623c1b3036a059c6234d5f864e232a6acd3bb175135468168dfb0816403a0f9d50103e5353e23c84652021352e305827491bf06bc4f488df059935267789003042e35e26a3c1ef03fe1ca602887289a6f45fc693877c9a33135c283486d838a21b2683c2171df107560ea80f69a07008c0c4818b008a2162680ceff1b0a085c81c4cf3835e029c3b84ce981462d12671c85911bd3386009907e99b70b3466bc44d06e532f632d8cbc99a30c9c089829483e735c477582171fc5049e0f98126999b0d443b8802b037e044c1794ccb80422e92663cd7b200a085c7794add8dd647b221ccadd15c22744572843915bd27de4f889f309de27da65ec5a711352d163b48b44997307c49044cb780320ec2655c4091999329e01f8dcc8ca7011ca40439f8ca60e7a650cf591dda082c7f74c9d841e08547654c91a406378a644d40d1ff1321e2f19234990b0d3c0df4c818046005c3584c7f800630542894c7b8dc617fa5dec6cb177931d67668d3698e7181c7994c6d9e62378c2028f1e98cb02840154c63864a2ed2630cf3d043234f25a7c60b0c2a0b3215bcb4f056e0ad47554c5fa0c248dc7454c5d87f64262335c6db0d9a19aa62ac8510ccd08168f186690c9a0812624c10f1239311e2d3868c977700645dd4c33aa0a442a479c70111e530c648081fc96cf2d9c1484c298ca2184a199c6c90665302e6058d07078a385a60acc1507b130866df906f078a434260ac3df09824e2a609c64d061a32e2608c6f51181303639482029817381470783bf1a09048e0c68122980f2b7c2768ae088eb11d447b4c0391ee11e48e146858b521a142af4bf7a51e194c2af495592b224bc17f89548a2f145c5f5c9d115ba12a4570439f873e164a28bc517095e129457344eb89d613e45774be9838e24d25f2c11123492f86237847108d641da32ac8670759194632a86510abd2f7646c801697b716cc3094bd58eca19b25e9c65b0cc2184a5e4cd3d1e7a0f147874bbb804205125dcc61521cd2ed632e86650c252ebe04e80da97571bf444d8ba790a219a25cad0ff2442307a5c7d10522952e365c486d319712e2e2c79244918707bc02881bf0ee2230a5c4c63b17031bd43584b7b83622de60d4818696e71b4c364866896c705fc0bc81be96bf19c48968506969f0adc7244b45828a06fa5a1d0eb07b12486490902e803f007c80e4b3f97ae19b42bb8850967721640df46bf821600aa241c0f301da06fa240c7df0fb61f1c3e8848109061afc0cb84ce965b15eca924b178eb61272580c0a7005527a60878144925700f475042b785660adc79949298d2e1a5485e4927a8ee12d2491c3230481248615f8e7c923f0afc81b491d8c2a0a420eec1db03ba3b3a26ec4dd0369246e8508fc91f4a409c13e908a89cb21742724329865208da23ec47d01fa18149ca86308537246c159829b1ccd246e73a82a71f5d24667528f2b054e3f2248bd4051901245609d8118922712cc5fe490d906e03da485cbe72749242603981c30612495436c4907873e0f52482d2f1245a481223fc3cd08fd240e068825a9203018c02f81be91fb06c48b28fad0bca10b247dc1170c362df23ecc575171d1cbe23c87d90e5e0d9a47cc021025923de47b88f91d6611cc74648f988b6117474b48f79d5e3afa47ac0a1037d23ce326914691e3031c2eb920691df07448f548ed857e5062271c3f507e616cc271425984b24d62445c64b098219ba001c003111523ae00192c8913b000c44e48678006219a400c00310010e36001838c91d3000c8fc45a78006169a26dc00309b52396001947491c7000ca9948df800641f246ec003257d236e00194ec91b3000ca5a48d580064b02467c0032081233600193cc9197000c60a40978006025a464c00328c5182e001860a918b000ca1d48c380064392460c00328d119c600186708c2b000c30a48bf80064c2a088c003022120c60018830917b000c96548b380064a72416c00325111da600191848e53000c8d646e58006322235cc0030d711b76001882c8d9f000c881461380061b920dfc003037d145e4eb84a113a514560218c0c8a27000c44583ac8a231bfc25f9484835b1534309924305e5000e0d68769000506b62888cca8007144466586cf035a000c28a8cc68007335c2898ce10cc6000c1078c6c8a271b3c0d684610c0a44ec0208bf68a23144c288847d198e144c36783b5035a14566108c331862338462a8ca11791144e66b872904162fda288c6cf0a22144c65b8c03176a336c2058b948a23144428a8517162e32f44f445138a2a144c1f189f90a2a144c2888b2d095e2c62367cc910d9e2d8c36e866729b222ca45cc9d113ee0cdc4e248b396be2d1466b4809849609022cfcb010697128425789de855f2bec57b84a913b90a7e039895c837718142cf41ad837620244598cd1053e0abc5fb8c7f05722f240d6834b021606045c042af916633441578b4f16860ae459f8181035a2cea157ccd7053e0844001429f853e304464382b917a622cc66881ad03022eaa14fcc7f1166334415d82bd117106ee14f81bb18ea318415d8be083770a7c4048c4703761b7400181ef05e23efc157480990120a8c15088b319a222e65e481ad0302))) (q (q (ReplayFast.packedGroup 6 0x3c4011805d04be349c6668021025a3732249c27904d2008c483802307a20ddc249857f8b8a3d5a249c27905ea0ecc1e8807d24ba0c3411d8ef1052e03d407780f104d20374011865300ba01ac6a5811b0d9e0b04015832d011635c442c94b3160204bc46f849309d24dbc2b08ecd0afe38bc38c8f2b08da3cca766c2971d9a3bec92f87191bf13b3645c8e051cb22cac5718337158d39660e39311231915fe2bf87191c1115fe2bf8f169a973bc41348023059a043c015816f1d0a0a522bfcf0f08ae3c3213ecf7520f6082c78b427987a2194c02e806b1ce239b403f91c7008608ec13e857f04da0c4c0118d4b1f1609e26a5c6611da509e632682d105ea0ddc7788b9d168e352c5bf8243076609e41cc842b26de1af42a28f4e84f32e94648930717de3e6c2b490550e861d8c13c925f1bfb11b42378eaa84f341847e082791f39352e16f825b036245bc19893a08aff09f41e886fd0bf6172c6a584c684fb08ec02e807f008600b48e38e6d1ce2008c1e88653061a43ac13e826d0afe241e31d870b968e3b322bfc2cd06ee3bc412d81b1036e4bd49b88295293e15348b7427d861a43ac14b823b00461bf42fd85c30b92241c5a78c550abe12ec3d1857f07360fcc3858e591bfa542413e4e599cb24f7213ecfc320c6413413e8f9e8e1717c41d9870b27b9396623784551cb24fe47255069988e060a65ecb2922d62c7a483c6fd120e32f4a4350658dde1ba459450598abe0e6c5c74f9b9d0e497c7cd901aa0ab374c88c50518056412e052914aa08f466c4335043a4be378c2048f2ca0832d842154c6585c2043c63281bea01b10248064b19963e13bc58c503f835e529281cc429292a17945d850278a8a22620b6c16d09cd33363268ccc8d7b29dc53d8a590d7a26b2811c5b1046d2e8615c8ba09c1b0a4c94688ca97172e2c92192352336184a087c10f1c194076249848f07a9300e021817502f623aa47bc6df0da219ba38ec71d06f911d660188f708ee11d280bc6a10e521f92808c3130dfe40163268666a00712a45175001881637b2769c3530aee3de40f28fc69407280c769495f92c224bc254895e95032a1c4d984a915013fe60fb8374948f291c4dd4ff394da2ff452a4ff1989a154ca7c4af795ee277457d86bd1599291e53d8a47221e29f226ec4dd1bb132169bd86110227044c0878c85051d3fb62d783f68f73145c4138ed3131a2c4437887b885f30c1c18182f9136d162e2bb85cf0fca162c6cf4fe99e16532c6f14fe397520a425edc6f50cd116be2d78bda9fa729ec5df8a588b6716bc2d98bb48897134c22544039c12100c8254fd1839e47aa7e4c2a505763b82735c157038e495a5f7d40320b922d645a8e6b14a917a65f7937f0bd2033a7e3d4f529593ef63518ef09f77230460641e583ca20cc6cf4faf9d4241827d2ce491e664f54785481b8852109c98181a9036e206a7d1c681046d16c62da85b117a53e2e87b86ff0cda3bc446083129f0f0c0c18389d09ef30d4432685a6968f15045a34ef7a31e3bdc9944f698b9a2e9a6e9c0411ba53d8637a8ba698530d446144b01822a21645804f5983ca218a7abc5cd1b3d0fce9a383f507e61a1c5e94f5587ea0fcc2a988989ea71b849d74e699ed637ac1ff8f7884f739a45d087430ec609ec75188ed21513d4637088e29e9f46941b94f359a4e0f52792d34729fa184a597c5030315226e191829905290a0632682808cd7226c3354a03965e4fbc5014b2f894a2cba653c03b194d374e01c803d1ba53c1637085930db93bce8ee8b889de31b4c36486669dcb2d84a54939c8c3b1b6c36a861d107d3b8e22d90c29b3f1bd46cf4ed18356060a766c66119793b2e41f842c9d8b466c3944e858aa651c2736c0132365379e6f382b9054239b26f3cfbd054e3a12385d25f0e16379a75ac2df1d3f18547564de79d3e0ffc6f34e9fa0a23c9474f925e8e17159c3854e9f9e4a3f1c1538e9e8e171c2c1be4c4985721c62389c1c70e25216e0e28eb48e5f008c42d41b98372312201fc03f0e5d06b630d81ac90e713d443942ab88f20aaa25dc6110975228e18788a29d7f010498b4cd18c32334275ec4d30a860fdc0108545089d1ca60f787289d77163c309472b82ce1caa75ac5d929ed1d4e2eb87529d674b643ba4443807a110a6f0c6571bc120ee011883a850349341404eaf82fe05e444e4ead8b92008c422882f0b253a967b58f8327aa395a747d169215d38c67f98ffc97c33a3c5f08e309d1f41ac83884771d1d0ade15b93349d373fac73a84791ffd3a3667a8ccc9cf70aec1528ee49cef39cc4eb830714bd0d2e256834a9ce70c0c18489b09cd70c244d54e6395e613f45704e3785de49343b8440f881e4e642914e27a11a389c1ff905a88eb117c23a90689c43186c7bb91229c3b46a4273484da49a213270dcffd1fd6101c7fc4e17846a157a709c2ff1549383608981be906f008c41b4e0b850a0caa1adca5f13622a2452981c5066e1bb41ad4e0596522b1419b8ae09b4b1d6c24c4d13896612b44e84d099b4a34241fe8d129b4b102c1ff8da49bdf028411b4c03a386300c8ea88f69bb3044447248a78dd6229c2914dcda83e472a6e3c4fb09ee2b9258ac4fb09ee2c526d1c64b2a392fde5fb86129b3f214462a86a10c25028e05183f29b3b24048ab4d938c1e0b326c3c6931b61) (ReplayFast.packedGroup 6 0x6b40bb82cc850f00b4262427b84d23c142e741ad84d233445da8f530a8a17bc44c94d3085100b60d6802d0cc60f542bd937c83bb3edc1538e7c835b0ecc0ee80231ce20a1c189827b06b61bf426385ff24820f4c67c8c87105e160c0218771035a1e0c36b8eaf08ea32fc60093dd12e6497a2c1ce710f06452a249ce611b3e160a1adc28706b6130c7c544518bb63e021adc95f005a0774136930304f60a1c18985a10c9a0bd436b835b008e114403f8239049633d42268683092613a40c546838d063caa1adc02d03ba09b49818e7112560a1c016895f03ba1b5c13d83130b42193417a806b2296145467a8cd70d7a3abc1ad495f83ba00b413693031ce224ac14381dd0dae09ec1e9802d0626168432682f500d6452c021807f19ea113475784750d7a0d6e6008973197d09ee01682870626168432681dd1ce209ec263849f07a6130c36b823f06b62004a7e818a86b708fc2fd84270dae0c4c32688010ce61bf42dc82f500d6172c75a8b7f080613a45af895f06b62efc5318a570dd633aa4b9c2bb276124864908efa84f7077411d826d005a11441ea84c304f511467368e2e84f700b40ee826d260639c45d28287062600b41ea866503ba1b5c24f823f0b4239b41d984031922395c274826d05a20bd402d82df04a63eec5bf84511fa609ec62f48af808607b44814287850e07747388023005a130432594a1243a50fc023901c9023265419b89728f0717fc89c93468dcb39449f144039c4e403420146838f061a0c10590d32182434471a8b9b1d6d1a0e7c78f851f1a396c5cd8dec8b073c047304287850e130c2c18023115e2f042eec6470c9221122c1c1dd061a39b4959828704da130ca1081a9034a1bfc73690f71de24bd446d8ef705990a1e2c18683061a0774738826126860b348e392bb18060a1c1e98c7717810a1e13086fd00461b942ff82410afa17744178287046d1b965d28e688b0700b40ee826d26061a0c7368e710dca24ac747804707a601fc3ce80d106ee333402d854504b6469411c94c918da204463285829d1f00b40ee8e7104da4c0c4958683059a47246018e699922395e5f7820b1cd124ae1fa85430b664df2372cd7105991a0e18681dd1cda1a0c77985cb061a1a0c37a81dd1cda477437286b31de60b047388023005a09b411d85c50b9a4c0c7aa885111c6236441992270c0208fc1d994011922374c14b87b924be3eba3dccc911cc2082c5f746838f7200b434183d3199a2f02341c7b9089a00b41ea865d03ba0c3416086830dfa09849a1892b0bc23a7c89c492b861a09849a18e6d1ce2008c4954b65a0864f72495c2c108ea0c3414b83b3031608fc11c857d08363d543008cbf24be4f844958e548d0739b473891e70a0e3abc0c181a9227a1a0c8828f548d072d44928868305291ee60ee826d061a39b43dc804707a60ddc03f80d10f3a016c2a2825b04560a523dcc02d03ba1ee4186826d26060b042268475052e39c41d98b6505820a5c7368e71031607b411c8f55197e497c9ee4b6588ea2e9411f8b471922410c5b291b104163daa3dcc26d26060c347368e7123ce141c22687b5052a154c30c83f509cd124e03587b909262faa717c04707a601fc068837700b6096a715c4a1095e27fa598cb31094a2812632ce2b08d23ccc63290d89c5743547a2820b1f2538660988aa09ae301140be817711d531b68598f7d04163cb2632c20b1f31237e36a825a916f2b1497e8b208d1b192c37086f510aa184a2d0c4c10ee9160e8538f8121723f3445b90828927116423890a883c31304a1f41dd83ba0c4c03e802301ea03bc03d8e2f0c9a31940f081bf027603c46b841e1835e0bcc12591272485077612f802d00f603d40778e2f00fa008c249802b014206fc18688df098211ec078872f0582029404582970d1a03741d9934326fa15840ee8c6d0e3238647158e291be637ac70a8e2d06da16842c191290c0e0782639cc731dc138be078868d0481367e98093ca8d1b08ec03e807b004603d407780f10e5e1b3c0158c7710b200b405383d50d1a4b5a674cf2908c23cca346c4c10d1933361ea857926f92fae72b8ea904163922483cff90db91a36011830d092633a40154279971e0902117d4fd229500b602e890700fe010c016866104f2194c5f58241045e08ac1278bd30c161a3435188248d1b1a348a584d710492fae330826d048244e45c7490784be349c5f580ef01ea0c4c03e80f104f2194c02e890697d703c4016863704f2194ca8d8023048216c482c402d84f20f4402e8bc11de200b4189864d199a01fc1368043276e2fac0a1910b2246367c1794beb84f20f445e08ccd04da3bc49db805d00fe010c8e38377005a0c4c608864d1f160bd45f58d9fa91e09025f5c05d00fe010c1e88653207e0bcc66b818b09d23a3c5f593ff104e38124afc95912c2257c5df4d71825a1cba6a5c20b1ee5333612f8d2701ea00b4189805d00fa03bc07882790ca6241e011824120963332016c27900ba0c3448391c707a22f0402e807f008600b41368e6d052e194c12082cd04564dc414a83730c0253547508fe8920f03d407780f10ca609e403e805d0046090482884938d9e043c166427987a209e42498313120e19847bc857700462c0413486611ef252b2580cf590b12367a483c3d109260c4c3268b9d04f2497403e80f501de)) (q (ReplayFast.packedGroup 6 0xb4300920c92431174831490b92164dc2323d3a51b26113a300c06b047e0bd4016834d062209941b1825d0dae39b49a18647093e198c32e84c10b4e218c5238601234a124a300c8630046153430085451f4a3a942e7820b0f661acc72b844b19fd218e6de89208c8f00b413283110dae0d8c1b0834d004608fc6e686670c8e1924431875c9b9b0f540118dcc9bdb0ddc48e8b7e9b9b15dc32d8fc70b4e2c026dec9731e660af472448e983de01440bf8179120205fc0bc88e89b3f46746cb840d1a09362e10982191e8533fe76191d31d6211847494ab399fe421c82483bf20f5139e42e84e6948700c464a48cd95663f82416c82d1486233247ac7b30d61027604e88f4919b20b44664d758216232a6aac64b1e4d302e0fc83aa85ef0bdc4aa44d19e12302c206840b09a132de0d18cb684d709ac6aa8d749ae7006c06d810e924719244914d5f8dfa008c31a8639105e17fa6a4c39b074613122eec5dd0cd133ce03a81cb23260c6a34acfab20161a548034cdb8dda52c266bd4a90a0d334e2459350999b403c80f83fd205932262058d94902320444be4c8789f6229a135cfef04d635ca632c09f07ed31861fa840298bf06dc6794c2f813e06fa601ce011bf240642069014974b170c59f4b8b84c2349a5bbc0bd016a213257bc51f05f12b3e464844895673f742038fe4948708cc2af439585960e5416749a582521ae22cfc00f075d0abe2cf82ae92bf38c47f5492b9aee052c73a46518e5236722c6d2210b1901a61d0806885e31944178458d9eda0ea4617858d05e1236e2f688da9247192c1d742fd9a92318410a82fc920f34f41df8f1a91b7036412d48cda506157a463c8c711b518ce08782948947128c4f9462d8c6614dc316489b9ff635dc10b8eee892f0aec7ef42fd842636f20c9c19310d50be617c849713520bf44d2449786120c0452140cf907e033a24ad10b21d6125424b858f1bd12266a6181fd1a4e07fc0a09352912317649344849821e0a4a423cc891fd51ee646d82950a8a4eba3aed1e903151b868158e7d205e14fc7db46bd94a60cdc54443f987f22bea341d30304d900b6016865580a22fcc1058cd28b5b01442d68b76854f0a9c7da4245818a07c4122875d0e6902de32680b68bdf18ec7788b888b170cec594446ba1be162c23588468b17437c4248890835b06b44fb429997fa371a13ec46708d209f20d6c4a9163102de4198906805b00b404380f501de03c47ca8cfb27ea06b405b865b0532162c02282c719763a3418945e9a08e0eba2c5c02d010e03c40d680b704be33ec1208fd120450a6616184bb18ce0b8449181be816f06b4016808704be03d407780f11f2a33ec9fa858b0626193405b804519761dc445f8e8d05260a6412045db95ea13bc576438795aa2b442778ace816f06b4016808704be03c467d80b70dea090435885b51f4502de0168087016e52740788dcc816f00b40d6858b062619341c3808701ea03bc0788665016e050c25f81bf23ce209205bc02d098a00b4043921b0626097c0788f9519f63f4428085db19ea02145c582f3035e02da249c4930dc9176ea0588ca870f021c07a80ef01e23e5467d93f5008e0e1c0158cb11d1a15143b489230525162e18681ad005a021c12f80f501e23e5467d93f50482162c4188177258e20922c5c18311360b32263c5bd282d0fe65df8acc835b00b41fc81ad27ea021c134865b0cc2169c3318577160252b21fcc1ad0cb619842d3802d010e198c2bb80ef01e209a467d93f5070e162c3f295070a9a0dd47659347080506b60168087035a54a41fc8b9d00ba0214022823b04be03c47ca8cfb098e0c4c1348b4719324dfc1bb80cf1bc22f9ca6944c7a93a54a418682cd098e176c37a91dd0d65176e1348b4719320ddc06794d3204e4dba263cf51283d0fe601681ad010e33ec33283f900ba486c25f85e9075e53f443343f987f20c4c24f802d035a01740428045010e097c693865301ea03bc0788f9505ea13140a1917f091606fc2ed9275080613a426389210bdd131e20184e9098e17be3dc8fd28bb719946af8bb48b072adc19c8af287f300b40d695290cca169c04380f501de3e5418683f9243612fc2f48bb116890fe601681ad00ba021402282cd061a1994043865301ea03bc07884c5092206fc6688655176a107c37091e7080506b601693fd03590d6e559943114e106b60168f95035a0c3496b802d06b606b43ba830d0c9a08ec1fc8be7173a021ca4e82f500d6245c57b8cd71d0e2dfc5598a7087f300b41ad81ad0eea021c07a80ef119a0dcc043949d05ea01ac48b8af686b706b4186802d010e097c07a80ef01e219941ad88d507f1131e4b98c9087f3486c7bc826919463f4490b88192072173c2f7919911810d6e016808701de03d412f81ad061a1994262864d02861df40df8e2109ba48d4179428791324e920d6c02d010e0c4c11d8cfb27ea06b4a4e8ef106ee5254143864b29424874a1f8045035e0b341989370850f245c189802d010e03d40778f9505ea2d1404380f119f601ac57b8cdb02ee05a413dc3f9080506b6016808704be4d0c189823b01ea03bc0788f9519f64fd4332865d0b4e06b425f827b0a8a1734143883121fa05a46238e111b150a1e166941f1132534c20141ad8cca0c4c11d802d010e097c07a80ef1f2a33ec5a282872436) (q (ReplayFast.packedGroup 6 0x556300823b047e058c0aa86f9035a09f421c879103163ecc08d810b0b06162c46f82f5062627dc88583d691bf444461a458b84de0bd45708b2714f6162c5fc87890ede527c58d92e1154a0b7c6a64583847e062c0c8810b0476160a44bca7f09de29e2408c4ed14f110e611d823d047e3ecc13e81ad0df205540b186010b720bd4189864d173a10e43bc82a9062619342dc82f509f6237c65e4805956a2b9419a8ac88ef313ec53f443995c22c9c53d851b17f237743c587ff081217cc6838d7e804b009421c8473124110e60128ee320e109f60aa86f9035a058c189843905be180413e46bd84b609b22c1c6f51bfe4a6c36a88ca8873225c11d8439047a13dc28dc6bd0b060cec19a8aca887319345ce4371900a4f1a0d6c23f035a0b040c541ad86e21be40aa81630c0208ec11f85b905ea0b344088edf025204ac11e830d0ef210e465e8517140623840d6851b226605a46e1878b296617443ff826d282e096c8fa82ae91c31bb44f98b1b154a2b1447f850d0c8a1e243c2876f22c24cf498c91310ba207bc4818a32887308fc7d986f902aa058c30085b905ea192c24d90eb0872237e28d8dc709f62cac6138dc3226a175c58a44399c0a35321ebc439163244cc90a83d68f83277403989828ef308fc9fb43718df205541b882c117c211cc233943686e30b34408830d0df21de427b86f906e2238401243718236055437c816305ea08fc3e085ab06e11de60aa823f1f6618043bc43719cc613f43e083711f5a52ca44bc89708ce11a480d4897a06e11cc80946f9912e05540b1860104760bd446f831306a219344db86f90f220b8416f8499158230746238517067632f2623cdbb1e7608247c4458b8b162b8260ecd851dfe08247b14ac1847e1bd46ff86d50d0235d40c549b794b2209c53d48df912e05540b18601047608fc17a829711be062c160823d102222e470289b709520c3460e8517197a0cdc5604c1d9f6650fc8758d5691bf40cc6c28eff202a0f0c92f489784760554041832d112e058c300823f05ea204446f87910df21af44db84af155f269c4da833713511af635e8a5e936f36ec7198fa920d63cec5df8fd5012215d418b871900e6270246fc23f102205540418601061a237c11f818b11c33a148d448df9f661de6a1f90eb04f90cb65f393a50659020e3bc808320ee11548644897a06640f42369014902317142e68155004621445ce432d865a0cac30b8f7682ab08fc7d9818b02aa17340b186010476199432e8dff23ae1b5433d91b911c237fc33d80230f660c3446f91971d610a662ec8dc282ab0a6424f82f5102226dc4088155047e3a1414c8163047613dc186889693a7428c85b846120b5225e0ec818b0236127c17a88df0df226a45318c9f1cd6296c03c84c114a920460aa823f1d0a2d1c14c81630c0208ec186818b02363ecc32e881111be08f417988970df21af4680489793a6097ca598e8d02d2225c54449d3893e0bd427e837091bf3b7c0c582df1ca22f2c0e7930911be09b2408ce6314be355c16f86f882ab0a640b1860104760c4c72b823f0316046c5a3849f047616e417a881102aa26de27b8bbe82ab076432e8665047e062c08d8e85168e127c2dc82f509ee355c0f78c1d04be094c6238189038214843ef87e10ede1ffc0aa89d9136e4c64a0b89d3098227320aac5210fbe1ccc735815500e604c44b34811847a127c17a8d63155e07bc60e805104be094c0f48371176a1bb4339835f0f0e1fdc27e927707ca204474789c8955f355c27884fd166a2abc0b494b29ac7275c7318ab71aae340460e825f12fa01cc6b583171ac50dc65028b37132a01cc1b84aaf955e281459b8a93132933de0b484e0987f0b0461f4a4799ee291a73dc25f1af90a6673d81630c020c3432e82991bfe19fc33d86d5047608fc0c58fb32372238647090eb093a2d5a549c1311211238676f825b1d610a6673d830d093e058c300823b047e0bd45a3818b02360b0411e88e1183a097c74f8a9305323402470cd4d117238140ec88e09527076445c88e191c22ff45494e7b8cba199424f81630c02008c11f82f506263a9473d85cd0d661ecc340867f1d6207dc7574eb184da2f34a594eaf893e35346ab8c07066a2ff45624e7b85ea3a9411f8b471d0a39ea752ca5917fa29ea73dc2f5062639ec12f92b905be2dfc37c811b05323a7e5708b29131a27cc3768e8f80e6535a73dc31304da3a340e78e7a9d1b0b7c8ab93ad16fd39ee7d98e5105e5058e18881629cb7117482b4e578582242c23a458f9a4e07fc61893f10b1e06bc0d884dd09392a0e27b84f115051e463c893a49ca3062c71e8bca9c631734527c5c518a9058e11f8361061e09741a68601257230c40fe818b02c6293a668c89729dd09f6264827d1aad1e465f391228df31e4437c4a4783fe30c4668872888b7116c79b8e2e853f291c14f89ba9c5f35147a582111dad35be15082bb1fb6085c6b7445b88e6116c79c4e279a8a0a946974805900a17ca710ce4f057a3d2a300c02d0c0245e470084c30c013806906802c9bf30c440164dcd8076378a5fbcfc9271d1e4673d8f4705423f62154c2a917ee0a943c84bf79fae0a847a042a9a06e3ee41548efc8c03180401646df8da61b6c36f8bf69b7b16aca49411382260a426c9d30321d6236a300c60107664832300c02d061e) (ReplayFast.packedGroup 6 0x13924d5c48b0899243648086f891f306c40d48182918b0dcc096877102160bca441d35711060f041e38d8e910741741e18dac864f0b841718327036a06fa3f5c7eb057621de6e582091f2d1fae15d87b9842e082c6ae45278a4e35bc1528e271d8e084477346a5a59a0cd419d89ca8c03082c68b42a3854639222c9d02b1b02085c77d40d381a6220a26fd3550c5912b685d9061078a36c21d4c8631796075214ccbfd150e0a6450941eb8d9a164a0aac601047e05540f5865b0cc252b43f585a683d7055435086610046171400b87290c024ae2044c08917fd070622491a51996137a0aac60103d607040aa81e505a5080655982bb1e0d05560aa8201038207ac11d83a904ca09748bc86a5095a218c56481d48d4b0d8c0118e308caf28344d58a6f12b6210c52245279a9a35bc7174155838207ac30081e502aa4ae45a381fe895b29b45338a6f141a256c97c8a7082ab07040f5934902aa1a940e0860127e62ed21d4c1eb03820c4a100c1c103d623e40f2c25d062507565fb9020838307ac0e081d504ba404410081d504ba07040f58601004608ec0f28ef126b64d5c984851b096612b445c420183aa09740e087b903d6055430080230476079480884e905ea3bc4984835b1a9a0b7c1008b7f1d0e26da0eac30f03820754a4e826c83ab075430082d38b06307a0eac1c10f7207ac300823b121a193477882af173a4c241ad90351dfa085c6c141c18f720d440aa8601047607540e08527097e0b4c60f8bd911b60ea460588c485a7075412e81c1097e0554293852904be1ee42748601047e16e42809217168e3a1455c84490cba0b4c249825320d10b4e95c820186a209441728acc838307543dc81550c0219947bc81c1183e080495c825310ee34644604201804617343528200838319940aa87b903aa131432b814304ba127c1a881eb09d2180411d823f0b720b4c2828acd009e4ae412982df03ea23045bf823d0e5e19cc5368a7106b6070456e4acd82fa05dc0df450584a24ae2169c8e304a64ae20eac30f0f720b4c2628601047e09b40ea80cd0a0a2d1c289d157257114163dc82d3098a14140aa42d3897e0c3c300823f04da45dc11d860102aa07ac3dc849f047e19947bc82d31a4e45fc1368bcd06a2328c5e6817d0216144c706929b168d0b4e27482f5183e1df4196879105a645fc3948e8d14aa2efc53647b98c020f7c47c835102aa180426184c107b21ee495c825304a246ec5da8d1921fd1ee630081550cca3de401185cd0d4a1ee2486cde1065a442a47cc6010e2b0f642c1cd2725710fe615c82bb1d2d0dce00888f885a71a9430b952683d70c440aa81eb05a60dcc14b84e90c0208ec17a83f9061a3bc42c195152612381495c882721d602fc5664583a6b61c521fcc3f904da008c0f581e487f31804011823f17f10b4e0f5860107bd07ae4868373052e05542748601004608ec11f85b905ea160c5a38bf904da090c1a983f90a52140455c8c1f213e460c67e82d303d6446460e8743059a46fc3a8916d29a6203c5f093dc957309b45668af915fe260c0e48be3066e4ae455c825119e222fa1fcc26d06a6127c274802307f2307c67e92b9183a4fa4875458385ea18040aa8373121a127c27480230b9a171435286ab15d609b46138353093e0c3432e8bb5097e160c46c85ed19d9309e1fc8201183d2bae0aa8601047e1974623490d8c020f641868903a1d64ae23dcc3d90403080495c437382aa008c11d830d0f720dcc094812b121a09b41a981e5183a2d1c1bb8cf1120524360aa823b061a1ee41b9817d004604ac0948601047e24320f2c3530b9a17140f247b995d61974332830d02aa180411d823f1d0a309c1368d01059a242c6948cff042239843dc82530a5241a2680caeb047e18040aa8b47184e09b41a98023183a31fe67892b8984f008c5fcc1cf10af215c07b4aeb8cba2fe418681550c02008c11d823f184e2bac282850302ee04ac58a84c518fe09b41a988db183a2ffc64fc0a70eb531fe11f8c4695d7309c5754bf98c020f7c186860104760f648758aeb061a18041ec90eb0986327c0aa8023047608fc5a391e7025204ac0be890d04da0d4c46d8c7f1205139e5a3936f09cd1ee611d850717ce2d1c186802303de33c4101805117f2006c3dc82cc993f008c2e685c510a2327c9eb4cc38ae64db488c4c9f82aa008c2e685c510a2309c1868601047608fc2608c9f07b2311c136835311b60ec40328c1d15d5327e37a86a511b209b4623d15f1ea130a619b80e286e70b344858372983b05f460e4bf9a3ce05f45fc4c2783de01447a888e304a609b260ec17717f32c540df4be1a11e0f146d04b19a0ba429423090ba840343ac1008c28962b215c427826c95972b2c6464aeb859a242c2494acb99ba11846614ac9a5ce439c560c61926112ad652f8a4b142626c442d8a868b1729fc52c8a51066e162a490c4f715d50c9e0df8327109123863b882f291bf122c567467f8cfe54da0f5c1eb0ae615a483d47159df6497c80746f99d8a455a0aac1550c5f074c317445b9aae058c041821708b5162e52c8a7d249229ca1d5c4c3097e0eaa2c1ca9915fa2b344ee8a93130510e646491a88107432c21c4025804a020a21cd06708ba41ea13ecdb504fa085c0d6427d9e8e1c5478841ada1ae41cc23090c482c736e46c8845d1b31)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ae20aec2750cc6155413a81650bf609842e485fd047e1974186815d18ee1e741e682cd001e07f475686190c2a156c768415d8aaa09d40b285fb0b960984016823f07b2349c0ae82c10316130c28391e7030606ac2c28bb482bb130c26082750cba0a5c0b285fb0bfa08fc0ae81ad0872323465585ac835b09d40b2826107b2349c11f83b308b5020e04181ac88b7116c5b2415d84ea059413083d91a4e17ec2e585fd047e141ca8b815d0872112c6468cb30b5905760ae858589ae39a20aec8011672314466e8acb02ba2fca2aac27502ca17ec2e582610bfa127c17a823f0b720c4c56e83510c9a13042c28c77079a3ad45bf818b09d22d7c7e9869f0aaa24944d48a5b16da298a2c2c02d0e29139e1078f2e84fb26f49b2427584fa15dc13a823f0046139c2fe82610b8617ec5d28bab0b0a0f4c278458590560f44738837523921ca40c594fd07ad139e11f827504fa18ec2bb84e7280213c644d84f11b5a085469c44f18432084c79744e7a6de0f5e8298c91042a2fba13ec0230b1609f42fe85dc84fb08ec13a82cb059e042c273826d0cda130c4378b7318ee08fc0118e850b0a4c2416582cf0216139c136866d09821134261886f16e6046c14b83b300462c5461a825b239209f427889d284fb09f40f9892113ee381418483d68b0b0b2c16791e726122c540be88b30729139e4378b7326ee1c0447988c7229d09d613a84e70aee008c5d28fc70b8a2144a8e427589ce08fc01184c10986197c32c8bdd04ea1a1c0c542758b9617ec13a85850c152f7627386590cbe47ec36b94e310b60984415485b80463f1c13685c50d422f723c8c39b1d95139e27385c3004617242fe8ba689cf538c01184e70b1717142e68f6089cf139c2c5823f0315162e273823f047631dc7428fb30b162f2ca6082f9108d162e5b9930889cf19b42748e8504da08fc11d85b90046127c26084c30a0e479c3da885b056e40fc34f8c810b160be4a6087910526139c7368579123d162e1d9858b07a6226a42dce8504da0d4c2dc8d7118ee46a46a9890304a22dcc43784e906a62304373885b056e1a7c48f8c8090b713a408d8acd179604bc701869f0aaa14743ef873303e6072c42d89a900e6054a42dd44d10b52cd61448d62964b146c25786a48b4f52b432f86590b4d225e668889694a736ac7968217216513c6a9084f11c0a217627684fb164913c627b84f109fa2cd22aac95912ca15544ab46878d5a15dc9b795070a0e2d1c8f38e850d0e169c83f885d0356413a355c5c50d563da234fc9611362070c5448a5f14a6146c34f4c8194fe29442aa8a5897ef008c5fb446b893e11aa09bc169026d0a06186828081af035c9614c2f80be34fa603c6ff1aa91afe05d8fd083cf079c35f485d90ba38725cac3b31729230e0f188c2910b026c44242238542088a5fcc6f5190124864908c068fd3174c2ea87e8912f225c53d44e589ca15148d44af998be0bc21cec39d19d92b060d781b7193d2a166858a83842e38a22c7c34d06c609742c74a4982163304560828c9423317c177490392060f624d7d04111b5269e0a6814f1a39247e67f86e5042e34a2448cdbd185e534a408ca83102229ea35cc1ef00a21ae242dc9b5066e269a14cc2991416224452f46df8d961b7a24bc1cb12b10ac624b953505620ad477d482b9afa354a342cd7b07b509f613e86848dc30f541ef805d238d1a1657c8d8b198d125ea9a84971ddd0cc6342833082c7058c6da458b9cea3ffc77788ed1fd5149e039926488ef216c41592231c990f9e2938d4c82cb05940aa857907020e26261951483cb48fc0aa416582aa48fc0aa81e5297a08fc0b284c108ee062ca0e838923ce141c74285a919c105960aa85790f3a004c0f285cf0b52480474293af02ca52f411d823f0b720bd498488f9052643fc5bf858b04da0c4c12182d107ce1b8428d89251ad505961868477059a07940aa94bd047608fc2bc85cf0b52247c0c540a782ca029a48fc50712162d420f2c1e504d9216e740891f1df9079611f81550af20794900818a83cb05542bc85c5004621441a988e304a607941e992b883cb26bc0aa857900461714428835311c617b412985d10dea090c11d82f503ca3acc42d49af82aa15e42e2802310a20d4c47182531bf24ae242dcc770b720e240088f2517f20f9a23bcc7702a9117e5428a5d149226bc42d8a1088bb117c23b845d1d4535ae25789a8939710ac69389ca9ac73ba40154d5d9c923ca42328f329877117c85184651d4d117e75590a908be42da272cc3b02d2139269fc25703f9346610b90ba9a2f369c79482172149341e85590b108ba4282680cb7d0a9a2e1a040c01301012fe65018bf90a2d33b6069842c99c739e415f901a99970d3c1464c4791aa060a42fc0d310be10a2613c1a9220d2c062e285cd00462c02100c201003d0426084818a983b3a2c75483c51a39206e9ce881a9817018406d4b79885a23f45bc4bf983d2370a3adc12b0eb62b325fbc84f11f107760ee82b90542399a5f0c6c124252db609991ee95f3365492f8d3e95d704ac6714add89864042564c1d3031238f46f74109825a04240c448919122298221cc44d08720b32217ce85168e15dca4593af085d2ae605a80bd005526960f780511349291616f8b6c941b283c19a8a1c939710a421380d727c913968d48c3b0a9a) (ReplayFast.packedGroup 6 0xd445bb8ba9035e069c0db813f188e3052193c4c11672334c193462b84662e322fcc1bd0466504224cc499093b008c43e903e88bf034c2fc423391ca08cc67d8087026e534c11d929b04be08fc7ca85cb037a05541b285c50b9a16e401192170c560114658808515f2016402e845f269a127426289171522504a22fc2f9051a37c422f4a438dea405c7b048e58b9623940de81550c330d942e285cd00461bd47b086a10c3209b2472c1cf0176239476f80f691cb172c0de81551077008c0da462b8b9606f40aa8023036a472a1cac1cf00fa01ec397423382ba02ec11986ad107508ce01185cd0b8a172c0de81551ec106f60de8c77037a48fc0ae80bb280200a20dec1bd26f20e540de857b0046062c81f8b670f3a1aa435182410022004c472862b148608cc97d855f0e5218ec3318fe294872d9c0c586a9048223943518023071a20cc9ac462b837a0e545b3818b0d5209042bd879d0022008c47c94a317da18ac597801327ce011c00786a3207e0f74433949f07612396308860b25f6093c9ac462b8af643fc215883f26b2184497d4395a3f606f635b862b2402150c0268b5304824e8c44d8395036e06f487492fb021620dc61343958d6e18ac026817d072a0d34367945702590e569d186b716a6090444d862b24021514026817702fa1074472839501ee53645ce439580462d2c13686cf037e4114116812d0ee20e52472c17d005a03dc136824b257118ae43193a316a62d9c20e91430c561bd45ce8acf11ca130400983828c57290c5a9841d0d1e2e74a6c862a9487293c4fb856f217118ae2c98d17148618ac684cd1d1a1636c45cd8dae96a71adc8a1868f0302438493191130ac21114a6c88630982112468b8a430c5634745a98db08c5700cc88c87490fe218ac68c4a439e6634e45218e48888b10745ce40e781ce11144904d0583d20d7a5bccb7922a91af611c86bc883b1b2c20e4c27849a309a649cb4b1ae1309e8748e3904d92d9e0d98ed087f30fe45b348a984722e3a37bc6f7229a226c37185e327a217842ef9407229609a40bf81791b3a22746a9489b8dee17fa3bec18b04820dcc11b459f87020e0c2a0859e8e8f0d0c01e87472231163674a889b1d22100474443278b1a1df2027c12b009d044e19381128b2f15142a085968b0b22a4237858491533c3422c8e4683770dbc0dd46cda6fa0e021f1c6cd184d08862598220833b08ac6c9419787c6487a0a3c6eb1152324c0cd8197033a051a677c30906bd33a609984ab25e5338e09984ab1a21338637485bd28a9337618794c2984f12f41cc9453184e10b266bcdc30f1a1c943db8cef01cd1b361cc86cd0db612f476e4cd196122efc5694ccb8e3233a2663c30f005908a62d18228994f374c6534cc184ca00b2183c30726252c5e3258b16995740047c64ca9880e433a64fd4e304d9320608894fa8a5714042954c638922019262ec05701b531466318294956b05740f242e785ce07fa54dc907153635024dec1c1042e32a222fc269137a2ad4276845e853309a414c8c511362071452f4c3b880241325b3cce31df127a62a0854516cd00a60e780288b1315e40aa445d8b1245620a2c45d187501960328144937b09a44f489bc98a3071c0e689a896db43445b68e3493d309a455a88271352282c0e392bc8247048c4f44a9b877a3c724dcc64b1739123e2478be482732a6c4ef813913712fa653e85bd14fd2f7697d8cd6906f20dc5664baf94e216f45374bab912e355a229c45308d242a25d2c3c3078235025b6c405212d1aae5338a5914f629dc2538bfc8b6b008c2be88f486533d9478541c19a1207020dac6ad0d55028605081b50b6a0ca25b2c405211d2ce6a6d911a8dbf15ec1c2433180460cc224ec6df09392c9615c925e854f0a9c77c429d880e317214dc29b05392c561038f70960309ac78382b51565028e26c80a295bf34cc1e38f1295bb2f6412d88db26a12b2e5658e0f1c7e101c71d4acb959641e420490d4959710342059072949f27dc7a4856b1e9527de2b485650ac63d324deca61104e2a1a111cfa920663f548668f3b217e168c1114907920e0f1c1dd8d348547077477082a31df51d760f4875c924307a449081c312f904660db811901a524860f4875d13ad24763758524923725ec4be84ef13012366760840b1bad231e72f840b1b9d226e20383fd1d3907066cb8d8d080a3412091c775024502260e0808889d713bc2758ade90b7371c731482b89f6116a3bcc1c5039224ea3aec1cb17d1138e665891c89c3138c270471596fe0a7a385c6eb21f11a7e4bc8bfd13191a1e007801b0739197e560943e8c33005c42888d88bbb0f3421445ad9232246a2c5c64d14210b7609882dc8b0b115472541eb8d9607aa2adcb251009155663b82c8892f3ecc24c445b89da2bba207c49714bd03860e4932701c10e7e44c839e84eb07fc9f8919b1d75095e0e5840e835b06b453d84fd151106b627b877882cb095c5d7415d84ea05740b2826702aa06b42bc834d06223f1c580937c835b09d40b2826702aa15e41b1815d0046293c0b2826704ea05541b0823f18ee53ac3ae416582ca057413a81ad04c215dc9be8d27005a4ae20d6c65b0cc2008c136885b06a64f5c385416584ea05942e4815d0357170c01185fd18a9057613a815d04ce05542bc879d001e0f4c12e830f03fa)) (q (ReplayFast.packedGroup 6 0x112c0109490806311c40a580310c191c1e6c18dc10d2636fa371c7f50c591b460998e188d97353c818469583a2060a348c77b0679190e01b80fb0c0e0c5c5e781248c3701ec03f403f9b1235fc01f8d648c2b1d443b18607176d10061728c3086eb0dd472480311a710fae27c89dc873b0c345d4439585be12ea114cebd0f3a00440098ff0836715bc9a787c2813f027c06983f4812706cc84783fd20ba1004797908f26f242ec1ce90ad24c6536488983b3079a024c0c08ea8812736b484080530066076c1b682131ff62e443a187510e1208e47d3809304521c1c18a80f901f60e547e5847b052a44a416f8f7e873b127c200937921763cbc93190e10a820604754803d073a36b41ee814b04123dfc03384f107d62e1c168950c873b10049bc90bb1e5e498c0c08ea9007a43842a083b3093e0f3c840839d214a185423d8775205642ec89087430e1244a48d88f7e8c2b11c422686431f950e762b7839d1721100684784012165183607d860718b517de07e82bd20ea2d52148d51122160a42143c11705be186c14345e5a9724ada247c17f091e2d8a1cec7490fe20afc52741b396ca38a20d2c1b3034906460c88bb884f309e42f2401d803a0e722f7c4f710b9138e36d84e280bf017c95a432785ea0c9a2c5c379194d05ae0b58e0a8b13248428c875c82cb017c0b245858b9216222bccb990fb6458427687e10ffe1bbc2ec85f7102a0314108864e86a30a5c6f640b786a202da28fd24d142113be021885e804f009c46243a9852e0ea226ec023105906960d284dc873b003c1ce44cd804623d2250c1b1207110be33a84ef099905ce280817286b322d41ac43678f260d9a1cfca7502a90e5607c80fd234a42921bac033007a34721a9c31104d9039e0e5925b01cd0d3e58a8f12869b099c016432b8d4a2aba028c1ef00a2017c0318b6285d3342c6c783ff1b410b165ec88db286a2b72141c3c51b4d09ee0c086b684f3014413c80f116b608245f9427996961b4411f8c7a824f049c0788278824f049c043815d048205ec0ba889d0da21b8c2ff8b4a824f08ec11c812723f6209213cc12723f609a44128127008a01ec042805d1dbe008c0f4842f024e01ec0e7818902d233ec8fd827a824f47ec011804502ee05f41418c9300f63e540428cfb106201743718127191a33b40f482790aee4dbc6594283804609a40438e711ae20d4c1a7815d048208dc2a18553083508d603d815c83c71a547f38fe10d223f920dac5852a2505be21283d48227059c524832a81eb3274650407b998201ea077c34d01ea03bc46a40898c2a044a03dc08900f6504a0b6c3d317a901f67fe8df51fbe3ffc73a8b9b1fe901ee03e808901e2097c921854100f608ec3ce941080f703c407a825f2686078c03e816d0b16090403d80ef119e00ac92185410c5609a4609936e82db01f40f1807b01ea03bc12f9343268a0ba459d40a79fd20854a85408984ca0222052c4fd2769022e27493b48113008c04480f501e2097c03e807b2a060bd4077808b0cda468478a88f70c3e029ca9885ef0c6e06d42748859022a00ac1ca816f058a090410e80a5046a033c2af839f17ca2d140b6851f03de0a0c5b682151e4237942028f3e8507145c1848283139227cc4f589fb133e2804410876124110a0e14184a122d627144f888b90c190a0e4ff89f9138e0cdc30641b5811203c4412807d01160bd405395310f39029e17a808b23423c5417c807d01ea03bc4678c1101e2097c326866d025a47ac053408b81ea01f403d82f501de022c17c88cf0c5600aa053d4e718ce49fa045c08909820f4c1e8807d00f603c41ca80f101de022c31b863d1d9609e2045c129005603d40788d0305ea03bc4379377106e2bac165828305d20904a8d83751c2d0226011823b0d9601f403d82f501ea03bc13483b301123a1405385610aee15e43368b7310de4ddc2608be501162bdc17c8849166a2302045c2f501e2037414b82cb059e079c04593dd103e00ec0578ccb0e39029e011807d00f6540c07880ef04d2173c9b785a90f3a100ca0f8b97014e1cea044c02304761b2c17a80f101de01f413485c50b9a06d437a8f610fca222c31d86350d421e440448af905f11b2e011825f05ea09a492185410a96290c2e742e78da61b2c39482e689c71b2c17184e28c1b19dc37584ef0c1a491a527c60526e9257e03c81c50de2166ca048cee91cb016c5a648b782ba021a37bc25d005917e618694c08bcb05d40bd87688a8f151c6e58d99078237022a3c54707860f148694547a0f60f1c83841e9837a0c9c2a393bf03d21bdc1938233037a386c4af85030d4645148b385e518d20e322a3c233064e3ff20f4c3271fee368c2fc80bb0dee0c9c1b28233037a008c90b951d0d961b6c94b914d09d205e40c0942f0a2e151c31c864903d220b45de895f14060f843788d050f1a1f8c3d4918d116d1df691286d88bf30c9c2fc46f7846619a620e8bda8c570dcc8df4327864e18ac1b282f8864f18ac11980230dea193433486390c6a0c9c340867d0d461ecc47281f70dee0dcc5e58e37017a1df2472c64d107f2ddc7d98ba88def06f48e586f7193d0c9e37a864d0cd218d431c8233229a547c1a8862b037a008c90b8613105e20cc41f83272a562394656929b149e5304633801b27c9293e1748241017a02d471b48e58c9a) (ReplayFast.packedGroup 6 0x1e243998221129a26740e98bb3144e33a43eb8a2e8c130d5437986ed146628dc20c863b17450fc6110894d133a070c1af91330dda0fc451944ab8b860f6a249c267146910665108a1d066e0fc690b8a36844309a4249825f133a28d40e2830911fe1e243c687330fc60fc4513822119c628cc98e8a2e87e31064249835507e20c4c03d84f08833097c20c8d27092609a44ce8309146a23fc3c687e30de2071492e85a11466400c292441987e2124c134825f133a0c2451a88ff0f1a1edc3f186f1038a49745198525104e127c25484e9145e42748bf85a11bc2442c515838b274a175c20c83e124550fc612f84ab146618242498269133a0c2451a88ff0f121ccc0e2925d144e01e44af815907e207bc097839d1431182624f949c8957124c134825f133a0c2451a88ff0f1a1f8c0e284ab09df222451b44ab84be124c134899d061228d447f878d0fc6088451380eb0d1a28bc2548bfc890f07140998ce309561cc439987c50f12512424344e79c2627ca26dc80110b9124e132825f144104f632585ed226a0e645d6813d09b6528223ac67d252910b609781be81eb03d4650434f9bd6102c7c040f581ea0d3a1fdc0d7078b504c0d2c1a5040e08547bf41a589ce3b3a077c0a72821035e016836101ae0c2c660808707a20f4c0ae825d268603bc381817911fa0fec9ee41838c121a42077ccc1010e0f4c0ae80d7048200b4185825d26860ecc0778297104a542c8a58fe90e3a3b9410582c31ed6124c92f40d7805a099404383d302ba060c412802d010e06941e88e6d06c2008c38184ef11fa035a0c1c02d06c219541e280ef03050f16016808707a206941b18e71036210a421684d90db6222a0d2c02d06c20f1438181af036222441e2871501de00b4187802d10260d8c1b087030362022404383d305ea127c331865d034a11d238ac02d06c20f1438181b1010e39b407782f51196198c46784c10e2a05a49e74715808601fc36d8cf51026021c1e9849f08eb11d41338714919f331c0b3828c91970f1401683610cab1c0c0d881af1121100632a84008eeb19543ba448f8caa123a3aec6550eb918ce32a863291931954575409d8caa0272044c6550111231632a8c80917b195462848b98caa36722d3c6550b4d09d632a82748eb719543ad48b78caa237a21cc6550871227632a8acc86a319541a8457f8caa15fa44dc6551ae9224632a8b628ca31954328488b8caa3fb2087c655021d1a3632a868c8b6719542d945b18caa16c22d7c6550b5d0fce32a83f290df19547dd48678caa376242fc655169d217632a8c0c90b319545e948458caa2ed2418c6551861200632a89008907195424140038caa000a3b4c65511d51c0e32a889c8dbb1954433438d8caa0e3226dc65509b51b3e32a88e28cd7195446e40978caa025a305c6550c15044632a81108c27195441845fd8caa22f22f4c6550ed1179e32a86dc8b97195436744a38caa184a0dfc655037d0f16043815d0482021c1e9815d171d03be0168df901de1b5a0b1c2af02c612c42558b1a82c7128c4fd4083810611d497584ad02c60f1472d89d28b9319540ba8d6d02f6000a2e1c3dd2211147e32a928d1191135e1598e9289ab195470680211ae5100e0e1926c87e30714a79435b9a4e4f94a4a43598392175c0638cd70db10ba64d3814885a7179c33541ab8caa4eb406d88dc835309a445b41778caa06a40e9870304d2057411f881904c2099c04381ab02ee18ac9d694d305a6036c56684f125720b9418942d384d2021c4e592b882ef19540d48703035605dc134815d010e074c2fe823f103209842e582e9036e0b4c32a839d05ae2432174c655035604a411f826902ba021c2e481a90702013c381817703a617f488388190bf6098411d85cb00462b341748bff29a633b400c8c63092209dc2f442e98caa09a4043802318be0b4e61892b883571954134815d010e06a40e985fd0b920e0411f88190bf6172c2dc802304ce40fc47c904f23d62244a4b81ab169e211432490688357195446582a3035629ac1ad8a7114aa2dd453241ab972a4ae20d4c5fd0bf6098411f826902ba099c04388590352062c47c84e903560b4c32a8359054613c495c82df0fca02220d5c655047e06a447c818b10b209a40ae80870bfa17ec0118b4f108a4ae45c58729085a0fc45f78c91042e0ba20d4c85904d2099c0ae808704c208ec2e581ab035205f420185fb04c208fc2e184f125720c345c581fd085a0064630440384d2021c16992b90b260d6c11e8c3f09e106ae32a85c30b92172c11d823f04c209a40ae808710b2100c26b81770bfa17ec011826710a206ac5d38801098a13545af851f1aea34dc189451f8caa09841868c3110b9135e32a81770bfa17ec0118bc30c16141c5048851009e0b1c4008d5309ae147c6184403847e062c201818890bb09a40ae808725712166134815d0b920e02201c26902ba17241c285c31f5a05d420148498c3e0b323eac65503a202f43ea428980260a2471b41ab8b9206aa1a0c2b9007a0d021fdcca921220fec85a48378386512c979482d932216f44c748218bda09b23fac09320f11f960e883128f234b14607477b81f604823bac577167e20bc1c6476380b632ec03d91c68ec313041ee475d805a0d84475473b8b4618545a0444b8916112a38ec4d316c118369d1889a8897))) (q (q (ReplayFast.packedGroup 6 0x1c2414e43b78a1614341e79473087e10f4002853706fa0edc1dc8cc916d62f1c0ca8663024d0f3e3de879f053b14bc66a4009801214dc39f8390820b2e4c1de84090a1a0fb4662850b0892065414e8bc7079e2f0c6298105087e1ef43e583bd0a12110466484b507860ed41d98b5d25b63292224c3bd088f1154221ccc90883065433185de853b2e4c1de829d0813102c66c429d853a33141f6c3bd06f210241de819517260fb41ff8cb487db16ac626802129f50a765c983bd0076065423194730e1a1e5c2058cd90aee0f3c35683ff196a4dbc134815d19aa0a741b4844119922d74652911724ea53f41c643cf877a0de420443bd991e0e5e0ca857b0f3a011c1cb42ab97ea084c3318c6a83434e0c0d08b6a853b0f042b3837c833f0edc0cf844083671434284814b077a1e840d0c50f0a1a51ba0cac44319be2e4c0d081950366323c23c8181178d06ce66f819517ea335414e81b3178d0a7623883ce8367110c5c98181034106560ca8cd919be06cc662947d0f76201c3028bf51c3e31f20d9c1a108862e4c0d98c8f0096143c285850d0a1208a43ce83830a920a745888b211636111c22f429d8366323c0d084431726143c286829d0a222c3a14ed11300960e0c1f1829c8367068466f819519b2110c5c98bf503660aac66241b3808251f40d982bb18f90aae0c08bc718fa1a4c1558c5329fe0ff465a41a1832a336466781a1080e323a0d0cccf07da110c5c9804b07062fd466a81a1079f3324a6c821716b906860d08217194a0f3c5ae43ed99be11cc2348c8f07da3322221c19519b2110c2068cce8887337c0ca8cd90886102c64744438886331411484051969110e2058c8f07da332422b947d0f861d345fa85a518f90fb6a6c839799aa2d7410b8bf48493143c28683968343143428483bb124e4e0a0cfd1252705065611f8b9318fa337c304861302ba48fc5fa823b032a067c2d2874b0f321d0c3d6850b1872323c5e383ed08da30642218cb516ba33142d591171899067e66f861302ba48fc5fa85a50e861eec15d823b191e067ca3e83ff18722f1c6628cb50c8653fc62941958b4a1d0c3dd823b02ba0654647819f07fe51f42858c39198a32d419684d329fe2b0c18b8c52833f1eb438484611872332466283ed196a16ac626844b222e32942248b5c832b06542368c8e832b046c2d2874b0f9e08ec2868509191e12e42d287430e961e6415d80390ae606540cf81a118323a8429e8c39012209240a892610e3109263a886c5032a068404882270e3203a438f9161040e0922309c15d047e48fc204cb93199e1024647460999be08fc304823b01ba2e4c61c8bf518fa02442b98c4918ee2f1a304c26902aa177e5fa8c6b042a3352299c4bf0dfe224a297c3b7270512ce34593b28893143c286805307720e42177c2cd059e0c34319429d8a02112207bc29d187641ba066d4c105f1032e065807b19f63e540788023039e0bd406693fd07ae16ac7d68613194503360d280cb00f603c417a8cb1008e03ba065c1cf0176008c065826510ae0be2065c64d064e12cc05d82f5039e09a401480f72776032c066805f05de079c5a3804d01dd12ce17a80bb1ab1129e25984a713dd14864f3830915a913bea678eec89db2da422444cf812642e2249d4250d5d10664028a5914a20cdc53f431b8daa53f487f4221933a088418d870104420fc617a8b6e86370c245104221883228cc110894d133a124c51380750966021c6d484930442289c20c8a33129a267403a8147146e0fc451084b3098e4c6c51a808706361aec0e18a41099e28640988c8b0e621cd43b6872305b244ac51585e10ce22874a228271141d133e1878d76898f01d40e187df0fc21ccc39181590336100a249c3f11442124c20c8a3307e2288438081d10442131c51b94e5146213b44ce8365061e2864098894d00e61bbc32787951cb248e406380a9023628bc515903f294d131e20c8a33044225344ce81c30dd613ec29187df0fc21ccc391807321f248e489580e9015228bc515819b294e054408d903e88332674110894d07e22884a758a27083212fc5178ce90e6a1ffc90b8a3704ce131c51a4419844225341f88a2129d6289c4ce81d70a6628d490b8a370b7a10645178ce90e6a1ffca0b44198b7a0fc4510852f09d21bec5188675099e1ea420c44cf8dd2207434c861f0a2110663258221129a267403a81c30e6e1c9420181990336133c0a88431023612621f8c221129a26740e183f106ae1e243c387330fee106437f8521144e33a451784bf03a6485c295853309dd148620c8221129a26740e183f106ae1e1c3fb84c30dfe074c90b852b176613be51b8a3110e628d220cc99d044228cc4898a2701d6057420c8a2f09de28dc37a885510fe1ad2277c3f111191066110899d129a04cc74143f1844225344ce81c307e21e343f18419141e283419d8a3702ce08cc37a921725f61a040f492d1170245349488a330c224e945fc866310b213a437982910bbe47fc501852088330fc43c687250f121ccc1aa8221129a26740e18609146a13bc51984190c82289c03a80e90efa066c05481510236074c8f5464189de0e2451944ef8c1228d41f8878d0fc608844a6899d0386244c8ff8a2709d20574a1184ee8c132674110894d0c1219545198913144e05743208a2b041b031c106465587e2) (ReplayFast.packedGroup 6 0x2ec1a090e10a82444c931807d021e025408c8761234a006c282851282332d4436a8427036e141447492b8812b012c1a0810f012a08e45f3850302f214040c090e10a92150c889876509d202a41bc849f07c253f41fa8229084604641df828f118252ac37385930822146a1dfc845059d043e1e683410302012c3b2911302fe08e45f38891021e123c870854916a20efc1e7410f859e0b3408782e105290f3e05a877106262dca1e6c3bf21c2150c03e809b07ea44f434143bf8682012c0bc817f21c2150405a825d11864ae21a0c341240215249318c7723f6012c13d80b5077e0a7614e92b8877f05a461a84e10d921b54637868703ce35b40ea831a868302ec931807d068208e45f3804b19ee46bca5c923b0d921b5430b876507521d84529843903590d0603e809b11fa2dec0c381d123be150c1fa8b79227a208218dc1ad14a50a4e81490a31e5a42dc30283ce819b0efc754407d879a48fc066807d214e0f343f940cd879a122c2cf407d879a4b1c1e683810a820e0c00783af09161fcca5790a9079a1fcc1c085410706003c1d7848b204a0f343f99427070215041c1800f075e122c75194af079a498c3f99427070215041c1800f075e122c79490dd22421d243bf8693052633f400980110a8a158445885b91c461014844834106864c5420f831506aa1034851831b108a01f416780cc879f387c406874d23162e446914293857e0aec73f40cd852603321e1c4532146115c85b43bda606206a13ac83102d209d21dcc9b30b7a26d21dbc1d125c50e9e3148eaa82b7056c16643a383e2205436182da80c3008c5ed841d10a617042e3854d00c23d821d0c8510d9d0e5e1cb91ab1b2211bc6d943979a36348422a8d1e87230574120438f80ae016444e434987b615ec25542f38d261b8c2df429183ea0a0205fc663017d088e470831283f307e41e183c11b9107e683c83c71b2d07de5d28ade8367393423c8f408287101c796403380664f4a082c10b0d7103e637a80c923ad03de870824081d71ca48ab40c98466032206dc24301d620ca064c0c90cc607a2064c0c9253608e406492fb25361a04011863901b63efc9008c1110962e3a06dc6f5229a032497d93a50c7618d4148929125362fb40b386810c72485c34a81e9036600b436e86cd07be220c06d40c9819207a206dc2af0c49032632d80230c6a18e431d86f501ee0324419825d0946179c18986a303ee036a064c0f70c7603241b982410b6208da064c0f7037a032433186f5229a008c0c586a310b2212ca03862481ef0324331865b0dea453401186350c7218ec05d80bd016a03dc87a81431b4a43ac9f38e6d099103de05a865b0dea45344458239020a18ec31c80bb0192198c0118635285e03dc35a8859030205fc425883309aa16b207bc6f5229a50bc0de863b0c7215b405a865b111608e408280c90cc6008c35187b301f20e3ca55936b01ee088a07cc6d5047202d405e80bb004609740fc8313005607dc8cb810b16f61af2064c65b0dea453401186390c76485c1a486a30f66032412e802d062607dc0de80db017a009c44280f881b7062c7d98ce705e503261a4867d0d461bd48a680db285e198c32d863b071e07448a6921704ce06f4132862b1406222c60080c9015232fc1c8846b0b1a26ec15c814b14f62574408879487231b5c1ef8883055d0e3e351863b071e09b4082818b06e611d21c7c63b039e02ec315847486931bd48a680230c6a18e442c884b106620bca03834904da06f4a4d43498dea1ad48a6940703a252ac6a381bd04ca452c0bc87032571036e331865b0dea453401186350c7218ec0a183130fca0d24425883321ea30b41d081bd04ca18ac06d86e11c2212621a4c6630c6a1bd48a6865b21ea18ec31c802302861f9418984a30bce1a8c1d183a704ca097431580db10ce1f5424b4143a1ea050c6f0910b10664e94251887105e50016002834886d3001438842ab800a1fba124c0050fd906ce2d88bf88343079c71b419587a6509a082c23f1abd03e66a68d571022163415c8cbe80c31a843ba400981122dfa002c44317ea00145ae8009077a11bc1e1814b01f10016002805d0a2a0412004c009077900160028ca4801300245e3810500c205ec0ca4061820a008c0868049000a02540158061194906560828175020a065430791a90046012443d81be80132f1c0048cd4833f09e497540f98a1a14246228ebe80130024082803584f203c48e3400996ba0f042b3850d0a1200d4004837d0f261e5c3dd87cd096e053c10b8105032a142c2868bfb17be10fc16380f917e1002622a8cc4800b00140048397071602fc0d087090f260ef40828cc919aa2d740cf8369178e119c1db419f800a0ef423781b3033e2daa002ccd5049200140ca8cc5178e0aac635820f0ec6308a155c2c726bd09260048cc9077a11bc0cf8c09077a11bc0cf83b5020a3afc3c98709049207b4615429d821a1ae2004c29d16ba041400488e507f50a761558194801300146628397191e002403d838f199e057466c83fd053a32d21c7c07b080e057466c429d832a183c0828a8f09a629a49c085e50a0e123435485ae80130e5c1c583d8800b0ef4287850b0a1a0a7422a83b5071e10fc21e800500110e3e287850d0f7a1c343cf8797071e0e4429a8766853b111c14e43b78302333a14ec3b70f26)) (q (ReplayFast.packedGroup 6 0x32435b405f8046017c064831b0bf6183218dc31b2911017e0bb805e8637171c2e083a085e308ac46d429d853a0f72067c855019d0bb63e0807900ee24ea044c36101110b6e0e883b7004a38f2154c49f231d0a0605e80b505010a563e983ee8447003c00c81f5109903be1d98c1f010e088c60f8cc101e203ba147c7630789088e60f80cb122d03ae00a815c802f469468b4015802a0a3c03d826907b20f7c01185a70d4e1a842e286dd002d0056111807b051e097c3b2800f002a1a9c35080eb1aa500561478765002609a403d823f179a15dc111823b168e3a147e385a70662155400a8294851f01ec1478c7725a600a214fc4c10cd90a3e03d8223053e09a41478b4707b20aa416d83b12376003c00c841085b701ec1ec948d1ed90aa603d822307b243ac6a9429f851e088c03d8d5300f609a44e594bd1cf50a3e2e285cd0446008c7b0422380f609a42c2823304460f742e793af0b522112111c07b03d7097c2c1417b82164bfa0bac677185104b6358883b0d65043610c821105b5041e43b8e2e81a3102420640cf83d21adc9e888588163465404bc1d102d220e40128186805739b4738804700b600aa041c3630059017e0648492802b01ec1ef83dd291a017c6ac80150166104200ac07b002a012c1bf93bb05e1017e03d825f29860f741ef854b0a86154c2ab808300be003c02583b1019e16dca6240838a9632da02fc07b07ba523420840279b3e125a012c0832a3205d40bd80491886009ca2b88a30e024d74335812d275a0654a8880250192539c32d820300be0f7c44182af0991017e36f857b069210941d8402582f6012401394570cd61c04076808326ba04b4a888175032a310c45180b12a32060401292d304f63bc426d8c3508e5009617a802513761b440ea8340804f009c0248c430106008c0ba817b00be15042a5864918aa03440838097021a17242c88222821b15348d4854102f605d40ca9519004606041ee81eb0b86220c4008025055e35b41548a66820f06dc083866b061a11ac032880103d50346011887d004605ec02480d080bf020c011817b0092017c43e80d1a87e025ca4f85c926b9017e05d80b104da020c013837702f605d40ca80b10092310ca8c802303020bd4068916f07ba075402f40d1837e33c435e405f81a2213c086828f0d55009e0bd8049058e0324a73865b0cd60c4c02f8026851f0f0c68340b1809205ec058866b025a0fd411f94888163020c163823f1781020e14780ed051e008c05880f103020254332808302f6012421c85c90a622d5a147c665030205ec298817502f617f4331823f012a15f405a827b0cca0124621808300460604262829f0b92000c9ae866b051e4e2c27083ad03562114411919a851f008c1cd84210c3a036426e8475051d0a7e04184c502ea05ec2fe829d812a0f62147c6f908e5067e1288d26810712fc0cf8023016a301426086630176025424f818102ea05ec02482f5162e1724001829d05da0a3c451825d053e020c32b429d809202d4011819f162e1724096866510fa08fc0bd8175037e0fd42ff419f817613040cf829c85db05ec0c086650a6202540cf8663093e008c02482f5016a0e7c13d82ed0b920a3c18d42ed94a6307c2c989291616262456a82ed1619125e6878c891b890556120817702a9123e3498342891b395415c8f5c88fb20c40b3827488eb139467b447387ce2eaa00fc01f1e0e0ab41354069828201a2200c1af08010a26324866e80830c244af40378b1600da019c041006500860108288803b006c00e43f584d20fd2235c8c90cd50d46802835085330a5c2ad423586c2163a102c49f153507de0fb8bc8835339d40d48215041e39120d4ce4f040e3972065c235010e097c1328e010352127c2dc83fb00b608143b181fd27d21bfc15b80cb053106a623581a90b4d11ae35085770c6a0e3406d923507f511a631982cc88cb02ec42b445f89f64e2222bc6eb1c0d1156a32946a84e717a404240c1a49603940cc80c3018201c418f9325044e09cc96e4453817a26940bd866a889f059c13f8822831f2f8c0c789048897119424240cd819a3a62224cff708de39d2223c4bf1865110e25f9328888308ac120443f887e010401c8e08887f37347854425884a008c30585e70c7d10f606494f48873073c33540379ba6377c01b8e468847004400c83730e5d107e5d8888b18ca2eec0df43ad875a13041d844118c9a2132206c51f089d10268c3811087eb178c2f0918686bb1bb41ae869c87db3ef45c0407fa58e01ec023807f00b64ffa1e7c04701090e3e02d808482db4b1c023816c85d30e3c042c61b010905260a482e912550f3612e823707210efe4d7824b1b250d0653b8a7b135a29f44ae86ef0952149a114c10b05824bfa0cac0f10e050516238847c82330b7c48a4095832a02eca41810f012a223c900854118fd025695c810f012a0654025876521c24b4c08c85410d6e017c11481d302f60b349d28593028a294c49485ef165108a60df88bf02ea325c166419580961d940ca94d902310656167819509e10466087809524c6012c08c8229051f075462182b08453294c261881082330254931807d02321d842764119812a43842a1914524c6043c5bd85dd10c6051453c8a73263e29e440884f5242e29fa004c29700120ada087d263012a130c0de8506812b) (q (ReplayFast.packedGroup 6 0x324068809715c21bc44c681c9066a48a43c28777063a4ba41378aa513e60c9c0398233037a07a41778cc7093e00fc74740c181f2022e0208ac5012e2b844c68b2907de1e3439289f301c2030404b8ae1131a01045628b2907de1e143bb86771c0a0724068932504de022c08c861f059a009416541198b7a336a045c041158a2ca404b8e0515c226341f787850eee4c9413780c10f121ccc06881190236022c4f98fb30bf22a9427381310ae1022e56283ef0f0e1fdc045411995c226341f787850eee4c9413787870fee19dc068818b09d221248cf40c193e629ec04b8ae1131a01045628b291c0a243c48880d107de1e2c3ff87850eee1e3439286770de207242de889519b64fb431386230ba61754060874101561d5c113831f01c306649584041808227cc04b898d15c2034408c8b290c0616f437887890f0a1e2c3b791610ffe038444a9455278a08f41108b110d8609bc13f88db154a07bc16e411981921bd4340812d1711038610e822b23220882020c09704da034404b8ae1131a27cc53d830500820d64588404193e6025c57080e1008204cc068898d0232127c484411993e6025c5708a7b060a0384020813301a21bc44c68d050f121ccc11588db03ea15c408d8167276e0cb441191a102323402020c9f300822c6c09b84c121390386115804101c22c6c26089f3026e529c09e8399035e05040918332826f034404b8ae10de226341068b1081c327cc55280d1012e2b843788a7b060a34143c4876f0f0a1914970826f15c21bc41a292fb165203843da8b2081c319d412485d7033a2c42020cafb01a2025c57086f1131a072417588f104422c4417881ef008227ca04bc0e106aa274438080d128ae025c4c6895d0dde0974a7194ab04423e1c0f289690bb20c644c1813705de03245c18b81098225c433986c7131504de04b80e1131a03441aa89d104ba08842ec81c710d6264204bc35513a2034409b809702e1033e06483ec812f008c12e815d04420314a7182f529561bbc0e18073108649f491c864f154213a4067809715524c8c551417181c20d544e880d104ba52ac1108843154904de06880e106aa274409b825d295608844218a98826f0d544e8822f20ca070c09b40e181a2485c10d899101c205c4a2b8a7f0bb203141aa89d108061c7c8b0881503de1c8439981c31f0e210c6718aa909962c7a10dd4ab07120974110919505ea034437482ed04c625a44c181f10b36086c3a787fd2415098e12e822106aa27440e180c501d208840688725100622520b8d4eb15fd051e2cd8dac826f50f4070c25d044103464fa839b01a22bf40708b2713ea04dc4c7919504ba0bd411080c508061c8438f876f22c252ac1d08aa681c327d438080e11656034457e8137131e01d41f8814681c3034409b822e81a327d409b80e101a205c459387050551034609b898f038605c4593870500e6097411080c501d21c84399919505ea074c0ab923d02362c74a5c84bd07c6192c068849882e30e6c0b88b130a3204dc4c781c300e644ac38f87230eee1f8418d849f1406098c29184e929c6515c53e802303ca0c3c16d80cf012e2a9c5638b2b0e7a2c8a131c6eb04c62caa18dc137131e070c039912b28ae29f43908733060e33ac0988365061e2a9a070c0e115c505c618d817115c50c6ea2b8a7d026e05744c781c30046097411080c500e63e1c07487210e461dbc3f08457165652ac18d8aa7253e2c721d6c0c5255d0e8609883a287372b8c09b80e082e304dc0b843658de61bac57183651655040637584fb020104de132839b24ba2b8c4fa83a114fa0c1459391e5165604dc9c88b228743073c1cd807b004611921cfd2ef110d0e6e57e839f16560e6c1328ae3115a2c9c4fa81c50dda0d7c3c4873319c64c7458e439b87360994571439f93ea0994571830915fa099457189f5242e244c5934263819226e20b8c9f501c3263c184826301c22c9ca2688ad093e2cac11982ee81c3098c4c780730612072490b8b2b0dda0d7c3c4878d0e661c943d481590742127c58980e10332031411092171656074c0b8852d08562c8c27483e124610386184898f0392485c59586ed06be1e343928073073e0382131c98f00e60c240cd8263164e485c4148b2a873f263c1d0839f16250e860e4807322550e7e18481c9242e2cac376835f0f121ccc0e980a900e6008c40c8b23073e0cdc19d8ac714fa47ac0b38115023604ac069842d0ae10e7e0e486ed06be1e343d484f50cea4c342029331105104b60f2812c87370c244fa437f8582226a1a4cdfd2a5d07960bb81e486833c7c10b908e86634f7c85641e5956a005413481e486371bd432588550946212c9d1423593620c04525422f8466017e0648235083a09ec02f921700462e745ed86b7098a08bc1a98bf70eb608b4120422f81921adc064827b284e0dcc1178b80846b08d4177c0c9088908d690b82ef06ca0c3c90684c5046a4ae2177c2ef05ea032433442ef863613a490b80c905de0b3c15b89b7037a3a6a177c0c910c6021c18d850309d2032437a82ef06820dd490b868f274606f48ba833086830c6c281805f18260d4c1df81bd048231c48a542ef80be0c6c04383750a0613a406486f51706485c347926302fe45d42da93a30a9a0cc41a9850505dd0cc624f89b71fe6307407784ad06f6325445b90568637) (ReplayFast.packedGroup 6 0xd3a090c379000104465f088a6821f0b8464240fd895e276a04ccb09095e3342037ccbd1c562cc2025c9bd0126390a01ec907040a3cf201cd42702e100ae2b18f30800300040b8801b8056006c6fc801b006300ac014ce0100f61b5a00dc593005608a401591fb006207540f280291a7236b46d78d670ad2006c0888d60803700c46b3860703ca006c69c81d50472342c01c8cc2805300c40ea92b903ca00f479790b91f96462c3a1804b0052092c77284ce8097168c30a403d8062075495c81e5042e27dc7988ee118e61a4c01e873b1db100f60f28f3104963b941a084050472378a018cf332176085c6d8402b851e13c200dcdaf1b0e3602000c1710002011c1c7801b00021bdc1e2400189e2006c0b8803d1a720dd412192b9049600040158297054645b42cb809880573b640ef81e51e6239246f18c5901221d5438d802b1e520dbc07e870f00da02ba015c29711f60a8a000d2b904963b640ef8d3903ca3cc47248375048600ac6f18c5901221d5439680011e52012c01880fb050e3b82018c72d00621c3a025d2b91a720dac78c847f22da0cc4770814b0ef500c6037812080031cb469c836f01fa1c3c037805300023c6422c807d066100ae0258f2f2572025419887651df634e4724814b03ca3cc42b183751e66043c0158693121600c201ec375003605c404e92b90496090c01e409d9a3a085c754403d8052079404e85a30ade4ae401e81231b62051488c87430ea2164c1128317062a359c16f8b70828b0ae46c0412383ca027410b90bb02460ae481541238af615bc88c91890e862a143a8880f23be0d0204ed22f217100f65c8874b0e5a1d0c3a882bf0b4646241138a85001602541988471024900ae16882df189e3b82014cfa7042e358200dc171005600f495c84f105ce523c091801b06c20d8c02a8401013a0f741338029100222e40df865104ca4f942a5816521d21a2c5b08426805306c40508259195a52a45b085dc803713c4a47812300460f7401482df187a07fc9f8801b0a9a22f2014c1e5005200648ab81fd0a821534172841b013a073c1364029805205141364029847200a20a2c1e5284a32bc0f293592911048e27881e52572164c0a285410a8615142bd915703fe08e443193e900320b7c18782370d7e09b4a12832f03ca11547bb8122828b13c495c81e5222a43ec007915727ca07f42a58237061e522435f826c807b00ac01e84f0821f39242b583751e5235742fb853b17360a4c795810f1bc500f6015803d02e104462d1818a806339240188ee0807b079495c8d27007a0b7c0ff85410482026614e910880ab0b7c1b08363148d00f601e81e5012a090201ed2b91a4e0f7401e81e50482012c93c8bc0807b4ae419882a303ca00f413680bb048100f669383dd05ce09941b091790802126c188830f150211540a38656805705c4023802b007a0a8c02a81e503920f3c02b8059005a38041b0807b0ed2090406b802d22f206f40b4889118da37e444b4055871e0f1201ec05502da035c01e93c280ab011c24f816d198e37e404280830036138c9bd8666805705c401581c9034900ae0b880470ca600ac7778e491e323cbc06b8f2b0776072476780551bf2331c0c68f29028a3ccc9bd801b010901560158eef03923b3c06b86531c920a8c02a82cd0af61b3202acf2f0ca63c6406b8f2b1dc222ec79481e500fe008c02a857b26c6183c59685b1083601ec43c826d1ce202641e640559e563cc47978f331de22e04349853f03e2285a015c07f00560ae41518e7517d600f616f93428057008c01e826900560d341e2403d80fe194c0e48beb007a07a41e28f7f2102079406b80550b0e42e49e1856f22321d0c3a487090efe38041d9807b072618c4894826d1ce2105c852847b06aa0d8462e81110f46123c85d41e9807a15a41058f5b22321d243bf8e0103ca3e0403f807b04da39c411c8355067a0d0c18a8693079a16c47c141c9808e0e3a0b8cf0b02e23e7482e8217042a4f746c78feb0496331c9a141af8dfa1e0a0b8cf0b02e2417c0f281ae82e33c2c0b881af83923faa0c5c607167a1854940417182e200940c54171a01e062c0b88f0b1c1210fc9b393690ea23f043a191fd22420ab48308feb19ca4f720c5d05d035e062c6c741af9d1606bc0b88f0b007a15bc80782b922321d0c3a893671c12168c112824303d107d602e808483d3035c9ee8f3511c906be0f48fea82e33c2c2b78315035e07d41068171040e415c1679122840f3c2c8308e8b17221d243f88feb056a293a0b8c1711c1201241068feb1e16084c1038d8f071e3daa106c1af02e238246028e8b03ea41840d78315041a415c891830d26e108367858b910e921fc45aa900e83eb06bc18a861103d23fac1618bc527b907a678581c9842a41720d7cfc1062e403a0c5c2171e1505c610e883482bb37f472384711e2d05069b89511051904f608f83a6826f54bc1a4906108e23a2a019c033223104b60968135826a3aac15d8d14826b0ae415e8d44825b39f42a782bf1a61048e6848da6823313bc6ed40118032004404240f9940a01cc4ca40e78696058a070c0d921fd033e06380e6818304d48b3408ba07636ba020c30b08d100fe04b80d1131a2b84045803f14f627cc0f480c903ca0c3435b80cf154a127c549403f80822b140608b2102c219e4045822f0766))))) (q (q (q (ReplayFast.packedGroup 6 0x544ad4207802a2582102c015125d07f600a896c83f700544b741f5802a24ca0f5c015129107a600a8946839f00544a941b3802a253a0d8c015127106be00a8976835700544a241a5802a25d20c5c0151311062600a8936830f00544a5417f802a26120bac01512f105b600a899282cb00544bf4163802a258a0aec0151259056e00a8940829f005449e414d802a24c20a5c01512cd051e00a896a828b00544cb4143802a2542091c0151269044e00a897c81db00544c040e7802a24fa06ec01512f5021e00a80868147079412080a184960b9c136830b06c20d8c61793f1014102760bb94248137010c0fa83d48133074c0b4850101324bb40c340998312061ca9c86b9107d024e049809929c62b4a04cc09d161a034404c8a6f13ca026c049833b10da301c5814099813a2c34049809b232a2b4c068802309fa074c051861f0c6e18f404c8175157a059c968855f10a2037454e855d004209dc0fd8ab91ada47aa06ec9e5038a027458686ed06be1e243e3809b01a2545424f84bf160605cc6868b0681472794049809b232a2b4c04e8b0d0dda03442998b03094a04cc184879102360b3a04ed2170137026c04994e2813702640688b0913ca12bc04e40998126538c4f2830915a5024e04d8b0d242e026c58689e50126079417a80d1062218ec04c409d97fa2b4a04dc9e501260bd4068809b161212bc27c831119a1026e049809b218e2b4a04dc9e505ea0714376835f0f121dbc399951513ca024c1868a9d02620bd424f8663097e303c581811b02b5024e04989e50cc602745698a6f0136034204ec093093e29bc0f282f501a209944c389e5023e017c5868663027a0094a558a9d0262326c2b88b090e62206428887c5160e3434581409394de03444f28093013a2b4c04dc0a3161a04f4012809a8147079417a80d1242e026635b84e90131026e0e280d10c520cec982809b161102760498a6f13ca0794132809d275a4baca558ef106ee1c04437819107cd0276068813d00be2c32049c9e514de079404e8ad304ca07444c380870146024c01280dd157a059ca7880d104720cb4039839681bb0ce41778b0c8127279404e8ad304ca021c4c381d101a229bc08f80dd0d2a413c81f816927ce024c0398d2081bb279404e8ad3014609940f2805f04ca261c0688a6f023e0bd4586833929562af454e825d022604c4514821d048a15c2051c9e5013a2b4c132808701a229bc08f81e51cfa4eb402f94e72956080c6a6409d81a229bc08f80a31cfa009404e40a386760324586409d838a187c06882f506ae1e343f1809b16121bcc27f409b81a2206490b8b07161a13cc1ae409381a21294a4f8b02810307b41fd405382c6039c25382ae80a3028ca96402b805605dc85c80510482014c049405180563cbc11c80808057098404d802b00a200d40f68bea80a300ac028809d004a13c2015c0510002082c01580ed05722e8406e874b171651ec3cc83b307a23afc23793c281db07b47af40dd800201441bc80ef0056082c92f846f03da0fec7bd402b80020de4028821702ee00ac2f892b90b26349c5d080ef1b361d142c0859c81370144040c0dd00010146028807b02ee532c000405180a20ecc040926302e102061d98379183651ec84f405180a234e402180ed04ce05dc5de8269010205c40a1817f02f21da2040c02d010101460288f2b013602540b8409b82ee0de41948053813606ba028c1231c9201ac076817704c200ac00092b906f2315c5c5832902861e4c78c80510e12014c5ac91568247006c076817101e306040a140ed82ee3cc400080dd02ee03b40f6922e81db05dc22840dd86f203740bb807b2282085ca6640dd869a0372015c569005503760bb807b01ba0de4a6594cd042a504206ec17102ee2ef4040d4d917ad01ee078800100f6378c0918dd501ba38940768e15076a11bc3ec8df3028e18441bc81451bea0b0c1ea881f16fa330404041478002378c06e8e2501da38541da81231baa23b4716412381ba03b440f800106f2048c68580451709048e5418de281db048c07641459bc6085471441239bc62a1466390eb103d037606e8de281e70114174407b81e201ec71280d701db38a46fa82151bc501ee0768df500f603c65428de280f7000471483c1093e0de46f18e011bf601ec3708dd508de2c92076c14f1a1605346ea87631c52083c6f540dd9c522a1410a80d71be9028620080a1037d03361b981aa81830ecc60b8039019a347205dc1e51aa502e617f9318816725d41848936814711e42308ea281171b2c73e405b82ba06cc787401582420054051808b00b6085c7f440a38116048402d950a8117005403580dc80b70054035825f0b06005403592b9047e016c798802304be02cc05c80a301160002051c0f309061dc4418408b86f2050c19484a10145016e00a806b0002085c12f80f3047e4e6ca4684f12172100404984070906030426c90b2802b00040458379002a33ec700825f01e20f5c1e2805b22ae0d6c9cb408b824605148a880b3011653f405d8d3906f209a412f80ed01e636044628dad1b4e060468e82b908c64e1492f8da901de11741c64145847e048e89f80dd83ca13c205dc3790176450405d8d0b1a7215d406e81e504760ac46b080910e31005600a807b03d60a7200ac07b04be04846be801500f605c47f491410412) (ReplayFast.packedGroup 6 0x2147f282790b4a37da065c04706f203c408c40a780d6011c0408ff7041e11b423380a701e64022053c06b0102049c107408181ae032c040807b07a605c4053840b1ff9029e065808107a6029a0abc1db03be3b6a0a0c24304f5047e4f3811f0a4208ec5859443023f08ec58586ff05520b4c0dc811f157e0b4c11d8b0b03ca062c1888e0102ce02c40a0868924c6454a0a0c23b161602c40eb88ef1c7a509c21181c116c253f4984411f8752062c1888e0115fe29c41d4818b05a6047c0ab87310eda0c3c538831505a608ec5858a9f04e24c3c58284bf028235a20c5c2d30316024c56a86f106bd0ea616981b884770cf41d489e70126062c0e58c2521b608ec3ef819b0e66054c57f811f28ae29c21d4c52115aa30945fe435f838a0d7c3c487331102513a015d30304f500560158014814300ac05040938056024a1d3c02b0771034601580d0807f00ac01f43a580562eba18dc02b06350e8e0158be885df00ac17742eb80560baa1d0c02b0bb5076601581d8873700ac501439780562aaa124c02b04910e4e0158a14872300ac4d0438f805627b21c6c02b14590dd60158aac86d700ac51c416d805605b20b2c02b02c9058e015816286cb00ac4d9435d80562a5a1adc02b150d0d660158af086af00ac4fe4353805626fa1a7c02b15d9051e0158146828b00ac0a241438056050a1a6c02b15150d260158a3a865f00ac473431780562762182c02b140d0bde0158af485a300ac599429f80562cda136c02b1561099e0158a3e82f30c549b84043808605e418b425f85423f3a119c2331ab502fe05f8ab284671a4c083ce2f0f72041a10cc0790245036606c8aca841f112402340c3818603a2020c85f008106f66c08217205506e60438d76808f05c46bb94d91aee011c5ea40d9804e086442340b78e421c7c3b791610745025e1c58bd080eb025c107802b14c201d44d480c725621c944018ce080eb295c03a8389012e0b4452f84fb005629842de81110c3e083c908856511121f8439187df0f8e1ccc43585d50ba61b0c4d486ef00ea227c450807321f24ac405580ad0336030c05b8a5b09820a7c84e8312816f12a40a98c410909025e0288a6280eb29540158a610b3629544d4802b14c2014453186e9012e1e9c3ff91491416083c03a93030716296425883c8812f083c52a8075005629840288a630dd21f847918a5f012e00ac530805114c616f437f85f30ffa14ac3d28a59093e0f2a04ec7270e72100c0cd92f2812f298411f8a5d041e02dc05480970af2282c220809c812f2984531820f14be074c4d480971416031444a88030e4a4ac204bc0d9012d02de530809714c6083c05b8a5f03a626a40e18551141603662f680d9013a059c9db822b104622fc36488b3037102de52e8a6309ea298437480b7041d027604b8a6114c61ba42de8a5d09ea08fc8208a6111b602740cbc0a910110276107809d016f43e44d4409d841e297c4d481c300e645cc0728a550e3e0f8c5264097841e298452e8a57032e1ec43fc809719c2298a04bc20f14ba298452b81970f621f6c5cc921714bd01862de84f5082501460648051012e01841978b8c812f0144117830d037a37e44814051837a014411780c901d62e045b9836111e609b420e867d0d6e1bd443a841f00a2099c1178097019203ac5c08b7306c209b433f86b7013a02dc1a480f3038102de1198179032a34a204ec05104ce08bc04b80c901d62e04136867f013a08cc67f82170dc90276064822f01d601445c0867d0d022dcc1b084230659014611780c901d62e0404e80c9045e03ac5c08b73083a2e740de82f7037a032412f822f01d62e045b9841d173a0c4c136867f05ea130c24f86b709d219ec34093a30dea133405b8d4902e20144454919680a3226c02883a91fa50bee1338096809f02f402742f783ca33e213dc02b04bd02c628080b0846708cc13d417782ee2d1a174c23915910abe1848486851b0c24747416b847205aa141c171095a2c642308282847f0794075808709e108ee468931a8347079427880cb03ca19b4075923f0aee05dc0f28f1501d60abc9b785cf168e08fc11d8fc703460a340299306851b0ba4a1f812b0939068ea1581a31932488405d41a3a1fe068c1d2831911f1052e14682f7060a0bec0a540238bd6008a198c2e528be436c19884c713a10d2e3258262869301440b84341804a218a19ec9e705a701cc0c5429da1d60a72145c2a11cc9028e1458a448047008c1694015802a028a050c0150141017e00a805e819b005406640b3802a02ca067c015019d03e600a80f885ef005417b4335802a302a199c01508a9025e00a8096807f005401f4331802a1a7a197c0150c3108be00a822e865b00541e6432780462ae218ec01507210c6e00a882c85db00541764319804635b204fc023013d0c5e00a875c85df00541a942eb802a1af2174c0230cbd0b9e00a877885cb00542c442dd802a246a168c015081d0afe0118ac0856b005437042b180461d6a069c02301a50abe011857e816f008c05b4293802a39b2147c0231b490a3600a8954850f008c455427f804621f2136c02310a909a6011884e84cb0054996426380464872130c0230ee1097e00a826c84b3005449d4249802a250a122c015108108de00a883c845300544ae4225802a255a10dc01512c9083e00a8958841b)) (q (ReplayFast.packedGroup 6 0x17b4215822d21c653f442240e3812e02ec4eb811300e6038c57380e70ee6207408a8171005a0c349a58d1504163492071c097017601445798359034613042de8eb8812f02ec4eb811300e600fc0e183590236038c24e94a703c2025c56c40e3823602ec57380e7103a200c3b989d702660a5c0288113038601cc08e8115247a05c4398802d061a1f146c08a9501c64b840c188a4822b02ec1ac805115e61ba417a827d01aa0b5c55b86770042187c42d927081cf02ec08989d7038601cc0d187370e4a48f413e80d5073a039405480a481c72bcc33b83590dd2216c2de85f50d321b0c22540d5827604fc193903e819750b402040bb81760e2406581a500e62732065c077043102ee0288389019603542cd80bb023d03561c480871b59034e13d824b048646247d040cb81a20e2406580928177021c2de81cc81630e6401540a5901209ea044c3630111027e0fc8c2081170b2c701807480830b2414d8074801300240208074808f1b944b9808a80430adc167807480334aa4030400380060064028809f0355006602881ab0492000c0ad86ef04ba52ac0ae814d0bb216f40c987588007005c12c80510356000c03a81230676011c00c80210c52029407384f301c60bd4223814a814b140402881ab08860082023c051035619dc0fa867501ce02c40234003800601440d54003a8ae000c04fc15b09f609242de812302321f743fb83e503ea011e00c82588007092402881ab0b7a515c37f8259004213f400180190c9612fc0fa852b0cee0294073881d102e058c0b087a90eee10c418f92fd293e126410e83e104fe04ac15f4021849216f40a7801903ea000c0e9824909fa029440e87a9296e039c2808169008e06240c2837b20290066001812300321ed407384f3004249ac0ad402182ce4bd4339868f00c601d411f86290042038a00cc003049205742ec8019013e1fec073409f82ce4b4428082e917cd0066124815d0bb2056c172886a8007048c12486e9066e07d400181a302b60b9427c8019013e06c429187db22c2090410e822b048e057204fc123066e07d419d807504f6113c0ce40198006056c27c82e502460cec03a82490b7a21ac49281110ea6176417a861f036208e40ae82cf134a236a001c123066e07d419d80750d1e09240e985bd00c60574001801923d6206408a812b01ce034c64181b08033059c9688249017a0064069809f0362320c25980e6803305ac03a400384921a3c19d8075066e07d4031815d0bb216f40e98167068a1ba445f812f000602f405a827f04c2053c0b9814d0c8a039c3448675190610cc15581b10f924b54244400383a60cdc0fa82490b7a059c968833b00ea1a3c40c80e7190606c405d801900060fdc21440bb83a647ac45f831904ee2eec11883e321fa09040bb82030175018e0e9816710464bd4227822b050a1b5406a88bf04b6018c6f4832702ee090206ac0d5064e2fda0b1c2490dd2063c09141198492056c172888880eb058c03a80170231058e08c838902c601440d6834d01261bb403b836506120d7c25880d0835b06b40b186f10666513c0cd805103b60e9c1d283a3096220da0edc0870666073611f8dae835b0c24028823f0666021c1d38dae82c7046400b8075040a058c18481ad00a2086c11f81c58b7a3ff20d6c1ad071204620d6c2f50232014410d801700ea081410681c502c6166c2de837082330734114811904f6073417d4119823201440d6411983b604648ff87e70f1e097403a86d918f201440d180210832073611a8075041e081c08c81a300a207340f4821b104e49ac19b802104490736107811903b608d403a81cd231a1f9c3c7820704e2180c4cc4271841e04640ed823500ea07348c687e70f1e1b6463c805103460084184832a80430bd49db822b05f21b4c0108223064e090211ac25d041e081c0ed811903d226648ff84af0fc21c8c08c81db0dde01cc958819b29c60bd4932420f89ee0462103c11909ee076c2ec811900a2081c10d8205038e21aa103c1db02321bbc0e59292818701b406141db83b601d40b18207018a09741c94207823201441a686eb06ca058c0e592af0e461f8427f80d083bf04c405b41db86ca04640e0c0d1095e35e20dcc081010d06462198480831710ec3c9837d086e10d48be41198322062c17a8118832306440c582f506b6081c11a80510e02193454486e904ba284ca1e866f14da02042784191840e070c4d8418b86b6081c0c58001038201d40ed82070372068c0c88dae83b726c40ebc07308161df20e0c35b040e26c412e81d68373062c1ad8207037226c40e081d79426210c1878a4a838309740dcc02d0315064603989b0823301d408c89b0831726c4a71811900e905c60228d768233081c7398073021f35dc0228086802f005c8ca40f19f7e0ddc0c84017a9d6021c8bc84bf01e20e0c3f983810026151400b40f1a2f219741888663010e07940eb8705016203c4012810f199a454c19489730665043e2d9914481e3452c211888a81970dec00040a7836e043a023c0eb21690116035804701960ecc0538ebf0f361d340228e7517423f7a06bc37907a9032e035804701020de4065809b1bb5032e035804701d6533a022c06b01d6011406580d70766029c035925f008d035e14b8030808b049c1d980a700d6011c0758ef51d7e1e6c3a6900b008a) (ReplayFast.packedGroup 6 0x13a424f8013062200145df803f098a0b1c079811b003603042458282809303cc08d80610182012400982c703ca005c02880f3023e007c0c080a4809303cc278401f84663532009c01300c20124009807502fa007c44e85cb18c6017c33182e103a9017e0248013003e22740d1818102fa09042e58c63295630dc038401f809206041b981a3003e004c02f8335049a090202fc1a30842452a024c01f00be068c4128075009200943df8df080bf0184009401f80fa004e009805f003e1994012866301d6020403a82411012093c115837f07cd017e0098025003e03ac13d824103a2017c036804d02f603340848bdd077901b600f808107b1017e261801e8027004c01dd4e304f5004e00f8051010200ec32c94e706e64eb402f80130342080c6a9405f8102009a01dc075003e0204701810b004f00ec6a986b90639007ea13808700ea017c00f806d03ca009426886b71806021c013406d810e08fc00f805f00ea2c0403694e31169007e02f808700ea127c33180c929c608fc002801f023e22d419d88cc80bf021c03a805f0402198c00f405f8302021c02f866300ed017e0c0808700be01de11f824129c601c601d827a80bf01c40c081e502aa017c03b889d049a09ec00b92e5061e063203bc11f275a042c680808700ea0b8418982fb0c52041a038c1d500e9009e08f833b0672009c943800c804f07ec01389c280db1adc6bb81e304d60cf2032c70104f5018625f8c3709862f646a984c3004a2f6400b862f0a5201849d68819075626bc13d406185de0c34162824d0b96019444e403b8496354a017c9731c4100ae0658020803b01dc03c80028033000c254816c801b0074002800d003a0144002801901fa2b9200cc0510176068c00e8dc70032072c002849f0b7a21ac08886c104f6187c22f866d1de24edc28b802d053201d41868d5b014a43ac13f943e8033001400e8175095e000a006c0d1095e0c5a002c051003a076405d8005001a0b7428e87e10ffe1f743d780ed01ba02140d185bd0bea09ec2e885d7035e03841f08b6100c2065c46d400d800a00645778085003a4c6c006845b005e2b6c01580b115ca0e2c0c88ae8805f4c6c3f08723018e4ac44ed4019800a00742758085003a001405d80190396076498d927d14461f843ff886b19c2174456b802f015243e44ea402f834603845b08240804f01cc0134019810a007498d87e10ffe00bc0e5872301861f743d787db0fa2076400683b30176068c4358ce10b7a17442e985d5022209ec038801911a6000403d803b00d900662de931b0fba1ebc3ed87d10766006405580ad01c20f84217825706de062c23088d680e316f40e5886b0baa174c054823900c204043ca841502ae0db41f4819900e2062c9024085801a001400e81d905ee0d3c1d0801d02ca0cbc04290f9062d021600e81cb26461f8439180c3076602b4000806da6461f6c3e8867507fe102c2179231190e2e7c2308366801b001400e81d9001a20ac000851d0fb61f843e887230ffe02140b282f7069e072c03b806d01d20ffc0cc9230810b505c2de840b01da01b603b80e4801b02ec002801d001a08ea017c5990b7617ca006c3870126068c2de85072169001600e80bb000a0034017816504f60b9427d918d0b7a1f7484d87af29d206ba017c27b010a01cc00e800d000a076405d80cf062e273c98d87dd0f5e13ec2de94e8801b0214076807313b5001613d8085005e007405d800d05ca000c07687b503fa19dc0b28237048a47c42de84fb10d6117c3ed87e72782321c2e985d506721ddc2cc81750c421fa43a087170ed602bc005808d011e02440028b4906410036121802f03b2072c039806d01be14943ed87e10eee1ffc4ed831710c221943da89c1068e19dc2de886b015617cc64385d30baa16644e886210e821d5c006822702be0da407f8320810b007405d81a3010a072c13d809705ee47c43ef87e10e661c8c07480e5033602a418b830702a6056403a811b060240fc1ae88090739025e00e808526361f8439180e50176027400081a30816025a04ec085003a07640e585250fc21c8c07280a90139021607680bb003a02140b281a30b7a025e85780811b5d02160b281a50b3616f427d93c0803b038c05d8085012e007428b80bb0346529c0db827f093a3ecc12082b1045a09ea071c0bb012e00741ac811313ae070c0398ad922562f44390838b0e66145c2d081e104fa04bc937849c810b025c00e80bb06b2044c4eb81c300e639dc0b88313010a2b645e8838b0b42145a042c0bb13ae025c08980731cee05c4189802d00a2021413d4097803a02ec4eb8ad1096200fa042cd810a36059c04b401d81760d640288af30dd2044c4eb81c300e6007456888f1287a2b64512808505ea09f473b864d04460a0404ec0bb0346021c0909140810b166c039809d0f5651641e4401d8176014408989d700e6007473b8171005a0c4c6c0851b02ce021413d809790460b7c17840858226070c1ac8ad922562f44390838b0e66168491e8ae6803b02ec08989d7038601cc1ac8097003a2b648958bd10e420e2c3998153025e04cc0f08ae6803b038c09580e7010200b404282870039039e07180bb00a22bcc08989d700e6068c0738707058e0bf2073c0bb00a22bcc07380bb0346354c08ac27b134a2022073c0bb0346009413d8241014a))) (q (q (ReplayFast.packedGroup 6 0x35da01fc0091b020ab46bb403385423ec2013c00f0576097a007c121004e00dc007825d006500ee00481bc806701d40f2800f00120c4c16f8d4d05721fac0188ce7004a1102018c009008d009e01d8027006e0b041618137001e0974006800903ca15b414b80330e921fc417a826f0086034417393c70f121dbc018925f1f2207bc8b6849507b604e416a8a988063151c018862c804f00dc00481e50ada0a5c16080330076127c007825d001a1d243f882c305ea009c021891f05ce034401f93c7098614443c482ed13ba04e488f4043822e191c3da9370807f0bd45fe803e804f0b0416181e505ea002400e8593004e1444226891f01a2166c6e58d251b922d546db4027893e010c01380ee80870344198803e8077002401b82df257100de00484f080634d6c2a38693013d003e01d827b06c600c4007801300b1003e01d8031006e003c03a800900860ae40234059a9c203c2023c061042e1802021c0091a9900de17d827a801f01d447d82df13d200d4023810b0f7e003c051403580a2312a018c2ef0075009e4d58d28804703541ce40098242002404381b9056900260118087001200d416780430372021c0758023052e00c401a813727c23d7472a80270d26137c5c840358062008c01a8df901e900d604381b901d615b40188009006e008c14b806b20aa1d2c3a4872d0efe00d48158e9320f241b470780d306aa0d0c34b907300b2043c020853920ce53fc3fa4059858602847e293691f4100d60118087001201ac02c403180460a5c04381b901d60ecc004806b006a00c402cc215021e010e050831c806b497c018820b118e11bc6554031a4be23642378e40804701d40118035008600c41fc4043806200d403a897300fd00d603a81b9052601ac01a81c925fe0164016807f05720a8402194e10975016608782b3035100d6018802300ea01ac01a810f042a135a01ac02300ea0a4c2468395006a0ae41534035851639f2011c075010e0a4c004806b06f2008c15682b90542043c016808306c200c44b980350086138c0538c67063a015e0dc8087064a0c8c25181bf02de093c13282728087017c6f34035810e03ac14983951ba2102c737402386f2021c0758d510013008c035808702e200b41aa81ed0012079401a804300ae01649bc856d1ede3954013848d0d2e1d1a02cc07f1eb9015e04380810a2a017406b4009804601ac0438171010200b4041851506c2016402b8035117e0ddc00440279a9641e2011c087042a020428a81ed00ae40ac156807528ae006617a827b00460baa001c27b0032000c00094e305ea01441888663061e01d40098027072e034409e871305a20e7c13640198006146413d806504f6000c28c801900ea0c441cd8ff68033006413d80030002538c013c051060a0d5c28c830f06a6221c3b987e30736009c88080d0803309ec001851900f200640b6805100ca04cc0a28ff7062201ec03a407984f6000c00080270a3201cc0288065021e0c3c04640658e020bd414494e103fe0e6ca0a4003800601940e0800c80cb01e40018001004e014466e808500ca0c4403a807d011b0eb439187e103be115c13640858e02192c17a866e80f3000c0008027093e1304068809300f235e4006805129560214180814704da03143758cf2810b0144000810f0622198c03a8013027a051413681df075901f60a2807d028d019632580650cdd01f6098807b99360342001c27b0006024c03d838f09820004013805119ba0c141a98cb90ebe1f8c22b40038002000c0628027003a03a439187e104f60d5402883051a26247203dc64b00021304a53839924e6427409781a706a609ec00180c5004e0144380914f0cce0bd418880b7165a4b7a031c063000101de04389e302fe01cc1848d7680e30a54a5b404985fe02e499d86d880370cdc63c400184f6005c028800104ce012451e89a30dde538c17a830f1436006c877400184f600041c885bd002e267c01384fb0222187c479886b0d82117c0d194e328ae01d403e83391335000613d8051002e068c380807100e6000403b85bd00f60744a719457061e01d403e8a1f04ea0ce47b3407d83a2059c16d88311ab6065407988ee80f701c4039800100ee16f40e1827b10d613ec32786c10222066c22f94e328ae0bd403a82bd1cb101de0e1827b002e0d2437584570fbe1f84a7187330e460bd4957912b2472066c1c6836b02a2529c08d849c800301c4039827b002e021c00081cd080e16f4205870b069101c613d8003002e06cc013807104f601440e780170366050c2de886b111213ec08886c30d821f7c3f0861f08be1dbc3ff9417030e23cc0f5813106020b640b882a5062201d2038c27b00a2005c0d980270006050c02485bd10d61b0c44484fb02221f7c3f0861f0ede1ffc47985f303d604c4086406da8ae01d2030ce4f1cba0824692405f8416394a024c1cf00e6268a013c1cb038e000a00dc4af044100565fe80f8800b06040798013000a005495c4005800a03cc009812929c6009c13d4005803609ec002804901e6004c134889d098a124401ccc170071006e00d94e2800b006ca71827b003601240d184e9093e046c26280051eda446c12581050481001604980050de22a445df89e3051a05fa00dc04909d2004c24f811b05ea0c440028bbf0036024c4f1817f0de20a3200dc04905ea) (ReplayFast.packedGroup 5 0xb8c02b8c668013002c003801f000e0a5c00580130012009a005c0070066002c1ef8297004a15ec01a82a2801700cc0128027000e0a5c5bf800b001d00ce1ef8027000e0a5c1b08423006610f42bd80350e560cb2019c29706c2108c019800f275a01340f383e680670d8414b800b16fe0134335819f07b9009e0138663000e0a5c013801310c5009e01383df000e4de41a04031800a0a5c6258efb12321cac14c4027814a4ae200fc663052e004c007c0051a9a00bc096810704220af472240098012002e02a825104a60222004c66316fd001e03a800703720c440028007093e01d417a800d0012002c331830d00a2007c08f801d1a82166c1368305028a322c098891328b61cc414f86bb0eda12fc16c82d104de0abc166838b0071002e002800904f6001c03a8809012a0c3402890eb1e0e024c08f85bd1e61002695c800704f601d44048095061a2d0a003c0751bf2001403a80070582002c11c80a11ab61a6c2058ec9001e0974004400f858e028400f827b045a093418c942700a21324034951500dd002e00380250481002600284051dca31d2003c00500ea001c11c80a10d36356c090840b1d91001e03a800906160d8c1b0825d000e0b0c31d823d04ea4ae2004c005001a01d400382c3001215b40fb800b05ea18ec0078d431a7a34bc68a8d3301f611bc8e080d103ae0c6a007c0050cc218dc13d951b01b6196c251830d0586090431d800d009e02d411e800f21d63b2476a88db07fa0fcc63a400f800a07dc1ed826301260bb419e81b5066e16f427e821f1386040c79f400b800a3bea004c0070af603da003c009000e3602004c0050242016c1ef82ec800f001403a82cd1a86350469e8d151a8a34b423886930b460bcc3168595100e202c406875103761cb43c08d3b000e090c13d8355061605e419f40078b46089c003800b0249001600281e5006d00160028027001e010c01f80332055001603a80310076009c8fd80091aa6011c0208005134a0024013803123f60362023c80904a2114a020c00905fa354c13d91950d0a2264029403b804e003c0204031804e003c0454027804e01d4018803b001e198c1668311022900ee00492b88063009c03a8121008e00ec0048883006100ee188800d00a20c3411c800f001207bc8758025009e02d411e82cd0696187c05f803b07b6024c08f8337151a270c0fd8049157500c60048f910992497c23780250061011e090802700ea09040508058804f011c0128241001e002401d802723f6017412e8ee500950176023803b004e47ec012827b101201667c880091ab6102c34d4047801e0772019c2130065010e0048215042e)) (q (ReplayFast.packedGroup 4 0x3ac004400181d6000c0008045000e03ac0018001010219b402281410016049c14980110026008c015400181d6000c0a08d53002e000422980eb000607cc00680510032127c261801f000e0cec00a8170803f03ac00181411aa6000405a80bd004a0a7200cc0eb000607cc0a080512342052400c801f0d4900660758003004205046a98001003212ac87580670051002e00580748047008c03a402f80c601d2000c809000100b604c807480530a0403a40278002113c03a402580020a4403a401fa76e000200cc63d00e9005e12880008027092c0004005800a3baa008c22b0001003e0028d3880170a4c040827b063a22bc0f682550031001e181800c800700247008051000a002c003836306c2005c187801d1a82166c12e800108fa000c69581f106e9002e02880070012047c049836106c60c3c12e847d0ab1001e003800b052e004c3318862801700140088009000e0a5c0fb803d045e5454007800b0af600c2008c005001208bc08f8093000e16f4781833b0019003e1b993ad070a013443489230a820a3c1d7400b800a3bec09a802f078e11da004c0090102002c090809a80170014007836306c2001c14b800900520204090824100220a4c00f800b05f616c40da93e729520cb200fc29306c60d42007c02d0011002e14980a726f6) (q (ReplayFast.packedGroup 2 0x47c005800f021e001419b802f138601cc0fd400f8006002c603800100a2002408f8141001a2a44059830913be2774017802d138601c44f0400b80020144004811f012605040068003034601dc0e2800100a2047c0068a9101660c2401389c307d6006a004c01d0002021c007400383ca000a000c00129c6) (ReplayFast.packedGroup 1 0x6538c004800300020034003810f003a0144002833b023d002603680510006000400681410012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30586 : (runProg 6 (evenMask 217) (s30586,get4 s30586 0) p30586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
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
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h76 h78 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,Z7673,(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R Z5047 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1932 38),(R Z6216 u82 82),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2912,(R Z6990 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z189 u76 76),Z4318,(R (R (R Z7779 u40 40) u104 104) u116 116),(R Z189 u76 76)⟩,⟨Z1264,Z5574,Z1264,Z1264⟩,⟨Z2210,(R Z6512 u94 94),Z2210,Z2210⟩,⟨(R u127 Z3154 127),(R Z7123 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4630,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u20 Z1402 20),Z5775,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u78 Z2378 78),(R Z6714 u82 82),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u78 Z715 78),Z4858,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6052,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u49 Z2597 49),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3604,(R (R Z7381 u40 40) u104 104),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7707 u94 94),(R u65 Z28 65)⟩,⟨Z1038,(R Z5457 u106 106),Z1038,Z1038⟩,⟨Z2016,(R (R Z6266 u40 40) u104 104),Z2016,Z2016⟩,⟨Z2971,Z7015,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z237 65),Z4379,(R (R Z7818 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1293,(R Z5632 u106 106),Z1293,Z1293⟩,⟨Z2243,Z6568,Z2243,Z2243⟩,⟨Z3208,Z7150,Z3208,Z3208⟩⟩,⟨⟨(R Z480 u14 14),Z4696,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1473,(R Z5843 u106 106),Z1473,Z1473⟩,⟨Z2477,Z6743,Z2477,Z2477⟩,⟨Z3394,(R Z7267 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z739 15),(R Z4963 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1800,(R Z6090 u116 116),Z1800,Z1800⟩,⟨(R u49 Z2706 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3647,(R Z7450 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4007,(R (R Z7731 u94 94) u116 116),(R u1 Z45 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z5509,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2107,(R Z6338 u116 116),Z2107,Z2107⟩,⟨(R u63 Z3031 63),(R Z7035 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4458,(R Z7834 u116 116),(R u15 Z302 15)⟩,⟨Z1317,(R Z5687 u106 106),Z1317,Z1317⟩,⟨(R u124 Z2276 124),Z6628,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3238 63),(R Z7170 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4747 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z5962 u82 82),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u113 Z2525 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R Z7286 u82 82),Z3467,Z3467⟩⟩,⟨⟨Z758,(R Z4991 u76 76),Z758,Z758⟩,⟨Z1832,Z6138,Z1832,Z1832⟩,⟨Z2781,Z6877,Z2781,Z2781⟩,⟨Z3704,(R (R Z7590 u40 40) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4077 u76 76),(R (R Z7753 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5539,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2144,(R Z6452 u94 94),Z2144,Z2144⟩,⟨(R u124 Z3110 124),Z7067,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R Z374 u24 24),Z4536,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1370,(R Z5734 u106 106),Z1370,Z1370⟩,⟨Z2343,(R (R Z6652 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3260 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4822,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),Z6006,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2541,(R (R Z6786 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3543,(R Z7348 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5016 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z6188 u82 82),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6909 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3761,(R Z7639 u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3847,Z7684,(R u1 Z9 1)⟩,⟨(R u20 Z973 20),Z5419,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1942 38),(R (R Z6223 u82 82) u116 116),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2932 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4330,(R (R Z7797 u40 40) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1273,Z5583,Z1273,Z1273⟩,⟨Z2215,Z6536,Z2215,Z2215⟩,⟨(R u127 Z3165 127),Z7129,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4640,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1411 20),Z5783,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6723,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,(R Z7249 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z4867,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6060 u94 94),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2632 113),(R Z6838 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z7388,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3930,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),Z5470,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2025 u104 104),Z6276,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2984,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2984,Z2984⟩⟩,⟨⟨Z247,Z4406,(R (R Z7822 u40 40) u104 104),Z247⟩,⟨Z1297,(R Z5637 u106 106),Z1297,Z1297⟩,⟨Z2249,Z6580,Z2249,Z2249⟩,⟨Z3215,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3215,Z3215⟩⟩,⟨⟨(R u78 Z491 78),Z4712,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1493,(R Z5849 u106 106),Z1493,Z1493⟩,⟨Z2493,Z6747,Z2493,Z2493⟩,⟨Z3412,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z744 79),(R Z4968 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,Z6098,Z1812,Z1812⟩,⟨(R u113 Z2731 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3658,Z7479,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4024 u106 106),Z7740,(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),Z5516,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2130 u106 106),(R Z6408 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4476,Z7839,(R u15 Z320 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5692 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2300,(R (R Z6635 u40 40) u104 104),Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z579,Z4800,Z579,Z579⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5978,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z6766,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,(R (R Z7290 u82 82) u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z766 15),(R Z4998 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1843 u40 40),(R (R Z6144 u40 40) u104 104),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u86 Z2792 86),(R Z6881 u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3722,(R (R Z7613 u40 40) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,(R Z4084 u76 76),Z7758,Z139⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5545,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2148,(R (R Z6466 u40 40) u104 104),Z2148,Z2148⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7101,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4542,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1381,Z5742,Z1381,Z1381⟩,⟨Z2348,Z6668,Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R Z7226 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4831 u106 106),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6018 u116 116),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z6813,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3560,(R Z7352 u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u20 Z878 20),(R Z5030 u76 76),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u38 Z1880 38),(R Z6196 u82 82),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u127 Z2849 127),(R Z6915 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3765,Z7643,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R Z7691 u94 94),(R u65 Z20 65)⟩,⟨(R u20 Z980 20),Z5426,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6232 u82 82),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u113 Z2947 113),Z6999,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4350,(R (R Z7801 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1285,Z5598,Z1285,Z1285⟩,⟨Z2224,(R (R Z6544 u40 40) u104 104),Z2224,Z2224⟩,⟨Z3194,Z7133,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),(R Z4659 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1433 124),(R Z5819 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6728 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7253 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z727 15),(R Z4888 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,Z6070,Z1787,Z1787⟩,⟨(R u113 Z2636 113),Z6842,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z7392 u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3992,(R Z7722 u94 94),(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),(R Z5489 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2083,Z6302,Z2083,Z2083⟩,⟨Z2990,Z7026,Z2990,Z2990⟩⟩,⟨⟨(R u78 Z275 78),Z4422,(R (R Z7826 u40 40) u104 104),(R u78 Z275 78)⟩,⟨Z1301,Z5651,Z1301,Z1301⟩,⟨Z2257,Z6600,Z2257,Z2257⟩,⟨(R Z3225 u94 94),(R Z7160 u116 116),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4738 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1497 u94 94),Z5859,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2504 u104 104),(R (R Z6753 u82 82) u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3432,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z748 79),(R Z4975 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,Z6108,Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R Z6868 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,(R Z7575 u116 116),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z88,(R Z4062 u76 76),(R Z7745 u116 116),Z88⟩,⟨(R u88 Z1161 88),(R Z5525 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2135,(R (R Z6422 u40 40) u104 104),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7052 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4516,(R Z7846 u116 116),(R u79 Z340 79)⟩,⟨Z1341,Z5713,Z1341,Z1341⟩,⟨Z2319,(R (R Z6640 u40 40) u104 104),Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z7183 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z586,Z4810,Z586,Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5990,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6770,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3517,(R (R Z7300 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R (R Z5005 u76 76) u106 106),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1853,Z6164,Z1853,Z1853⟩,⟨Z2806,Z6888,Z2806,Z2806⟩,⟨Z3733,Z7618,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4100 u76 76),Z7762,(R u20 Z153 20)⟩,⟨Z1236,Z5550,Z1236,Z1236⟩,⟨Z2152,(R Z6482 u116 116),Z2152,Z2152⟩,⟨(R u124 (R Z3123 u116 116) 124),Z7106,(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4564 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1392,Z5747,Z1392,Z1392⟩,⟨(R u38 Z2353 38),Z6682,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3273 63),(R Z7233 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4842 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6026,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6818 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3577,(R Z7359 u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5037 u76 76) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1918 u102 102),(R Z6204 u82 82),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,(R Z6960 u94 94),Z2859,Z2859⟩,⟨Z3774,(R Z7657 u116 116),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R Z7695 u94 94),(R u65 Z24 65)⟩,⟨(R u20 Z990 20),(R Z5436 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1998 u40 40),(R Z6252 u94 94),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4360,Z7810,(R u65 Z226 65)⟩,⟨Z1289,(R Z5610 u106 106),Z1289,Z1289⟩,⟨Z2238,(R Z6558 u116 116),Z2238,Z2238⟩,⟨Z3198,(R (R Z7138 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨Z1453,(R Z5838 u106 106),Z1453,Z1453⟩,⟨Z2454,(R Z6737 u94 94),Z2454,Z2454⟩,⟨Z3375,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z732 15),(R Z4952 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,Z6080,Z1796,Z1796⟩,⟨(R u20 Z2660 20),Z6847,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3639,Z7397,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4000,(R (R Z7727 u94 94) u116 116),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5496,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2096,(R (R Z6323 u40 40) u104 104),Z2096,Z2096⟩,⟨(R u124 Z3002 124),Z7030,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u86 Z285 86),Z4448,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u86 Z285 86)⟩,⟨Z1305,(R Z5665 u106 106),Z1305,Z1305⟩,⟨(R Z2265 u60 60),Z6610,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R Z3229 u94 94),Z7165,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4743 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1507,Z5954,Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3439,(R Z7282 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z752 79),(R Z4981 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1822,Z6124,Z1822,Z1822⟩,⟨Z2753,Z6873,Z2753,Z2753⟩,⟨Z3688,(R Z7583 u94 94),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4070 u76 76),(R (R Z7749 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1168,(R Z5535 u106 106),Z1168,Z1168⟩,⟨Z2140,Z6432,Z2140,Z2140⟩,⟨(R u124 Z3100 124),Z7062,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4528 u106 106),(R Z7852 u116 116),(R u79 Z346 79)⟩,⟨Z1364,Z5728,Z1364,Z1364⟩,⟨Z2330,(R (R Z6647 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u127 Z3256 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z590,Z4815,Z590,Z590⟩,⟨(R Z1628 u24 24),Z5998,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),(R Z6776 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3536,Z7333,Z3536,Z3536⟩⟩,⟨⟨Z811,(R Z5009 u76 76),Z811,Z811⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z6182 u82 82),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6901 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,Z7629,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4112 u76 76),(R Z7766 u116 116),(R u20 Z161 20)⟩,⟨Z1257,(R Z5567 u106 106),Z1257,Z1257⟩,⟨Z2156,(R Z6500 u94 94),Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z7118 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z406,Z4580,Z406,Z406⟩,⟨(R u20 Z1396 20),(R Z5769 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2360,(R Z6706 u116 116),Z2360,Z2360⟩,⟨(R u127 Z3293 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u78 Z706 78),(R Z4852 u106 106),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1712,(R Z6036 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6824,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3591,(R (R Z7370 u40 40) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z962,(R Z5042 u76 76),Z962,Z962⟩,⟨Z1923,(R Z6210 u82 82),Z1923,Z1923⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6982 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3826,(R (R Z7669 u40 40) u104 104),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R Z7679 u116 116),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R Z5051 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1933 38),(R Z6218 u82 82),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u49 Z2914 49),(R Z6991 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z190 u84 84),Z4322,(R (R Z7780 u40 40) u104 104),(R Z190 u84 84)⟩,⟨Z1265,Z5577,Z1265,Z1265⟩,⟨Z2211,(R Z6516 u94 94),Z2211,Z2211⟩,⟨(R u127 Z3162 127),(R Z7124 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4634,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u20 Z1405 20),Z5776,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u78 Z2384 78),Z6715,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u127 Z3298 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R Z4861 u106 106),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),Z6054,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2598 49),(R Z6834 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,(R (R Z7382 u40 40) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,(R Z7708 u94 94),(R u65 Z29 65)⟩,⟨(R Z1044 u22 22),Z5459,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2019,(R (R Z6267 u40 40) u104 104),Z2019,Z2019⟩,⟨Z2972,(R (R Z7016 u40 40) u104 104),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z238 65),Z4384,(R (R Z7819 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1294,(R Z5633 u106 106),Z1294,Z1294⟩,⟨Z2244,Z6572,Z2244,Z2244⟩,⟨Z3209,(R (R Z7152 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z483,Z4698,Z483,Z483⟩,⟨Z1490,(R Z5844 u106 106),Z1490,Z1490⟩,⟨(R Z2478 u40 40),Z6744,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3395,(R Z7268 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),(R Z4965 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z6092 u116 116),Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6858,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3649,(R (R Z7468 u40 40) u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4008,(R (R Z7734 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z1129,Z5510,Z1129,Z1129⟩,⟨Z2108,Z6344,Z2108,Z2108⟩,⟨(R u63 Z3036 63),Z7036,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4460,Z7836,(R u15 Z305 15)⟩,⟨Z1318,(R Z5688 u106 106),Z1318,Z1318⟩,⟨(R u124 Z2285 124),(R (R Z6630 u40 40) u104 104),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3241 63),(R Z7171 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4748 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1526 u14 14) u22 22),(R Z5964 u82 82),(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨(R u113 Z2526 113),(R Z6762 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R (R Z7287 u82 82) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z763 15),(R Z4992 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1833,Z6140,Z1833,Z1833⟩,⟨(R u86 Z2783 86),(R Z6878 u116 116),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3706,Z7592,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4078 u76 76),Z7754,(R u65 Z128 65)⟩,⟨(R u88 Z1218 88),Z5541,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2145,Z6454,Z2145,Z2145⟩,⟨(R u124 Z3113 124),(R (R Z7075 u40 40) u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R Z375 u40 40),Z4538,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1371,(R Z5735 u106 106),Z1371,Z1371⟩,⟨Z2344,Z6656,Z2344,Z2344⟩,⟨(R u127 Z3261 127),(R Z7222 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4823,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u88 Z1650 88),Z6008,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2542 49),Z6789,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R Z7349 u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5017 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1873 38),(R (R Z6190 u82 82) u94 94),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u127 Z2841 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3762,(R (R Z7640 u94 94) u116 116),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3848,Z7687,(R u1 Z12 1)⟩,⟨(R u20 Z974 20),Z5420,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1943 38),(R Z6226 u82 82),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2940 113),Z6996,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z194,Z4332,(R (R Z7798 u40 40) u104 104),Z194⟩,⟨Z1274,Z5585,Z1274,Z1274⟩,⟨Z2217,Z6540,Z2217,Z2217⟩,⟨(R u127 Z3166 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4652 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1421,Z5785,Z1421,Z1421⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6724 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z4883 u106 106),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6839,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,(R Z7389 u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3934,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u65 Z34 65)⟩,⟨(R u86 Z1051 86),(R Z5481 u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2027 u104 104),(R Z6283 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2987 u60 60),(R (R Z7020 u40 40) u104 104),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u38 Z251 38),Z4408,(R (R Z7823 u40 40) u104 104),(R u38 Z251 38)⟩,⟨Z1298,Z5640,Z1298,Z1298⟩,⟨Z2251,Z6584,Z2251,Z2251⟩,⟨Z3217,(R (R Z7157 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u78 Z502 78),Z4720,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R Z1494 u94 94),(R Z5851 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2501 u104 104),(R Z6748 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3417,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R Z4969 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,Z6100,Z1813,Z1813⟩,⟨(R u113 Z2732 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3660,(R Z7487 u116 116),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4028,(R (R Z7741 u40 40) u104 104),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),Z5517,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2131 u106 106),Z6410,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7047 u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4488 u106 106),(R Z7841 u116 116),(R u79 Z328 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5704,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2313,(R (R Z6636 u40 40) u104 104),Z2313,Z2313⟩,⟨(R u127 Z3249 127),(R Z7178 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z580,Z4803,Z580,Z580⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5982,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6767,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R (R Z7291 u82 82) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z767 15),(R Z5001 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1844 u40 40),Z6156,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u86 Z2794 86),(R Z6882 u116 116),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3726,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z141,(R Z4092 u76 76),Z7759,Z141⟩,⟨(R u88 Z1228 88),Z5546,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2149,(R (R Z6467 u40 40) u104 104),Z2149,Z2149⟩,⟨(R u124 Z3120 124),Z7102,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4544,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1388,Z5743,Z1388,Z1388⟩,⟨Z2349,Z6670,Z2349,Z2349⟩,⟨(R u63 Z3267 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4835,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6019 u116 116),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2546 49),Z6814,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R (R Z7355 u40 40) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u20 Z879 20),(R Z5032 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1886,(R Z6198 u82 82),Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R (R Z6925 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3767,(R (R Z7645 u40 40) u104 104),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R Z7692 u94 94),(R u65 Z21 65)⟩,⟨(R u20 Z984 20),Z5427,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R u38 Z1948 38) u40 40),Z6243,(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u113 Z2952 113),Z7000,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z213 1),Z4354,Z7803,(R u1 Z213 1)⟩,⟨Z1286,(R Z5601 u106 106),Z1286,Z1286⟩,⟨Z2230,Z6548,Z2230,Z2230⟩,⟨Z3195,(R Z7134 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),(R Z4660 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5820 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6729,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3335,(R (R Z7254 u82 82) u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u15 Z728 15),Z4891,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,(R (R Z6075 u40 40) u104 104),Z1788,Z1788⟩,⟨(R Z2645 u116 116),Z6843,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3632,Z7393,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3994,(R Z7723 u94 94),(R u1 Z38 1)⟩,⟨(R u86 Z1058 86),(R Z5490 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2084,Z6310,Z2084,Z2084⟩,⟨(R Z2991 u60 60),Z7027,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u86 Z276 86),Z4426,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u86 Z276 86)⟩,⟨Z1302,Z5653,Z1302,Z1302⟩,⟨Z2260,(R (R Z6602 u40 40) u104 104),Z2260,Z2260⟩,⟨(R Z3226 u94 94),Z7162,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4739 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z5861,Z1499,Z1499⟩,⟨(R Z2505 u104 104),(R Z6754 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3434,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z749 79),(R Z4976 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,Z6110,Z1818,Z1818⟩,⟨(R u113 Z2743 113),Z6869,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3682,Z7577,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4064 u76 76),Z7746,(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),Z5528,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2137,(R (R Z6423 u40 40) u104 104),Z2137,Z2137⟩,⟨(R u127 Z3061 127),Z7055,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4521,(R Z7847 u116 116),(R u79 Z341 79)⟩,⟨Z1343,Z5714,Z1343,Z1343⟩,⟨Z2326,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2326,Z2326⟩,⟨(R u127 Z3253 127),(R Z7184 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z587,Z4812,Z587,Z587⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5992,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3521,Z7324,Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5006 u76 76),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1859,Z6168,Z1859,Z1859⟩,⟨(R u63 Z2808 63),Z6891,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3735,Z7622,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4104 u76 76),(R Z7763 u116 116),(R u20 Z158 20)⟩,⟨Z1241,(R Z5559 u106 106),Z1241,Z1241⟩,⟨Z2153,Z6486,Z2153,Z2153⟩,⟨Z3124,Z7108,Z3124,Z3124⟩⟩,⟨⟨(R u88 Z393 88),Z4568,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1393,Z5749,Z1393,Z1393⟩,⟨Z2354,Z6696,Z2354,Z2354⟩,⟨(R u63 Z3274 63),(R Z7234 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4845,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6028,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),Z6819,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,Z7360,Z3578,Z3578⟩⟩,⟨⟨Z935,(R (R Z5038 u76 76) u106 106),Z935,Z935⟩,⟨(R Z1919 u102 102),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6964 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3794,(R (R Z7660 u40 40) u104 104),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R Z7696 u94 94),(R u65 Z25 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z5442,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R Z2001 u40 40),Z6256,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),Z7011,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4366,Z7813,(R u65 Z227 65)⟩,⟨Z1290,Z5611,Z1290,Z1290⟩,⟨Z2240,Z6562,Z2240,Z2240⟩,⟨Z3199,Z7147,Z3199,Z3199⟩⟩,⟨⟨Z459,Z4680,Z459,Z459⟩,⟨Z1455,(R Z5839 u106 106),Z1455,Z1455⟩,⟨Z2467,Z6738,Z2467,Z2467⟩,⟨Z3378,(R Z7260 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z735 15),(R Z4954 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1797,Z6082,Z1797,Z1797⟩,⟨(R u20 Z2666 20),(R (R Z6849 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3641,(R Z7434 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4002,(R Z7728 u94 94),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5503,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2102,Z6326,Z2102,Z2102⟩,⟨(R u124 Z3004 124),(R Z7031 u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z4450,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u86 (R u78 Z287 78) 86)⟩,⟨Z1306,Z5666,Z1306,Z1306⟩,⟨(R Z2266 u60 60),Z6616,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u63 Z3233 63),Z7166,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4744 u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1513,Z5956,Z1513,Z1513⟩,⟨(R u49 Z2515 49),(R Z6758 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,(R Z7283 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4984 u76 76) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1826,(R Z6128 u94 94),Z1826,Z1826⟩,⟨Z2764,Z6874,Z2764,Z2764⟩,⟨Z3697,(R Z7584 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4072 u76 76),(R (R Z7750 u40 40) u104 104),(R u65 Z117 65)⟩,⟨Z1181,Z5536,Z1181,Z1181⟩,⟨Z2141,(R Z6438 u116 116),Z2141,Z2141⟩,⟨(R u124 Z3101 124),Z7063,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z349,Z4530,Z349,Z349⟩,⟨Z1366,Z5731,Z1366,Z1366⟩,⟨Z2338,(R (R Z6648 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R Z7200 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z591,Z4816,Z591,Z591⟩,⟨Z1629,(R (R Z6002 u40 40) u104 104),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6777,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3539,(R (R Z7336 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1868 u116 116),(R Z6184 u82 82),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z2826 63),(R Z6905 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R Z7631 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z174,(R Z4120 u76 76),(R Z7767 u116 116),Z174⟩,⟨Z1259,(R Z5568 u106 106),Z1259,Z1259⟩,⟨Z2189,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z7120 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4588,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1397,(R Z5770 u106 106),Z1397,Z1397⟩,⟨(R u38 Z2362 38),Z6710,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3294 127),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u78 Z708 78),Z4854,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u38 Z1723 38),Z6040,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2575 113),Z6825,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3598,(R (R Z7378 u40 40) u104 104),Z3598,Z3598⟩⟩,⟨⟨Z963,(R Z5043 u76 76),Z963,Z963⟩,⟨(R u38 Z1929 38),(R Z6211 u82 82),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u88 Z2889 88),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3827,(R (R (R Z7670 u40 40) u104 104) u116 116),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3832,(R Z7682 u116 116),(R u1 Z5 1)⟩,⟨Z969,(R Z5053 u76 76),Z969,Z969⟩,⟨(R u38 Z1934 38),(R Z6220 u82 82),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2920 49),Z6992,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4326,(R Z7788 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1267,Z5578,Z1267,Z1267⟩,⟨Z2212,(R (R Z6522 u94 94) u116 116),Z2212,Z2212⟩,⟨(R u127 Z3163 127),(R (R Z7125 u94 94) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4636,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1406,Z5778,Z1406,Z1406⟩,⟨(R u78 Z2390 78),Z6721,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u127 Z3300 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u78 Z719 78),Z4864,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R Z1761 u102 102),Z6056,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2608 49),(R Z6835 u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3614,Z7383,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u65 Z30 65)⟩,⟨(R Z1045 u22 22),Z5460,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2022,(R (R Z6268 u40 40) u104 104),Z2022,Z2022⟩,⟨Z2982,(R (R Z7017 u40 40) u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z239 65),Z4392,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z239 65)⟩,⟨Z1295,(R Z5634 u106 106),Z1295,Z1295⟩,⟨Z2246,(R (R Z6575 u40 40) u104 104),Z2246,Z2246⟩,⟨Z3211,(R (R Z7153 u40 40) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z484 u14 14),Z4700,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1491,(R Z5846 u106 106),Z1491,Z1491⟩,⟨(R Z2479 u40 40),(R Z6745 u116 116),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3397,(R (R Z7269 u82 82) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z742 79),(R Z4966 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,Z6094,Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6861,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3654,(R (R Z7469 u40 40) u104 104),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4012,Z7736,(R u65 Z63 65)⟩,⟨(R Z1150 u24 24),Z5511,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2109,Z6346,Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z7037 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4470,(R Z7837 u116 116),(R u15 Z308 15)⟩,⟨Z1324,(R Z5689 u106 106),Z1324,Z1324⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6631 u40 40) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3244 63),Z7172,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4750 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5968,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6763 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R Z7288 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4995 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1834,(R (R Z6142 u40 40) u104 104),Z1834,Z1834⟩,⟨(R u86 Z2788 86),Z6879,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3716,(R Z7594 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4079 u76 76),Z7755,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5543,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2146,Z6460,Z2146,Z2146⟩,⟨(R u124 Z3116 124),Z7097,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4540,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1375,(R Z5737 u106 106),Z1375,Z1375⟩,⟨Z2345,Z6658,Z2345,Z2345⟩,⟨(R u127 Z3263 127),(R Z7223 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4825,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1655 u94 94),Z6010,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2543 49),(R Z6807 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3557,(R (R Z7350 u94 94) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5018 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1874 38),(R (R Z6192 u82 82) u94 94),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u127 Z2846 127),(R Z6912 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3763,(R Z7641 u94 94),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3849,(R Z7689 u94 94),(R u1 Z18 1)⟩,⟨(R u20 Z978 20),Z5421,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u38 Z1944 38),(R Z6228 u82 82),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2943 113),Z6997,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4342 u106 106),(R (R Z7799 u40 40) u104 104),(R u1 Z195 1)⟩,⟨Z1282,Z5588,Z1282,Z1282⟩,⟨Z2218,(R (R Z6542 u40 40) u104 104),Z2218,Z2218⟩,⟨Z3175,Z7131,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z441 65),(R Z4656 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 Z1424 124),Z5787,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6726,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R Z7251 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R Z4885 u106 106),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1770,Z6064,Z1770,Z1770⟩,⟨(R u113 Z2634 113),Z6840,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z7390,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z35,(R Z3976 u76 76),(R (R (R Z7716 u40 40) u94 94) u104 104),Z35⟩,⟨(R u86 Z1052 86),Z5485,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2028 u104 104),Z6288,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2988 u60 60),(R (R Z7021 u40 40) u104 104),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u38 Z260 38),Z4410,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u38 Z260 38)⟩,⟨Z1299,Z5647,Z1299,Z1299⟩,⟨Z2253,(R Z6590 u116 116),Z2253,Z2253⟩,⟨Z3220,Z7158,Z3220,Z3220⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4736 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1495 u94 94),Z5853,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2502 u104 104),(R Z6749 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3418,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4972 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1814,(R Z6102 u82 82),Z1814,Z1814⟩,⟨(R u113 Z2733 113),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3661,(R Z7567 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4036,Z7743,(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),Z5521,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2133 u106 106),Z6412,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z7048 u82 82),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4498,Z7844,(R u79 Z331 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5710 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2316,(R (R Z6638 u40 40) u104 104),Z2316,Z2316⟩,⟨(R u127 Z3250 127),(R Z7180 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z581,(R Z4806 u106 106),Z581,Z581⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5986 u94 94),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6768 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,(R Z7292 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z768 15),(R Z5002 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1846,(R Z6158 u116 116),Z1846,Z1846⟩,⟨(R u86 Z2797 86),(R Z6884 u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3729,(R (R Z7616 u40 40) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4096 u76 76) u106 106),(R Z7760 u116 116),(R u20 Z147 20)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5547,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2150,(R (R Z6468 u40 40) u104 104),Z2150,Z2150⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z7104 u116 116),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u88 Z382 88),Z4552,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1389,Z5744,Z1389,Z1389⟩,⟨(R u38 Z2350 38),Z6672,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3268 63),(R Z7228 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4838,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6022,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6815 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3572,Z7356,Z3572,Z3572⟩⟩,⟨⟨(R Z889 u22 22),(R Z5033 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1897,(R Z6200 u82 82),Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6927,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3771,Z7646,Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R Z7693 u94 94),(R u65 Z22 65)⟩,⟨(R u20 Z985 20),Z5428,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R u38 Z1950 38) u40 40),Z6244,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4356,Z7808,(R u65 Z221 65)⟩,⟨Z1287,Z5604,Z1287,Z1287⟩,⟨Z2236,Z6552,Z2236,Z2236⟩,⟨Z3196,Z7135,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),(R Z4664 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,(R Z5822 u106 106),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6731 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3341,(R Z7255 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u15 Z730 15),Z4900,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1789,(R (R Z6076 u40 40) u104 104),Z1789,Z1789⟩,⟨(R u20 Z2654 20),Z6844,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3633,(R Z7395 u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3996,(R (R Z7724 u94 94) u116 116),(R u1 Z39 1)⟩,⟨(R u86 Z1059 86),(R Z5491 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2089,Z6312,Z2089,Z2089⟩,⟨(R u124 Z2992 124),(R Z7028 u116 116),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4432,(R (R Z7828 u40 40) u104 104),(R u86 (R u78 Z281 78) 86)⟩,⟨Z1303,(R Z5656 u106 106),Z1303,Z1303⟩,⟨(R Z2263 u60 60),(R (R Z6603 u40 40) u104 104),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3227 u94 94),Z7163,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4740 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1501,Z5865,Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R Z6755 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3436,(R Z7278 u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z750 79),(R Z4978 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1820,Z6112,Z1820,Z1820⟩,⟨(R u113 Z2744 113),Z6870,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3684,(R Z7578 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4066 u76 76),Z7747,(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),Z5532,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2138,(R (R Z6424 u40 40) u104 104),Z2138,Z2138⟩,⟨(R u127 Z3062 127),Z7058,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4524,(R Z7849 u116 116),(R u79 Z343 79)⟩,⟨Z1362,Z5716,Z1362,Z1362⟩,⟨Z2327,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2327,Z2327⟩,⟨(R u127 Z3254 127),(R Z7186 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z588,Z4813,Z588,Z588⟩,⟨Z1606,Z5994,Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6774,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3524,(R (R Z7325 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z793 79),(R Z5007 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6172 u82 82),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z2811 63),(R (R Z6894 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3739,Z7623,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z159,(R Z4106 u76 76),Z7764,Z159⟩,⟨Z1248,Z5561,Z1248,Z1248⟩,⟨Z2154,Z6492,Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R (R Z7111 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4572,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1394,Z5751,Z1394,Z1394⟩,⟨(R u38 Z2356 38),Z6698,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7236 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4849,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6032,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),Z6820,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3579,Z7361,Z3579,Z3579⟩⟩,⟨⟨Z960,(R (R Z5039 u76 76) u106 106),Z960,Z960⟩,⟨(R Z1920 u102 102),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6975 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3814,(R (R Z7667 u40 40) u104 104),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u65 Z26 65)⟩,⟨Z1023,(R Z5447 u106 106),Z1023,Z1023⟩,⟨(R Z2002 u40 40),Z6260,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,Z7012,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z232 65),Z4370,(R Z7815 u116 116),(R u65 Z232 65)⟩,⟨Z1291,Z5614,Z1291,Z1291⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨Z3200,Z7148,Z3200,Z3200⟩⟩,⟨⟨Z463,Z4684,Z463,Z463⟩,⟨Z1470,(R Z5840 u106 106),Z1470,Z1470⟩,⟨(R Z2475 u40 40),(R (R Z6741 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3380,(R (R Z7262 u82 82) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z736 15),(R (R Z4959 u76 76) u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1798,Z6084,Z1798,Z1798⟩,⟨(R Z2668 u60 60),Z6851,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3642,(R (R Z7446 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4005,(R Z7729 u94 94),(R u1 Z43 1)⟩,⟨(R u86 Z1112 86),Z5505,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2104,Z6330,Z2104,Z2104⟩,⟨(R u124 Z3006 124),Z7032,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u86 (R u78 Z290 78) 86),Z4454,(R (R Z7832 u40 40) u104 104),(R u86 (R u78 Z290 78) 86)⟩,⟨Z1307,Z5669,Z1307,Z1307⟩,⟨Z2273,(R Z6618 u116 116),Z2273,Z2273⟩,⟨(R u63 Z3234 63),Z7168,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4745 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1521 u14 14) u22 22),Z5958,(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u49 Z2518 49),(R Z6759 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3464,(R (R Z7284 u82 82) u116 116),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z754 79),(R Z4987 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1827,Z6130,Z1827,Z1827⟩,⟨(R u38 Z2767 38),(R Z6875 u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3699,(R (R Z7585 u94 94) u116 116),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4074 u76 76),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5537,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2142,Z6444,Z2142,Z2142⟩,⟨(R u124 Z3107 124),(R Z7065 u116 116),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨Z353,Z4532,Z353,Z353⟩,⟨Z1367,(R Z5732 u106 106),Z1367,Z1367⟩,⟨Z2340,(R (R Z6650 u40 40) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3258 127),(R Z7215 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z618,(R Z4819 u106 106),Z618,Z618⟩,⟨(R Z1630 u24 24),(R (R Z6003 u40 40) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2539 113),Z6778,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3540,(R Z7343 u94 94),Z3540,Z3540⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5014 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6186 u82 82),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R (R Z6906 u82 82) u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3759,(R Z7633 u94 94),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z180,Z4314,Z7768,Z180⟩,⟨Z1260,(R Z5569 u106 106),Z1260,Z1260⟩,⟨Z2191,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3152 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4624 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1399 20),(R Z5771 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u38 Z2365 38),Z6712,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7243 u82 82) u94 94),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u78 Z710 78),Z4855,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1736,Z6042,Z1736,Z1736⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6826 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3601,(R (R Z7379 u40 40) u104 104),Z3601,Z3601⟩⟩,⟨⟨(R Z964 u84 84),(R Z5044 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1930 38),(R Z6212 u82 82),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u88 Z2900 88),(R Z6987 u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3828,(R (R Z7671 u40 40) u104 104),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3842,Z7683,(R u1 Z6 1)⟩,⟨(R u20 Z972 20),(R Z5055 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z1941 38),(R (R Z6222 u82 82) u116 116),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2921 49),Z6993,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4328,(R Z7795 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1268,Z5581,Z1268,Z1268⟩,⟨Z2214,(R Z6532 u94 94),Z2214,Z2214⟩,⟨(R u127 Z3164 127),(R Z7127 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4638,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1408 20),Z5780,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R (R Z2395 u102 102) u106 106),Z6722,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3317,(R Z7248 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4865,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨(R Z1762 u106 106),(R Z6058 u94 94),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,Z7387,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R Z5466 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2024 u104 104),Z6272,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2983,(R (R Z7018 u40 40) u104 104),Z2983,Z2983⟩⟩,⟨⟨Z244,(R Z4396 u106 106),(R (R Z7821 u40 40) u104 104),Z244⟩,⟨Z1296,(R Z5635 u106 106),Z1296,Z1296⟩,⟨Z2247,(R (R Z6576 u40 40) u104 104),Z2247,Z2247⟩,⟨Z3214,(R (R Z7154 u40 40) u104 104),Z3214,Z3214⟩⟩,⟨⟨(R Z485 u14 14),Z4710,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1492,(R Z5847 u106 106),Z1492,Z1492⟩,⟨Z2492,Z6746,Z2492,Z2492⟩,⟨Z3399,(R Z7270 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z743 79),(R Z4967 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1811,Z6096,Z1811,Z1811⟩,⟨(R u113 Z2727 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3656,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,Z7737,(R u65 Z65 65)⟩,⟨(R Z1153 u24 24),(R Z5514 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,Z6404,Z2122,Z2122⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7043 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4472,Z7838,(R u15 Z309 15)⟩,⟨Z1330,(R Z5690 u106 106),Z1330,Z1330⟩,⟨Z2295,(R (R Z6632 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u63 Z3247 63),(R Z7175 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z569,Z4799,Z569,Z569⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5970,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6764,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,(R Z7289 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z765 15),(R Z4996 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1838,(R (R Z6143 u40 40) u104 104),Z1838,Z1838⟩,⟨Z2790,Z6880,Z2790,Z2790⟩,⟨Z3719,(R Z7609 u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4080 u76 76),(R Z7756 u116 116),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5544 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2147,Z6462,Z2147,Z2147⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z7100 u40 40) u104 104),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4541,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1376,Z5739,Z1376,Z1376⟩,⟨Z2347,(R Z6662 u116 116),Z2347,Z2347⟩,⟨Z3264,(R (R Z7224 u82 82) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4827,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1659,Z6014,Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R (R Z6811 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3559,(R Z7351 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5020 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1879 38),(R Z6194 u82 82),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u127 Z2847 127),(R (R Z6914 u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3764,(R Z7642 u94 94),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z19 65)⟩,⟨(R u20 Z979 20),(R Z5424 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6230 u82 82),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u113 Z2946 113),(R Z6998 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4344 u106 106),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z199 1)⟩,⟨Z1283,(R Z5591 u106 106),Z1283,Z1283⟩,⟨Z2219,(R (R Z6543 u40 40) u104 104),Z2219,Z2219⟩,⟨Z3177,Z7132,Z3177,Z3177⟩⟩,⟨⟨(R u65 Z446 65),(R Z4657 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1427 124),(R Z5817 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6727,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R Z7252 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),(R Z4886 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,Z6068,Z1786,Z1786⟩,⟨(R u113 Z2635 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z7391,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3990,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u1 Z36 1)⟩,⟨(R u86 Z1053 86),(R Z5488 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2029,Z6292,Z2029,Z2029⟩,⟨(R Z2989 u60 60),Z7022,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4412,(R (R Z7825 u40 40) u104 104),(R (R Z268 u14 14) u22 22)⟩,⟨Z1300,Z5649,Z1300,Z1300⟩,⟨Z2255,Z6596,Z2255,Z2255⟩,⟨Z3224,Z7159,Z3224,Z3224⟩⟩,⟨⟨Z512,(R Z4737 u76 76),Z512,Z512⟩,⟨(R Z1496 u94 94),Z5857,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2503,(R Z6751 u82 82),Z2503,Z2503⟩,⟨Z3420,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R Z4974 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,(R Z6104 u82 82),Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R (R Z6867 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3672,(R (R Z7571 u40 40) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4040,Z7744,(R Z87 u82 82)⟩,⟨(R u88 Z1159 88),Z5522,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2134 u106 106),Z6416,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4502,Z7845,(R u79 Z335 79)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5712,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2318,(R (R Z6639 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u127 Z3251 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z585,Z4809,Z585,Z585⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5988 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6769,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3510,Z7294,Z3510,Z3510⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z5004 u76 76),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1848,Z6162,Z1848,Z1848⟩,⟨(R Z2800 u102 102),Z6885,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3730,(R (R Z7617 u40 40) u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4098 u76 76),Z7761,(R u20 Z149 20)⟩,⟨Z1235,Z5548,Z1235,Z1235⟩,⟨Z2151,Z6472,Z2151,Z2151⟩,⟨(R u124 (R Z3122 u116 116) 124),Z7105,(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u88 Z385 88),Z4560,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1390,Z5746,Z1390,Z1390⟩,⟨Z2351,(R Z6678 u116 116),Z2351,Z2351⟩,⟨(R u63 Z3272 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4839,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6024,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),Z6817,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3575,Z7358,Z3575,Z3575⟩⟩,⟨⟨Z917,(R (R Z5036 u76 76) u106 106),Z917,Z917⟩,⟨Z1913,(R Z6202 u82 82),Z1913,Z1913⟩,⟨Z2855,(R Z6929 u116 116),Z2855,Z2855⟩,⟨Z3773,(R Z7649 u116 116),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R (R Z7694 u94 94) u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z986 20),Z5430,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1977,Z6248,Z1977,Z1977⟩,⟨(R u113 Z2955 113),(R Z7006 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4358,(R Z7809 u116 116),(R u65 Z225 65)⟩,⟨Z1288,Z5605,Z1288,Z1288⟩,⟨Z2237,Z6556,Z2237,Z2237⟩,⟨Z3197,Z7136,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),(R Z4672 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1452,Z5824,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6732,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3372,(R Z7256 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),Z4902,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,Z6078,Z1791,Z1791⟩,⟨(R u20 Z2657 20),Z6846,(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3637,(R Z7396 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3998,(R Z7726 u94 94),(R u1 Z40 1)⟩,⟨Z1075,(R Z5493 u106 106),Z1075,Z1075⟩,⟨Z2090,Z6316,Z2090,Z2090⟩,⟨(R u124 Z2995 124),Z7029,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4444 u106 106),(R (R Z7829 u40 40) u104 104),(R u78 Z284 78)⟩,⟨Z1304,Z5659,Z1304,Z1304⟩,⟨Z2264,(R (R Z6604 u40 40) u104 104),Z2264,Z2264⟩,⟨(R Z3228 u94 94),(R Z7164 u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4741 u76 76),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1504,Z5870,Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R Z6756 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,(R Z7279 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z751 79),(R Z4980 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,Z6118,Z1821,Z1821⟩,⟨(R u113 Z2745 113),(R Z6871 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3686,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4068 u76 76),(R (R Z7748 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1167,Z5534,Z1167,Z1167⟩,⟨Z2139,Z6428,Z2139,Z2139⟩,⟨(R u127 Z3063 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4525 u106 106),(R Z7850 u116 116),(R u79 Z344 79)⟩,⟨Z1363,Z5727,Z1363,Z1363⟩,⟨Z2329,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2329,Z2329⟩,⟨(R u127 Z3255 127),(R Z7187 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z589,Z4814,Z589,Z589⟩,⟨(R Z1627 u24 24),Z5996,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),Z6775,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3525,(R Z7329 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z794 79),(R Z5008 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1866 u104 104),(R Z6174 u82 82),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6898 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3741,Z7626,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4108 u76 76),Z7765,(R u20 Z160 20)⟩,⟨Z1256,(R Z5566 u106 106),Z1256,Z1256⟩,⟨Z2155,(R Z6494 u94 94),Z2155,Z2155⟩,⟨(R u63 Z3128 63),Z7112,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4576,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1395,(R Z5768 u106 106),Z1395,Z1395⟩,⟨(R u38 Z2359 38),(R Z6702 u116 116),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3292 127),(R Z7237 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u78 Z704 78),Z4851,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6034 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,(R (R Z7363 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z961,(R (R Z5041 u76 76) u106 106),Z961,Z961⟩,⟨(R Z1922 u102 102),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6980,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3823,(R (R Z7668 u40 40) u104 104),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u65 Z27 65)⟩,⟨Z1037,Z5450,Z1037,Z1037⟩,⟨Z2015,Z6264,Z2015,Z2015⟩,⟨Z2965,Z7014,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z233 65),Z4377,Z7817,(R u65 Z233 65)⟩,⟨Z1292,Z5616,Z1292,Z1292⟩,⟨Z2242,Z6566,Z2242,Z2242⟩,⟨Z3201,(R Z7149 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z475,Z4694,Z475,Z475⟩,⟨Z1471,(R Z5842 u106 106),Z1471,Z1471⟩,⟨(R Z2476 u40 40),Z6742,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3392,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z737 15),(R Z4962 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1799,Z6086,Z1799,Z1799⟩,⟨Z2700,Z6855,Z2700,Z2700⟩,⟨Z3644,Z7448,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4006,(R (R Z7730 u94 94) u116 116),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5507,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2105,Z6334,Z2105,Z2105⟩,⟨(R Z3016 u106 106),(R Z7034 u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z300,Z4456,Z7833,Z300⟩,⟨Z1308,Z5671,Z1308,Z1308⟩,⟨(R u124 Z2274 124),Z6626,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3237 63),Z7169,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4746 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1522 u22 22),Z5960,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2524 49),(R Z6760 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7285 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),(R Z4988 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1828,Z6136,Z1828,Z1828⟩,⟨(R Z2775 u22 22),Z6876,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3703,(R Z7587 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4076 u76 76),(R (R Z7752 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5538,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2143,Z6448,Z2143,Z2143⟩,⟨(R u124 Z3109 124),Z7066,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z354,Z4534,Z354,Z354⟩,⟨Z1369,(R Z5733 u106 106),Z1369,Z1369⟩,⟨Z2342,(R (R Z6651 u40 40) u104 104),Z2342,Z2342⟩,⟨(R u127 Z3259 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4820,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1631 u24 24),(R (R Z6004 u40 40) u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2540 113),Z6780,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3542,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6187 u82 82),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6907 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3760,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4316,(R (R Z7777 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1262,(R Z5571 u106 106),Z1262,Z1262⟩,⟨Z2203,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2203,Z2203⟩,⟨(R u127 Z3153 127),(R Z7122 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4628,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1400,(R Z5773 u106 106),Z1400,Z1400⟩,⟨Z2377,Z6713,Z2377,Z2377⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7244 u82 82) u94 94),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u78 Z712 78),Z4856,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1754,Z6050,Z1754,Z1754⟩,⟨Z2594,(R Z6829 u94 94),Z2594,Z2594⟩,⟨Z3602,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3602,Z3602⟩⟩,⟨⟨(R Z965 u84 84),(R Z5046 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u38 Z1931 38),(R Z6214 u82 82),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6988 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3829,(R (R Z7672 u40 40) u104 104),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30586 ok30586)
