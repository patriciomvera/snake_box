import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s26813 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 85766403620892) (lf 90119) (lf 90119)) (node (lf 15302197380) (lf 7822203199355556839452) (lf 15302197380) (lf 15302197380)) (node (lf 8929206032956583854226) (lf 1117012562409111628) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986667575) (lf 134151828045866) (lf 7986667575) (lf 7986667575))) (node (node (lf 1138699) (lf 8043483056850111528976) (lf 1138699) (lf 1138699)) (node (lf 130853629116558) (lf 9297942731852075089960) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725987057755) (lf 122607492284464) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 8560280149878373056580) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 720655664502898824) (lf 981863889644388368) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12550824091) (lf 136347495530540) (lf 12550824091) (lf 12550824091)) (node (lf 1990851) (lf 8560054936911655288840) (lf 1990851) (lf 1990851)) (lf 3359023)) (node (node (lf 8043618171440365453450) (lf 1008906378532012056) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128106595131529) (lf 9150422830154240180278) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 8707908114877520871436) (lf 16846250155) (lf 16846250155)) (lf 3277149))) (node (node (node (lf 4630618117) (lf 116553870049315) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 7379535384781250838556) (lf 1384489) (lf 1384489)) (node (lf 134705007206611) (lf 9150593983432754987092) (lf 134705007206611) (lf 134705007206611)) (node (lf 13872528070710259417144) (lf 990899676335603760) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 42333143932939) (lf 819734300642869264) (lf 42333143932939) (lf 42333143932939)) (node (lf 1089973376620322962) (lf 1134999473396219944) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725718556701) (lf 909834883244310596) (lf 68725718556701) (lf 68725718556701)) (node (lf 3252619) (lf 134155988795496) (lf 3252619) (lf 3252619))) (node (node (lf 1946329107) (lf 756690501989793816) (lf 1946329107) (lf 1946329107)) (node (lf 581699) (lf 1117015860944044076) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 8560172030501967134728) (lf 16443547845) (lf 16443547845)) (lf 3522871)) (node (node (lf 10805813389) (lf 113254932774936) (lf 10805813389) (lf 10805813389)) (node (lf 1053955576127045770) (lf 9298167919530025418806) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1958063) (lf 1098959680723877908) (lf 1958063) (lf 1958063)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 1135014320159031342) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160329) (lf 1116978477548535836) (lf 128105521160329) (lf 128105521160329)) (node (lf 12618104422856248672278) (lf 14966390792) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 15838576688) (lf 8255135803) (lf 8255135803))) (node (node (lf 1171471) (lf 7822203192758487072784) (lf 1171471) (lf 1171471)) (node (lf 101717107859607) (lf 981880382318559276) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232471708) (lf 1062972121162809418) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3490065)) (node (node (lf 5838675991) (lf 900812289282998296) (lf 5838675991) (lf 5838675991)) (node (lf 1026930679425286276) (lf 900815588086579246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 9002677717688710758412) (lf 15503777959) (lf 15503777959)) (lf 3227975)) (node (node (lf 778263) (lf 1008923970718318616) (lf 778263) (lf 778263)) (node (lf 12322920488879339945998) (lf 1008916274136842312) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16443662515) (lf 134150351650836) (lf 16443662515) (lf 16443662515)) (lf 3416479))) (node (node (node (lf 40133852274697) (lf 927820693310210064) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532859376786292748) (lf 92364077367336) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 104576584825608357357895706) (lf 81370236190740) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245789) (lf 111063023042616) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 26939175854089) (lf 7600896307069098344464) (lf 26939175854089) (lf 26939175854089)) (node (lf 8120639513) (lf 954865381221548076) (lf 8120639513) (lf 8120639513)) (node (lf 15101304993) (lf 630578717843881992) (lf 15101304993) (lf 15101304993)) (lf 3408159)) (node (node (lf 1946378259) (lf 123151745122328) (lf 1946378259) (lf 1946378259)) (node (lf 8486430125394151096454) (lf 9150512897748741242926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 7305712370893166362636) (lf 16712016073) (lf 16712016073)) (lf 3162451)) (node (node (lf 2214830097) (lf 819740897712635932) (lf 2214830097) (lf 2214830097)) (node (lf 1843345) (lf 9150593976835685220424) (lf 1843345) (lf 1843345)) (node (lf 139104933028069) (lf 828755793683021866) (lf 139104933028069) (lf 139104933028069)) (lf 878297594512916496)))) (node (node (node (node (lf 1204357) (lf 1008913529384468508) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 9150368772665060474908) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327672045651) (lf 1135043453861691468) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 882803388063301680) (lf 16712130743) (lf 16712130743))) (node (node (lf 5033385995) (lf 756683905188560912) (lf 5033385995) (lf 5033385995)) (node (lf 26941055115281) (lf 9150422822457658785832) (lf 26941055115281) (lf 26941055115281)) (node (lf 51133398294557) (lf 115455096930352) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023663) (lf 127556637229126) (lf 2023663) (lf 2023663))) (node (node (lf 5570256915) (lf 7896134284241535614992) (lf 5570256915) (lf 5570256915)) (node (lf 1126002723126591642) (lf 981897974504865836) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7852597349) (lf 882780298319101960) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 10477894764999764770828) (lf 102259682131992) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 50033081294923) (lf 9298059833138968330294) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792233005) (lf 9002758786880050085908) (lf 68726792233005) (lf 68726792233005)) (lf 3440993))) (node (node (node (lf 1122437) (lf 123151745310764) (lf 1122437) (lf 1122437)) (node (lf 57727649128457) (lf 7600959364060951412764) (lf 57727649128457) (lf 57727649128457)) (node (lf 134704470319253) (lf 9298167937122211463254) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775456441) (lf 13288128560) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 42334217707533) (lf 927820693310373904) (lf 42334217707533) (lf 42334217707533)) (node (lf 169328549183508) (lf 9298113868637915480104) (lf 169328549183508) (lf 169328549183508)) (node (lf 139103322218715) (lf 14966882372) (lf 139103322218715) (lf 139103322218715)) (lf 3350935)) (node (node (lf 5704458261) (lf 837755296490422296) (lf 5704458261) (lf 5704458261)) (node (lf 1630403) (lf 7379517380278345973806) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 129751499767816) (lf 7047274567) (lf 7047274567)) (lf 3440955)) (node (node (lf 121506572181645) (lf 123151745384472) (lf 121506572181645) (lf 121506572181645)) (node (lf 59928551710789) (lf 9150485882748046737466) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040911023) (lf 7748515297854340235284) (lf 16040911023) (lf 16040911023)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 981891933633462330) (lf 11208351879) (lf 11208351879)) (node (lf 58827831894059) (lf 8265096193911231774748) (lf 58827831894059) (lf 58827831894059)) (node (lf 135804116164759) (lf 666609717040283660) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980598971) (lf 1062977062656868400) (lf 16980598971) (lf 16980598971))) (node (node (lf 9731956875) (lf 9297942718657935556624) (lf 9731956875) (lf 9731956875)) (node (lf 1107986675685277862) (lf 837769590141796396) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 778327) (lf 14764728412) (lf 778327) (lf 778327)) (lf 3424537)) (node (node (lf 12282159239) (lf 1008898681950502936) (lf 12282159239) (lf 12282159239)) (node (lf 47834058006599) (lf 8043681231726390607918) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282128667113555558440) (lf 6567806579146423091212) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424585)) (node (node (lf 1319063) (lf 1135026961187029016) (lf 1319063) (lf 1319063)) (node (lf 13893197967) (lf 7896134315027861192776) (lf 13893197967) (lf 13893197967)) (node (lf 16846315699) (lf 801731996492890150) (lf 16846315699) (lf 16846315699)) (lf 3539325))) (node (node (node (lf 79791760605869319544422404) (lf 1116971880478343184) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941189349415) (lf 981877083783659560) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439131) (lf 9932890132) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527069) (lf 129754720993336) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10035172900632860393480) (lf 9150422809263519252496) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16711622839) (lf 109956263641132) (lf 16711622839) (lf 16711622839)) (node (lf 942183) (lf 8707493781512778776584) (lf 942183) (lf 942183)) (lf 3522847)) (node (node (lf 3959644179) (lf 837765192095219736) (lf 3959644179) (lf 3959644179)) (node (lf 57729259987013) (lf 9150539919346505515054) (lf 57729259987013) (lf 57729259987013)) (node (lf 9150634525732254580904) (lf 101164465455116) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3391829)) (node (node (lf 6509830161) (lf 927827290380140572) (lf 6509830161) (lf 6509830161)) (node (lf 102158438020456222141603906) (lf 963883575726948428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513108) (lf 1098971775351783466) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 1135014318145765392)))) (node (node (node (node (lf 1204363) (lf 900812289282998307) (lf 1204363) (lf 1204363)) (node (lf 127005338443943) (lf 819740899189112860) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135158293) (lf 8265123242996786741326) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577781943) (lf 882806686598234160) (lf 16577781943) (lf 16577781943))) (node (node (lf 11476770955) (lf 756683907336044560) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 8043681228427855724584) (lf 1466419) (lf 1466419)) (node (lf 53332555767885) (lf 134155384815664) (lf 53332555767885) (lf 53332555767885)) (node (lf 8658067577) (lf 129755928952906) (lf 8658067577) (lf 8658067577))) (node (node (lf 14161191059) (lf 9150539902853831098384) (lf 14161191059) (lf 14161191059)) (node (lf 2072733) (lf 1008922871206674476) (lf 2072733) (lf 2072733)) (node (lf 7852564549) (lf 1044909887320358920) (lf 7852564549) (lf 7852564549)) (lf 3375413)) (node (node (lf 10478164980977407000588) (lf 1116994970222805016) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99739700883462732043010058) (lf 1116992771199696950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16980484331) (lf 93468420816916) (lf 16980484331) (lf 16980484331)) (lf 3539297))) (node (node (node (lf 13221601413) (lf 138551552344108) (lf 13221601413) (lf 13221601413)) (node (lf 11342766217) (lf 8265042150715703230492) (lf 11342766217) (lf 11342766217)) (node (lf 134704470204565) (lf 9298276029010826690656) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905708437688) (lf 1044946171204288560) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 81000834017453136196747268) (lf 1008885487811002384) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1499191) (lf 9298275998224501112872) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 1062972120760156228) (lf 139103053766813) (lf 139103053766813)) (lf 3326217)) (node (node (lf 954848892909928580) (lf 981870486713761816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 46734412161093) (lf 8264961095818015064110) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 9003056017858387312648) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 270363) (lf 1008919572671741976) (lf 270363) (lf 270363)) (node (lf 59928551710733) (lf 8265069188806141919290) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941737) (lf 108861583835156) (lf 1941737) (lf 1941737)) (lf 3408249))) (node (node (node (lf 13356032135) (lf 702640708586242064) (lf 13356032135) (lf 13356032135)) (node (lf 128655344124075) (lf 8265105201110486532124) (lf 128655344124075) (lf 128655344124075)) (node (lf 1108007568553951382) (lf 1004413776973873164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 108863597101106) (lf 16846119099) (lf 16846119099))) (node (node (lf 11745222795) (lf 7822239221555506102288) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 954863182198259756) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 15838576735) (lf 1827031) (lf 1827031)) (lf 3277083)) (node (node (lf 31337759285257) (lf 100059182366744) (lf 31337759285257) (lf 31337759285257)) (node (lf 98530627489893313900199942) (lf 927837185985052718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016103) (lf 828739301008605196) (lf 16712016103) (lf 16712016103)) (lf 3391821)) (node (node (lf 1269903) (lf 756690502258327580) (lf 1269903) (lf 1269903)) (node (lf 15101190345) (lf 9298086864632337252424) (lf 15101190345) (lf 15101190345)) (node (lf 68727597867093) (lf 990883183661023270) (lf 68727597867093) (lf 68727597867093)) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 6420169578360718196752) (lf 92918464454789) (lf 92918464454789)) (node (lf 91277957943850287122169870) (lf 6862972514117985091624) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029675210) (lf 1062972117538930708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054703836) (lf 111063828348996) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10035244966473436856328) (lf 7822320286348798918672) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 1531963) (lf 981894675969933356) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 81372987424776) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424553)) (node (node (lf 10537361555) (lf 954858784151683096) (lf 10537361555) (lf 10537361555)) (node (lf 1477237857281687560) (lf 8265123225404600696878) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7181262891) (lf 8560172032700990390284) (lf 7181262891) (lf 7181262891)) (lf 3473751)) (node (node (lf 1319057) (lf 1008892084880769052) (lf 1319057) (lf 1319057)) (node (lf 120410953392339) (lf 981901273039798348) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135041812513980628) (lf 9002812842170206535722) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 95660598911000)))) (node (node (node (node (lf 872488965) (lf 95662008287276) (lf 872488965) (lf 872488965)) (node (lf 1035927981531660455) (lf 8043600157037493141532) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 64327135043605) (lf 8265105231896812109908) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621122665) (lf 1062950674377408560) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 11476885643) (lf 8264898028930557345808) (lf 11476885643) (lf 11476885643)) (node (lf 102266796662930) (lf 954855485617045544) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555702301) (lf 1062972119552196658) (lf 53332555702301) (lf 53332555702301)) (node (lf 3187075) (lf 9003002015344788996178) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 9298140877041540218896) (lf 14161240211) (lf 14161240211)) (node (lf 516143) (lf 1117010363385823276) (lf 516143) (lf 516143)) (node (lf 1908965) (lf 97865662087176) (lf 1908965) (lf 1908965)) (lf 3359031)) (node (node (lf 121506572230797) (lf 954873077803057176) (lf 121506572230797) (lf 121506572230797)) (node (lf 129207314800843) (lf 9298113876334496874550) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 9932505108) (lf 7449731119) (lf 7449731119)) (lf 3178857))) (node (node (node (lf 1105927) (lf 954858784151855150) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 954848888547278876) (lf 128104447402121) (lf 128104447402121)) (node (lf 1098995421161226388) (lf 1004400582565707784) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389615731) (lf 990907372917112880) (lf 8389615731) (lf 8389615731))) (node (node (lf 79174300680324) (lf 6862972500923845558288) (lf 79174300680324) (lf 79174300680324)) (node (lf 93696104730989123407757334) (lf 95662612267052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053717661) (lf 13556768842) (lf 139103053717661) (lf 139103053717661)) (lf 3375377)) (node (node (lf 116558702747780) (lf 92361929850904) (lf 116558702747780) (lf 116558702747780)) (node (lf 97926681115943859833552900) (lf 837765193303277614) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 6789068428839538032652) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 221207) (lf 981901273039798296) (lf 221207) (lf 221207)) (node (lf 59929625468941) (lf 9298167921729048674362) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679219) (lf 9002956945263654748180) (lf 7852679219) (lf 7852679219)) (lf 3187075))) (node (node (node (lf 40133852209159) (lf 819734300642705424) (lf 40133852209159) (lf 40133852209159)) (node (lf 59926672416811) (lf 783718697226567720) (lf 59926672416811) (lf 59926672416811)) (node (lf 51133398278219) (lf 990868890211549196) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025499227619420) (lf 127555295051826) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 7600842263877932630150) (lf 9150404794865009737744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772715033) (lf 1116992771199516716) (lf 31339772715033) (lf 31339772715033)) (node (lf 1585320401457348640) (lf 1062970465587028060) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3473693)) (node (node (lf 10330428896601853558792) (lf 113254932512792) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 127008023109831) (lf 1116988373153185838) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 990868890009862156) (lf 16712016101) (lf 16712016101)) (lf 3408207)) (node (node (lf 1826959) (lf 8264898035527627112476) (lf 1826959) (lf 1826959)) (node (lf 1695889) (lf 9298113886230101524552) (lf 1695889) (lf 1695889)) (node (lf 112434676557187077582389332) (lf 8560172046994641551398) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 878294295977984016))) (node (node (node (lf 7379454313395251101828) (lf 702640711807500304) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384971407) (lf 7822203205952626606120) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956382669815962) (lf 1004410480452206634) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 120959433146436) (lf 1007735) (lf 1007735))) (node (node (lf 88520417976457) (lf 9298059812248247402512) (lf 88520417976457) (lf 88520417976457)) (node (lf 11585104751532957909018) (lf 113254932774956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 8707610875103090622472) (lf 1876163) (lf 1876163)) (lf 3391789)) (node (node (lf 14698111123) (lf 1135002771930857496) (lf 14698111123) (lf 14698111123)) (node (lf 13490512009) (lf 9298167915131978907694) (lf 13490512009) (lf 13490512009)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059)) (lf 3473755)) (node (node (lf 417827) (lf 6862972507520915324956) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 981902372551442508) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 8560172049193664806954) (lf 8121147495) (lf 8121147495)) (lf 116561319460888))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 107212853051420) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1867908) (lf 7895990175650529263644) (lf 1867908) (lf 1867908)) (node (lf 8929206034056095482002) (lf 1135026961187029068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 8707908131370195288106) (lf 16712130803) (lf 16712130803))) (node (node (lf 2885787659) (lf 8264843985735028801552) (lf 2885787659) (lf 2885787659)) (node (lf 26941189365801) (lf 9297978760649094119464) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332555816989) (lf 107758515421232) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056439) (lf 9003002007648207601732) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 1008885487811264528) (lf 1204243) (lf 1204243)) (node (lf 16845856947) (lf 138546787221548) (lf 16845856947) (lf 16845856947)) (node (lf 1089999768121016514) (lf 8707628889501600137224) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3408175)) (node (node (lf 1286173) (lf 1116992771199516696) (lf 1286173) (lf 1286173)) (node (lf 15638012041) (lf 900819986133090358) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 9003056020057410568204) (lf 15772246187) (lf 15772246187)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 116553870237740) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 837755297698627612) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510330785941) (lf 9298167936022699835476) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710125199416) (lf 1044942872669356080) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 15944059559941) (lf 837748699420786704) (lf 15944059559941) (lf 15944059559941)) (node (lf 3825623061) (lf 8265069178910537269288) (lf 3825623061) (lf 3825623061)) (node (lf 68725718491165) (lf 1004413780731969604) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260675) (lf 134156257230956) (lf 3260675) (lf 3260675))) (node (node (lf 1946361877) (lf 85764859985944) (lf 1946361877) (lf 1946361877)) (node (lf 614467) (lf 1135030259721961516) (lf 614467) (lf 614467)) (node (lf 2007269) (lf 9002893888271801679880) (lf 2007269) (lf 2007269)) (lf 3326265)) (node (node (lf 121506840682637) (lf 116553870311448) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053962173196812426) (lf 9298276005921082507318) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943823) (lf 97866467393556) (lf 16040943823) (lf 16040943823)) (lf 3244397))) (node (node (node (lf 10134560903) (lf 981891933365026870) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 1134992876326453276) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12618104422856248573974) (lf 990866691188293640) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 16375513136) (lf 16980599027) (lf 16980599027))) (node (node (lf 3154255887) (lf 8043564121643404345360) (lf 3154255887) (lf 3154255887)) (node (lf 135802102669463) (lf 1008901980485435436) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826911) (lf 1099000918181838922) (lf 1826911) (lf 1826911)) (lf 3522833)) (node (node (lf 5838921751) (lf 92364077334552) (lf 5838921751) (lf 5838921751)) (node (lf 8412670170696942895236) (lf 7600959373956556062766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 747674507178983436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260743)) (node (node (lf 778255) (lf 1135024762163740696) (lf 778255) (lf 778255)) (node (lf 12322920488879339913230) (lf 1117002666804346952) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880275) (lf 9003001981259928535060) (lf 16577880275) (lf 16577880275)) (lf 3441021))) (node (node (node (lf 40134926016521) (lf 954842291477086224) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351139264859291660) (lf 927833887449907240) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 104576584825607806998102042) (lf 122605479002132) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599029) (lf 115461069619256) (lf 16980599029) (lf 16980599029))) (node (node (lf 18143082815497) (lf 7822257235954015617040) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279021593) (lf 1008908577555300396) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709958095008) (lf 6567671468958578475016) (lf 123709958095008) (lf 123709958095008)) (lf 3440927)) (node (node (lf 1946378251) (lf 136347495268376) (lf 1946378251) (lf 1946378251)) (node (lf 8486466154191170060422) (lf 9298086850338686091310) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016041) (lf 97865930522636) (lf 16712016041) (lf 16712016041)) (lf 3277139)) (node (node (lf 6509830173) (lf 837755296490553372) (lf 6509830173) (lf 6509830173)) (node (lf 123159128375440) (lf 9298167929425630068808) (lf 123159128375440) (lf 123159128375440)) (node (lf 139104933028053) (lf 11408900138) (lf 139104933028053) (lf 139104933028053)) (lf 878301992559493136)))) (node (node (node (node (lf 1597573) (lf 92361929850915) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 9297942725255005323292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132995624981) (lf 7896161339924160348238) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 945853783786012720) (lf 16577880279) (lf 16577880279))) (node (node (lf 5033517067) (lf 6420223621556246741008) (lf 5033517067) (lf 5033517067)) (node (lf 1369121227842879528) (lf 900812289551695912) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 68725718605901) (lf 778288) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 129755660517446) (lf 2023647) (lf 2023647))) (node (node (lf 10134659219) (lf 8265069165716397735952) (lf 10134659219) (lf 10134659219)) (node (lf 1532061) (lf 1008919572671741996) (lf 1532061) (lf 1532061)) (node (lf 7047258181) (lf 909801896485978120) (lf 7047258181) (lf 7047258181)) (lf 3178801)) (node (node (lf 85837127537679366701088780) (lf 954865381221548056) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 58829174317131) (lf 954863182198439990) (lf 58829174317131) (lf 58829174317131)) (node (lf 13429788191944845590604) (lf 765693303735009300) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3473761))) (node (node (node (lf 13221568645) (lf 123158389325868) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999369) (lf 7822320292945868685340) (lf 57728185999369) (lf 57728185999369)) (node (lf 134705007206597) (lf 9150593986731289870426) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905641238713) (lf 1098987168514752560) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 42334217805837) (lf 954842291477250064) (lf 42334217805837) (lf 42334217805837)) (node (lf 169332575764530) (lf 9150548923247225389096) (lf 169332575764530) (lf 169332575764530)) (node (lf 123709890977949) (lf 990899676537126980) (lf 123709890977949) (lf 123709890977949)) (lf 3178761)) (node (node (lf 1946329093) (lf 900805692213133336) (lf 1946329093) (lf 1946329093)) (node (lf 1663171) (lf 819750794793762862) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 134149546344456) (lf 7047274535) (lf 7047274535)) (lf 3473723)) (node (node (lf 14832345237) (lf 136347495530520) (lf 14832345237) (lf 14832345237)) (node (lf 42336231399437) (lf 9298059835337991585850) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040714415) (lf 107762072190996) (lf 16040714415) (lf 16040714415)) (lf 3277173))) (node (node (node (lf 13355835527) (lf 1008913531397734458) (lf 13355835527) (lf 13355835527)) (node (lf 90068884478223274941366282) (lf 9150539909450900865052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135804116066455) (lf 1004400582834143244) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315739) (lf 1099008059235991600) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731956871) (lf 6863008529720864587792) (lf 9731956871) (lf 9731956871)) (node (lf 1107986675685277846) (lf 900819985864507436) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 778319) (lf 14967079004) (lf 778319) (lf 778319)) (lf 3473689)) (node (node (lf 14429642887) (lf 1116985074618007576) (lf 14429642887) (lf 14429642887)) (node (lf 56630151028807) (lf 8265042160611307880494) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751456828358694338600) (lf 6789167508031340363788) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3457353)) (node (node (lf 1319055) (lf 1117015860944044056) (lf 1319055) (lf 1319055)) (node (lf 16040714439) (lf 8043708267617806041160) (lf 16040714439) (lf 16040714439)) (node (lf 16309182643) (lf 882796790993518630) (lf 16309182643) (lf 16309182643)) (lf 3359103))) (node (node (node (lf 92918464454791) (lf 1134986279256260624) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941189316623) (lf 1008898681950535720) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003542139083) (lf 14966489108) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980549869) (lf 134152767569976) (lf 16980549869) (lf 16980549869))) (node (node (lf 10035244958226898321416) (lf 9297996761853464100880) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 136901614297257) (lf 927851479636181036) (lf 136901614297257) (lf 136901614297257)) (node (lf 942187) (lf 6124985639985762959368) (lf 942187) (lf 942187)) (lf 3162407)) (node (node (lf 6107127827) (lf 900815587817930776) (lf 6107127827) (lf 6107127827)) (node (lf 40136939708425) (lf 9298113871936450363438) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 8707691942095406694412) (lf 1925227) (lf 1925227)) (lf 3424597)) (node (node (lf 10805813393) (lf 954848888547016732) (lf 10805813393) (lf 10805813393)) (node (lf 102157552558725185994768402) (lf 981897974504865868) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 7453286339975785627690) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 2953076760)))) (node (node (node (node (lf 1597579) (lf 900812289283219496) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 7600878299267658596380) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045637) (lf 9150593980134220103758) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577650871) (lf 891813885987192880) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624254603) (lf 7600815242275805528080) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 8265042157312772997160) (lf 3959873587) (lf 3959873587)) (node (lf 68725987057749) (lf 1004410480989077554) (lf 68725987057749) (lf 68725987057749)) (node (lf 8658067553) (lf 134153975529546) (lf 8658067553) (lf 8658067553))) (node (node (lf 12013723795) (lf 9298113855443775946768) (lf 12013723795) (lf 12013723795)) (node (lf 16912957596) (lf 1117009263874179116) (lf 16912957596) (lf 16912957596)) (node (lf 15906709733) (lf 1062924286098276360) (lf 15906709733) (lf 15906709733)) (lf 3391797)) (node (node (lf 10478164982626875768844) (lf 1135009369000722456) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 99740291179273090748661770) (lf 1135007169977614390) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980484325) (lf 9002776801278559600660) (lf 16980484325) (lf 16980484325)) (lf 3162467))) (node (node (node (lf 1220741) (lf 878301994572759086) (lf 1220741) (lf 1220741)) (node (lf 15637749927) (lf 9150485866255372320796) (lf 15637749927) (lf 15637749927)) (node (lf 1098999269653364932) (lf 1004384089891045384) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905708339384) (lf 1062960569982206000) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 86321394720901) (lf 1116971880478507024) (lf 86321394720901) (lf 86321394720901)) (node (lf 93694038668630720082395158) (lf 819750793317302316) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103322218709) (lf 1099000917779185732) (lf 139103322218709) (lf 139103322218709)) (lf 3178765)) (node (node (lf 116558702747794) (lf 1008892084880637976) (lf 116558702747794) (lf 116558702747794)) (node (lf 97926681115943860034904130) (lf 9150404811357684154414) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 6124985642184786214924) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 270359) (lf 1117005965339246616) (lf 270359) (lf 270359)) (node (lf 59929625468997) (lf 9150548933142830039098) (lf 59929625468997) (lf 59929625468997)) (node (lf 15973843176) (lf 111060607123476) (lf 15973843176) (lf 15973843176)) (lf 3424633))) (node (node (node (lf 1122313) (lf 756683904919994384) (lf 1122313) (lf 1122313)) (node (lf 128654538793098) (lf 8265123215508996046876) (lf 128654538793098) (lf 128654538793098)) (node (lf 1108007568553853078) (lf 1004418175020449804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2072701) (lf 111062620389426) (lf 2072701) (lf 2072701))) (node (node (lf 13892706443) (lf 7896026197850478526480) (lf 13892706443) (lf 13892706443)) (node (lf 3825655849) (lf 963870381587218476) (lf 3825655849) (lf 3825655849)) (node (lf 1827023) (lf 15839518828) (lf 1827023) (lf 1827023)) (lf 3375389)) (node (node (lf 84626873552489231146975240) (lf 102258474057752) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 98531217785703672605851654) (lf 954858784151928878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 882782497342357516) (lf 15638257865) (lf 15638257865)) (lf 3457357)) (node (node (lf 1826971) (lf 6420223628153316507676) (lf 1826971) (lf 1826971)) (node (lf 1695945) (lf 8043735289215570313288) (lf 1695945) (lf 1695945)) (node (lf 8389599349) (lf 1044926379994775590) (lf 8389599349) (lf 8389599349)) (lf 3539327))) (node (node (node (lf 110512261111941) (lf 6715317483540607893520) (lf 110512261111941) (lf 110512261111941)) (node (lf 91277957943850287122137102) (lf 7379481348182792060968) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8191345281055680184474) (lf 14966636582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 115461874925636) (lf 1056891) (lf 1056891))) (node (node (lf 79724190736521) (lf 8043681215233716191248) (lf 79724190736521) (lf 79724190736521)) (node (lf 32439015923739) (lf 1008916274136809516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 6272640657369000624136) (lf 1892581) (lf 1892581)) (lf 3162411)) (node (node (lf 10537361547) (lf 981880382318559256) (lf 10537361547) (lf 10537361547)) (node (lf 1477237857281671176) (lf 9150566940944269787182) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040960235) (lf 108861046964236) (lf 16040960235) (lf 16040960235)) (lf 3490135)) (node (node (lf 1843361) (lf 1116978477548273692) (lf 1843361) (lf 1843361)) (node (lf 133605092925651) (lf 1008922871206674508) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135043461982748884) (lf 101166478721066) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 95662008287256)))) (node (node (node (node (lf 1409359877) (lf 107214597963820) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583082487942) (lf 8264961085922410414108) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12544308438262509879316) (lf 8265123246295321624660) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 66528306077753) (lf 1098979471933243440) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624369291) (lf 9150341744470226436112) (lf 13624369291) (lf 13624369291)) (node (lf 133053390700723) (lf 981877083783921704) (lf 133053390700723) (lf 133053390700723)) (node (lf 68725987057693) (lf 14966784056) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195139) (lf 129757136912476) (lf 3195139) (lf 3195139))) (node (node (lf 14161436819) (lf 9150593946049359642640) (lf 14161436819) (lf 14161436819)) (node (lf 1515681) (lf 1008926169741606956) (lf 1515681) (lf 1515681)) (node (lf 16443613413) (lf 8707664918298619166728) (lf 16443613413) (lf 16443613413)) (lf 3408183)) (node (node (lf 14832345243) (lf 1008916274136809496) (lf 14832345243) (lf 14832345243)) (node (lf 120410416439435) (lf 8265105215404137693238) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958123) (lf 990873288056373268) (lf 1958123) (lf 1958123)) (lf 3211625))) (node (node (node (lf 2617319431) (lf 981891932828155950) (lf 2617319431) (lf 2617319431)) (node (lf 12416524425) (lf 963856087936237596) (lf 12416524425) (lf 12416524425)) (node (lf 9003002017000365523092) (lf 882780300131205128) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615723) (lf 1098993765584617520) (lf 8389615723) (lf 8389615723))) (node (node (lf 85771571798154) (lf 7379481334988652527632) (lf 85771571798154) (lf 85771571798154)) (node (lf 101717107957927) (lf 927837185984806956) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135030266232520916) (lf 14966931530) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 3408145)) (node (node (lf 1237015) (lf 783718697226534936) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 7822257252446690033710) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911015) (lf 81373255860236) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 221199) (lf 1008922871206674456) (lf 221199) (lf 221199)) (node (lf 12249052438445024641036) (lf 954873077803089992) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577896691) (lf 120956211920916) (lf 16577896691) (lf 16577896691)) (lf 3219847))) (node (node (node (lf 13745036271621) (lf 837748699420622864) (lf 13745036271621) (lf 13745036271621)) (node (lf 59926403964941) (lf 819747494782402600) (lf 59926403964941) (lf 59926403964941)) (node (lf 67626072629275) (lf 1062926485121916940) (lf 67626072629275) (lf 67626072629275)) (node (lf 14020102025499227553884) (lf 134152364916786) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1187857) (lf 9297978747454954586128) (lf 1187857) (lf 1187857)) (node (lf 66524279136281) (lf 1135007169977434156) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695200) (lf 1099008059235991647) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3490077)) (node (node (lf 10330428900450345598984) (lf 116553870049304) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 118211393151111) (lf 1135002771931103278) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241481) (lf 1044912086343614476) (lf 15638241481) (lf 15638241481)) (lf 3440975)) (node (node (lf 999887088542466190) (lf 9150341751067296202780) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1843401) (lf 8043744296414825070664) (lf 1843401) (lf 1843401)) (node (lf 139104933028083) (lf 8560181054193896308774) (lf 139104933028083) (lf 139104933028083)) (lf 79167790276624))) (node (node (node (lf 900812293645844612) (lf 7600761199080276983824) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 96218677297294) (lf 8043564134837543878696) (lf 96218677297294) (lf 96218677297294)) (node (lf 1810525) (lf 14966669354) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 127556503011396) (lf 1007727) (lf 1007727))) (node (node (lf 9731940489) (lf 927820693310636048) (lf 9731940489) (lf 9731940489)) (node (lf 11585104751532957843482) (lf 116553870311468) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1925351) (lf 9002758780282980319240) (lf 1925351) (lf 1925351)) (lf 3440941)) (node (node (lf 12550627467) (lf 900819985864507416) (lf 12550627467) (lf 12550627467)) (node (lf 128106595147913) (lf 9298276001523035996206) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819)) (lf 3490139)) (node (node (lf 15369314437) (lf 7379481341585722294300) (lf 15369314437) (lf 15369314437)) (node (lf 8929206034056162730178) (lf 1008923970718318668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8121147479) (lf 8707773023381373927466) (lf 8121147479) (lf 8121147479)) (lf 136352529055768))))) (node (node (node (node (node (lf 1106053) (lf 878297595318222876) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 8043564128240474112028) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 1117015860944044108) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 9003074050948594499626) (lf 16712130791) (lf 16712130791))) (node (node (lf 5033271307) (lf 9150287701274697891856) (lf 5033271307) (lf 5033271307)) (node (lf 26941189365777) (lf 7379535391378320605224) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133398294605) (lf 122608700391472) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056431) (lf 8707908145663846449220) (lf 2056431) (lf 2056431))) (node (node (lf 1812111379) (lf 1116971880478769168) (lf 1812111379) (lf 1812111379)) (node (lf 12550758555) (lf 954876376337989676) (lf 12550758555) (lf 12550758555)) (node (lf 1876069) (lf 801715503818473480) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 51129237069837) (lf 1135007169977434136) (lf 51129237069837) (lf 51129237069837)) (node (lf 1044945627757707400) (lf 8265042165009354391606) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 9003074034455920082956) (lf 1941613) (lf 1941613)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 117660831105068) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 8264979100320919928860) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704470319301) (lf 9298276022413756923988) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775554793) (lf 1062957271447273520) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 24740957921293) (lf 900799095143497744) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852154901) (lf 9150512894450206359592) (lf 7852154901) (lf 7852154901)) (node (lf 105181121531399715726983244) (lf 1004418178778546244) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3285391) (lf 8707908158857985982556) (lf 3285391) (lf 3285391))) (node (node (lf 46731190542357) (lf 783712100156669976) (lf 46731190542357) (lf 46731190542357)) (node (lf 680003) (lf 1135043453861691436) (lf 680003) (lf 680003)) (node (lf 1876165) (lf 108860778528776) (lf 1876165) (lf 1876165)) (lf 3359035)) (node (node (lf 14832378013) (lf 117653516156952) (lf 14832378013) (lf 14832378013)) (node (lf 8634058124478159274122) (lf 900822185156345914) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 101165002326036) (lf 16040943791) (lf 16040943791)) (lf 3342701))) (node (node (node (lf 11208302727) (lf 1008913531129298998) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 7896134290838605381660) (lf 1400875) (lf 1400875)) (node (lf 135804116164807) (lf 1062924286098661384) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 1062970465587003440) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301739535) (lf 8264925050528321617936) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 1116988373152940076) (lf 135801968418983) (lf 135801968418983)) (node (lf 794719) (lf 14093639762) (lf 794719) (lf 794719)) (lf 3375385)) (node (node (lf 12282159251) (lf 954855485616750616) (lf 12282159251) (lf 12282159251)) (node (lf 1026937276495052932) (lf 7822320302841473335342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 6567788564747913576460) (lf 1908841) (lf 1908841)) (lf 3293511)) (node (node (lf 86441664369572614215221262) (lf 1008926169741606936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893198023) (lf 1135017065582264392) (lf 13893198023) (lf 13893198023)) (node (lf 16577880243) (lf 9003074038853966594068) (lf 16577880243) (lf 16577880243)) (lf 3473789))) (node (node (node (lf 40134926082057) (lf 981863889643962384) (lf 40134926082057) (lf 40134926082057)) (node (lf 1351139265060642828) (lf 954855485616783400) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 121510733439179) (lf 882786897200971796) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067180253) (lf 120958627840056) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 26939175837705) (lf 8043618164838932889616) (lf 26939175837705) (lf 26939175837705)) (node (lf 11511308765289750265880) (lf 1116994970222805036) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843877) (lf 6789032397843495747592) (lf 843877) (lf 843877)) (lf 3473695)) (node (node (lf 3959660571) (lf 138546786959384) (lf 3959660571) (lf 3959660571)) (node (lf 8486466157489704943750) (lf 8043735274921919152174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638012073) (lf 8560090967907697573900) (lf 15638012073) (lf 15638012073)) (lf 3293523)) (node (node (lf 2214797329) (lf 900805692213264412) (lf 2214797329) (lf 2214797329)) (node (lf 1728595) (lf 9298276015816687157320) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 990885382684278826) (lf 136905641205973) (lf 136905641205973)) (lf 878304191582781456)))) (node (node (node (node (lf 1138823) (lf 92363473387560) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 6863008536317934354460) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 11945787440) (lf 16577880247) (lf 16577880247))) (node (node (lf 9597722763) (lf 6862945479326081286160) (lf 9597722763) (lf 9597722763)) (node (lf 11215841098488869093392) (lf 7600959370658021179432) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51133398229021) (lf 1826864) (lf 51133398229021) (lf 51133398229021)) (node (lf 1958111) (lf 120959835799626) (lf 1958111) (lf 1958111))) (node (node (lf 10403094675) (lf 9150512881256066826256) (lf 10403094675) (lf 10403094675)) (node (lf 2072763) (lf 1117005965339246636) (lf 2072763) (lf 2072763)) (node (lf 7852630117) (lf 9127198728) (lf 7852630117) (lf 7852630117)) (lf 3211569)) (node (node (lf 10478164982626875818004) (lf 981886979388424216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 43435877294091) (lf 981884780365316150) (lf 43435877294091) (lf 43435877294091)) (node (lf 13429788191944845590572) (lf 6789167512429386874900) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3490145))) (node (node (node (lf 10000375941) (lf 136352529055788) (lf 10000375941) (lf 10000375941)) (node (lf 10920724719606218145800) (lf 7896107269240841109532) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 121510330671253) (lf 9298167939321234718810) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905708437736) (lf 13556596784) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 80999653353768227677749252) (lf 963849490866208784) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387172460663029780) (lf 9150593959243499175976) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 139103053766869) (lf 1044942872669577284) (lf 139103053766869) (lf 139103053766869)) (lf 3211529)) (node (node (lf 5704491029) (lf 85767007469592) (lf 5704491029) (lf 5704491029)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 8707854069482969071624) (lf 7986798663) (lf 7986798663)) (lf 3506491)) (node (node (lf 14832345229) (lf 138546787221528) (lf 14832345229) (lf 14832345229)) (node (lf 59929625469003) (lf 981886979388571706) (lf 59929625469003) (lf 59929625469003)) (node (lf 1958125) (lf 8117450179329202356244) (lf 1958125) (lf 1958125)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 1135026965952036954) (lf 11208417415) (lf 11208417415)) (node (lf 90068884532266470469812234) (lf 9298113862040845713436) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1108007568553951430) (lf 882782499154460684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315707) (lf 101167015591986) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745239183) (lf 7379517363785671557136) (lf 11745239183) (lf 11745239183)) (node (lf 1107986675685179542) (lf 100060658843692) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1843423) (lf 15570108511) (lf 1843423) (lf 1843423)) (lf 3490073)) (node (node (lf 14429905047) (lf 1134999473395925016) (lf 14429905047) (lf 14429905047)) (node (lf 47834057990151) (lf 9150485876150976970798) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196222757367775272) (lf 8560054939110678544396) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3162443)) (node (node (lf 1826977) (lf 1135030259721961496) (lf 1826977) (lf 1826977)) (node (lf 13893165199) (lf 8265069196502723313736) (lf 13893165199) (lf 13893165199)) (node (lf 9224480056519836713138) (lf 891803990382477350) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))) (node (node (node (lf 110510650499207) (lf 6198808649475800924176) (lf 110510650499207) (lf 110510650499207)) (node (lf 91276186993368266130636814) (lf 1116985074618040360) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510733373595) (lf 990873288258060308) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980549853) (lf 108864805060676) (lf 16980549853) (lf 16980549853))) (node (node (lf 10035244966473436872716) (lf 900799095412162576) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16711622825) (lf 954873077803057196) (lf 16711622825) (lf 16711622825)) (node (lf 942147) (lf 666607514862911496) (lf 942147) (lf 942147)) (lf 3211559)) (node (node (lf 6107389979) (lf 95662612267032) (lf 6107389979) (lf 6107389979)) (node (lf 57729259986953) (lf 8265105211006091182126) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315742795) (lf 107761535320076) (lf 7315742795) (lf 7315742795)) (lf 3359063)) (node (node (lf 1319069) (lf 963856087935975452) (lf 1319069) (lf 1319069)) (node (lf 102158438002440724053245970) (lf 1008919572671742028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863572) (lf 97867943788586) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 4496654360)))) (node (node (node (node (lf 1597587) (lf 1116999921246863400) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 7822239228152575868956) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995510293) (lf 9298167932724164952142) (lf 51132995510293) (lf 51132995510293)) (node (lf 9150697582724241866934) (lf 12348489776) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11476787339) (lf 7822176171160722800656) (lf 11476787339) (lf 11476787339)) (node (lf 7717969971) (lf 9150485872852442087464) (lf 7717969971) (lf 7717969971)) (node (lf 53332555767837) (lf 1004418177570586674) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658034785) (lf 8707908148962381332554) (lf 8658034785) (lf 8658034785))) (node (node (lf 14161207443) (lf 9298122862643030704144) (lf 14161207443) (lf 14161207443)) (node (lf 516155) (lf 1135023662652096556) (lf 516155) (lf 516155)) (node (lf 16443580645) (lf 1098953083654111240) (lf 16443580645) (lf 16443580645)) (lf 3424565)) (node (node (lf 10537361557) (lf 109956263641112) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233316286277107722) (lf 8265069186607118663734) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817700) (lf 828743699055116308) (lf 138554371817700) (lf 138554371817700)) (lf 3309923))) (node (node (node (lf 13221666949) (lf 107214061273134) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335497) (lf 9298059818845317169180) (lf 101716168335497) (lf 101716168335497)) (node (lf 990909030104334484) (lf 74773166424072) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905574121656) (lf 1098989367538040880) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 702640716170477700) (lf 1134986279256424464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407855654) (lf 837765192095219756) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709890928797) (lf 13288333382) (lf 123709890928797) (lf 123709890928797)) (lf 3244301)) (node (node (lf 116558232961156) (lf 1116978477548142616) (lf 116558232961156) (lf 116558232961156)) (node (lf 97926681079912863791333380) (lf 9297978763947629002798) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 6272559594774731063308) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 270351) (lf 1135020364117164056) (lf 270351) (lf 270351)) (node (lf 51132458639373) (lf 8265123232001670463546) (lf 51132458639373) (lf 51132458639373)) (node (lf 1990771) (lf 115458653700116) (lf 1990771) (lf 1990771)) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 79167790186512) (lf 13745036271623) (lf 13745036271623)) (node (lf 128655344099466) (lf 9298167905236374257692) (lf 128655344099466) (lf 128655344099466)) (node (lf 9076798001593970114710) (lf 9396019212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 115460666966066) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11745222791) (lf 8043600150440423374864) (lf 11745222791) (lf 11745222791)) (node (lf 3825655833) (lf 981884780365135916) (lf 3825655833) (lf 3825655833)) (node (lf 1843297) (lf 16375513183) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 10330320810210796666888) (lf 109955994976280) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 98531217821732469624815622) (lf 981880382318805038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257833) (lf 909804095509233676) (lf 15638257833) (lf 15638257833)) (lf 3539277)) (node (node (lf 1237135) (lf 7379454319987958022172) (lf 1237135) (lf 1237135)) (node (lf 1843407) (lf 8265096218100487585864) (lf 1843407) (lf 1843407)) (node (lf 8121131093) (lf 1098969576328527910) (lf 8121131093) (lf 8121131093)) (lf 107212047581200))) (node (node (node (lf 110512261177481) (lf 6862891436130552741904) (lf 110512261177481) (lf 110512261177481)) (node (lf 91277957943849737030778894) (lf 783718699239850024) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 9224371956933029675162) (lf 1099000915765919782) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 8117513256112264724548) (lf 1056887) (lf 1056887))) (node (node (lf 9731956877) (lf 8265042144118633463824) (lf 9731956877) (lf 9731956877)) (node (lf 11584834533905444192282) (lf 1117002666804314156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925349) (lf 6567788562548890320904) (lf 1925349) (lf 1925349)) (lf 3195179)) (node (node (lf 12550643867) (lf 1008901980485435416) (lf 12550643867) (lf 12550643867)) (node (lf 13490512069) (lf 9298140893534214635566) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 111060070252556) (lf 16846266603) (lf 16846266603)) (lf 3359067)) (node (node (lf 319523) (lf 1134992876326191132) (lf 319523) (lf 319523)) (node (lf 133605361361107) (lf 1117009263874179148) (lf 133605361361107) (lf 133605361361107)) (node (lf 2023543) (lf 8707691958588081111082) (lf 2023543) (lf 2023543)) (lf 107214061027352)))) (node (node (node (node (lf 4630585349) (lf 109955994976291) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981128999046) (lf 9150404801462079504412) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12544308438262509764628) (lf 9150566961834990714964) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 13872528070710259515448) (lf 909834881834975280) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 13624500363) (lf 9297915697060171284496) (lf 13624500363) (lf 13624500363)) (node (lf 133053122240658) (lf 1008898681950797864) (lf 133053122240658) (lf 133053122240658)) (node (lf 68725718556749) (lf 891820484734795844) (lf 68725718556749) (lf 68725718556749)) (node (lf 3219847) (lf 134155183489116) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 9298167898639304491024) (lf 1220629) (lf 1220629)) (node (lf 1507488) (lf 1117012562409111596) (lf 1507488) (lf 1507488)) (node (lf 15906676933) (lf 101164197019656) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 10805813397) (lf 1117002666804314136) (lf 10805813397) (lf 10805813397)) (node (lf 1053962173398212802) (lf 8265123229802647207990) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1958119) (lf 1044916484390125588) (lf 1958119) (lf 1958119)) (lf 3309929))) (node (node (node (lf 4764803079) (lf 1008913530592428078) (lf 4764803079) (lf 4764803079)) (node (lf 15637881001) (lf 981870486714155036) (lf 15637881001) (lf 15637881001)) (node (lf 1098999269653250196) (lf 1004410478170505224) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615707) (lf 14764703792) (lf 8389615707) (lf 8389615707))) (node (node (lf 85771370446980) (lf 783705505100316688) (lf 85771370446980) (lf 85771370446980)) (node (lf 101717107957911) (lf 954858784151683116) (lf 101717107957911) (lf 101717107957911)) (node (lf 9298167940976811344028) (lf 990902975072010314) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3440913)) (node (node (lf 1677910035) (lf 819747494782369816) (lf 1677910035) (lf 1677910035)) (node (lf 1026937276696404162) (lf 8264979110216524578862) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 8559955859918876213260) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 778267) (lf 1117009263874179096) (lf 778267) (lf 778267)) (node (lf 12249124504285601103884) (lf 963880277192048712) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846332147) (lf 127553281785876) (lf 16846332147) (lf 16846332147)) (lf 3375485))) (node (node (node (lf 40133852209157) (lf 900799095143333904) (lf 40133852209157) (lf 40133852209157)) (node (lf 59926672416781) (lf 837761893560320040) (lf 59926672416781) (lf 59926672416781)) (node (lf 104576584825608357357961290) (lf 1062972117002059788) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020102025498824900700) (lf 107764488110136) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 9346855575561) (lf 7379535378184181071888) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825541145) (lf 900822184887795756) (lf 3825541145) (lf 3825541145)) (node (lf 12987084341976450695200) (lf 1099008066416705644) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3522845)) (node (node (lf 10330428900450345582600) (lf 117653515894808) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8486466157489772093634) (lf 7822347324439237607470) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638241449) (lf 1062926485121531916) (lf 15638241449) (lf 15638241449)) (lf 3457359)) (node (node (lf 1318945) (lf 9297915703657241051164) (lf 1318945) (lf 1318945)) (node (lf 15101141137) (lf 8265105225299742343240) (lf 15101141137) (lf 15101141137)) (node (lf 136905641320661) (lf 127554489745446) (lf 136905641320661) (lf 136905641320661)) (lf 79169333854224))) (node (node (node (lf 900812294115631238) (lf 7822122127965194256400) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 130853629149350) (lf 8264925063722461151272) (lf 130853629149350) (lf 130853629149350)) (node (lf 53332555817045) (lf 1098971775352168490) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007711) (lf 129755526299716) (lf 1007711) (lf 1007711))) (node (node (lf 10805715085) (lf 954842291477512208) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124557991190806554) (lf 117653516156972) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990887) (lf 765686706665242632) (lf 1990887) (lf 1990887)) (lf 3457325)) (node (node (lf 14698111115) (lf 100060658843672) (lf 14698111115) (lf 14698111115)) (node (lf 15638012101) (lf 837769591349788726) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787)) (lf 3178845)) (node (node (lf 1376388) (lf 783712102170083356) (lf 1376388) (lf 1376388)) (node (lf 8043744303020015894674) (lf 1135024762163740748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147447) (lf 127554758180906) (lf 8121147447) (lf 8121147447)) (lf 138551552344088))))) (node (node (node (node (node (lf 1138821) (lf 878301993364799516) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 8264925057125391384604) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132995625029) (lf 1135030259721961548) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 828760191729549360) (lf 16712130775) (lf 16712130775))) (node (node (lf 2885902347) (lf 9297861653864642740240) (lf 2885902347) (lf 2885902347)) (node (lf 26941189333009) (lf 8264979106917989695528) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718605909) (lf 111057050353712) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 8707773038774536716358) (lf 2056415) (lf 2056415))) (node (node (lf 5570207763) (lf 1134986279256686608) (lf 5570207763) (lf 5570207763)) (node (lf 16845856939) (lf 963883575726948396) (lf 16845856939) (lf 16845856939)) (node (lf 7315726437) (lf 828737101985349640) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 51129237020685) (lf 900822184887795736) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 9150485880549023481910) (lf 1663051) (lf 1663051)) (node (lf 68726792429645) (lf 747678905225494548) (lf 68726792429645) (lf 68726792429645)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 123151745122339) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 900805692481929244) (lf 57727112241161) (lf 57727112241161)) (node (lf 117112149942421) (lf 8265123247394833252438) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775554745) (lf 1098986069003108400) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 42333143965709) (lf 79169937834000) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852204053) (lf 9150539916047970631720) (lf 7852204053) (lf 7852204053)) (node (lf 123709890978005) (lf 13154115652) (lf 123709890978005) (lf 123709890978005)) (lf 3293443)) (node (node (lf 1677893637) (lf 819740897712504856) (lf 1677893637) (lf 1677893637)) (node (lf 1614019) (lf 6863008546213539004462) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 127552476479496) (lf 7449944167) (lf 7449944167)) (lf 3391803)) (node (node (lf 10537312397) (lf 119852807847960) (lf 10537312397) (lf 10537312397)) (node (lf 51132458688581) (lf 8265042167208377647162) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040911055) (lf 9002839851673342902292) (lf 16040911055) (lf 16040911055)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 1135014320695902262) (lf 13355786375) (lf 13355786375)) (node (lf 32438747504683) (lf 8265069172313467502620) (lf 32438747504683) (lf 32438747504683)) (node (lf 118211661586583) (lf 1099000913752653832) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 1098999263142838320) (lf 16980599003) (lf 16980599003))) (node (node (lf 5301985295) (lf 9150368766067990708240) (lf 5301985295) (lf 5301985295)) (node (lf 828762948696850582) (lf 1135002771930857516) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 778331) (lf 14966997074) (lf 778331) (lf 778331)) (lf 3408153)) (node (node (lf 14429642899) (lf 981877083783626776) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 7896107279136445759534) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 91268860657676) (lf 66527500509225) (lf 66527500509225)) (lf 3342663)) (node (node (lf 1319067) (lf 1117012562409111576) (lf 1319067) (lf 1319067)) (node (lf 16040714443) (lf 7822347338732888768584) (lf 16040714443) (lf 16040714443)) (node (lf 16846315731) (lf 93469628776486) (lf 16846315731) (lf 16846315731)) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 1008885487810838544) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1433647) (lf 963862685005742120) (lf 1433647) (lf 1433647)) (node (lf 138003542139091) (lf 1004410478975811604) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980599021) (lf 127555697705016) (lf 16980599021) (lf 16980599021))) (node (node (lf 82208726765350394861289480) (lf 8264979093723850162192) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12416639145) (lf 1135009369000722476) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 76974940848136) (lf 942181) (lf 942181)) (lf 3490079)) (node (node (lf 6107144219) (lf 819750793317302296) (lf 6107144219) (lf 6107144219)) (node (lf 1646665) (lf 8265096203806836424750) (lf 1646665) (lf 1646665)) (node (lf 136904835670185) (lf 8707664920497642422284) (lf 136904835670185) (lf 136904835670185)) (lf 3342675)) (node (node (lf 6509830169) (lf 85767007600668) (lf 6509830169) (lf 6509830169)) (node (lf 50033618214931) (lf 954876376337989708) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104664461525) (lf 1044928579018031146) (lf 139104664461525) (lf 139104664461525)) (lf 1008913528579162128)))) (node (node (node (node (lf 1204359) (lf 878297596123529256) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 7379517370382741323804) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734814781461) (lf 8265105228598277226574) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 1062947375842476080) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403029131) (lf 7379454313390888255504) (lf 10403029131) (lf 10403029131)) (node (lf 1369121227708629008) (lf 7822320299542938452008) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 68725718605853) (lf 127550328660016) (lf 68725718605853) (lf 68725718605853)) (node (lf 137455464202462) (lf 127556905664586) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12013707411) (lf 9298086833846011674640) (lf 12013707411) (lf 12013707411)) (node (lf 16980074653) (lf 1135020364117164076) (lf 16980074653) (lf 16980074653)) (node (lf 7315693637) (lf 990866690986606600) (lf 7315693637) (lf 7315693637)) (lf 3326257)) (node (node (lf 10478164982626875817996) (lf 1008908577555300376) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 99740291233317385855918146) (lf 1008906378532192310) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429720636300764741676) (lf 7231889370199221420052) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3514795))) (node (node (node (lf 1155205) (lf 138546786959395) (lf 1155205) (lf 1155205)) (node (lf 12416524455) (lf 8043681221830785957916) (lf 12416524455) (lf 12416524455)) (node (lf 134705007206549) (lf 9298276025712291807322) (lf 134705007206549) (lf 134705007206549)) (node (lf 1121531563521933496) (lf 990902974870536240) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 81000834017446539126980612) (lf 981863889644126224) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169332575764500) (lf 9298167911833444024360) (lf 169332575764500) (lf 169332575764500)) (node (lf 121510733455517) (lf 1062957271447494724) (lf 121510733455517) (lf 121510733455517)) (lf 3293449)) (node (node (lf 85771907383428) (lf 954848888546885656) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 8043600166933097791534) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 8707908112678497615880) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 954876376337989656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 51132458688525) (lf 1008908577555447866) (lf 51132458688525) (lf 51132458688525)) (node (lf 1958121) (lf 9002893894868871446548) (lf 1958121) (lf 1958121)) (lf 3375481))) (node (node (node (lf 13355901063) (lf 1135030264486920288) (lf 13355901063) (lf 13355901063)) (node (lf 102266259726474) (lf 8043744272225569259548) (lf 102266259726474) (lf 102266259726474)) (node (lf 999917328870719638) (lf 1004410478438940684) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250203) (lf 107764085456946) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892722831) (lf 819734302119346192) (lf 13892722831) (lf 13892722831)) (node (lf 1107986125593821334) (lf 927841584031383596) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827035) (lf 15571083368) (lf 1827035) (lf 1827035)) (lf 3244315)) (node (node (lf 963870385950048390) (lf 95660598984728) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821735768226848834) (lf 9298059828740921819182) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282196222757233557544) (lf 801717702841729036) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3244363)) (node (node (lf 1269911) (lf 1135043453861691416) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 9150512912042392404040) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 11140464678) (lf 2007157) (lf 2007157)) (lf 3408255))) (node (node (node (lf 110512261111943) (lf 702640709660016656) (lf 110512261111943) (lf 110512261111943)) (node (lf 91277957943850287122169894) (lf 1134999473395957800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 138003407855819) (lf 1062930883168428052) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980484317) (lf 8560181070686570725444) (lf 16980484317) (lf 16980484317))) (node (node (lf 10035244966473436872712) (lf 7600959357463881646096) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 136351858475176) (lf 963880277192015916) (lf 136351858475176) (lf 136351858475176)) (node (lf 942115) (lf 7231790284410349322248) (lf 942115) (lf 942115)) (lf 3309863)) (node (node (lf 85232590957988797898440714) (lf 927837185984806936) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 57729259970569) (lf 9150548926545760272430) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742763) (lf 8117450174931155845132) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 15100813469) (lf 981870486713892892) (lf 15100813469) (lf 15100813469)) (node (lf 102158438020455122562727954) (lf 1117005965339246668) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498644) (lf 8707664936990316838954) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 13086588952)))) (node (node (node (node (lf 873778601320824964) (lf 95660598984739) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 819750800968704134) (lf 7896026204447548293148) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 64327672045589) (lf 8043744303011894837332) (lf 64327672045589) (lf 64327672045589)) (node (lf 2039929) (lf 1044936275599491120) (lf 2039929) (lf 2039929))) (node (node (lf 13624270987) (lf 8043537100045640073232) (lf 13624270987) (lf 13624270987)) (node (lf 133603213631667) (lf 9298059825442386935848) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057741) (lf 14966734898) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 134154512400466) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 8265123208911926280208) (lf 12013756563) (lf 12013756563)) (node (lf 516151) (lf 1008923970718318636) (lf 516151) (lf 516151)) (node (lf 15638241477) (lf 7748434226463977652232) (lf 15638241477) (lf 15638241477)) (lf 3506485)) (node (node (lf 10537361549) (lf 927851479636181016) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385788735498) (lf 9298086854736732602422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 882786895388868628) (lf 1957999) (lf 1957999)) (lf 3342691))) (node (node (node (lf 1613957) (lf 954858784151683107) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 927827290380402716) (lf 128105521160359) (lf 128105521160359)) (node (lf 1098999269653364884) (lf 122604673695752) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056315) (lf 14093533232) (lf 2056315) (lf 2056315))) (node (node (lf 702640716170477700) (lf 6715398548333900709904) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93696104730989123407855638) (lf 900815587817930796) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218653) (lf 14966898758) (lf 139103322218653) (lf 139103322218653)) (lf 3326221)) (node (node (lf 954848892909928580) (lf 1134992876326060056) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681115941660810297348) (lf 7379535394676855488558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 666609713886167052) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 778273) (lf 963886874261880856) (lf 778273) (lf 778273)) (node (lf 59928551661581) (lf 9150593969139103825978) (lf 59928551661581) (lf 59928551661581)) (node (lf 7852679251) (lf 8117513229723985657876) (lf 7852679251) (lf 7852679251)) (lf 3506553))) (node (node (node (lf 40133315338247) (lf 783705503086870544) (lf 40133315338247) (lf 40133315338247)) (node (lf 26941055131661) (lf 9298275991627431346204) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794139) (lf 14966423564) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619436) (lf 120958225186866) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 13892968591) (lf 8264961079325340647440) (lf 13892968591) (lf 13892968591)) (node (lf 8120639543) (lf 1008906378532012076) (lf 8120639543) (lf 8120639543)) (node (lf 1585337444088922204) (lf 16376389748) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3440925)) (node (node (lf 10330428900450345598996) (lf 5100634136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 127008023060679) (lf 1008901980485681198) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 9395634188) (lf 136904835915977) (lf 136904835915977)) (lf 3359055)) (node (node (lf 1826967) (lf 756690504405811228) (lf 1826967) (lf 1826967)) (node (lf 15101190289) (lf 9150539933640156676168) (lf 15101190289) (lf 15101190289)) (node (lf 8389566549) (lf 101166210285606) (lf 8389566549) (lf 8389566549)) (lf 878287698908119056))) (node (node (node (lf 900799099506311300) (lf 7379400270195359711248) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 131403384971431) (lf 7600842277067709333544) (lf 131403384971431) (lf 131403384971431)) (node (lf 9224371956933029609626) (lf 882798991828877354) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 9002956971651933814852) (lf 1056863) (lf 1056863))) (node (node (lf 9731956873) (lf 9150485859658302554128) (lf 9731956873) (lf 9731956873)) (node (lf 11585104751532957909034) (lf 1135017065582231596) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 91268592222216) (lf 1990885) (lf 1990885)) (lf 3326251)) (node (node (lf 14698127515) (lf 1116988373152940056) (lf 14698127515) (lf 14698127515)) (node (lf 15638012103) (lf 9150593962542034059310) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 120955675049996) (lf 15906726091) (lf 15906726091)) (lf 3391835)) (node (node (lf 352291) (lf 6715398554930970476572) (lf 352291) (lf 352291)) (node (lf 133605361377491) (lf 1135023662652096588) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 107763548586026) (lf 8121147507) (lf 8121147507)) (lf 13086851096)))) (node (node (node (node (lf 1409392645) (lf 109955995164716) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 9297978754052024352796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330785989) (lf 9298140914424935563348) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872496543863466164280) (lf 13153894448) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1155085) (lf 783705503087034384) (lf 1155085) (lf 1155085)) (node (lf 133053390676114) (lf 1116985074618302504) (lf 133053390676114) (lf 133053390676114)) (node (lf 51132995575837) (lf 1004411581708681284) (lf 51132995575837) (lf 51132995575837)) (node (lf 3227907) (lf 129757942218856) (lf 3227907) (lf 3227907))) (node (node (lf 1677893651) (lf 9298275985030361579536) (lf 1677893651) (lf 1677893651)) (node (lf 565315) (lf 1135026961187029036) (lf 565315) (lf 565315)) (node (lf 1941733) (lf 107761266884616) (lf 1941733) (lf 1941733)) (lf 3506487)) (node (node (lf 121506840682645) (lf 1135017065582231576) (lf 121506840682645) (lf 121506840682645)) (node (lf 981897982089117834) (lf 9298140897932261146678) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1958095) (lf 1062930883168043028) (lf 1958095) (lf 1958095)) (lf 3342697))) (node (node (node (lf 4765048839) (lf 1116999921649516590) (lf 4765048839) (lf 4765048839)) (node (lf 15637749897) (lf 1008892084881031196) (lf 15637749897) (lf 15637749897)) (node (lf 1761367) (lf 9127583752) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 15570108464) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771571798148) (lf 7600842263873569800208) (lf 85771571798148) (lf 85771571798148)) (node (lf 135802102669491) (lf 963865983540641836) (lf 135802102669491) (lf 135802102669491)) (node (lf 1135030266232520860) (lf 1062960569982378058) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3457297)) (node (node (lf 3691192343) (lf 837761893560287256) (lf 3691192343) (lf 3691192343)) (node (lf 954873085387358340) (lf 9150422825756193669166) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 8707529812508821061644) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 188431) (lf 1135023662652096536) (lf 188431) (lf 188431)) (node (lf 1695823) (lf 981894675969966152) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 129752305074196) (lf 16443662547) (lf 16443662547)) (lf 3391869))) (node (node (node (lf 22541666230281) (lf 79169937670160) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351139265060642858) (lf 900812289283031080) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 104576584825608357357961242) (lf 1099000914021089292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245805) (lf 108863999754296) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 26939175854093) (lf 837748700628860944) (lf 26939175854093) (lf 26939175854093)) (node (lf 8120639529) (lf 102259682132012) (lf 8120639529) (lf 8120639529)) (node (lf 1585337444088922144) (lf 5460866824533992112136) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3359007)) (node (node (lf 1269787) (lf 119852807585816) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 8265069182209072152622) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835899593) (lf 1098955282677366796) (lf 136904835899593) (lf 136904835899593)) (lf 3490127)) (node (node (lf 2214830105) (lf 783712100156801052) (lf 2214830105) (lf 2214830105)) (node (lf 1646737) (lf 8265123239698251857992) (lf 1646737) (lf 1646737)) (node (lf 139104664576213) (lf 9003056034351061729318) (lf 139104664576213) (lf 139104664576213)) (lf 107212047745040))) (node (node (node (lf 900812294115631236) (lf 7895909104260166680592) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 130853629149326) (lf 9150368779262130241576) (lf 130853629149326) (lf 130853629149326)) (node (lf 53332555817037) (lf 1099000916034355242) (lf 53332555817037) (lf 53332555817037)) (node (lf 974959) (lf 134153572876356) (lf 974959) (lf 974959))) (node (node (lf 10805715081) (lf 963849490866470928) (lf 10805715081) (lf 10805715081)) (node (lf 12550824107) (lf 123151745384492) (lf 12550824107) (lf 12550824107)) (node (lf 1990891) (lf 93467615510536) (lf 1990891) (lf 1990891)) (lf 3506477)) (node (node (lf 14698373275) (lf 954863182198259736) (lf 14698373275) (lf 14698373275)) (node (lf 13490495625) (lf 8264979114614571089974) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 8560280119092047478796) (lf 16846250187) (lf 16846250187)) (lf 3244381)) (node (node (lf 1867944) (lf 7600842270470639566876) (lf 1867944) (lf 1867944)) (node (lf 8929188018558074372242) (lf 1008926169741606988) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7986896951) (lf 129753781469226) (lf 7986896951) (lf 7986896951)) (lf 85764860043292))))))
set_option maxRecDepth 524288 in
private def p26813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eec356419f805a04ba01cc0391dd501b601681a7025d00e601c8d1d033e01b2079c6490d1d01b628f8e690a4639ac01c8d1d0a4a39741b780f300da39841d4856d0646141419a87350d3a1e6c39b86a10f4614142a785d30b1503ce00e8f0080db01b427c84f501e60c8472f83c5074103ce0798f0083f3036c05c419f84523852081c76d0f9a1b12079c5231cd601b401c8d1d06de03cc39986990e7e13e427a8ef681e7141427c84f5066e104c2068ef3074501b601c8d1d0a4639ac2828011012635a400c85251cba0c7c1b7806d01e60cdc0fc81031cc901b677687370d421ad439986990f261cfc37980391a3a149472e836f063e024c6b48019013a37cc76e81f7010200442918e6b1df615bc1f68e4d1dea3bba01ccf010a4639ac03684ed0072141421f8e65082607e40cf83330e661a6437982671ad202446f9851f09d5099e03684ed0a4639ac21f8e650826141401c81f9033e0ccc39986990de6099c28f8e6109d602746f9443f8a4639ac03685b71cc600e400884f909ee17cc7308093020611946b48403004210fc2918e6b0b6e398c23284ed09d2141427c84f5073a0efc1e28e5f06d20cdc1a7874d9d7e1cca2f9c039000e099c6b480fb035a02fa275c5231cd601b42dc8e4d09de13ac01c8081002239a478183ed89ee0fb2133c5231cd601b42dc8e4d09de13b427584e900720204008850509ee0eac0cf851f01e639a439986990de6099c6f9825b07db0934178829e84cf008478341f9876a0e9c77c410389f213dc202840d1dd101b677680390a4639ac28285251cba3bec0cf80f30e661cdc34c86a100da1e8c730809d012637cc0818d6881e70c7c19984051db501b62b680390a4a397477d831f0102004400685050e9a1e4c1c983bf01e6397c294806d09e103ce27c84f306f20d82036c1f703f23b846f94039807213e401480170a3e39a42928e5d0a4639ac28284f500da35a41db802101e6036c1f687350d3a07f438682210462375c70a825d051a099c13482531be50fb618f8ed90672369420681111cc5040e2b7825b0b1d03ce2928e5d0042147c73483b702060c7c01485231cd614142f98da5021e04447268e630b72103419c87330e6a1a6434e87610f360fb421f80f309f213cc1b3836906c6397a2f9c5251cba147c73483b7063e00a42918e6b0a0a3b6439a869d0f363c2c78685f29e1700a40fe40f38be607f2036c03909f200a400b85251cba0c7c28f8e690a4639ac2828c9b01f201b46d28f0b02e206b473283b31db21cd434e879b054a07f472682210462044c6eb81db0a5603cc2a48f0d86ce01da785c029017917ce11082310a9214ac6eb406d81f2069c08580f3016900e627c8005001e00e42928e5d0042008c6b48da5034e02d42f981fc807313d464d806d1be600e46b482550086010400280f91e130c140ed403980da37cc0228dd70a4a397428f8e69008e397c1b48529064200e40078505076e0cd439986990e7e0d4c1df851f1cd20edc0fa85231cd613e427a8f070ada0e847304f078a0a0cd439986990f2613c42dc8ee19dc23932782c7371dff1eb43d1406d808a375c2928e5d0a3e39a42b780471cbe0da40fa83210a0a3c0c0368d69076e020c19a87330d321bcc77f824a80db01146eb80430082003c00284f9193603e40ed8197016a17cc0368e15044a297a07cc1a101f202d2781c2591c293c062928e5c9dff09a470a4efd89ea094a0cfc367033d3bee1d483b71df339840498d689def0e8477ac3bf078a397c294803d06a53bce73284651cc53bbe14881f90a0a13e427985b909e214a42958e5f1bae01441b28eef043a3bc6309814d05953bbe1188d1d1c2a039412e80ae9dc313dc17f829e9dbb096c776419f833e3b84730419f9dd63b740cf87330d321d3418f84f30102004c00683691cbe0d841df83930ada3bb628f8e689dbb008400e8edc833f067c2918e6a833f0c7c2828339080a3b64209840d1b4a3994731819f1dda397a76ecd1d1dba35a20cfc01309ee0044200817d07fe13cc006800719360d8422380d303b6067c09b4eed86d23bae28c8e669dd3398c23284009dcf1d343dc87329dcb15b42c74ee39a3a039470a4ee189e6004c00685191cce0da472f83c506c13b7e006800700ed3b76006800701f601da76dc31f1db23694008800706660cd420980211cca35a40d481309db31444011841906713b5e309814d08a11896312868e9dab00c41a04ed38d9a1e3c3db4ed183960724140868905993b3e2d082808273191c23a41338a3207fa03fc139001204ca03ec07f000a01f2086c32b02193b3629b82371d970b04026821c9d93042c097410d8b0602741d0410b821a042c0ed4ec7845e07f275bc44b0c291bae75b86ea9d8b16ac14047458f061d12761c1a7017d3b063dc874c9d7f1a6439f4eb78f721e623a9c7a90ea51d8e1938eb68e471ee437946a98d521c8a352c6a50ec53af634e879a9d73145c75c4ebb8a4a080a75cc32706fa0d0275bc52108620d12376c6ed0f761bd275ac7b90dd53ace3c586bf8f521afa758c1eb016606ba757c1470296005a0a2c149028a005a756c7250f9a1ef22f9c06b00e2005a073c0a501cd17b62f984f70bd934961b4836f1a493aae27e8297043d3aa6024804d03b53a9e01883449d373a9c6bd83b51d353a9e1db83b31aed) (q (ReplayFast.packedGroup 6 0xa47314f5b8ec21b1a7acc2d106393d5e0f784e29e4f0d241b84f198b5609fa139c59904e538ee2088e3a9e031afc36c4ef98d4a1ce222fc63d08bd3bce3cb87929db73d4432d8e5f8f2e1e1a37bc6f70dc936d60a081569a5f1b3c3c247d383da0c723e8c0410086076a3e7c0030dc51f3637c82648f97031407747c18d26126c7a847bf9ab6392412d8de68f77168413e47b98236172c14f47b586563c9a3d6cd2f0435062e0f1818a89b71a5426d47ab899a36d23d4c3b71df11e9e00e8f008be719142f9478f86323c623c1c31f1de51dee18f8e5e8e6315c476d46ad898e1ab207cc02501f109c618c8270849b07dc126424b83ee092a1cbc323072d0d3e190834e86ab0c841aa42b9862e0ae2106c1f50419082e0fa820a84e70c64139426d863209b21c9c32307250ad618b82b485670c5c15942f7862a0bda13ac31904e909be18c826e866b0c7c19a4339863e0ce21a8c32106a10d4e190835287d30c941f443eb864a0faa230c4c708c10f0626583c088bb131c22e46d58e621b52390c7310e411b0e39886c2838b1e3c0e246db8f1e1b6a3afc78f0ebd1cbe3c7877a8d831e3c36046cd8f1e1b32387c72f0e1d1ade39786b68d631cbc35840038f06000a3b2c7830ec91d763d4875c8e971ea43a547078f521c1a37ec7a90df91dae3da876a8e2b1ed438a476f8f6a1dba3a4c7b50e911e5e3e087be8eef1f043bb47698f821da23a8c7c10ea11c9e3e087268e271f0438946f98f821be2373c7cd0dcd1b3e3e686ce8eeb1f343ba476d8f9a1db23abc7cd0ead1c963e687248e331f3438c46a78f4e1a9a3cac7a70f551e063d3878082df1eb40b7477f8f5a1dfa3a7c7ad0e9d1c363dd870c89e31ee427846978f721a5a340c7d30d011e4e3e786808dd31f4434046e78f961a02278c79309e11b963cb84f08dc71e5427841c58dce071236fc6e503891b5637481c48da31b8c0e246cf8dbe07120b7c6cf02dd1a9e368816e80071a9c00146a38d46000a34fc69f00051a6e34d80028d2f1a5c00144dd83c6131426e87870f821b540b2818d0f7e18fc32c87851eab1f3439282a505f13d4e01a842d06890bf618a82fc85eb0c5417a42f9862a0be217dc31505f5118e263846288bf131c22f444189921102221c4c908850f0e26583c287230c8c1c8439586460e521c7c323071d0fbe19283ee9ea3131426d44d7898a135a26cc4c509b13cee1938f3a8273133c09c4ea7864e3a9a792c3271e493c8e1968f229def15c477b479b86561e6a3d1c32b0f4539ae2e58e6a8d430cac35044ed83de13b2324c3150c911cfe195873e86670c841994ed5864e3b5234ec4cf0d393b1e0198ec6879f134c1e74343864e0d0a1a0c327068111c62678470867f0c9c19f4345864e0d1219ec32706790e9619583a4873f0cac1cf439d86560e72201c32d08050ff619683fc86c70ca41b1445589a21152229c4d108a51146268845086cb0ca41b2436186520d821aec32906b90d7e194835e87430cac1d043a386560e8a200c32d08011136268844c889f134422744e3899a138a23cc4cf08f111d6267847488e7133c2394477899e11da739c3291ce53d3e28f8e4c87f70cb41fd4f4d8a463b6276bc4d11dad3ae60188eb88ec700d43b14f4b83e20c727a4c1571e8f1e24364c7b50d91039e0f080a501ce06ec0c44137822204da7a2c5a104fd3d0e2e582ce8dc31b840e24f4180460cda79fc4fd0bd51bc63da86f08ee71e3c3b9471d8f6a1c7279ec5a10b65085e10b8219000a13cc1004f3b8a3a0d1279cc5910b26140a09cc17d02713cde0228051070939ce028854106c90cde18f83369b6b12cc27144119b6a10442068daa9b6b36d420c8e7287ff0cb41ff4f35819a3b3a73ac4111ce93cce34a84951dd2078c798c791031a1b7639886dc89bf131426f4f2f8a6e15a2796c59d0b36140a795c7890f671ed43d94ee9898a078c24a84da9d3314947744e839b863a0c2078e9887ff172c1ff4e3b9c4e36842078e3a87ff046c1ff4f298be614fc2814f27870a0f141b246f78e5e1bda792c03706893c8e088840087f7133c26883fa8a7f14fc29d868e9e430cb408883fe9e3f1e74357c7830d5d3c762ac85a11dc13c6e29b82189e33030c1394f178d22174c32c4f158a46080a789c27d0b5316a42d285029e230e141e583649e1f23b451380a515d139b67878e7b06da39b2787c36f06d63a22786c93510d202944b14f079ad2054469d4f0385aa0b5c4d54f0186de142c19b4d2f845e0b2c10f4d01806604ba67ec6830c6533ce67e8d01044a33ca67cccf91a2608946974efb8b7a17041844ef980423bca77bc1f70116093277ac5ed0b7e10d2779c50f06711cee3c1873a9ddf148c2f54eed805e07f2775c02f04053ba601b82009dc302fc3474edd8c521a3a76dc08b04953b6601982009cd7046c20142b7862e0ada732c2670e69398e28c82009cbf007419a4e4d805e08023d1c093073d1e6e0bb8173073d1c063e687008317131426e818b0f1b1e1c3b0c7c10da902fe32286430a0502ee05d8007017d1cfe04983a08de70ba418e46b5837603b2356c16708c11a8604983a28d3b192c1fa84748d331e3c3c646498c8205b417c45f38b361a3a276c4cd096a138a275c033087913a60f9831c887f172c08d829c87db03340f88100866714bc01f835484cf) (ReplayFast.packedGroup 6 0xeac19c442786fe00aa1fec42707f9438627f8402a1bf00343d643a5899e134c04e8583074912f633684bca1bb1ecc31050dba19241a40d750d98a463baa86bc4d1099e39aa86ac483134d434e1da8338a1a327342e989ca9f5b031c7d64bfd89a2133c5fc848117f9433e0198f14a19b0f7c0ec81cd0a3a00ac76a8100a19719043c98ffe86bf0d9c26884d3199e31041b7836d195232dc1af835d000a13cc1a043fd89a2133c1fe43fb8b7e0fea1fec11107f939ae1968e6aa193147c7d550c7899e134c2bb839ca18b011c1af4fb78d261972717ce2f1f6d430e24b861d1e563d427b5c0511ed5136e26284930ba2136c860cf2b0c3942fe7eb8548a17b08a42a446818bfa1a0285dc72705f142e629a8360a16f1d0c1f450b58cde42ba859c64708e142c622c8bf0a15f15e42ca50ad8aee0e82855c4bb098242a60bb8478872702142b68392a14f14a41b6803d06a53fc62958ff087270ec41c950a5876e0cd2819c6132065428e27a84f3078a0d8400683a0a143004405e509f802202e284ec51b0be1426e27a84ff0bd1426622c83eea12f15bc2c75095801a02e2838c02520e1424e0048011016d42460338f1f0a91423e2948548a11b007419b8e6500cd3bde2b886f71ded422e10f9089800a080a843c4fb0b2904c60d58130a10b050481790839da6055a840c03d00d141fe27f85eaa0fb00f40a88068a0f713ec1d047438d4a1d0a83cc4cb018e071283bc54100a2087a83ac5610c5941ce006821ea0e301dc837c00d016d0d3e294834e8d431194350506d808e0d8a753c5211d4d41ae36681569d4f10ac753402b80560d02834c51f1dd51e963d280b0a0cf020c0584135802204d21aac36d0a5200f41aa4f238b7e3c8a832c0290a460802831c3150c7e1b9a1fcc4fd06c20fe422a45c98ac616ca2e2c5c90b8941862fe829305ae0ad232dc63f0cb5417e2908ed4a0bb3cac3114faf818e3eba82dc6890b65400e0f480c52006137a82cc1e720af055c364878909bd3fde0bf865108e9058e3498ff6814302840b1818ea0ab1a4c2408f50a0a707a47e1505183d2137a827c60102860ae2826c1f120970bb418e50498936063a823c1410bf61102822c71d0e511e4e39387929cbf397c32e504389023002820c63f1db540fe26f90390e421e4281eceaf08a540ee0f1816709063d7a80fc1e3203d046616d8118a0730b6c09f85fd057140de81a8b1f090627d281ac481093627ba819c14d08a940c60f3815aa05f17ec30e4119827e409a08ac119022a076a816c63f1ef13a467488d7b075639f2815d02b092e126c496502b935a126449b4e9b9d3639e27e7c37f1f9d293624b849909222932814c921015624e2813c6951f3b079c7ce502585ce13a23aac0610ea93fb60a18feca0470244810c57904a5407e0b2864109060bec7f2818e8d6b078436086db0d69407605381e120371f0475980eca033050c30081c50e3e0ada7c7c1e91f1e03ba697c3f108a1038626281411a5e137a06fc165062a0784070818901be039436886c902a5038636b86d30d921b3c0708152a00f401c0bc8298a02f146c2f54ff1807608322d5c5ab1fe14056030815aa00f10fc803829aa027160412a501183720bea807c18d0372054a806c12303be0632805c6cd0e3d3dfe7bf8192a0133c040c944dd8d261372803c5c908e9401601380768fa31f4403b5003878240063ae878a9fff0a4c3244ffd8926079c7fb4ff582863fd27fdc10f05313fe60a684529fef3d4472f86589feb132418a860105261a0615b87210d013fce06280c316c13b6e3498eda9fe3035c1404fef837e03ba7f6c601056d3fae007812e9eb73d6c0c44fa39f461d6a7f4cf9502a53f9e173831c9fcb1b6c3964fe38e4e1c0a7f0c15d1f2a03a27efc1531eb6064a7eec6c90da1137624d84dc9fb70c5439286cf05f204ec14882ca9f0f083c14081d505993c661f88ed68d6f035c78c40af815e1adc39e412182423e1a7ecc2d51f3d152e2a58fd79d7a1cd27eac053040a15141214fd3813a094a79dc0311e753f4672f8f509f9f00ac19f4fcd8a7a0d8a7a3c1e3024a3d1c7744fcb821e04d27e4c52303fd3bf60fe81ff000e3bf27e3c0291f8b147c1014fc3818a03b27e0c76d0f0a137a0b9c17102e6005a7dfc20504851d5609f815a8d871b0c3aa4fbd8eee1d627ddc4df1e8f3d1c0ae47a58d6e1e927dcc5ed0b993ede6ac8d53074e35527dac3ab1c493ece305868e9f630e247d7c599078117162e2868e9f5b16641384fab8066080a717ce2f076a0ebc70e4e2f9c420eac7174fa98d263d427d3c57904a11d2e3a5878a9f4b091c17d4fa38ede110a7d0c06101dd3e7e0f480611f3b137c7a3815a9f3700c419f45a584f60a042d282549f3319bc7cbc1f309c53e5636486bc9f27063c7c8c7610f0e13627c7ceb309bd3e3638086b888c319041c484609f17031c1e14f898ca211e27c3c16103193e1623c847707e213027c1c02d016d3e0621f83089eff1b5c36481569efb1dd436946dd8dba1f227bdc18f1e0203b27bcc693092e162476d46b58d6a063a7bbc1b105f53dd629b821a9ee7147419e4f718282056a7b7c51f03fd3db60bb84769ed715041b144b7896e3d5a7b4c6990e113d9e0668f449ecb19cc7a84f638d7e03ba7b0c165031d3d7e0c7878d1ea13d7632384769cc7))) (q (q (ReplayFast.packedGroup 6 0x169413d416f8ba61a4406284cb03ca18743db87af0d9a1d7c0e290630dce055c0ad83c1020a022431e8123024e01540b7869ea30705fc0bb831286030c0414f51818e2a1b5a8bfc1e722fd3f6609f8fd8a2ff17f409f869509be1e248bec6c90e3a1ecc8938157054a18728bdc293224d3a8e2eb8ea2a2f304a42ea82aea2ef1a2431951758d22174c30e51738a660bba03dc007001a01ea766cecd03b545c634a916f83ce137a837c00520dd02d60cb80b4a2db0ea43bd4ec3805a3b0a8b5c13f1f391d162e986228ddb048c842420b8dda082a199c6ef0e8a0cca8b4c06100ca22228b3c3b1078145961e5805106c1458e04781970179458607288a68e971d2c26f45a5860a02642d2515f8d2a45328aecea11b7a0a9472c515b835601fa6c1c349088534f6186829e99f7360c69e82a51ac933d618880ba99d713dc279821d053a33ac67d82a519e945660ea8100a2af3c7c0335155896619c28a9cb150ba62c4a7bfc1df1efd45460d680baa29f1a24316514da1d6137a8a5c12913d545262fe8620a28f00748a3437b86f6011c85c514780ce3996732877aa28b3cac26f4ddf9bbe088c6985143812202e28a0c5d70baa2c9289fc1c703a2040275ac01d06de00ec3ca8eb500cd44f60a08f9ca277011c1b05139a17e0cd289bc03303f944d60f58100a2671ebc30e513184ee094277bc3231ded406626490189f77079c7dd40e183ce038226dc69109b542f628390bca093078c8244ffd8d263ff23aac1e50ea931fe2418c7ea1c700848715099881642620fcc50b03f141e618c90789f63031c7d8446182da1182894c25b2251122624f84889fe3089c7f847c183c61f023d4c31f0f511e9e18f87a68e6307dc398512f823a318a791c4291e4544b60058f2c9843142c610512b8a4a3baa894c0830ade092a7fcc465074504c601981308a67184c7fc45318a6214cc34745178a2e3b5288ec4af2239449e2fe82b6a24b146412151238122023413f51219ea2447e80083c2a23b0fc488d40b78022002407e81a3016d446e0bb8474a233019416c9030a22f1a2434285cd1e590fe60e781c9035d051e007814707f1445629c8360a1df1a24268814b08a6439602581daa18f07ac06581da9bb70dbc1b58dda9cc708fc731507d8b8a0a7a82fc3290a8202fa525c9350252292a82ac1e503ce246a156c29305593f062ce821e8b47168c2814f4f813611b41d14ea78d0a19c2661ca6500be22aa63fc1670ecd30760f1818c949f07a482a476783c6063a357c695205d0e9666183a518fd13be1178f6e869b1a540f38fc1208d07e61b48f408163176419081cd03a6133c2698545183a43940fc8c57198e0c3c00f811d07fa06bc6658187040213bc65d83a5073e431c63d808119a607dc12d83b9016228f451b834d0d6513be22c83af1479139e26884cf0932120c5fc4201899a13442678a3b149e11fc52841f9983a00c42908345183a3a9c66590ef1976439466384590062148463985d9080a10c4635810720be0d9c2138c41003607e4273850707de334c3b38f4f04021ac4110907d193507e660e8521084e310482f836703f21e7476390bd191907e660e90e5198e10c46358107080a3a9c66590ef197614842ec8765213213bc82f83670d5e00c419084271882323401e801b0452000c033808103f142660839098983b151460e8c62a227134426785bf0805307660e910b18e543f63d9861c983b17641a38545070a32a487e8c1d0bb144462e085eaa21f1db43d742018a4608bc100503b8d2a40ea886c40f198d43f679290fd1952106466b50fda21a101487e510d9e4a103c6544f258a4a1014792510b8462419275aceb50d55442627f84f70b29441e0488252a20b00b40d39100a18b134426990c4a163101c1d390b0a207147476a51019b6a02f287fd0931a01434e14e830898c7434c63150ed839a0c72869c30f20d741a462b43fb88420fea763c52b0a5217626dac011025d0c3e18790c718c53256087812e98c71a342d94c258a4a3c92187cc2519a60c3c63584cd099e06ac33784be984b1a342c285b298430dbc3bd47958a5600ec113820a897b06ac26684cf085e12f238bc57904a9186612e8c6287fb1334267842b21d90c3e1878c6a87cf29042418c04861f43e4665830f19760f9c1fe868b0c5a0ebc2678cc708b230021f3cccb21f20c3c65d83af07fa333c26884cf07ce335c30c8cc708b21c5c3ca8bf909be133c3ca82d10f121b246da89a68f2b079c4d34717899a133c5ff43e799ae186c64d434d87ce0d3434b45b5818a3e3a1afd06b0e2d0c3e654868b21f218b46658ccf099a134c28580210b6a434c39a8ebd19ae0c3c30d8c9b184214ac6128c41044e00ec64a835f0f293256667850b06ce1522612c027047607f2610cec718e530766208c1d0452323260ec03d06d2142c26684d30f2b0f8c06d908c8bb313442698c731ce632da2dac41319ad0c3e66b80210a161334267841321a61ce43ca90fb086630746108481090617646128a4b0b6a16e42db830f21ea325287dc4d1099e044420184f71f55122626684cf091243ea87ec3fb198d43ee24a8bfea1f3433c63550f78b8243d6087829ea1e7148c878c029040543be26784d30f4543b633684baa1d73cac31050e98282079c34990e79e923d42872c42507f5421e2799086a1c7) (ReplayFast.packedGroup 6 0x1d5c1e083870712483453d51698c7e01840f286931f3a41440dc87850f161c9435f82fb04ae03a28b3c0c503ca1a142cb80a5024603a435c86bb0eae1d841e0819303120e1c23d815f02ce11dc53d4d2d913a01f42cf85a10d0a482c185831103da0c74168919d240a47fc69688a9113e229c45288a322d23d5490391670eb61dac27688ab02520cc42eb849d0839459e7d88faf242222ba7aac63f03ce1a4c24b8fbb09be3e740b1878503723d52696c59f0b42165c143805f03ca2aec55c9167240e484c2d68d2ca427056409484ed157934b606286c50d961d5c35f83c101d20e241d783b1158212ac696519d85a2167c2d086851272297c52c8a6314c245a41f192130eb61b248ce8158a4273ec47d78a6924230e1c906c4ab234d482e2d0889d00fa02ec905920524020b74091920d114a45a42cf88a9114e168444f81df024616b40ac92110d8a1b1c45a87570ec20c347d788a302ca06241d7818ca423229c25188a903be056436286c70eae1d847d78193076234a2906c5a1050e017c55c80a719bf44dc66f520b8b3e168449c8a5f1112296453089d122d2079406180a7024603a41f186bd09d21b2416881589a67048c3e0849b0f121e1c364876102aa06e460e489d8ab60f6c69985a1113a0a241418857117a231416e81e7241621c41858311117240b4464520b83ce1a2409180ab0932064c36b87610e2a1e1c1578f510b9e1a54908489d8b42227418583112412482c44c828514f92276344921310a62244436889923da126409180ab241a064c44e87610f0e3d4434a91b71135484e3448285127629d44e98a7d23da02a424c8123241a064c54087610f0e3d4434a8a7f236f17843164d3387b6167c2d086850b2e34cc902920703ce46dc185831123fe1a4c8b388a9113e229c45184970c7e3d443c287870eae1e5c7d78fb10cb20e1c45785d7234e12bc45551678d26079c143805f15762ae455a80c5092e18fc7a88edb0f0a1e2c3ab86bf22cd46de2d08d33240a0b741ed92070b3e1a142cb92010246484c454889f114e031c18c8499242a22d40f384c5061a228c0b28c1d0da61d5c36783c3027e05041a391b71141485645384990246194c3e090e90f0a1e1c45687570ec23ebc7d88c1d070e22bc0af8f84a427168490292010246079c2cf828700be2aec55c80c50932029c804d00901d134ce2d083db0b3e1a1449c8a5914c629848f68a6b1a660c2c1888a5d14de18fc34984971ea21e143c387570f2e3ebc7d88659070e29a42eb91a7095e2992699c3db14d624e48f68a610b42296444484f509e602ec4e88123014e44c4537830d03fa094400280331a6a086c1348d32a42318b4463520da41a214c448886d03ce483e09180ab2261483614281e9127629d44e980a92371482e26a920b10a6224444691ed2059482e14281e914e240b453a520995020a1444e520791620a1c5614fb79fa23eda902c855050e253a901ca6d11660a1c562520190de0a1c4ef51ff916a0a1c5634e5f8d2a174c72f51f58bfa47d28fec47b234d47ee0a184409cbf126c72f87c09de73bcc32b514b8246452a8fcc05f023147de2cb830b0622239c48e863f20c6174c8cb51f58c7e418c8cb51f383ce137c3c387610246415c7dd81b923e303940c450cb862e432a8f7c2e90c5d47b60f381e5113147ae524917f142947a6568917f162145ee09f917aa3cf174c34886c70d9a1e5c3db91e58cae19e430e51e183be47828f1c695015605948e351e18246055a8efc5d31645477634482ed0c5d476e40e881ea3b3174c32b4a4b8246292a8ebc1c708e93e8e7d183c28ee30d2422181030ee206d43ae83c28f271e4c17b41038282110c081815a9adf0cc424f8d6ea3ab36ac6d883691b79474e0c8838708f611da8e8c3470a65110e0a08442a39f06e40c5469b827e449a133c06704ce1a6a7b0c1e31ec1473634a903ea39704fc8e4c1231eb5110e1a485fb088540fe0f3903e9eb7077c7ad8156a38f078c7afc4991ebd466e09d919a8d3f39b434f51c5824606422d2c5a503b5470e01e9157211d470609181651fbb3f740ab4117822e076a743c36b1ae60edc1d58e86a37f0ea43c151bd85a22bcc82682e712aa2bd48bf8aca9da7056c769861ca2cf459c07451bb829a0b328dcc123226146de29988aca36b0a4c451481f903e2bac4528acb15ee46ce18b91b18bfa04fc0b747458f661d128d7ceb301d146b63af83c29d2b3a546c083ab1d0946ae08b8300a35317943164e8b9a5239f41b58e8aa34f460c23b4191832206c40c9415d8c461edc366815982ba06cc0ac505d8ba6417426f51a5825a3cca8d1c1651e65403e0f0849b0f8244c43c4878701ca1b243b0900ea34306e40c6519f892e29828cec12909da29928cdc34708a546661498deea32f1ef432b51958e3a449a898c49b0f821e363c68192a1bf0d8406a827a9beb37d417082d710b137d646c82d510d135ae27a84f30d1209dc89882ff21be094a6a5cd4b1ad6095c6fa4d4b84ba09646a54edf894e3e5a3e8c093017103e63dc82ce816b3b7c01280b51dbe1a3401280f90fa1464e4a0812313a9464611d8f0aa31f014410d518d8076451a8c5c7130e35462629587950dd71bac2a451558d0a45528c3c5d5230b04a46e0435fa2f204a41af4d1f8ba6430426f469f9a4e349468f45a583a2)) (q (ReplayFast.packedGroup 6 0x168405d86db0fd702a405289fc8db7168436d87eb0b260b842d084f70d0a048c413830d0a4619c423d81910dae1c548bc82a90fda0f6c8aa8b448fdb2cc41498b3c8db71b6c3f5ca0707b627ea36dc1230db61e345bc83db169d1e3634885d30d811b6e5a083db16ad1b062c484a303221b7432e458d83ca015c14287530b1a1b043c686da8d831684185831103da1b048258b59205a2cfa3c6c1e5050a15742cf85a102461e3405291b90d8229dc5ac8ff3093240223c6c12303ca15742d080e523721b0453b8b5909321e3236dc5a119d22822360c5a119d22dea2c6c1e500ae0a143a985a10c7616340f2816f0f161afc14282e11032409c4fe81bf015203a231dc5a106160c440f6831d05a20b9c8bf8639964e2cd48168b2a8b1b014c02b8753017607940b787870f2e0a142d082e122fe20644fe89f705160b9c505831d224a164c0e48d6b1a950a2e34a85890ba6125c32e424983ca02940918fe082df1a5426f4161814e279202bc7530b3e165c0b789590996015c185831103da254c4b2831d20960b44173896312a204ae2fe86910ba60486831913280af167c0b789590fda1fac0b083670516030c18c87530aba168427b84f50a0a13cc2cb892303c22b9c4b0902509d2254416882ed12c617f44ab80bb014e015c4b28593061a09444a9829b02ca0a4c80c8d491ace359413482490b1a35143d0823522ca3afc67183551ac1015e34885d30c3a128c05381e10996030c18c87b70f5e1b6c360875f0dce0484050819101d20f0c31c863b0256015c1a587ce95cf1354366c36707c505be0b0828b0ea6380c030816f0d9a0c2c18881ed063a412c16882e715b22b94592813f0c7e0a4c56086c50ea92b0638c8cde8d9b0794061855d0d9a409427482d105da27cc56c8123027e054c36586bf01d22276053889c8d9b1a24560416f80c2079406183190b3e165c170816f06160c440f6831d05ce1ffc69c86c50d9a1c64573917b15b534e6030875502b204a42768ad08d9b174c34886c70d961b348f387970d7e1edc074861d0cf217f478b83b915991ffe1708d3882df0b8418c859f0b2e3d1c3ff89e9100227c481289e1027e17f43aa816f0d8a27d438c830d224e0a4c4f14f4785c201840f280c30246056436586bf01d2029c57f8af9204a132c566813f1e8e037c581830d15bd3d1e170812302b21b1c38985d3055d380e26a816106ce37fe2cf83e29a9b2c4c57284951a5b0594355cf3109b10586145875302c2255435583db12c11aae674896312ae07a434a86ab12460c2c188895312ca18fc24b8fd11e2d1aae67489630d2a07a44ab859f12b21fb43f580c30442165c05384991ea244843c287870f161d5c3b086bf1f5e03a41c68193807a064c090812b0d2e1aac840416185160c643a981e502c20c2c18881ed063a412c16882e7102e34b457a83db164134b60f6831d05a20c44185859f0b2e34b469ccd03164534b60f6831d05a20c442cf859707b6476a681c69116162b8c56b84cb0c7e0a4c340c13f0d01205e40b8ae5164a2c0456c863f05261a4c24b813f1ea21e243c2871d19bf1c94159826905ed205e8bf8adb159a2b242e984970c7e058a0b0c7530516167c2cb80bb02c22bac40e89e50996048c40b8af3204a13a456582d105da04fc57a80df15ba0c3440f416182c233a44f98cdf07b627c2674c55d11171a244454cdf85c245fc4f082e70071058640b855d0d1205841ed8ac191162c8244ecaff160220a617684e882c3048c0f280c30b3e13dc1708ac1113a029c1ed8b0b1646209c56b813f02c23fa4074416183ca030c02d805502c1209e34482e7063a34e418681c921ea0b2a0b0c82710520b8409185050b2e04fc0b086c502ad05862fe813f09960b8418c87190eae1b3c81c82b71f5e0f0c04481610a5e0a541c587ce95830b8409181e50ba6227405384a303261b5c38a82ae913b0f6c57f48178aba048c40b8819113a29dc58080a7093207943c6c78d09b12aee7a484d8913b1a24592888b85da18ca40cc2e10d2a47ca40bc1230d12222c80782d105c218cc580470b892a0794170869514e203947a3428b8ea608842d0894f05161c2c38787230f3e22742cf85a115760d9c40c88170b2e0f8c81284e915660b441768317027e2b142fe875502de1b145638719061a0adc1498ab4913b16842ae8ab71572079411084f50a0a16b41ed8ac3113a2b1c18889df014e12645388ac514ef17848ee4a7182460b8434a91cf20ad22762d08ab707b62b0c2cf8abb018a079434285970ca6125c3498f5122421e14847875707820e1c1c487311582222c4ef830b234e09440d68d4d0762380a445c1e50246029c89847539a5a227403e85a109ea1d4c144828310ae22ec03288bd11160c2c1888251119216242d68d031dda095c674488b917a21c405d81230156337a3a9cd2d113a168427a8a7111161d4c185831104a2223490482471122162453ac5ad1bfd224e0a682ce8ea7168444e8d2d14e2222c2cf8893018e223c429807d0b2e21b409181df0176224405587532412162436c85ad19d11d4e44584f5061a09444468247226e34d236cc0ab094616240c986d30db21d5c3a983c306d60ef2538c5a10b3e1a142cb8285127629cc53b81e500c203148b389d306160c440f68a7124120c74168916914fa29d405480e90d72) (ReplayFast.packedGroup 6 0xf04179852d0bfe3bda3a2c05707c214943b887450aba015c7a591bd0ba629c42918ea094e3148c73f823b06de34aa47dd0c109ad1dc61ef80568e8b015c1f080571e960b442cf85a109e6165c2d783df11f61d143b8919103fa001410d85d3120e29ac57985471bbd1d161688691127225844aa84970a8e1d1426b43738a8e0dca3b8c2d10d22185c2e7890714d62b0c5858af3018e01943b88547162e188c8b987b7068e46b2483c691092e079c0b18679218523ee168869114c22bfc574895703ce151c82e47458e8a1e22470c6911197125c0f38fb6917f127419883bc90cb179c8aa481980c20b8406281e50252175419881590d8a1b1c36587570ed21afc7d7841d075e03a23a9c1e709b6174433c8ffc8e431a248d4463b83ce1a4c26f87890ed604a424985d71f760dac20e429589623db2147c0610205082612382931be1015e104875319d218ec02b859f0b4213dc27a8597051e24144868819204a236414a830b06220944474829b0e42247a14ac86911b204fc6fa80c7120a02ec44280ab02460f6c47b86d9123e0c34128829511d11b6605581df09461b647ef4819920a21a482a891b10320c2c18888e9205a247a40cc91b10d2415448288850156048c24c91b90322247c3698761061a1c943c388e91ea2091c0b287f38ce60bea147c2090ea633a431d80570b4213dc27a828f204a37d43f9885f10b22064185831104a2216c14d886b0e43091c14985890e41206642c85fd10be02ec42880ab0db621ac186825110b60a5614d82948fe71d4c6748057051e40946fa82090c76168427b84f50fe60c2c18882510536206447588db048e0a4c6f648198b2e167c09585ad09ee0a6c2d084f504a21a1434885d30b1220642fe882711c218743db87b10ebe1e5c7d78fb10cba0e1c8fe88e4904f091c8cc48199196091c53a412b91f6233c48388df099604aa3f9c75319d2015c14790251bea082431d859f0d0a02ec3f985930a46455403f918710fa23f405581231a751fce3f98907121e221c46d81df0156048c09f91cb02ae057c0b386c50d8e24643ab876123a63eba3f9c6910ba61f6c09f85fd0fe61624360887b0c3a1edc3d8875f0f2e3ebc7d8865d070e47f444047f390f21fc60ef81230fbb420c30e47db90e6233c360c0ab02461b02147c2090c760c6402b87530b3e1a142cb828f10c2217c43384cb0d2a1b94428830b062207b442d886b063a0a2c31f82e70f7a1fc437346e58d2a078c05584991ea21e143c387570ec21e5c7d78fb103221d9c145838710ca04b40af886b08ee12b4431428f8412015c3a9859f051e0c2c18881ed063a0b9c372890b1206235c48e84cb0bfa1a442c491f68dcb0b840f3917f119e232c81688da851f0b84104863b00ae1d4c2d084f50d1202ec14782e7063a072416586e50e1f0bfc12846e58a3e352a147c0bb0b4213dc27a828f1206220c46b80ab02461e3448e830d04a20a6c4738295848e0a4c6a4428f85c2079c8bf8873016a233a104c75319d218ec02b8221051e1c3c45988a70b3e22a43ed87dd10aa141417087f3204a228409f85fd04121b143d78295062245d445a429590aa0b848f0886e841304fc17087190eae40e48938faf04120a541c586e48fe70b8445386850d1222c40f3917f02de22843c282e70eae0c747d88faf038e07240f688af070e0b2c43784790f72485418688b48fe317f442c463b80ae168445e859f117e132c42b889f0ea6165c31d902509d222dc1768317118e17f43f9830b062222e43f888c88fe71d4c02b85a1117a227c42b863b204a1fcc27482ed118e22dc09f82d110e2048c3c688c923920c340b288b88fe7168445b889f09ee13d412e8257015621c4185825111720a6c14987218b5a37ba31dc5a1118a18ec67488c68c77079c2d088bd0c7621c405ac0ab093229c2050c5fd2195015e02b82850ea6168405a80a119d225da050c057050a167c2d080b512de132c4b687530442165c0508975204a13a44b382d1062e17f4390830b062225a44bc87f18c7e1a442e985891de51c8614289670bfa25b4054892501761c8436d89788e43259c27b84f50b260c34128896905360a4c6b382591a911b6e34885d30d9b128c2c4865d0b1b43f43e140a18b3e16844b7896d0fe21fcc2cb84d503d21a540c989250d9a02820c9c30b062225a48168978814307a406280a9093244847a887870f161d8435f80a1032603a205ac057050a1d4c2c686db0b4213dc390830b062207b418e904b05ce2ddc5ac8b33167e2dec14d80a9052616241ed8b4d0b5a01846b380b51a351c860f2859f0b421fac390836700c237fc81284e905a20bb47f98a09166603a4091813f1fd11c862d0872109d20f6c1768b4c8e4316846748b768db7163402b87530db601840f282850b3e168427b84f505c21f24185831103da094418e82e70e420a6c2d68819104e1b2c35f80e9018a2d8c5a8858923cd209e03081590eaa04a42768b2c90330a1412e80a904ae2ce48cc8b2a8f9301840f287eb0492281c4ff9025018a27dc0748f950ea909261248123037606fc7ad46db8b1a015c14287530b3e16842cb86db06160c440f6831d05ce1c841ed8b4316822d3c5948b370996162434885d323e91c861708b5716622cf43f6813f224e1c845bc85890c7e1f2434891d88db7163402b82850ea6)))) (q (q (q (ReplayFast.packedGroup 6 0x7c47a583df0d5a02d42d086ab05061d143acc9991256261c4a0812d02ca4134799899c8d5725c44928969025a059435542f380ae0f7c05a82f3133e1dc47a546ad816a0bcc2cf85a10d0a25944a789590b262d6c43285e712c2255c338847b095a12e44af89231f620e240f187590eae1ddc3c28f650d592d6e05a805705e625944ad8311061a248c4a9812d02ca1aac1f089608d57078c24a86aa966f13643c380ab0ec231fa54bc3e508f12a4604a8252950740047d840b580ae0f8405a46d797ca17545ec46398baa302205ac6890b5e2a0c8d48639016a13cc27b85a10b3e015c1ef8a83152e0c4418685ad0d0a179c33884ad16b60a0c27a839d08f609447a582d103e22a4436b82e70e8a2a4a36bc29b0dae291c50d8a25166e294a36bc1df02462b9c36b86d30d921dd40ab813f172a2dfc2308b9c952318e402b83df03e23d2c3a28bc08c73079c05a84f30b3e015c1ef8a83152e0c4418685ad0d0a179c33884ad16b60a0c23d8f4b05a207c426c87850eae1d1431c82e715162a347d88a9096b711ec5ad8b0b15fe2b8c58d84611f7a3ec25adc47b1e960b440f881e709b21e243c286c90ede1dd45ad8aaf05ce29d42998ceb00ca05648188123028227b2675ca6314da110c5334aaf955e30be09189f3173f45fc4f04b5b95d22b74575846115e12cde1238293071237aa52bcc2f22fe2e7a50fca5722fe287a554cc0922fe2e4a541c5af0d122a0c8db8aa8955f079c55d84d9037204fc3c38ceb13c12aa602b81f11e961d1405a80570b5e0f7c5418311061a13cc2cf81f114ea2aa4141807f06220f7c2d68f4b05a21a14291867108f62abc173863917aa461c5f0463983ce13643c387610c722cdc5738a32966f079c26c87870ec245fc5738a0e955f2a548c38a8e955301fc8a58aa91b7a36c41b4836d1b563f3c6784aa995ea2bb457989e523462b72541c057016a3d2c16882f3152e41341748b5b05062aa45508aaf166e2a0a5adcb1516062c8c56d8b37892234e254bc05707be0bcc05a8f4b03e21d141688af717c62f941418a9705ce45fc5c440b58b5e2cdc34491a901692ad609f9118816b168402b82f3166e16b41f083df16b62ad47a581f10e8a02d2696cb7916f645fc59a40b596962d3c5a681e7062202d44fd4b5b8d0a2d5c5ad81e706220c342f389fd167219c4091816508f61aaa55acac315722b1c0f38311061a277c55a8cf38932048c6964b3780ae07c47a582f30b420f841ef8cf30e8a2cda69cc1291a37079c67cc13f15752cde5a58b41168a2d3c0f3849106220c3426c89fb166e1e1c05587611ec133ce5618ab9158e2af40f38311061a124426c89df22962ad43c3816519d71d8460e42f380ae0f841794ce9818e29c60a18a7099c717f487e4cdf8cb21b740c64b638ba6175c5b44b5196b22ccc5b48a0916a22cfa370c7270dc12d4609f8165015604947ad48e18c7e0bda465c5890a5a079c7bc863f15120c2c90789da902f16240f3852d1ef218fc59f830b241e2822296c5d311c10bce296805705e6194c2cf85a10d0a3d2c82682e705a2205c46589b112ea272c4d4898121a21a442c485fd0c3a194c3db87b10ebe1e5c7d78fb10cba0e1c8fe89c491970bcc02b83df0a5a413440b8f4b05ce0b4459384970b121a4c0f884d70f121e1c3d9879711961d144ce4b278d2613142cb897d135617f42e9861d0f6e1ebc34c90630f822624185892c95cf02ac8e24ab7848e2a161c48dfa902f13d427b85a100ae0bcc2d683df0a5a41347a582e70ee2205a53bc38708f1232e2e991e4902f3d2c1688a77102e2f845e08b850d2216242e986c114620c2c128829b104e2e9a40bc1e70c7216247bc86790d26232c0f3869309be1e2438e85d3170e04fc15b82a520ad18e65e1917f170514b602b81f11e9614b41ef82f30b4218e4141874512d518e602b81f11e9614b41ef8745128114b602b82f30a5a0f7c2d785ad0b4213cc7a582e905a2086440b828314ee019431c8b570b12464467c46398ca6079c390813f0c7234cc18589f694ef2d2c5a081e71ef218fc59b830b241e27ea40bcf4b07be1dc440b4a71869218047d1481795262a2c0f38f790c7e2a14185920f13a914b62d082f300ae0f7c7a582d10a5a1dc60f8874587be16bc2cf84f314ea14948c8869e8a5b14b454a8283169914b63a28283169614b45a0474595262a2c296c5d3120d0bce02b83e10e8a015c17986530b423d2c82682e705a22b144b18b2115b21a4c0f3813f102e415c185812313e50bce2d780570ee21d142cf85a10a0a13cc2cb8f4b05e614942919137232207f40028009043644542968939129e258c1748951040e33ac1148ddb1bb114b627a80570b3e3d2c0fe80070b42094c3b88005222a46447768009227e44dc29185970a0a1d1417985af0a5a29c4177452d8b4213cc10d82d10b3e13dc34282e90a5a0a74032830919e629dc561826919d529de390813f159a3d545644a75a27620761ae8361000a012c40e90ee94e30b44174853314da2c8458c806502821c8240ed16302011c863498f9c8a5b165c52c8a630c76031c390852c8c77467c535452d94d6299434981e70c764482179c2d112aa2bcc55b881d15d62bd45748a5f098a1a4c0f384970632031c1748f5122422b2c3c48785027e081c38e87010eae1b3c15c82b304ea) (ReplayFast.packedGroup 6 0x15c4158f2d0d120b2c14b8ae301be05046718b16862f168456183190b3e25842cb82e7062e0c4418587fe862f0b9c56b85fd12c204fc168859f1616132c0f289f10246037c571830d1646477c34887dc83bb0bcc18b81dc88371a546b541dd863a07240e381dd0d2a015c34285970d12106c42a87ef0b36167c2ce8f2d12b2400c26f8441070e1e1416b872512a20b2c1488ddf052e11e44a9864912bd18ee1f984508883167c4ac85a1129e030c2ce859b063a07b449181c9038e077434a84c500ae1a142cb86892006137c22083870f0a2594186895302ca41744a882cb1fb6377c3208dbc88370c740f681c70d2a015c170859b0b3a18ec43787df0246106c7ea463b863a07740e381ed0b3a167c2cd82e103921a5402b86850b2e1a24220863b23e60c344f489e3200605bc8bf83870f0a278439282cb0522377c324847913dd18ee8f989f488831a5434285970ca640fc4f490030e8a0e1c23d91a72069106e23d8483115d0c5e179831706160c441688695098a16843428597083641844b2895305ce18fc4a88ff50bfa2574865911d12bd106e185831105a21a54342841b08820b9c56444418b42174c48387450c762ae218bc2f308821a5426285a100ae21544a787ef124641842cf81e901863cb41738959062e0fcc35687851ea212644ab46ad8632165c34487571f16380c1a386cf02761152220c2d10b42110435682e7173d110634a812305a23f5424c91f3114d106e16885a1016a0b9c8bf8ada85e7106c188830b05e63f7c4b142f3883607b418e82d106160c442d0859705e62b0c4b089311646167c18c82e71a050bce179885512b625944a981e9092618fc2ea816285e71a54168812105ce0bcc3a980b48837110418e81dd083622cc4b18b13164227cc24a812509b235343c3830d0ec22c940c8870b81ca34ca20dc4410836258458889f1024a1c2a3b5c4a119bd1c2e170807f1b49106e220831d038e1a5434285970e1621544ad89230b3e04b424a85d51dd23ccc4ac878902ce400c3b5895f070e2a5c20d470b80fe452c1708da48883330c17382d1088222cc4b18b13164227cc56c81e90246125467c444199860b9c16885a1088222c4561896113e22b5c0f280c30632048c7a3813f0cee1a440ab8b230d8a1b3c0b2830d15c5110616886950882248c4f589e103ce3e8a220c69505a211044ad8951166e3ba2220c2d123d21c2c22042f385e62af2661c5a120c2480c49886ad05a2330a830d2051271330e09181e30d2a05bc7dd878919861ecc38585d50c3e08a4444503f8d2240fa82ec2930f121e1438e872520c209a417a503f83c63f42816c125066236aa133c3190eae031c7c58faf0d9e00f40448266a053079c094849321cd407e0e78308a033177c338500b8796114a804c29302ae402c8934ffd89322b3226dc1e709b52b260f384df22fe1e2456d8ac90f66174c88e86af15a52b2656d8ac915aa174c7f4c63f0902058a7f0c49b1fa93f7e5908b13164a2b942eb863f1ff904860f38121162a3e8c56d4121898a174c3a98ad102422b827a3cb1113e23d1c56b4fa3827e3e8a7eac1df1ea21e243c386c90ec246840ab4fd18936174c355c6ab1ea13f3e0f38123031a06e455d4fbd85ce3d2a798c1e70246359424a8ee903723cc2457c69d115d169e16d917e8b47169c2d14fb7852e0b2a6d3c5d51b4d3e8e2fe8ea0851f07941474f7d87ee052a7b2c2d109d13d0e0a68f4320653d6e1fa911a9e930fdc88d4f47827e17f40ef8ea09def17546a0c12d014e35020a1c1431b053bce7348e5d076e35a2768c5fd1d4204a42ea81df0c3a21bc3d8830b0e260ab44514ea1825217543ee4e038d0a165c0dd815f02ce0f044af838707ee11e26fdc3f508e137c61f9814b88a211340a583609bd70cb4194844c9bbf0cb42e585029bb70b54450445b85321732220c8b322fe228218bc4c50d0a165c4ac895110aa257418b81430bfa07a406284df20061e243c283870ede1b9c367844108b6057c1f28dbd88f2257a6d8c2e71fce083c7684d6ba07e04647ea91489acf17ec0a081e709be3e743c4822921b935960f381251e923ba26b0c33d1cd9352e8a5895b025a248a6a4c5bf0bdd188e188807e8c3f188c33a861e9a8b11c40be83a09a7319b42f647df8fbe140a675c50319c70fcc76b498d8d2626325ecc4970e892d6e06c81da8e8b174c34a874491f71a542ea849111f52cde3c485d519c5163631f858d0cad1e4e149879294cb18fc8318589232d04862fe8120931b125c26b493f927e0a2414188c6927f29fc142889a9263481c53549298baa454a31dc4d5092e18ec3b8c287114d1d1635584d68d5b48044e846ab8f121e1c3d987970c3a12e633c8f1685e722ac1438a64816b47fc537405785e61aac2d686850bce19c4256847b10ca02d42cf85a10b2e0c3402b89b112ea26a44e2898f018e0e242308fbd0781015e17985ad0d0a1aac2f3830d00ae3d2c33884b9095a11ec35680b50b3e16842cb874505061dc482682e70eee028605089c71262478c4c640a1898a24fc49a8927014224a249fc1e3166d1dde26289ab12fa26244d380a18d2a02823b8c943124224fc4a39029048e407a3a2c96f12da24944b989690156059c2308f7d0ecd1aae02b83e100ae0f7c05a8f4b03e21aac3a2899a8d57015c179830d0622)) (q (ReplayFast.packedGroup 6 0x168405a80570b2e17b42e98cdb129e254e4a9830b12b2257670282571dd636124acc57d04a1254e03f81291b89253e2e98b2d16a617f4360861d14021ebc1859063167524c60f387531f462cd2494ca790ea62a0247dc0bb1af522be0a085fb05c23a82156c1650baa04b41569181031122b61498123027e077c0ab86c705531c4c154489d81561e32124c061014a0922411c6911045222e0a383f308b520be1fa8ff6905b12cc7cb48238ba61b02410c3f5200e173240fc5bf0295200e82782b305262eca3ffcb91174628747bc830b0c7e2e023f8c8cb153d1d9e0f18f510f121e1c38e8761057206e43b347ef8a8a1882376cd6503721bb23b8c4af1eb51cbe0f3816f0f121c5417091788ddb049479941dd85b6077236ec13f0bfa45f232cc5fd11f511860b785fb21d50bce0f3869309263d443c487150252175c15740b5816a0c5c2b1888a83670f8453541218d1241d2070c34909be40047c540b581c202d4090859f12b2015c3f78f2d0b3a16842cb868907b625546f8895d07c2253c0639061204a29c44a84121816a256c2cf895900ae1fbc796896301c21a1427482d102420c44185895712ca24a44a9849d0d2218fc32c87c30f8e1ecc397902f08c225744af84ab1e91048607083e1016a248c070895b12c6015c03f812d0baa048469c8dc082432154491895b07b6255419e89570176029c6b740b581c202d409085a1158a167c58680c700ae20b4796859d0b2e1a241ed8af51be22c641f0920314e2409456c4121816a2c4c2d08ac501c213a4168812106220c2c5928ae50bae18fc09481b315b240941f09202836704fc156829315821c42090c0b513e603842cf8b0d099616841f08b13024a13a416892031166409456c813f01be2b941868b250942409456c813f09d20b4426a889d1efd02d6070812109da03847b280e107c2038409083110b3e16842cb81b3158e20bc5878b15116a2c0c05a8819204a0f6c40f41b381c2048418889290b3e16842cb8691062e409417986dd0366079476888a08dbb0bcc34886dd02521bb43ee88a08ddb04a43ee8acf15660f6c40c91da8dbb2b34356c1290fb90bce4108abd160a208c4558ad1063246c20a9c7711571048607081f302421eac09080e109d20b4402b86890b3e16741ed815313ca27a440189f51e5a1a442e98df113da40bc887844282a703841ed84e905a21b7417383e10d5a048c0ef859d0b3e166c2d0805702a61a44842859d0b3e1a243ee82f31be22b4a356c1230b3a167c2cd85a100ae174c0a9c1df158e2c3c56d88b50632132c063813f0d5a059c36886cf0d921b4c8f881528d5b2c7c25386ac8dbb077c16880e10b420bbc1f080b50dba1a44376859d0b3e168434487f1115e1ffc1ed8df08fff22b45338287157d1b762e980b4831b063436e8f168243038427482d102420c348a5831705ce1ffc4f589e113c6175409f85fd05260ab48c582b68fff03841f080e109d20c5c1738121229601fc2d0859b061a09440f9859f05a202ec54b85d51262364c3ff8269045e362254bc8ab160a2b4457084cb027e037a498cd3909c51ffe44f8d4115710bce2ce859b05e61ffc34887dd827e17f43ee48af80ae3cb2418c38902da1904324846307ca0a4488b4825895a1a723f8c32d065240cc4124121925217b403f914b1b8103862d080570d0a04844a787ef12c625842cf8f2d0d2a25640708311061a248c4a981e302ca46944ad895709323d443c287571f623ebc4af8387095a37ea070c12112ca25844b180e11e960b445ec8956824303847a582d10b4204845628b210632167c26281e7161a031c3f88ad9027e20c45928311061a27cc8e08ae4906304840708f4b05a22c843f88ad9027e20c4589869303ce168456286850b2e11044f9830b15ca0a4c31f8ff515822c643c2911d1ea2120458e48318d2640a23f8c1211642015c4168f2d01c23d2c16887f106220c344f988310bbe079c34285ad0ce211ec7c88fce9063048c59081e71a991fc609080e11e963ef45368b2105a22c9422089f306162b941ef8af5160201947aa44418d26048c7f0412181c23d2c16885a102422b0c2cf83191616132c063844115ae04fc3f88311061a27c457181df02ca0a4c8ca86d08fe32b0c18c8f4b05a2167c591869115ae17f409f859723be340c18587f113e120ae7de81fe903705341f982cf231e40ca090c0e1088204823ffc81b1e5904867a5869505a21a1409087ff06220c2c56447ffa2fe2abc7fe89e082431a542cb87ff06220c2c09047ff83ce452c82b813f15a23cc44f047df8d0a1a2414b901f059d1ab61798b1f0c77460c34e444181c2106e7de831780ae07fa179c8310a0507760f3816f1e56106a070c5a100ae1a2417981dd24062b1441688b312c62c84061859f1e5a07a4220831d039207b44f980e115b2258c16a831681c32c3418c82cb05220a5c572816519c62c640a080e120f219cc39682f888832c844b185a1158a1a142cb82d105ce2b6409f831706220c2c5928ae50d2618fc1498ff515822c643c2911d149e2c7218bc96315b204fc59084c5185e27cc06f8ae5061a403c59241dd85e616840ee88b112c224c418b831d03da27c40e4859f1616132c02b882b1e5a079434482e10246110456b813f01be2b8c1868b2323be1a44842863b162d11062cf8b0b0996) (ReplayFast.packedGroup 6 0x11d448041b185c21a5443681231faa1264448418583ce1a5436e87891ea211ec37d813f0bfa131418c81230c92055c2e786c51d4e1c642c2903904d209ac368818504c500562d0812505520aac7a582d1016a015c20d83df0d020c2c2cf80b50d0a005460a8ba117c62ee42fe813f048e0a4c34d871f0e361dcc393844305ee3ffc17a8c290ce630b40d8911d1d42308a00ac5a112b2167c2cd8319016a015c34285970d22174c35680150d823cb40db85950ee20e7434e85fd0c3a1ebc83186e70c7a2ed200ac0150a02211442582a10bd60822360c5d30d22167c2cd86851e5a16543b8839d0d3a17f436e861d0eb61ebc38c869b05262ebc5d88fb117691a765bf8b95171e2e7431dc2470c751a061ef82d10b3e166c18c868506261a045f18a55109e30545d081df02463cb426580c7027e055c36287190eda1b3c34d844302be059c1488c29185a0c241fb8fd308f11a0618c869105a216742cf85970d12174c3408a1b1012291c2fe8f2d099628c430e87b70f5e1dcc37384430c7a29447be8a528d03174c34886c10d22048c2e981df0fba2e3a0c6c63d091e059c0c64649824618743d88713055d18ee2c48a84855702d414282831132167c48584cb00ae1f9c796891d0d2202d42cb82e10ba60bcc46b85fd0c760c2c473829320c61c44155463b8ba61a4444186c112050bce173863b0d390aa615481250b42166c2cf859d05e63d2c168864912b20c4c34086e90b3a167c2cd80570d0a1cbc3a9917f108d1d4e34a81e70a061dc48bf8aa909be295c5418b968e5f1ab42ea917f17311ba62d089590b3a166c0f380b500ae1a142e986ab120e11ec24086ad0dd20cb400a850122360a842f5884304122122374c5030ee245fc5c646ad816a015c2f68e0104ae3bac6be46818b420494154859b0b3e167420d82f28c9316842cd859f0b3a0bcc7a582d1016a0a0c02b86850616192450f875303ce1aac8bf8807142a1a0428146ab8ba61a54355468188f6120450c817f07ea11d2324c30b1f7a277446589d685e71a540f384c5016a0a1402b86850b2e192434e82d10d020b9c17988870fd223ac46d85030bfa04fc8658ea112321dc448942f38d2a079c262828506320bcc2e986ad0d561a540f384c508f612043c685fd0dba1ba431f88e30fca1cbc472478d8fc6234446a872f9eb6140a356c87510e618fc2fe878c8d03079c142828324120bcc2e986808d3b0c740f683128d0321b444a87d9111a140c31f877102c6120444b46498d2a079c262828505060c642cb830b110e21b43eb887b0a060b8417980c70c7621f443985fd027e1b743c486e90da23d4431e815f08f61a7444042a9824a015c1548f4b05a21bb40c183131e960b4434a81e702463f447ea847b0932120c3248f2d17ee20bc6014649865a3fdc42642a985c202d414280570dda0aa231dc68905ce0a5c18e81c905950aa634a81e702463f447ea89130fd211ec2418f2d0c762462092c125062216843248a0705c2048c3408b31027e0c343f6912705521c6a340c5a10c92167c09280b500ae16742cd86890d0220ac462468196be132c1888a0702460b841448a7d05ce0c740e4830d05962cf46ef80df02823b5c5b64649824a0c442d0868105c21f8409283110b421a042cf89ff05c2015c402859d0b36140c34a80b50d0a165c34486491f7a274c3568d6719c6280a356c72f14011926188887114f2414480182e70f0a0e1c18e8725038e072418682cb13f20a446ef864908f22812340c2e10b42015c37686950d0a048c7ea847b0932120c5a986811e5a0cb4195847110751a062cf859b0d0a2d5434e83f51a8917461d08470824b168409285d10b3e3d2c16885970d5a2de45038b5f0d220c2c2658b3d062a18fc4078b310fda1a02356c5a1024a17442ce859b1e960b4405a80570d0a1a544078931106634b40f38f4b05a2174c40b87e1061620d43564833a2fe2cb2407c41b02491ab6281877116723fa45aa45d1824a3d2c0c182d10b4202d402b83130d5a077c2e846ad96f21a442e986c116ad174634a86ed12be40fc4208f2d02463f5423d8483105e2dd2092c2e10b42015c3428597024a1744356859f101e20f45bc8a0716be2cc479686910616132c2fe8771167a432c5b8480f9a5a1f848bf868510663cb43b8874509022cba3f0d17f13ed1e3636e86e88d5b174405a86ad118a2de405281230f1a2d5a356d03f1a59174605a86ad107207b418e82e70ba223141448a7c8ba3079c05a8057107207b4185831d05ce174434285d3101e1f8445c8f2d0c7e1dc40b184811185203e3428289101e3cb43b88745090229ea41cc0b500ae1a244028a791e5a0b9c18e81c91f6e0c4a356c05703be1ab441e8b791e5a1a442e98123210a338c5b646ad83be060c05a80570d121ab4173831d03920c4c1658297106f44b410146ad8d2a3f442e8ca8105122322092c5a10b2e04942cf8837107223145bc8b3103ca1a442e886ac90731a544984837918220dc41c8b6b165a46cc5ae41258b4202d40928a1d12520b9c18e81ed14161d4c503492992520a2446282f3119124a64948a7c94f321c414489d2943b2304500828903da3f9c53c41258b42060c50e812500fe17b418b82e71b4d28760ef8b6712bf2dac34a8fd08ddb1a5437649538b422dec05a805716d22d8c2f68952929f))) (q (q (ReplayFast.packedGroup 6 0x25dc42b8289127604944ba84e9204a0b444b3812b06220c3449287eb12d2078441682ad12e104ae81289670bfa167c4b784cb0b36165c4bc86910ba604ac492830b12d229944b6412b92f225b42ca8146824b215c05a8057024a0c4449280a50d2a25b418691c702ca25a2092c1e912f20494492819312d904960f4859f12de03143fa8f2d0d0a165c05287c122621e143c387570ec20f0463f9049070e25cc0af847907ea04b44b8400f8b4202d402b868d0b2e04ac092893f0b3e166c0a18285121a247c063818503e6409446c8209110a0c2c4ac88e90b2a241412382930b1237bc14c8011001e05c40898b5a8413409446c813f09d20b44091891f120a0f6c36c88f6830b04ac09280b502860a140c2891e83633ab432d418592361a4c82a8905092e16247a887870f2e0614442830b0cb623a20c2c9051236415490741438b4204ac09280b5127e231c2d08143204a2ccc2cf8ff300ae20fc7968b7b16c2166c2ce80b50b2e1a242ca8b5907b616245a689531be229c45b741438b422ddc2d08b7b0d26167c5b081e51fe602d42cb8b59092e16240548f5122421e1c3c583470ea21afc1de80e9065e014c03081431699051e2c48183015623ea0a1c565070904ae2d080b50b2e1a24188812b0b3e050c82a81471412231c5b080a502463fcc2658185063a07241868b3f062a05940c486d30eae1b3c1e18141027e0d1c5b78b331de21ee422a4185918e167c5b084cb016a24fc1888a0902460b441738b33027e037c1868b3e828f04ac05a82850b42167c48680c7062222140a1893f0b2e1a240918147063a0724186895911d2059412382a11bea0b341658205052209aa0a3c311110a048c48d905505a20b9c46c813f120a126455d41438b4204ac05a893f0622015c274902507b60c34168882d00fe0cf40a1828516a1050e4428911120a40b447b412b862200542d0830d12b220b403f8057025607fc05a8285062202ec41684e905a20c3402b82e707b60cf40a1887910ee21d443e8331048e04a46c74143850a050c46888cf205a23320a1c1df02460a1409f81570d8a1c6481c912704d20a4c69a80ab11bd04ae0928311002a16841868959016a02ec416807f0b3e015c18b83db025622ec19e8871117a40b4460412b86221fac1ed84e905ce0c3416884d500fe0cf4095813f02861f244fd4143824634d4624825901be34fc59d8b390cd63bda095cb2b13ee2cb48168b28824b02d409282850632005427482d10b42015c2cb8689062e0b9c2cf859d07b604ac48788f90fd2236c0638f2d0286221c185895911d629c448a84ed028e17b448982990baa08220a1c13f0bfa243c26588f90d0a1a240ef812302ae1b1438c876d0d9e1a6c0a181670522245448c8df107ee3ee2095c057002a02d40928285062e166c1ed859d0b3e13a417382d10b421a142cb86890ba606c41858595025625642c482490bd617b42e08df10ee2061424588d5104e2392124c0b500ae25720d8c5d30d2216742cf85970d1206c412487db038a1f5c43d8f2d018e29c46f8887e849317b403f8249038a461c43e42498ba61a443ed41b1919a071443b41858d22174c32e87c30f6645d481785fd11a5049605a85a1002a049402b818509da02d42d08015024a015c0c2830b09d2166c2ca82d1036204fc12488c916d607941af4249836217f42f685a112b2005427482d1016a165c34885d3129e187412c85890f5e31f48318b388363005427482d10b4202d459a8b2b0d2216244a741858b3a167c27482d10d120614505880510e227dc4ff86911e5a07942fe813f1d4228041ed89fb1be20a3c501418589d20b441ed81850362071609181df0d22174c3ee41b1919209245a74185916e09245944125802a13a41738316802b06142d0801503620c344ac8f4b05a216742cf8311024a02d402b86850d120aa41ef81c5143620245238a31144a17f41498f2d0d361c7c38d87730e4e050c7ff8a5114a6051c40f83f708b5071609182ab02ca091c09181c5115a048c0ef859f0b2e1a244228b951e5a2e3c055818923921b4c09d81410eae2e6c7c583f3068e1152155c1df0b3e0c645bf884b176204fc79684cb018e055c36287190d9e40e40af816704d22ed441281c485530c342cf8311016a0a0c18c85970d123ef455189d9150e132c06381df0246091c0b28a9d0156062436987010e4a09d417a82910d9e081409d82ce830b1a540f385a1002a06c418689591e960b441888125016a015c20d83df030a0aa4123832b025247ac8bf82aa86570aa434a81e7038a0aac09f90088557167c34285970d12201c5098a0f1e5a03842ef888b142d0aa68bf8a0c830b1a54342818502463f5423d849909062df412381c505523cb4196832b08e2210a154c6850d12177c4108b8c838b01fc6c841b18b3e005405a8125050a16840d8890b0996031c18880b5050a220c0ef828311320c641708123061a2564473824702ca0a8417388d7027e0a4c0e2872d05e90a8602b8fab1b1909ae13a8fe305e906c600a8311016a049414282e1036209ac1708695050a048c0c28fd50932233a135d17f10e506c60f3859d0b3e166c18880b5050a0a0c02b85970d120c340d882e7063a071c0e482cb059a377c102826b10f621d4063824704ea1c2434c816e84d70b8434a868502463f5423d84990906) (ReplayFast.packedGroup 6 0x9a41138eb4826f390c20c8d98805b00b421181368cb7002485046599c52387c1b58d0c8c9338a4686836d1c7d18f66868e3f044e373a05ec1e31f25023e04780bc8c7700f401d8dcc8553172c15445d19c52387c1b48e3e8b9b40047d745a589062fc22c6c2db0fb914066db840d1b5912e60b38483183912ce71e8e1f1c5a42c471b44ad9c2a38fc30d8e42864f0ca4193838488c3046c21c445b8d2a347a22ac5d3086b1a548a286ae88370dac6b643f78af60f1c1ce43f5a24e06e417c43f3895a19c21b8c1e906e10eee2558f5686e3029c7af435f83ce0d7a106c03f04190d7e38591b881bf048c09f82db0526059406f869b0cfa42ec38d432d8392138a195c4ab1ed9045e2598865022e3cb2180c4b922e90bce0f4816e855b46bc7a840e99e0203a2155c69508c10aa608d840080ef009403b42a18d26448214bc1e922bd0a3e837836084f31ee487b843484ef15bc3e7426b863a072416641178d0a4062089c68d0d120b3c0ed83010d1a044c08b426783be04e2118c23b04620b3212cc74b06e1092624c81231fa9082629c836483270b8481f418d85963f020c5c011053d06260e49158830b37ac81e41479e2214e41c241278bce3a9a092c57b0741047e2e08eee81c31a3413b82790b490286346895915223c2204ac005000e0362025c04b06c100562be825280270a4c7f6400f862e004c00785a1016a3ef400a8311061a061404a898312ee24d44c889ab139602ac24c824702ca0a4c7b08fe505e90256009800f1f7a005418680b50b423d2c1688311030a03842d680570026003c7de8015061a025408f8311016a1a142cb86890406002489682990bbe173475383f508f6028208fc5970fee1ddc79684ad07ea177c803911681c3167c2cb8689136225d44c08933131e091c0b2829305ea1ca4396871d0ebe3fb48938f8b2336270204ac1850b42003c00a830d12b20c4402b81f107be3d2c110859d0b3e004c05a833d14ea02543ac85ad0b5e064c6b091911a4a349a04ac07f12ea26ec4cd89a91266263c198812d048e363a00ac0570b42003c7de8f4b05a2166c2cf8013016a1a1400a87fb130625dc4d989cf1e5a06144e589ab0b2a162404a80e1126a0c2c3b8899112b2271c1ce8ab681c3125c2c4869303c61f040558f790f0e19e437c826304d21d9a04ac9cf137a17b4751401580ae003c7de859f002602d43428597002a061404a830b01c226d43fe89cd130a264c2658f2d0d2a17f43b890cb139103867a582d101c22f6459340e18d2243444c089a9131e17f42c4858c812b061400a80570b42003c7de83df1e960b442cf8013016a1a142cb8095136a1ff44bc89cd126e26144cf89ad018e3cb434a902b03c602ac2fe80e1229a137c890903b238e270c3c383691392057c1f9875114ee0eea04acf4b05a202548158744812b1a448688933130226a42fe86cc802b06140078fbd1e960b440098015139a26144df8659135900562cd85a100ae174c0a386ac802702d40928283001e0054009809506222ac41f087f115590256009831100ae003c1ef8fbd012a16bc7d58057106e003c2ce859f002607ac53a859b00ae165405a8f4b0b420c2c4ac83e10306005409286850ee20e740c581e70ffe04fc0f384c50b4225641688015001e004c0f5859f016a049414180db00ae165c344818904063bac8c88127023e00dc89f810103263ac40ea831f08f6114c26c87890f0a1b2438e815b100639b40fa8267179d062e6188c13180a2edc31d8c2a82e310d421e85bf0bd5025602b80b5001e166c7a580130b420c2c4ac8fbd07be00540f5859d0b3e1ab42d6833d14ea064c1018eeb1f564644003800903120e8414c8129054a2f5c5fa8e871a31004e00a80b5024a0a0c00785a100ae063400989db1e960b441778123012a0f841868aad153e2a24055849915ce091c0b286d303161c943f9409593b6048c40a8f2d0b3a1a2455883e106262ab414b849b21d2206c5554013801e0f7c00a818d0b3e02d400785a100ae004c7a58fbd061a16b42d7895904063eac8c88005001244b401b91150532177c0c4819322ba048c6928a32802706342cd859d0b3e003c2d080570d1a1a240f88f4b1f7a0c4c0b88253060a00340088013012a076c7968df1029d05c600783130b36167402b868504063bac7d59191006e44fc0b883091bbe10e20c6c015149601fc2cd80b50b42015c10185ad0319064e6fb82591cf906360c4800704a506266df82591b2106161f0800e82e33bec2f5414784a6001c101414383ce0b84355413982460632095c691092e3d42092c00f0b4202d402b86850b3e166c00a883f16c23cb409c8311061a282459f81df024605945ac80ab03121b4c3b087250eea1e1c0958b690bbe20c45b984ad024904ae0ef849f09b204aa09cc015001e168405a8b7b16b2205c095c3e116ed005600783e1002904961fa81390ba1003e2d080b5001e0494142886902860c44428812b10ce0c3405d885f10b6256441680ab048e218c03f812d1a6904ae188812b10a1050e092800f016a0a1402b87d51e5a0a0c4298869028e21440a1886709d2409416888590bfa21ac36d885e828f21ac348859f10c2132c18c85970616216c179863f048e21642fe87928287003c05a8125050a21a4095c85f0b3e218434286e4824b168400780b500ae)) (q (ReplayFast.packedGroup 6 0x25c4123898b061a26fc0d8826f061a26fc1458207137a174c34880d5125e19743e286fd04c5081e10389bf12b6097c1228f67061a25c4123898a840f256c06a892f209a251412f824503e23d9c0d886f312e225fc10383d9135e09cc38186f904c7268c055858904c9097e0f8831d12b60ad44b88263137e097c06a892f05ce25141418274856b097c0f88db10569098e12f81f11f7a098c15ac31d23223bb41f6426384be07c4379825f1f7a25144de82630a8e0f7c4cc426384be3ef44a2895b04c625c41418f4b061a25643ee8de684c7097c7de8f4b1ede1c1212fc0d5125e1fe44bf825f137e3d2c18682d11316059414982f50e521cac38e87071fda26dc2688263056e0ad40df82051e6a25c41038945209a0bdc193868f0c1e182c79c87058fba16ca193c597001e09c217bc6670e5d098e12f89bf1e960b444bf830d13160a4c06a892f02ca0bd4394871d1fda26dc268872b0e0e1fe42fa85fd137a41344a2826312e20c9c2d08f3d0567199c347428b81aa24bc23d849b1f2e26ea136c36f2119097e4ad825f01aa24bc136897104eb0f641f089af13763eb47b487c084db035449787d513761f044d18787015616243e64263840e0acc15a81bf0cfe09d212fc0d5125e06c43ea89bb0d26078c24d8f5113461e1c05585890df2098a0d8cf4b05a2035449789710506251482683e1137a40fc4dd40d583da0c444df828b137a412c18e86f3061625144ad82d112fe262c149863f04da25c406a828910c61f547b389a3137609142c484970d2606c206ac311137e0a2c4de81ed209625144ad831d05a21bcc4bf830b13160a4c136897104be09142d0827f04fa035410e84f303fd097e18889bf051626f40f6895b0de625fc185898b052618fc17b872b0dfa097c137c589134509b631f8283040e091c13682f70cfe1cac383826e85f713cc27e85f085170c444df828b12fe0fd4185898a85171f4c4ad8311137e174c30b85ed05ce2514185898b0c7e0bec144828310c625c43ea8f67137609144d18497051616243de87251eee3b6a17dcf6f0fba07f47768e4b1e7a001c6af825b049e37a2136c63f048e09b40dd81bf05f6411415c426d848e18fc13687050e061c743939011057120ee17486090c651f9616e82e1153d18e63f285d70c7106c60d882f6907314cc36d86e4906b158c17586329067182416548319e5a16ca417c59919d11ebe51c8bf709362fca3bec0370ef91c4e0728712815f02bc3bd43ef8b6e0fba125c7d507c5082e105824a87eb0b5c14985fd0c7e0fd43d7917487eb1c6439283f48bcb072418e45dd8c0e11320bec5e50bba140a0bcc17d02f1201e0128806905b181c319482b82ee07b40d741c585c20712413ca310246266a412c3430a060e6423b482183960c7240fc5bd0b7e446a3d0c7a1212d206e290833c852b0a5403f417982f2005a40bc80f1991193e0038db48c9705fc7c443438c96193c2814035806a0d0a1f4c51107d1205685e8c82901f105c634439780420e4477383348117132c263808b0ae20e5a126c38f049a12921c8c4cb098e0e42404c4131991129626384c509490fa620683371df2131c26485b707d1201e04980168cab131c264840d0b6e201c3c144a58caa1292403cef907d11df62928340871f132c263856d071d0d3e26584c9069d0e46042839087d7131c264810707d50936760877c82d300f41a840878e46021c12681690d2d0e562b68394900b00dc75d4527818a153c84785490d2a149c88f90508d3b07dc34e48038c121a3a3ffc5f50d120ae410282808ffb0f640668ecf0feb01443fa47fb8012427a3fbcea9043d058605481608feb15041b047f395ee174c57a47f1860e404a3f6c4fb09ea15a23f4c5c505351b5e36b85d70ba62f5a3f3c9d500be24aa2e3cecd1d9d170e2e385c30d1d1f965fb85d317e91f862ba85948fab1f843ea8f3c81a342b408680d104fd1f8e2d084ef0a3e3b3c13e8579215e0c3406882548fc313a43eec23d02651f6e0ef81e110bd1f664768a8b00be26523eac4e90b421f54277827c8faf16f42dd868e8fab147c0f990b509c5063e0f080a5031d1f2629185f084e7031c13947c39936076a302c599040e1e3a301c6050c06140a3d8cf390c06176c31740f98c2603e23c9c6070c591e362b086328abf079480a45578aae157a3bfc5e30c590e6e1cd83ce8abf157c05f477783d619bc0d74773888e013c1b144538c0e114a3b8cd0d1c7e0dbc70f47678a7a1a3a09bc1371c3d012e27e804a8ebf1ab47108e470832366a03cc04700f11d6e7108e39081e366a3acc035067d1d4e2bf839c8e971a142d9472f8d0a1c7c2d9455b8aa6156c05f40f9829a14cc76b86db01f11cb62ac8551017d1c263af87088e3f15542ae80be8e3702c46674713807a141c114852906da4242388c31d03963b3a368c3290da11c2e7118d5b075638c2016c1a900591a6e16d869a8def184c7a146e98b323e2a373c64b0ee10a5632382948dcb184c8dd46db8a82463a193c5511e39051e19381468db3385c70883691c250f2e1e591148da7386470883b71aa11b4629c85028d9b39e46bb83ab1d191b0602391148a3b38bc5dd402b8a3a00aa357c77f0e6d1236246849918351ab63568da10826365a356c417082a389a29dc53b04311a762b886f70e611a06032815a8ce7) (ReplayFast.packedGroup 6 0x2c1a14831801620c20bcc00b02f105ce00581728e3f002c38f472d80161cb2301c00b0c05156e005855a822f002c08b45a38016168a444c00b222d221e0058f38910b002c794488180163c4a43fc00b1dc102fe00580be828b002c0a2487b80163aba00bc00b002d140e005850290eb04cc7b785b290e71584416439787560e5a438c4d10fad0fce32383f28ffb0f7c3fe4605850e1812070c0e101411fc60f3887081e314f407842638b42098a36ec0910fe109d61ba82748afb0b5c36e40a18afa0282438c49109b1123624f848c90db0b6c3aa486b8a1e162a433c48f201921961d5802120cd19fe09185e580be0562163c5e5058d0d261a487570eda0f0c33f8d8290c30bb403e45578016178c34185570c59216e0d480931f0521662d687d690af355470e83b71c65213e0a88d0c909b144419b484b8ac618ba166c60905991f3e00e87ce89b717f416d84da840f07a417980a90f161afc10344b9824612e2424c59f0b65211e00785b28257079c0954843840a09ca3d0c3490dd11cc630486308acf159c41d47238e620ea439187a081d306440f080e890833a444208e71076235b2366c6cd108639c41d78d6c90830ea44204845a09a003a421c3a7076a35d2420c3b71ae920d63048834907f0eac6ab483d8a1e45b23fcc50f04b6163c782877a8f9f399403447cd8ba6390a106c52f041910462088e7f1b82103c74b47c59ec61b2a3dec1ed209513e60f686f2801713e400582028f63072c7a24795847e3d323b4c2e90c120b2c0e486f28ea713cc27e855110611d0e2b087928e5f128451f472b8d1e11bc1bd46658cca1a3a394c51b0b511c4e0f886f2808f0de4023807c86f7170c20042b3879a0252023c047001e0de41bd82b30e261c9e1778f4a86f7011c007837b0b651c4e29e861320d90ace8628713056613cc1ec913a8e2743142b942b385661652386cae307ea2b5a12cc54704b10dee1ec837a8e0b3e1425f4047808e0de41e590c507b20dec22b83610b661a3c381c667210d1b062cf86c08ae715cc2ba868e8dfb031c2cc91208df316fc2f845a98b52140c2bc827e8deb13d483f465d8fe21a3a08dc11b1dad18762df84008a4f176c2f0850288af14f43038364883b08ec83243ef84423c2a1dfc4c1097e0e8e232843886530ca41ab8cea819f033c06483a086ab375c1348df286a700841a2c50b0a5644e2104c59f04110cfe01b833e864f02d42d94325864a0c9c444806510a90c9e031806112710c9652f88a500be2552190c61311250aa623282a885eb392c6af825b1bd10ad685b835482c30584452426588420992146c6f50e1a0a32156c0190e250a2e2bf846b07450a261e287f4812f025c1e4839e850712ac03f427788d61d4a137c3b71c9e09bc6d183b91cae14947a94275a1460f141a08005000e41ec1b0426f84de0a241d88283000e09bc1a08e5321463942137c283184a007c1d88275083e0a2c3be826f04ee0dfc1568d1684ef14a428683210102041c2db8e5306fe027468c8ded007a07dc13b428b984a09d42158e5a850730941dc828305163952156c7131c150a2e15a82ad0ad6309400f83b107720c94083828b007a1df41378e571ca6141c294842b0b06396c6f685b703ee020c3e742b7878a0d8215ac2ad09ea0ad2156c2ad184a09d420f8e54855b0ee472b8525055a0ad62138d18855b1df41b38c250856041c20283b1051600f472d8e5304de0e8c1d0852908ae0efc1a9874307dd0a2e3be828986ea3942141c41f1cad09d61dc8e5684df0df472c42658b7e11942004263841e0a0212fcef50bd5085e13487948423119479141b589a23eca0d8c4971db505fe21e8ff9087105be2158521068903c6225836481d703ac0da80f081af3d4420e87690f0d035606b81b110c605fc4a2895b0512035449780a502de26ec4df849b017613046ac40d7842206c4431817f128a256c14480d5125e029406b89bd00fe098c12f8eed03fe07f427b85930a46002469e8cfb0456089c6a88d431e7a0ba410b426382fe3c2a12fc95b02fe251406a81b110c60a2449780a51dda3382108c13302ff256c06b89bd05da412c0e5856301aa06c43fc80bb134605fc4b88f3d0e223d1410887b1215e146c31a417f82de26ec06a892f093206c443180a501ae26f42b180c3050a40746ac89bf0cda19bc8ee85c882df035c4de81f302de412c4a2416f8362218c3ea897107b6266406a892f0442018c143807d12b6029405d8ce081af06c443180d5125e256c05281e11346035c3ea8971050a081c35c87010eae05bc4a2902507aa26bc7d88fad1f5e26e41228247070e262c328864b02fe3e020b7c1b110c60354497895b014a035c3ea8971050a02ec110886307b6266403e806319c1035e0d880d510c624bc4ad80a503c226ec0b7878b0d7e035c14480f120a6018c4d783d31331035e4dd80d5125e06c443181e102de1e1c4a2895b014a1e2c35f820712e236c44bf82d70bfa1d443c487b31346126434a80bb0c42151479e8585077a097c1e980d713323b141b78d69046a339a12fc9a301aa24bc4dd84990362218c4ad80a503c205bc3c387510f161afc10389710f121ecc4a28db112fe17f416b86950c42151479e8585077a187428489af07c603141b382ad0a4e3f5c3d34207850a030c07641b192b6097c1228f6704be))))) (q (q (q (ReplayFast.packedGroup 6 0x134e3b483fd074a1532268c5e90b7616f42d781d8810302042c144cf8102153a266c0810a71130e0408858897b02043f4449b810215ca247c0810e550dee040837a891b0204332448981021972241c08120f9120604085c688b302042e1443581021f5a20ec0810fed0ff6040880287f7020486343e7810214c2079c08101e50e9604085c4822b020408a435d810217ca187c08111090aee040853e8523020476e4239810221fa10bc0810c49076e0408ec88217020408541d981021a3a0e9c08103b50736040858306c1011602282391ee9059e88384f51dd50206040919121d9020687687dd21da059c040868b199e18b463985d9045e13bc77682ef057607320b3cc8d03a6201411190ed042e31ac040816709a2133c66b8c9719521444735835d0fba333a0e9d0ed232231020e6d0ed042e31ac04081671872122462582ad190102068768081199619b40ec867b199e3b1c38d85c10522074c87c84bd07f6107408f87c9061e185c20283a5187a30dc285822503990e966678227074907660b38c9683a70204665836703a6075e215833e83a70204665866d21da059c64b8ca90cf61074667836f188107362a5833682db1acc4324167891e07640eb81cd03a61f0c8c8816d0fba059c29181ff02da020466583fb199e08841488c41074b0e942858ca8874b32a41aecec706de42fc88687a6852302041fe8cca82cf1f7466782a50522311c0b38221045e31d4648835d1dd6317c1d2880519650e96072803b0a160dbc339914707560e921aecec70a0a147c292848919660dbc2a491890f3a09a439d883d0749059e3ee8ccf1d8e0a941488e991dda3dbc6598c5f09120dbc1db8c210e6a3af40b3416d82da31aa18ac0051fd5086e002821a861f0c3c011801d18650c3e633801b1879085e446912e84030aec1774167a17a3242083c78b0d7e225a040c16708f61a1c04086710936041c402843b02db3eac28c912e820f059c343847b010219c41ae81cd03a6041c87d81ae820f1a3477585190b65020623d816d02ce13342678081020e2ffc57f84d3042e0d7451f85e7219e43641018201000e00241cf911318a211646294201830e12320b6c1cd03a6433c86c81ae82cf11ec0b3835d039a074c86d4167899a020408389a9099a02040838167062228fa0b3c4d1010213340838bfb0282133c5ff812302ce05b424791c882db16c4187410788f60204240821706ba080426784e7020e28f409181410d0e0734267816d0ce20c342d88bad063a0c3c0b282d1239105b62e785e3086a3002083c0810902041c1ae84cf09ce080424189e703ce050434681d9039a130c18e830d05a2288c320816d07ce16cc18a89fd09de0a0218ac315018e1b847d243e784020d7410b808108f61a1c26685450b620aac33885e307cd139e86a892c8903123c1888081099e120423d81d903ae07340e987c309e20bb4273448181021a540e684cf09020c74173831117fa0e9c2fd81e70a2e1e248b845178f6615f48ba8b928903145c04084cf0622120228bc22108f613c60e681d302663bb489781ae89cf410c60444819542120454d449b81021334267848788fa2ffc603848717e511f624d849308fa300a24dcbf709022fc2247c1cd1eb110d60f382e108690d7604084cd099e0d746038bff091e28fa1aec35d1486120451e448d8c3231c2244cc99054a33721d3c9ad0902269a1aec4830936300a10bc081099e122410b84950b49085e51e847d1471041e04084cd099e134c5f58bed090628da040c10709a6133c040839d1975041e26984cf01020e741d683a7020e085c2d884e70a2e32c210bc107074e0ebc34685b3042e41a46274217899a134c86683e2820f041c1d383ad0d1a32c41be85b2820f0ebc83540b1800a4252040c48d0aee32ec1d78c57091a15e463d8c8d091a02c4866910309ea109c79d8375006216c465b84ff1882133c26887fb0806331c01e80b90102133c26887fb08060c8c23d81071d8631aa083c1f7199e047400d8107086e000c38d86ef042d02c61d3848d0b62333c0ec85791e8a13ec27f88870ad631e4642876503ee0e9c1918ec7099a1344269835d07c6327c07d8c3d06da08a445d8269016232cc284908f0f3213c42db85b9194a435c64948bb9696125c5a74765874e12342bc8c7903ee32140ec8f450b6213ec27f8887099a134426783df0ff6100c65284590eca32cc38d826916e2125c5ba47658646333c763856b0a1216dc37187652132318a246c48d09ce22ec45e8cc1074e32c245ec3b3075a328a45dc4f509fe3ae441844e789ce31741d78cc089cf0ee41d68c50891b133c26987a319a60ee462b4489899a133c2448a49147e12145294489899a133c244848d17e50806273820091731a4c7cf46018c0247ea45bc6db0a65223628c888c8cf71454315911084e309c433d8fa4836316240f481b0915b029480d489987723892433c16710cd225e0f480ec9127048c69b46b5827e05041994583809e4392129c0a70d69027604e858304a5223611e8ed8851b095c1469128911716cc3b3c6890c5d16a625384e3039234ba199c3330419153e29b85150c4a1f5c2a6c5810a0513962a784e50a9914e629c87668017002c2d4472980161ca2293c00b0a4d1d4e005875285ef002c17b417d801605f2403c00b100d209600588248687) (q (ReplayFast.packedGroup 6 0x26406481d28587180c31642518b020c1a02bc05704a20b0c2d9919122ed0b0e00782510b65095e28d84c30be109467e3805682eb08741fe40f1886a405a02bc0f1060a05d42d9805704a20bb40ff4251906e1d9c2e081ff0406090c00287691f8104862cd817d024105d642380f181e23dba09cc09915220c1c0e982c303b103c618280f1027219ac33385930b22234400781d90c221df446981390b22164c333866b11a2003c0ec80f1040608bc0028175062e04e418880bb061a0c142c882510d3e199412b85a482eb13341b1860b110d04e618285ad02ea0bb418285ad02ea04e40e3c4c3202d05d684381c6827303c43be843b01e204e428f859509fe15dc0ba843f065613b486482030d3e00242008317060a10443958285168910fe18582e70b5a03c42c28317060a0f8c1e788510d3e11ec41a843f050a233447a88f70b4e217221fc96b168223645a54175a10e16b4182831b05ce10ec0ec851f0b2a13fc30a857702720c2c0788317009e111416283d5079a41a486481d3087210440cd80d50eca1b3414288d516b104e618282e7087616b407883170626147c857817507aa0b1434f8203001214fc1849183087e0a144b58b4f169227ec5a681e5027110fe47c887711ee217441188ec858b422423b4175a10e16b4173843b03b2147c2ca84ff0c2a15dc857831301e20c5c1f18175079e07440ea8309087e113a0bac3050b5a0b9c21d81d90a3e421c2ca84ff0c2a0c5c2bb8313088a192c86484390822152a078c30502ea19ac33385930b22234400781d90c22234c18b81750b22164c33588d1001e0c3433381d9060a0c4433783d3063620141018005000e002404a80f1215a074c0c0847108b2221c29e838482eb0c1484385ad02ea071e18e8243119e147c0e381ed215e0b141894175900a16b4182831b05ce10ec0ec82ed07b6421c1e98585062e432428f8203118e1654002809509fe03c430a81d3070a460c2228411087203542a581750eca0a145b48b5316ce14b45b5454b8a960a143f588c88a97152c489891110fa227447e421f9e6e087a21dc57511750c1e1838250862f10ec18b8845087710ec1ec83050b0a41a40c4913f0b5a44d41ef83e107f603248108477100a147c3dd88510d3e07fc101859508f6189400485750f4e0c247a5904d11b70b9c41a88db0faf2e9c3eb8b8491b7231446c898712f60fd44ce48d98a5a079c8208ba8918b2e0c4ca85a717851e9e462853e887710ec3d38316814307c405047a788763dba23bc68d0e060d82136c03b04d910ee42288d907c20f641ef913f060a16b440290c90a3e080c0028007001240848568f4b209a0b9c117853f0c9a19bc335866708ee076434687f70d3e10ec443860f0cca100c12b87a68877116421d86cd1775193618990870c9a0c2246cd069108b21142d948d7899a0732127c24f04a2001c27a820291ab2cac2d38b5691a7090c15d88ce91a30bb431748cf8486147c84548c7886a3bba097c1db025e0c5446342c5863a072410e81d9058a0c22465c08106c51e9e21e847108221e9a464cb6714022da481d8b64918f004406c48c5858a0afc121441d857610723ddc66f10a113be07e80f503a50c1618285a10b661eec7a281cb09de0c72461c5910b26199c460c61103b10876341830305950126024821c917b0c2c05d465b800a1a322fdc1fd03fe00142fd419f8cb6067a45dc51f0b2922161ef848090ff0aec10e4865882a102242cc40908323a0a428c1cb03a2436a326c5750c9a140a41acbe3106a2f9241ec1b50c1e140a41ac99f0b4e2e22401c4191af90d5e1ab8542860b16842d9851f10060c341828202900716843f485b28fef10141bd84108fd3147c85747d787ea2f823e1c87711f221740c988f68f4f28ac5eb8bd520762f4a3b2c913122223441fa88e28e6b0e141e98e728e571a7c47845a59a8e339c6b685a51af117ce2f98d288e373c1c6734717805e450a370c6e11e0e339237ccd690dc30974734468f8832105c73c468d899a0d82308c6110c1a140a2bfc57f03b11a2e21a85ee8d0f189c0ec467b82520562182c0070e2d026618280990e2d19ce33381d8862f0c5c2d9444ba20e13d4726404f809e112a2dcc0210b71199667f8dfd1b8e16946fb465d803a142c8e146438b2a190c281462f8c0618ba320c0ab015221da312c49b091a1652078c0f10709023e047913e8c331d9c2e445fb89e608722f9c1511b7d17661d282c50b9b126c28145c79ce60e120b9c21d02e605140e940318b42448c0184199834606640e94031a2060f7c01845c58a3616542b5c5930986197c2b545c38a5216e2018c031017116ee15f853e8b73142c89c45a5807614ac114801d0a1646242a4828522ad160e2b18cfd106a15ce15d821e8ad70aec281454f8c6618d428d8602802f043c00b454d8a42109437c454b8a9604a409688508a97218c091887c87cf199c1f3453f874a0a72225c44b1f9914e6212881a8a6317343e045178ac63cf212cc69503d2018c12c4501878a39ca026c04d0092074a115c03d04560db40a8801b00d112262888f40881312242048db9082636a2204c407081236ba244c5011b8512062d081f11e96033479a848903a6120476585b309e613c627d82bb0cce1652244cf671e961684182809909121c5c12a8f3d0c521fb2273c60923dd) (ReplayFast.packedGroup 6 0x164c44380bf036901ee2b1808900f6011a044d05b0ea618641ae852680f7164c2c8856b0c5d017641b81d8808f3f1c1214031808e08bc018404d907a0762022c72d052100c602380310a6e07c44428f75008a3c6c002804d0166023a018c031019e0f84535893903ce298402e8311061a27446798a5c80bb22140f88031019e0f8453581e714c2011c168821900ba29ba02cc59301fd011e023823d008e3cd416880cf0062296449c831900b201ec18883d9061a27445318a5d03be048c0b284cb018e3f740a080f914cd01ee01880cf127215141688a6f00f629b42e9861f0f6e1a640d980cf006204ac530407b85d2016601880cf05a2036c17786290ac215642a883d907c216bc11c8058808f011c03d82e705a2033c018893907c2298453581f10de60c4453689d10d2a092203dc04705ce01ec16880cf006224e453789d107c21104535407b808e0b4417381eb019e00c449c8a6f07c2298453581e700bb125c37986ab14d9011e023803100f60f641ef83e10efa02b41f781f101121df42c9805c815b3cd403d80ad05da033c01889d10062033c49c81df14b604fc52c831905a2048c18683d914ba298c0b284cb018e3f72056c31100f7011c79a82d1019e00c406d83d907be0f8402c877d05da07c41f7807b011316cc2ce881d0d3d01ee01883df07c2036c06782d107b2016417683ef0efa147c02ec2c50d3d016652c880b101a24e452d8a6f14d6298c5308a5f063204fc34984c503ce45bc0638599105e125c39090590f0a1e1c53386fd00b201743ab86cf0ea20dac1a58fb11f5e057c0828a69070e02241c580030d2e1a8c359807b030605947c2865114b901ee35380ad20c60ef42ff85870dc5011e0f88f3505a20d241ec83e107fe0b9c07b80fb07c20f7c1ec80531e6a033c0188a59127229845318a5f00f629ac063804703ce1b0417a8a67029a1bdc08943ff80a6033c01882e705a2296449c8a6f14c2298c5358693018e166439081e7092e050489091d114cd0fbe4aa8af51596169c579434984760d221f6c6030efd0d2602982d1019e00c449c8a5b027e0f845308a6b03ce1c848188a6f0d920c443c489d109321362137cf3d031104062d0853a81ff180c161865f03b1026e04d839e808f16cc2c980ff0056164485686110a8612340238e2e819f0884776826f0b5a16bc1f783df0b3e00c42cd8685044207c408080cf1d320fb44208ae884df09bc1a443fb96022bfc4ab834d15f90d262d982211edd0c0e181848281971c4c1a440b383d600340658149016604021f6ce9903fa0d5e32d869e843314ec10c90870b650d2611087271e961f74110888506ae00c41a480b510e90d5e10c84f309e21d4a1a4c2211b9e38fc78582271a190c2632381d8860f259424b895685eb05040ad83490d8909b60be881a813322dc1904031813200c47b7426187fe1042128c43d0872066c23484be848310d42f4423780ae385210dc60f06ad083e29586eb1fe1076e0858115087106260ff81fd09e6086a0b3c4f309fa17a2050c94d05c22ac204cc0311dda02640ed803101423cf422540a183b6059c1ef80310312120405085b283b700c4099419f8fbe044a0b3c0311e15053e2dc8d568273149476a40ff8b22164c05f88c081c3199c3f04031a09a00c204ec527229d00c601890690062027407083df0efa03f41f083d9005e458c02b80ff02723bac27981cd0d3e0b9c26188350b12390209cc0e1013a0f7c3be83d901b6088402b82430fea1a7c71f8d0d1c3e197471440ff8062027407083df0efa436406d822100ae16cc7758ea70a0a06b40cf8f4b045e04dc6e78e3f1a1a09b470f40e1860e00c204ec0fb0063038404e851f0b5a16c41ef83e121921df407f8595093615d489f85850062015c3b88f4b040600243d3864d061244d4428847b11b503fe89f80570cd619bc3bb875f087a1dc45dd8a2b0156355a070cfc7013903364d6898907ea25f2064c50b0a0e389204ec0310133015c03acde31c82096c6ab407180ae0bd2035cde11c32096c6a8403180ae09140708585013201ac04f90230dba098479a820f0df61bfc38e869901f63d2c11b82d1006216841f080cd07be13bc3fe81d902761a7c3ff897b170a45c45c3406b81c201ac1f6818907f501ae0708f4b00ea01ac0388241046a3cd42bc8a9107c202741ec9021002209447d380570b5a03fc015847703b2032409c85d1029e182c30784490a06221c325851b0616076c25f87f708721472070c0e10b423cd47a582370b6503860b38f4b03e209bc2d980e123220622137c7dd1e9505ce6a7826f1c1d015e0b985b100ad05ce02b817302650a1644d8061152909763e188f484974494775417384ba015c2b28173050a08dc2d5824a850b015c12e82330e21097602b8e6300ae15943be80570aca10ec3ee855d1f5611642b182330aaa080c002825d06c642e437283c502e61be44208df5050a25b212ec25d0a25116622c86e0865711140ec425d86560974745451382e62174142896a88770c1c02b43fb83e203220b9c1730876015c2ac81fe82e7003c21d8874816707ac0cb80b307f605ca1f3c5130fda15a41f38594898723145e044598e3609742f9443f8a2a10d42f5443b80ae08f47a5441b85ae249a195cce7083635ca18bc5191dd5046e08d8ef0860f157477540c9a042))) (q (q (ReplayFast.packedGroup 6 0x303a13fc68904fd11fe2a98541070911f623e847f092e307a242c491090a127461642df80ae0b7a26bd06f09ad161e2178d388a2b07847bd44d18a2a1342181c685060516062e382428ad715ac4b2457f85c617922bdc0a51aa115ae5928adb0b4e2c8a2aac0a71155152e23f89c88a8746ac0d7453b8596427229bc5fd027e3b4a26bd093100d1336266906c82ff05fc6a9404ba0ee1adc02587f509e6437a0edc04b0db5041e08384d6836b076c0da40bf817e0132219ce43058a18e2203c43d08660444680427b8eb638dc2038e1e80971adc3fa8881009609ea296c0331f9514ae6768d05054a3452135cf4f04d514762418450826b001c09a40bf8d0a02fa289c999151e017c478450582ee11ca082c1050f5d127e05380ea89071a0c344804c88c311841d58db308323a4a19ac3350b1d028605082d505c22b6220dcb0105c2255a1e4c03109d50efe1a1847886c722c405389f086ab240c0528a3e85bf07a445642d7811e1cbc60342c7821e120a0b0c1611e1d0a8e7718d6882c319040b0406989d201a41aa426b8792074a034c0690ac60ffa130c057093d07c60f48fa880d301a41aa417f9ab60dbc67040698b6201a2050c95105ae258a034c41b01420c740e591251f561f4c2aa806906ce07c40188eeb0406001400380090a0a02d41f182a30dca09ac16383630c1a34f41e785eb077e05fc13082df05c22c4a151c0b50a7e144c69d82a31ac5144e05a8df50a7e039467882a31a311416191830712ad11864018d3a88370284892855500d2015c20d83670dca196423082028837092c05091251f561f4c0f88031083511de23b87828837015c6ab83071bea3c34052841a80d30d542d8806884971f4c103406983e213bc1ff824b00d213c64aa82e115e901a6892822100d1127e6cf8d8b04b634da0a8c1511b2d01a602b83231aae390470f8d0d1b9e0084287803b0ef63eac034873c8497092c1ff40698d620c1c03441f186aa16c40f84355848602820f8c1f1046e00c468e849f1c2907c601780311cba39a470a80570e2e02e46f98355012607c2277c56507fd13ae6ff85b281ff039407f449f9ad23bcc8b0448d84860ffa19acf050669120634a85b488ef3c1443544698bbe179c28141f183e23982230c00506c511661f884450895105e29084f11f2d102620480ab015221f2204ca39014a23f21ffc4e90141013e02783ce87cf00c41f143079c2a213c6cc42df92c2255c1838e9a85a7143c1db918c840f00c405d40d583b2133430a40a187ce02841ff849e8143081c24f82df05a6081c1f3849f07a6028402b8031139621a40f489ab136602a482986bf0f1613647e4847b09220352103c1330142015c01883e710a6252c4a4820709d612b2050c03107ce0b4c11b82dd23da0f4c3f282e100ae2ab444d8aa50152414c35f878b09b2263424c84090141035624080d488130c444ed43e787ce3f2431a43e78ac20b4e1f384ef07ce1024169813310750f9e20b848d1f92015c1f3847b08b21184018846912962524429869520a21e2c35f847701420c4449080a5017a06ec44b448d9f92105c246849e882f3f2420b44f188560cf2277c3ff081113ae2d085b30cd603c2103c93b040e250a204c03108110f9e7e483e708b1127e01c81fe89033a6427581fc87cf105c24083e7091b00c424643e780620ffc02b846108d2252c1f384ac8903105c0188481091b0b7416f8461133a018c4344481882e0ffc018846108d2214c4a5894905e61e1c3b08477014219c418886471242251c0528c7e88ef015c3e6446985c20a12230cd2b054e44dc67843ff87fe0b7416f896288b3347401882370649105e099863485a7105c16e82d312a1105e49c82d514b510261928d1c84371a4c2da41a5825a04a4496419b834a066c0e941978342065c0e941b389e63cfa05fc21b017d02ce0598409082e06ca225c3bd073905fe21c843d02fe119487044498f7210ca21dcf031721102e6ca8e1b054a381a201c4031aa62264710440388060ecc1da8d5c880739141db8d58864f0c9c42b43ff94da0b8449c43e18bda390a1efc999024628aa1ecc2e11c290e8e1d1843c877b15ec2bf438b87161d7a0acc12302b10e2e2328e3a803f007c01180211a6d0dee1fe887e86bb043c230428d8c120a3206ac2dd01a90d2e304849a8693072c1e74327864e3ed46ae432787520c9a145c12505160762193c3b11aa50c8e70f8d57076e390200fcd53003e365a130c40504c10bfe7138e350756357a17ac0571c5d0b2e313849b02f90b16716883f1c3d0a36174826a83ef0edc0fb425580ae1efa124c53d1d6d04862ce812084730b8433d421980ae0c9a0c5c2ff09ee13d40c58254815f007405741f78ade1fe2043c1f7010d039e02b80e683e3143c39141eb86461a7205ac0570169054e02b8152820b023c0828a4881b303640e941df9cf239fc20b8daa836b10e421e84af080505160a282ca8367102c4328e7682f7130425f84690871033606689aa82bf041452a849d149105362e087c8825700440bd90d282272f0c5d28bc507ea2e0a082c49f0946308a063c0c7146503fe134828c81ef1a7c5e040cf8fae2f8a04ec7530b66166c04e40c7944228d41fa8a0e81673a0c42c8e750811023e26a8a4d011d02b608a837a811f1ebc2498495148500c60188f4a8113) (ReplayFast.packedGroup 6 0x278415589ed1de21b94309871f0aba0e94187410f820627c408789d1043627cc0a1c14313cd086e176807a821f00c408189f113d6079c110810f13e60b3c4f282ef13c2086c55a42ef85d20a6210dc6c90f12086c26c42cf821e27cc2b0810313e227ac41d914b13c20b7468d821b8922279a087c2e3006221bc02f810313e21a548a58fba82070b047b2821b0faa277c06181e50206043c4f6814100c20b3a081c7d505de07cc18e82ed020627ca177c5c70581040e081821a83e33c2c6864103806221bc03081e5021e27b47b2810303e10b3e3e2855e85430bb431a426d82821a020b6c2e91071052e03e8d0c821f043c4f9860702da052c7cb416d810e07620a5c3d5010e0f6c303816d029613cc27e85510c4a20c20b6c63708f60f544f489e707ca119c4f7838908ba1de43ae8fb102d9043e087821b87b62792087c03110de043c3ea83d513be171c4f489e7204a278443688190d8a27ac3ab8edf1f6227ba087c10f0faa277c2cc81f0821f0b0408781f187aa27a20b6c7d513bd043e0f28061018a1f2c35e86b90d921d5c43683c323a22782043c0b5010e279408789f30062167c2d0886f13d2277c491806103ca1f2c35e86b90d921dbc3ab886d08861ba44f091d113d9043e04389e5016a165c34480310b3e166c2ce886f13d20314491806103ca1f2c35c875707820e1c2d685af017618b44f3826d064d021e49183db010d035e03f8d98810f27c408789f3010e27ac018859f0242035a087c9f1016a167c2d089e9059e277a06bc4d507c5021e26a80b5010e2794018886f00c2167c17b89e9043627d2043c367080a079c26a84c5016a165c40080310b3e168417b886f13d2277c4fa810f018a0c6434981f10542041c2da90030f0a00f400c805f0e0227443c78fad05de1ad42b885cf0d9e452c043816d01ad0bde4f881e7016a00c42cf859b0b42167443789e913be031416789f30a4e0bbc4e8805f01de1afc3c587f113cd0bbe2b191dc859f00c4437869505e616d43c2805300c2017c38089e513a209cc2b282c71f7d050e17091710f121ecc16782c703ba278405a8695028627d417b88c303b216cc2fa87ee859f0b1c1ec8922858f0b9c49185a713c1050e24b814312450b06018886e857f1a543498b24857b0b74818403f8a5e00fa15bceb301d50a6603e83fe84ff3c2c1ff42698a6a0ddc15b42519dae114413f9076847f04541324233894e0fc42d484e30d06475a10fc1d9057e12f2105c233047e01a2104c5ad011108060b08d5683f734ec6d983ab1b55046649189f113c227cc0308118836b357c1db8e26833f10f40cc887b0369060657b8acb07ea2b7201fc269007e082a097c0850729043e0878495092627d2087cb23094227c201ac5210069026e236809a81b303646b88d81076635fa06cc0d91d0a0ed475240d987720edc74040999c96383c1528d9e80eb02fc087830d07e601d4188864f062a0c6c04c835d1ff60b1c0c082bd0b3e168406c410f80ea02641ae80bf093a04bc18d8303192a043c1778201057e0af40ec859b0b3e168404a870f033e0c4a097c1ab0616112204cc31b017e127403a836707a60264110856505ce16cc79e8ec30b3a003c10f812f0806387c6e78d5706a638fa097c423035622240fd812e813302fc24e807505de3c2c44683850b660264160820881330b3c79e8098821f043c17382990616340207ccd0f1c8a38846ac81f71bc901d605f83a304a210e418687b907e60f4c1ed8367093a01d4110856505ce086482d85b31e7a007c225859d12b20c9c10f83fa80eb127403a837722e6169203ac49d08720c341f983e507a60f6c10c905b0b663cf42258959064e03e410c849d00e90e8e8a8843c84a302fc21c843d07a60f6c1b3849d074612fc0f6830b0f7209442f282210aca0b9c10c874b20b616cc79e841d003e112c4ac832707f711f42198255068a387a03ac07507f51796185849d0b4a17941bb91728bcb127479e80f981f20bba1d1c36707461794110856505ce08642d98f3d003e0c9c2ce821f1c7e387c1a28dce8bcb10e41f885a5826616cc78581fd000a051a167d05b0e6a0b3a24ec5610939136e34984de893b416c83a448b84763dba23ecb0115fe255c2d38acc817f3dbc11d80be88c318ec84643ed8e1a2c82165c0a9020d02fe7b78565017e0b2c2d683ed00b3164402c43ed87a61594843910908c242743c942cb8aca0b2c2c8859307d90b2e2b283d3210e1184165879288c315941c2836501ab147c84440bf9ede159406a85910b260f4c1c285ad08c202fc2c98203000a0d9429e867288c30e1482f804d0e6910ce6ea8d87054a372213ec27d12ad0c8623e8c230916306a068c0d10aee41cc1d0427d96022b348e68afe81ab3dbc13e85ad01aa442480b851f1dd616542bb843281ab159406a838484fb3dbc884901705ce161402b83db0ad60c8426d827d0bae127473f8e9d0976456c8a8841108ca1182190cf6f0aca0e1405a80d585ce442480b851f1f56165421c857501a909f62dc830b0b4901267a2804904f908263448321059e052410445c780ae277c14389d08b732b445898b1507ea2b8226dc95715fe2c0c5668b0109b62bea2d2cb1313d62c4472f8b1481ab126c22280d48b1f15dc086839d215a194409542418a3609020a9c15314c1154e26284c90996)) (q (ReplayFast.packedGroup 6 0xfee1da8cc887ef1d341a743e58826106463643e3899613141ed83d316150f0e010838e874f141c1128548871f143c85243518996132401e836b06a10a861d4838e82ab018406f8f9502a90a5e03d877082cf059c26888cb0d3d0a0625a84b70bd909fe12b82c284fb0b443e9415b80c207943c4878b0d921afc0ad81bf01bd06960d28a388313062411241dd9b82186c6ce41a390f2290451b8481147d054e20a83a681bf07947d040878c56068a03dc1dd040a021c03d815301be015c3ea82ed04f9077604380b502a6037c02b828103961f54825847c810f01ec173815280f702d40a980df03ba021c0ee815301be158c28b829700f60814023407b83ba054c2b1807b0c6617d402b89570062229c0f28b03159a04fc57f869309be1e2438e82d50571077602b8b0100ae255c0a980df1b6213a456681dd15fd054e13f80df0fba054a14bc7d501bd07662d086f309a61ec20a9cf6f1e79037e0a983c30062015c1f188a7016a2c0c10d831105422c0420d812307ca16cc2a2871f03b217d414b8aff204a0c3456680df15bd0f9658080890b262bec03f85d50d1637021f1c05712ad0f0e02b895707c6054c1e184d500ae004c3e987bd05ce11f21f1c05707860d7c1ecc031114d0f0e0a9803100ae229c4ab8aff03ca20a481283db1602106c5668ae90d22174c2fe813f00c23b4a0a9c03100ae054a114c5a7142106960c18123034a268a112c2211e16088e31e82250452088c6ee42259a4e18f41128cf6878341dc76b8e72874f104c6e043a587ee0f1c25483e68277102409d8012872b08841ca43a38bde1b44343439b884a35221cac7d900c6019442f41a38b5e10fa0cfc3c50e7d02be03a83e68127068c04984650d4202bc04b84ff033d089e1b7822706890e260ef868f082a3a721b9c7e710ed0d761a682751d110d361a68e8f075239ea1a9c0fb06fe01021a6ce8f076244ac6bc433b8b62153a19ac6890b7501de1bc8076809f1a2402740d381a60e6a195c50f06690ca616e867e861f167c1f343038e9619c42ef883084273aac281821305390bc60188f6f061e2ba402b82f1174a0c2c05d90c906050bc617883130fa61ef41738112861f2ba402b831101763dbc181808900fd04560778f8d0c0902de0e5904a815f1a8423284ff012e100405b811480ef0f1489d400186de142c8a38001015d010e2928426808301dc838804100860662044c0890efa19bc188866b080d0c0e0b089951126289a044c3030b2643c41e98031017e16c41c280690b0216b42a080888607164c19d820285fb00c467a42f79de2176437242c99ce60b220c0c18115e90bbe1d384970a9500d6218803485d70ec477280850f490b3e1748730835706ac260420b8aca1df410542c789061132160c5750c850af620c848885573cbc034428d9bb62152143c37d0ef909b61e28384847b1c24374420b847a082a12cc5db10610906030889083d7150c3fd829e83ab13242638bf882831abc19c404f83aa013a09dc55515f50466334824080eb00c403a410f89da0f9a081c2050b55004e009892281e710bc7cb40878c123e1a009c10313e2004c4fa8693010e00c443780f313e6043c4f681190282274402f81eb13ca22e48b5813b13c20ff4174821d843a0c4a0f5c5610e8621cc2d98871210e14ea0dcc1bf1f1d050607989f30232043c4f68607006221bc00989f5020627c404385c90282278409f88b913ca442484387430a3617320a0c5c90c0e0bac372834b0b8a212a08cc0f313e6043c4f6860705a20b1c2b18632821f040c018886f13e2004c4fa869303ce050426f87890d92043c4e8805f0579043e08189f1002627d434980f313e600c4437810f227a014c05d82ed0545043e07989f30ac6021c16a89e10c12139c14685c909361712079c103006221bc4f8801313ea03cc4f681410232043a0a1c1e708a9046602f82e30e4103ce08189f1006221bc079810f82862742079c10313e2004c4fa869303ce137c3c287750f121b2402f82e323f215fc39089e10372452c76b83f107ca27bc81b845e8027040c4f881e7010e0a844e882ab13ca0194018886f002627cc08c869505c609642a382c122be45c47ce8fbb068e27b42fa86790bf217dc3c487850f1606fc0dc9033061203cc3a487b30e4a1dd435f80ef07ca27bc4f183730c3e0a1c23182a50a2207ac17e4013821e021c2f1801313da181c3c9872d03b1004e043810313e20aac15089d1021e178c17789e1059e27940f3826d0d8a1c64186801313c50bbe1fe872d09cd0b3e15082c785ba2742155c10313e20aac4f9869503ce137c3c586bf021e0b044f682c70c8a0a844e882e30062156c437805f23f23e744f081bf0a660ca4077859304310b0615089d105c6040c4f88695227a017c16042c7855627cc150810f020627c404382cf05de0b1c89b8e9908720e141f2834d065627b2177c2a1021e179c0ff42cf8a8a0a844e882ab13e60b8c08189f10d2a079c04384df0f121ecc31085f503b10b1e1508f0a8557043c2ab808703b2181c4f682a113a20ff44f082d9021e178c08189f1058e11ec15587890ede346c300811d07ca3a6421c42c79ede19c2155c10313e2079c26c42a185420b1c4f942a18556043c2f182a0858f040c0a189f085570aac10d89f28557151408189f103ce021c16385a705c2) (ReplayFast.packedGroup 6 0x8cc5f54081865a113a026c4cb09920e5c5f483d107ae2ef447f84c900f606dc0e081c302aa269201ac03d18aa006c28d8577009a10a421280350a3a0b1c0e483c509c60f9a01ac02d18aa1324262803507f62fea01ac03118aa132c26483d51eae00d2026c01b0cd6095c00d403d807a0f5401e801b085e00b426484c5009a022c1e98bdc809b00f41e283c7009a006c108842f023a00b462a85cf036e19dc26285dd023233441db89a9171e1634602403d803610bc1088081007a17742c3408180da315421283e680db026c13b84e101020f6c346404d80360844217804d1dae00f60168c550996131c2648c0d0aa6302c5f484ab066200f45e4404d80360844217802d065e131c26483c520660134045806d03aa0cc460b408b899213145fd8331183101b61b38211078a40cc235839908da0f1c21784e109520f5c13583fd029240140b3404d803610bc1e9804c80cf0edc668404d8036084426584c9009a3b5c5e4404d8036084426384c9098a0f148198bdb05062f72021c4cb098a2fb2020c02d18aa0edc1da8cd8805b00b41b3877d194d00f626584c907ba0f4401aca4517d2029c484402d994e00b400d84cb098e13242628521006a00f423d8043009a01045ef8bcd17ba207c0bb88250b4606bc1ac8348808311ec1fc801b06ea0102026cf570069010e01a847b07f2006c26384c904ea010c0f781af0f3605dc1e88bdb0a72113a021c03504ea11ec1fc801b00831484020844f08a60e6a020c47b098e1324262882b184d00f6016803500361484664842b03ae05bc1ba8007008200f4188804d00860f44255839e809b0b1c2ee909a80870f4c2a9403d803619b400d84cb098e132402185e9213616f416390ab215200f2021c4cb098e13242ee8043007a12ea021c01b02ee0bec1df4041803605bc004842b0c3a12c42a6403598aa00d42128c54807b0f446064035803614840eb833d006a31a40c38cc8806b131c26484c5146228b41198a2e805b315401e801b005a00d426584c508262bcc1ea8aea807b006c62a802d006a104c1f1403586ea00d2016c01b005a1d8c64e402d8086006c020802d0f2a30ea016c0410036006401e802d0e8e1ac464180e500ce08847a64043808232b4294834f1d7e1e640268caf0086205461d404d808232b41a7801b0a3601b40268ca080db006c28d87410e9e0e4404583af18ee42d4655404d8aee0132021ccad069e3afc3cc8529195a006c88583a680831d8c00d402386d20fdc0fc401b8222315400d8f250036309400d841b19aa01b420f804119a233240118cb90126010c61f4093803609d465a85290836334426590a706da3afc3cc90bd191501b600d8eb900da333400d8cd5098e132466285b7056a32d41ba813880db441421b801b06a630fa020c01b1d723332016c4cb099205a2011c3ad0499006e653802d19aa202400d802d1991006e20d8cd50036008c036401b803604c420d8ec318de0104630406d81f6334200dc01b005a04440498c4d18ca03f407a810b00d9024e049837c81f714440a040939992322c020c3b300f5006e020802d194e006c1be83b31991006e00d8cd5023a0f9420d8cd119aa144419c87390f0212946644041823a00b420d8cd500820f9401181a901f630d4049807a8353335428881110836316c62c814187660504252409398860ecc62240418222313407d8c3a805b329c0988cd5008230fc00e802d18d206a404983e9057a331439984651d7e1e8c1a883c51969024e1b3836b06de32d40498ccc805b30fc00e841b19a23354134836706d60dbc65a8ccd0a6a00b4662840d054232e442d83c501fa0732134ccd507d200b466241cd81360732049c3c504d2026c1f384e10101010609880fb01260d9c02041a9883633546688c691972008c20c82a0812704c466a8093081a1064662802d18d1024e20d8cd1026203ec0128cd5035231a401183e9054233140498cb8835300940d491008127024c26b42a185423b9c8df413198aa044666a837d026200841db8655077233541be81110262008428683b706721ce43c0838f199233541be8111026214341db8409055a01ec64342ad898e131423283f107aa2ffa098cca7055a1df2088c2ad19aa10141c181111012205c3ac8caa82230df41568cd5084e1014088833f194d0446202841918d204440984427884e329c0108cc5076e1952213c405067d104e02b8c82877301ec6444397899213145fd438399aa0ab42098405101e1d6465342ad88360ab4668437d88363342156c38306ea0df41bf82ac871f0ee425242ad996a0ab46664383994e0e5c1bb8cb506ce00841c787331d7e0e5c1c18351187d0e5e6668367194e00841cb8426855b30fc1568c8a884f32d41fb838e87e3132c26384c917d22fac1f88be6872f109c1b38cd50a220e5c218841b19aa132c263880919a232e423283b7078a2faa218ccd50a220e5c010841b0996131c426873919a232e43c083b7094a0f14664846517d5109e1b38cd500420fa4662441ba0d2315420d84258996131401883e307a60f6c5f680a91215106e3be8ca720d2106c62a841d875601ec645441b883632e2026c04d1905106e64585770a3e013605a80570996132426285950836191c0268b0707aa2c5a20dc4cb098e131458483d5163510261d583911dce438a203c3ab1971)))) (q (q (q (ReplayFast.packedGroup 6 0xb4405c8a11144e01ec34a81e920a20c74496878b0396018417186bf01de275c061826313f9034e0468a27008a01ec0698a3f0d2a41440ad892c81a7036c0468a27125a018404680b9142201ec812814a8173023449680b1944e0114018887910da1b2c35f82db027e02c451f807b0faa27f406180de8163011434a8f9f012300c443c408d808a0f6c51f8695006221e4046892d07a628dc82887850e0208a403d82e71b621b9442189fc811b0f6c0188879008a185c03d89d7125a017c03cc3d303450116496808d146e0f4c03c804513ae02c4018807d00f60b746834045811a28dc022803110f207a4520807b0436290c1e9892d0d26136c513878b00c21afc07780c313fa36c47ec8a10811b01e4520807b011a014c05889d704360c7410580910486072c3c282050e0209cc4fe85170fd23d12058c03110f2017c496408d948201e40188879008a07a403d87cb0d721c0435f878b0122275c0468a11063a01ec0e481cb059a20cc102827313fa3d1410a818b03b10246022803110f207a4520821b09b6290a046c07b04423c2c49682d91a0d01e652082e9142224b409f803110f20bb44eb805f05a201140f4807b20621b1436586c90e321afc3c48079144e414406f87cb0cea030c51b82b9020627f203cc03110f2290417689d7125a017c1748a11027e0b4402290310d961afc0f4807b0f960f4c51b4045948228fc1ea8a37006221e41ed8a27125a01840f2807b0f961af43a480450a8a3c9c51d820b13ae1ae438087d513fa05b43028a10808b00c443c83db144e0f5451b892d00c2079403d87cb0d721d5c38087d5107627f450887a10c0a28ec4eb82ed105900be1028224805b0adc17940259dda41a410585c921b2453a011c03101760dd40188025017e0ddc3a580b107a6008c01790d9040602e43e8807509e602341b29151032e3db42238847096500961e9837506f201a47398025011a02441038f450782111c0cb4025806200bc05c40238062008c87f81a7004700b4834802306ee04842d94023a0d21d4c0168031004613b41ea828e804741a43a9802d00620c3c1f384eb0b920f342ac8eb9004a01e43158045052210f421c83430ee6008a03cc06901a60144341837a805b00b401887fa805b0c5c03c80e120d2039410c83d308ae035c83a802d0e9600c48a891a70c3a12ca072c079079641a42d940e186ea3e6a03cc03101610096012807881af0ef40cf40d38ab2082c0348631099e076a04bc8870ce100ce01988a0812713a41f3408b8372409a036c0df0d8622fa033c5c10cc6019c2f0806d106e0ff2040cd4b01ad01b62e0829d00123c52033c5230cd6019c2e085ef0cda0c3413c40678b820c3414f80090a42198c41b821f068216cc1c084ee8037006c36f404d80361b3a021c01b0da9005e00b814480833dbc0998218807b077c1c481531b7500ce42a81e7027e0b6c0198789007a22d418880130246055c3628719061a46d434d403d8f82004c18583f5114500ce34a81e70af900b683485e104b1009e2c8833a8047066425f401b8046436400d402398aa00b4013804d196a00cc634840f07d6008c3528ccd0e721ea42d88cd08067006c01e8041006613840218cc4809b00cc01e83c500da0102021c465012e08fa020cf97006500f665c8c55083a00b2019c03d00663154262803106aa2bfa01ec03d0066315426280ab00620d8a01ec033098a00f40188882807b31542628033147e036c0548362806b0d8c57f4033804e131c2628033006a01044158bfe806b00cc00d84c7098a146c335859501c215dc7b6804c8067131c262803317fe13142638c550062245c0548b1a8067006c01984af0cd2095a019c027098a00cc257803517e626a40948c68806b00b40338c54806700b462a84c7098a019c5ff4027805a315400d8027006a020401983ab076e00f465f8669035500ce00d80330b7e02047908043006a009c26584c517da022c0498f5d039e074406983cf088a0c22069c5bf1e421a248054093803600cc2df80810f91022e04080350356010c0408027052900ce0408043006a009c08e801b098a0e5c5f9808b0126198423c81cf098a132c5f6844f06b600cc0bc4093823a009c01a8043098a02045f9808b003642ac2de87c88117131400d85cf0cfa06f40db867721661414603876b147d02060218035004e006c26484c5085e10a401e847108e61a0c0e78d2f17f5010e01a80270036131c2628043085e013601e8bfe8087010c26384c5006a132c1e98c108087131c2628035183600b45ef833117fd00d600d80f3006900f60168c5507560ed465e403587b6009c0168c55080e131c01e8035177d00f608e803d006b0a0c01a403d80f6132c26381b70382070c5f589a707ae05544804027804e010c01e80359eae01fa013c03d006a010426584c517da00f401a8041078a009c1cb84c50a662e3a013c3c5078e00f401a8041072e0474016832f003613140268f2308de034c0408607042e0614013826d01ed02062628c050036173c0db86770b1a26a2026c3c5007a00d40208397023a006c2e784c7036e19dc262844d0bba113c34181cf08ea30ac2c689c4808700f401a8041023a006c26384c5085201340408043078a11342278683039e11d45ff4043807a00d4020801b0852047402680430103132c2638081078a) (ReplayFast.packedGroup 6 0x1945f984e9204a0f541688b8b17ce1d547ca87ca80cb00c447e807900c201ec032878b02b61afc075803104fa04ea032c03111fa018c179808717ea086c5fb406380c62a6405c8f0b01e601945fb831100f603a2032ca9900c6032c47e8bf301e6019403d869307a616d45f340f380c62a6403c805f019623f2032ca99177603cc032807881e701ec0f8406380f62a640798bbb006223f403181f081e72a6401888fd01e6017c03c40f397ea01ec1ed8bf30d2a0f4c5f380310b6a23f205cc1f3017103a60d2807f19d9039e28980e700ca018c43140e7912a01844a2406b80be0ca4091806a817f00c405f40d381a60c52058cfef204d025e2ce868500ce025a047c08f02be02c2072c2311e1500a62d685b121923f144028f6f005208bc6cb80091c4608846848dcb0a12083c158853f054a382206fc22b1e3e423a06dc80520d200c418b820722a2068406d803109c6008c27540dba3220c7206bc5190fba3a64155401d803a089a066c2d500f102f610585b281570944227403f80ae00fa036ca6d00da276c0188a9f0156035c05d8041019a252a036ca9f01ae2a545368041017a2ab425b894b1562162401887d5113629fc05480c300da13b455340d7817a0f6c55640cd80fa0a1467040bd8062226c54f8a6d01ae276c24c80a50082078c05e80ed0d761d840668190817b035c4ed81bb0179035e54f8a6d06160c445448ab10c7e06c4018889a819b252c09189da810f1a4c8284079810e0c44022803110be255c05280bb00f6201403c8d5f016a356c066821b1356186c2ea8d511346464403a817f1329033605a89431ede09bc11240b5841604ca03cc031010e0c4405d804510be255c052807b100a354c3368fc9219e356403c8d37082a268a043c9ad0062217c03d80b513521f540f9896d0186021c06b80cd2096250c03e80b701b6175c4d184ed07aa0b3c02289a112fa1f6c08a40db80f63452066c0d7010e02d44d489ad0062217c03d89ab0ba6036c02280df204a033445e8957014a357a06fc07b00fa02dc68a40db935a26ac2e980d7132a021c05a89a900620c2c0669025128601f405b8547026634c206bc0b507b626a2043c0b513520f6c05a89a903e601ec4ca8417063a00c41ea80870ee2174443081b3227502d64d680b503da0c2c4ab898901ae11ec24982ef134605dc06d829312fa03847769137035d036e01881ed06161b9c06d807b1c19036e87a81ea81731bcc05c40d78c7e00c442f81e902c6174c4d5904b01ae0a4c06f40d78062217c0f486931ea21e1439290410c7e01ec17c88e10376096c08340b5935a011481589570f821e1c3b0803110be063c0dd82de81630b5c082409b87b61df2046c3c507ce026c13b84e111ad012603d8e3e80731c04392808c8067015c01c80490ba60b840f380310d2202c402080b50066414422d87870416211c33c87970b0a195a05ac2e105ce0002024c03100720b842e9869100ae012402088b103ca018429b8ad7016a038400940b580ae00c402488b100c200e417085d30d2202c4091815902ba479c2a28585108d00e60588038809302c402080570ca613a47cb82e70092174c05a84ed094e004c13381c515a902d62f6915b1b82461c6a5830b0b710126274803100820b9c1688f970162015c3298ad911661d543638761016a17b40248b1322b6461205ac4ed094e004c4338b1c816301043de80b08017082c00540b1816a0104176904b0392194c18981750162015c00980db06be2b5c16a8000816302c406d8057002602d432988b10882035c14640db9052010201cc03100ae22cc03080db0026048c07283d500f62c3401c84a3018a03a2072c05706be2c8206dc057006222cc020865301b62c8415f8fd915b2038617387d281b7015c02080532212071c3e982e706162b6414d8ae5052613b40248e5a81a3034402080570fa60b9c185818081a3015c01888a50026078457a8af70d221fcc020895509e2064c091826715e64214578805315de071c11980da8163413402040538416211a024d14122a500e605380a9002500de05883de8003000468e803921e100060008e6700a60122000c0010a8a086470a400181c2375c02983ff1c2a02d402b8221006e39741b78545007200c48348d6905462294000873507a611fc1d582f701a23982011c023070900de01c803704050386102854500a61232069c195033a074a05bc7d9072a09044a1405989f613d410585688093082c1ff400b8b423cf400585a11e7a012441d80590a3e0bb4069405980923cf42d08635063a10d40e5872880933cf42d08059210d002e07084fb09ea13fc2bc834b001602dc02440e180b2147c13f40df8de602e449e40db80fe370206bc6f307fa0ba40e4821c81a716cc024857902fa0b0a02cc059013902e605c82211e1604cc11140b9844217ea058c129025a24aa048cef106ca14f4164408d82ca091c1384079841602242d98127060501ae36386cb0ec21afc0734045808a01ec0188879125a01ac4eb805f029501164968045006221e403589d700be185c03d83db00f101ae035892d204a0f6c0588a1080d70114496803110f2079405d8013011a28ec048807b147e1a544578a390286169c5218a1101120c346d882e7049e01aa048c04505c224b2046c09101a60b4404684e9147d0236046804501a6)) (q (ReplayFast.packedGroup 6 0xc9c21d8000804b02d400484e900ae0c740e581c9061a3cf42d989590e9619c4012915b01a610b4211804b028d009605a800904320c4417e8009111600c425683071e1a355a001c031018200dc01283d50faa13a40f982d105d2000c4778a8d179e265c05581e500be03bc35e86c91ee208e45e48bc709da1eac78c8a2917a2099c5e54003804a13a416887d5006200dc060800300f202dc4768b4103ca1f2c35e86b90d921d5c7b886e923a22ef2001c02509d20ba4001899d00520f543ea803110ba02ac4b58037018200241928027133e162402640278062217406084b706e6078401386b900720c344c340298062217401b894109d20b4403e83d5018200a44aa80a901d61af4378802f0459000e01284e905d21f5401b803100fa0f540608003005a00a40c4888e805b13a417488f7006e0304004802d096e23e405f804d8ba63f24725402d806e030405d816106e6048c89b8d368007009427482e905a21f541ea803701820ac405581e5005a204c408806d14e6016402a805b009a1ae43ab86e91f5e0e34001404d806e00c403180a90649000e18c87010eda09cc199820d0d6a411c377804d0212000a02cc1e501de1af435c86c90e021d5c7b880b2805b079401283d50faa02ac27482e905a200dc018807d0182017c07786bd0d721b243808029044a08143fa82731ee214cc5a3402980120a1c02c8d131a120edc1d48ce10e7e342a012c031004a00dc0144025804a00dc018802d006e01f401b80c1001201ac06b8f3c80d73bb47208d5704b63bf46f1402d81162bca012c4f9005a00c403588a5004a004a035c2e9046d009601682e9004a00dc060803100d615ec192406b805a0ba401b803100fa0304683402d806e00c40168a9311ea2f844cd805f00e21af436488270afd00b601b802d146600c443b81e901820dcc49591710f161afc058402d806e00c4004802d10ba23dc8b887890f0e1b2438a876102b2097409186ed09720abc07388f30b9e0fca016c03701160294060802d00d6267434a82f30f161afc44b81bb06e201e2035c0370182017c03691710d2a1e2c35f8897037e464c82c402d814a0304016806d00d62672045c0c1006222944aa8af5064a1a540454071818228c424f8bc0804f0304013899700be2a32031c0c1015603b201bc037006201c403188bd018502fe47688a50b1223e2031c07101263e5c23d84e905a2082c81280090b66167c79e80630062030405f8113018e029c12987b70f8e02ac28a816517560c045d4407181263e5c1059025001216cc2cf8f3d00c60c2c0878281035a25640c086d700e1030e0608200812700c4105800909d500de1058009006216cc2758311001200c4060811700fe058405d80371a6d0226004905a80c7082c0048031209607cc275405780120f22023c071054e098201ec0091115008636c802080570024018807d041613a42754027814e3f0a010cd511c22008401e400981260f4c023802b062200c400480270b22164c14c80890002018c308866b1f56028402b8086808f0024049859f008e030c41083ce818715dc45d40939f8e201400480930b62011c1c240ab818603145a140658416090a025c0ab00d1011e2d88009008e3dbc02582431ed60dd439a404b86f241b438184cc808f3dbc2d68065001216c4416860f0c26182c2228249041222ec2bc80470486208405540478c1e082445d8579001216c430983790096011a01ece131c2e170c708402b801200ac01e8f72818300c402080c10f7a20a410d8057114a2554579801306be2bda060c20b001e211c06088c301a103061058847001213a402b83ee817f233447b88dd07ea23e2046c367011a1a7a05ccd23054e33ba059c6e9066609ca056c34d1d2902561a68e9e809f0bb4173856a807b02241ff403388ca0994008839e80530b4414c4009807a0c4488490871ede147c40290c901b6080c2ca82c1017200242bb80291eda10f420082ed05ce0c2c059806105ea16e2014cf6f05da3dbc11d8805017e00f43f18311210e00c428f9109106e036c23d86250406002419a820b012a0f5401985950aee013c05c90c9045e0884173830b03360304159869f07de14ac06784c3106a0bfc38586930052175c28482cb08c100ce18882d100ae032c17682e7061615ac01983ed0e8a258a04ac03d0622147c2ca8577100a02fc06d80d52212421c05c8837040643247b7823b0fc6082c018809506c20f9c0f783bb09da1a7c056841100c22bb402b82c481970bb406840b98a76405a01ec0cb007a19ac05c403d9ede0b9c06688050b5a00c417680f10176147c864908722121654160857709361854070803d0d9a05c403040e182f61c12066c8051ede082c84383d505da032c06680d10916147c10182c106ad03360188f6f22120b9c1ea83130b1e02ec06580cd058a0bc2066cf6f041608ec3b840cb900a02fa05ccf991ede0bb43be85b105ce00c418880bb011201fc1f3808700ae01ec1f78d4b23aa0f140fd4087817604dc09d8d5680c7126c2d6806280cb126c031c673117501860308bbb00c601941ed80e117e601e43de808680cb00c403280bb027601845dd806300f60f6c5f980791aa20bb4173808797ea169c5c5406580ca2fd404380cd1715021e0308bbb0ace018a032c2e100f1018601888fd00f20794030806300f6) (ReplayFast.packedGroup 5 0x4c0c1801507a60d9c015820b047600247248d5b1a22388c00c850f03ee0bac0364029841635e400a83d304160024014810d012900a600a802b0416088403183b700520de41ba8d21005e37e2014c20b00c60edc014802c805f08bc71180ff1bb100b61ae8e6e8053082c03183b7002a00ac40282211bf20e142b78083046a376401f8e22802700541b3802b04160024009807b008a00a41108e491ab608ec1178805014a34446e982d31c4500a60098045005201ec00a8367041600241ec8e491ab638c42b680a3065620147114029802a0f6c1e9820b070e04340298af915fe00a47d78305157100a63ab87850f82000458140138026082c00480948027082c182801507a604340298013070e0f6c015802f014e00c40168029000214c4027402f8416012c6ad4015841601241058037002a00bc031834d04ea0154324402f8416005401b829704160054031803700120d3406d808d01b100561058057041638fc00a804c805700bc015806500de082c031834d00d32014144806a80c7082c0048e9e805f2014125806f0012082c05680d9005600ba029c20b00120952017c06904160e14031830520ed00ae015820b01121f4c037800906fe1e340298e491c460d341db802f1ab501be03d820b1c7d01b66f3810d1c6101ae1c280678d3e00da011c20b01b635e2007c5d122761dc2005c2890a8201dc13a86db078a043403185011dae0ddc79b80910b96046c309800906ce008c0058459091e003c04b840301f2047c29686ad00c1018e1e285011dae0ddc79b809108b20aa202fc3b1025d016e201806080b3010402ac20b0095002e0058582804f009c24340538012211a026c00900a5012e0048218808f00243a540398a460e8a01ac17d029900c60188034805f00c426b402d8062227a014c0311151009e2428320804b00242d94015806220a403e400580121722000c0150002019c18e81c9001202d440290f31f9202f478a8f3d20b601a4002818c802b009400480010fba086479e82fd062216cc2ce859b08d201fc40285231062080c2df8007002a0984336840304f60692012c00900021f7410c83110b6616742cd84690101005e004809c8003002405a874b0b6619c42cf80010636005c8ad842d004d005e4028009016a0c3479e85b312b21d2c338821905fa194c00f8017074a0c9c09b8024804f1eac05740258012387c7208e2d1bc615c423b40178002002405a8219062200c403a80868003002405a830d1e7a16cc4ac859f0e9619c410c905b06220bf444584e9063a072402b80251e160dfc0378073095a000487880e509ee0a6c20580470141000632780170516))) (q (q (ReplayFast.packedGroup 4 0xbb41739077003e006c03a8523219e097a00fce211a1e00746e8401b811e3db4013400b8042082c005880500d5002e10580890c66006c1e9800b004201941028055008e00241a3837520ee01441e08091064e172c00f84ad0a46017200fcbef16b208f4139401b8042015410580370efa1dc2005c02100ca082c03483d306ce00840328055001e082c044804700021f4c18e802505760ef40e48125001a00442b987ad1a020ac40058023007a00a4202801b0a4a084c18384ad132224d44e584dd139d006e10580550042004c11080090192006c00f802b09ca1e743cf873b0d520cdc1728151017100ae0ee861b1a2a037c715402987a604341b380550042003c0048c250982023c07c4023806a047a010c02306fe0082011c01304420024010836706f2015471485291c3e0c8c0a74021801e024a00dc20b0442002436980208033373c70f801f0689003e10583db006e00942ce83d500b2026c007401587a6119401980750975004e009809f0045004e015823b002a0f4c0098053021a0914402802900f60d9c015820b044200241ed8e49191e356c6888e231c6208bc1e18019063e143c042856d1ba61ccc39b81f5231a00ec7608eff0d2e037407187cf00be0e4c2c5813d02d6006c02187070f223eb4527830516ad004e402802900f6) (ReplayFast.packedGroup 3 0x4dc1918060801b082c010800b00aa004c00b810d001e0f9c00080890012001c006820309e613d429187b5073a41d403a8011026a3b5c09b801500b5005e10583d3078a019a008c011000e0004009800b00aa082c0238009040613dc291812b053a01d409a838b013201842dc81b502e60a94130401380160154010820b011200241938771006e004c2e7907500ea018409b86230c71004e00d8001001e0084005820b00d601543b88037002e0f4c0048327002608841f08075084210bc1e08018802f082c02380050242453c00b859b215616fc01c401b8002008410580550ee200dc0358009064e002c00780470026)) (q (ReplayFast.packedGroup 2 0x373a001c0b500020024020800501b60c9c3b88003070a0c1436d400380022a2c001822502020092002c00700160012003c00100121f740ff81fd09ea001c42483a080170004785400587fe000606d800104160c12000c8050042002c02a8013002e003c1f380010012003409283a1000a13d437a8fab00ea) (ReplayFast.packedGroup 0 0x580011d3200240008041000a036c19380b5000638fc70f8d0d003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26813 : (runProg 6 (evenMask 217) (s26813,get4 s26813 0) p26813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h44 h76 h82 h86 h88 h90 h94 h96 h102 h104 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s26813 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4127 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5095,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2134,(R Z5809 u102 102),Z2134,Z2134⟩,⟨(R u63 Z3037 63),(R (R Z7482 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z194,Z4763,Z194,Z194⟩,⟨(R (R Z1180 u88 88) u95 95),Z5221,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2351,(R Z6352 u88 88),Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z7763,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4871 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u94 Z1479 94),(R (R Z5388 u86 86) u102 102),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2537 113),Z6790,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3536⟩,⟨⟨Z669,(R Z4987 u76 76),Z669,Z669⟩,⟨Z1860,Z5596,Z1860,Z1860⟩,⟨(R u113 Z2744 113),Z7034,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4285 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z970,Z5128,Z970,Z970⟩,⟨Z2168,Z5848,Z2168,Z2168⟩,⟨(R Z3096 u44 44),(R Z7527 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z256,(R Z4786 u86 86),Z256,Z256⟩,⟨(R Z1287 u81 81),(R Z5284 u102 102),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2367,Z6539,Z2367,Z2367⟩,⟨Z3322,(R (R Z7847 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z465 26),(R Z4904 u76 76),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5413 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),Z6845,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3579⟩,⟨⟨(R u94 Z711 94),(R (R Z5021 u76 76) u102 102),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1920 u102 102),Z5649,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z7094 u88 88),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4368,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,(R Z5163 u102 102),Z1016,Z1016⟩,⟨(R Z2212 u44 44),(R (R Z6012 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z300,Z4806,Z300,Z300⟩,⟨Z1375,(R Z5322 u86 86),Z1375,Z1375⟩,⟨(R Z2400 u102 102),Z6624,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3397⟩,⟨⟨(R u15 Z519 15),(R Z4927 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1761 u102 102),(R Z5464 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),Z6900,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3645⟩,⟨⟨(R u15 Z737 15),(R Z5043 u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2001 u40 40),(R Z5757 u102 102),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2947 113),(R (R Z7166 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3875⟩⟩,⟨⟨⟨Z159,(R Z4743 u76 76),Z159,Z159⟩,⟨(R Z1100 u30 30),(R (R Z5199 u86 86) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2319,(R Z6115 u88 88),Z2319,Z2319⟩,⟨Z3209,(R (R Z7662 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z359,Z4841,Z359,Z359⟩,⟨(R u26 Z1410 26),(R Z5356 u86 86),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u104 Z2495 104),(R Z6717 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3462⟩,⟨⟨(R u15 Z619 15),(R (R Z4948 u76 76) u86 86),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1814,Z5486,Z1814,Z1814⟩,⟨(R u120 Z2690 120),Z6962,(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z3697⟩,⟨⟨(R u15 Z760 15),(R Z5075 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5784,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3002,(R Z7399 u88 88),Z3002,Z3002⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4176,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z5100,Z935,Z935⟩,⟨Z2142,(R Z5816 u102 102),Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z7491 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4768 u86 86),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1194,Z5256,Z1194,Z1194⟩,⟨Z2355,(R Z6379 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3257 127),(R (R Z7788 u44 44) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4877,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1499 u95 95),(R Z5392 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2543 49),(R Z6796 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3542⟩,⟨⟨(R Z692 u30 30),(R (R Z4993 u76 76) u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1873,Z5616,Z1873,Z1873⟩,⟨Z2773,Z7067,Z2773,Z2773⟩,Z3760⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4299 u86 86),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z989,Z5149,Z989,Z989⟩,⟨Z2172,Z5859,Z2172,Z2172⟩,⟨Z3106,(R (R (R Z7534 u44 44) u88 88) u108 108),Z3106,Z3106⟩⟩,⟨⟨Z263,(R Z4791 u86 86),Z263,Z263⟩,⟨(R (R u26 (R Z1309 u18 18) 26) u30 30),Z5297,(R (R u26 (R Z1309 u18 18) 26) u30 30),(R (R u26 (R Z1309 u18 18) 26) u30 30)⟩,⟨Z2377,(R (R Z6552 u44 44) u108 108),Z2377,Z2377⟩,Z3328⟩,⟨⟨(R u26 Z475 26),(R Z4909 u76 76),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3593⟩,⟨⟨Z715,(R (R Z5025 u76 76) u102 102),Z715,Z715⟩,⟨Z1930,Z5670,Z1930,Z1930⟩,⟨(R u127 Z2850 127),Z7131,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4496,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1038,Z5174,Z1038,Z1038⟩,⟨Z2231,Z6031,Z2231,Z2231⟩,⟨(R u127 Z3154 127),(R Z7564 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4812,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1389 u95 95),(R Z5340 u86 86),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6675 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3434⟩,⟨⟨(R u79 Z555 79),(R Z4933 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1770,Z5468,Z1770,Z1770⟩,⟨(R Z2670 u56 56),Z6933,(R Z2670 u56 56),(R Z2670 u56 56)⟩,Z3654⟩,⟨⟨(R u79 Z743 79),(R Z5050 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2007 104),Z5762,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2956 113),(R Z7307 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩⟩,⟨⟨⟨Z165,(R Z4749 u76 76),Z165,Z165⟩,⟨Z1130,(R Z5203 u86 86),Z1130,Z1130⟩,⟨Z2328,(R (R Z6151 u44 44) u108 108),Z2328,Z2328⟩,⟨Z3220,(R (R Z7680 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R Z375 u40 40),Z4847,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u96 Z1427 96),(R (R Z5373 u86 86) u102 102),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u49 Z2515 49),Z6729,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3467⟩,⟨⟨(R u15 Z630 15),(R Z4954 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1821,Z5492,Z1821,Z1821⟩,⟨Z2697,(R (R Z6977 u44 44) u108 108),Z2697,Z2697⟩,Z3708⟩,⟨⟨(R u15 Z767 15),(R Z5080 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2104,(R Z5790 u102 102),Z2104,Z2104⟩,⟨Z3012,(R Z7410 u88 88),Z3012,Z3012⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4213,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z950,(R Z5118 u102 102),Z950,Z950⟩,⟨Z2146,Z5828,Z2146,Z2146⟩,⟨(R u127 Z3062 127),(R Z7502 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4775 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1235,Z5272,Z1235,Z1235⟩,⟨Z2359,(R Z6400 u88 88),Z2359,Z2359⟩,⟨(R u63 Z3265 63),(R (R Z7810 u44 44) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4887,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5399 u86 86),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u49 Z2549 49),(R Z6803 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3563⟩,⟨⟨(R Z696 u30 30),(R Z5000 u76 76),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1893,(R Z5623 u102 102),Z1893,Z1893⟩,⟨(R u120 Z2781 120),(R (R Z7077 u44 44) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4312 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z999 82),Z5153,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2182,Z5871,Z2182,Z2182⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7543 u88 88),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z272,(R Z4795 u86 86),Z272,Z272⟩,⟨Z1341,Z5312,Z1341,Z1341⟩,⟨Z2384,Z6564,Z2384,Z2384⟩,Z3359⟩,⟨⟨(R Z507 u76 76),(R Z4916 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1723,Z5439,Z1723,Z1723⟩,⟨(R u113 Z2621 113),Z6882,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨(R u15 Z726 15),(R Z5032 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1934,Z5683,Z1934,Z1934⟩,⟨(R u120 (R u104 Z2897 104) 120),(R (R Z7140 u44 44) u108 108),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4733 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5179,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z2238 u108 108),Z6072,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R (R Z7600 u44 44) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4831,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z5345 u86 86),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6683 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3446⟩,⟨⟨Z579,(R (R Z4939 u76 76) u86 86),Z579,Z579⟩,⟨Z1787,(R Z5473 u102 102),Z1787,Z1787⟩,⟨(R u120 Z2678 120),(R Z6947 u88 88),(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z3672⟩,⟨⟨(R u79 Z748 79),(R Z5057 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 Z2061 104),Z5767,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2977,(R Z7316 u88 88),Z2977,Z2977⟩,Z3883⟩⟩,⟨⟨⟨Z179,Z4753,Z179,Z179⟩,⟨Z1153,Z5210,Z1153,Z1153⟩,⟨Z2342,Z6164,Z2342,Z2342⟩,⟨(R Z3224 u128 128),(R (R Z7743 u44 44) u108 108),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R Z379 u40 40),Z4861,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1447,(R Z5377 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3510⟩,⟨⟨(R u79 Z645 79),(R Z4959 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5499,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2719 49),Z6998,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3721⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z5084 u86 86),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2110,(R Z5797 u102 102),Z2110,Z2110⟩,⟨(R Z3016 u90 90),Z7422,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z4061 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4255 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u81 81),Z5122,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2156,Z5839,Z2156,Z2156⟩,⟨Z3082,(R Z7510 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z237 65),Z4780,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5278 u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2363,Z6444,Z2363,Z2363⟩,⟨Z3318,Z7839,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z450 65),Z4897,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5406 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6813 u44 44) u108 108),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,Z3572⟩,⟨⟨Z706,(R Z5014 u76 76),Z706,Z706⟩,⟨Z1911,Z5637,Z1911,Z1911⟩,⟨(R u63 Z2826 63),(R (R (R Z7090 u44 44) u88 88) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3793⟩⟩,⟨⟨⟨Z88,Z4343,Z88,Z88⟩,⟨Z1006,(R Z5158 u102 102),Z1006,Z1006⟩,⟨(R Z2186 u108 108),Z5980,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u63 Z3125 63),(R Z7553 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4801,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1366,(R (R Z5318 u86 86) u102 102),Z1366,Z1366⟩,⟨Z2393,(R (R Z6611 u44 44) u108 108),Z2393,Z2393⟩,Z3392⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4921 u76 76) u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1737,(R Z5445 u102 102),Z1737,Z1737⟩,⟨(R u113 Z2632 113),Z6889,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨(R u15 Z731 15),(R Z5037 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1944,Z5704,Z1944,Z1944⟩,⟨(R u49 Z2921 49),Z7162,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3866⟩⟩,⟨⟨⟨Z150,(R Z4738 u76 76),Z150,Z150⟩,⟨Z1080,(R Z5193 u86 86),Z1080,Z1080⟩,⟨Z2300,Z6087,Z2300,Z2300⟩,⟨(R Z3200 u30 30),(R (R Z7624 u44 44) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z349,Z4836,Z349,Z349⟩,⟨Z1402,(R Z5350 u86 86),Z1402,Z1402⟩,⟨(R (R Z2476 u40 40) u44 44),Z6695,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,Z3455⟩,⟨⟨(R Z589 u44 44),(R (R Z4944 u76 76) u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1808,(R Z5479 u102 102),Z1808,Z1808⟩,⟨(R u120 Z2684 120),(R Z6955 u88 88),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z3682⟩,⟨⟨(R u79 Z755 79),Z5069,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5773,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨Z2986,Z7359,Z2986,Z2986⟩,Z3984⟩⟩,⟨⟨⟨Z190,(R Z4759 u102 102),Z190,Z190⟩,⟨Z1171,Z5215,Z1171,Z1171⟩,⟨Z2347,Z6312,Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R (R Z7759 u44 44) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z390,Z4867,Z390,Z390⟩,⟨(R Z1470 u30 30),(R (R Z5382 u86 86) u102 102),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),Z6777,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3528⟩,⟨⟨(R u79 Z657 79),(R Z4965 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z1851 104),Z5505,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2733 113),(R (R Z7028 u44 44) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3738⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5090,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,(R Z5802 u102 102),Z2125,Z2125⟩,⟨(R u63 Z3023 63),Z7450,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4096 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4128 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),Z5096,(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨Z2135,(R Z5810 u102 102),Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z7486,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1183,Z5246,Z1183,Z1183⟩,⟨Z2352,(R Z6363 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3253 127),Z7765,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z406,(R Z4872 u102 102),Z406,Z406⟩,⟨(R u94 Z1480 94),(R (R Z5389 u86 86) u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6791,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,Z3538⟩,⟨⟨Z671,(R Z4989 u76 76),Z671,Z671⟩,⟨(R u104 Z1863 104),(R Z5608 u102 102),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2745 113),Z7035,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4287 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5129 u102 102),Z976,Z976⟩,⟨Z2169,Z5849,Z2169,Z2169⟩,⟨(R Z3097 u44 44),(R Z7528 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z258,(R Z4787 u86 86),Z258,Z258⟩,⟨(R u26 Z1291 26),Z5288,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2368,Z6540,Z2368,Z2368⟩,⟨Z3323,(R (R Z7848 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4905 u76 76) u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5414 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6847,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,Z3587⟩,⟨⟨Z712,(R (R Z5022 u76 76) u102 102),Z712,Z712⟩,⟨(R Z1922 u102 102),Z5652,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2846 127),(R (R Z7102 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4452,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1021 u88 88),(R Z5164 u102 102),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2214 u44 44),Z6015,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4808,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1377,(R Z5323 u86 86),Z1377,Z1377⟩,⟨Z2401,Z6628,Z2401,Z2401⟩,Z3399⟩,⟨⟨(R u15 Z531 15),(R (R Z4928 u76 76) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1762,Z5465,Z1762,Z1762⟩,⟨Z2645,(R Z6918 u88 88),Z2645,Z2645⟩,Z3647⟩,⟨⟨(R u15 Z739 15),(R Z5046 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z2002 u40 40),(R Z5759 u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2952 113),Z7169,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3876⟩⟩,⟨⟨⟨Z160,(R Z4744 u76 76),Z160,Z160⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5200 u86 86),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2321,(R Z6116 u88 88),Z2321,Z2321⟩,⟨(R u94 Z3210 94),(R (R Z7673 u44 44) u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z364,Z4842,Z364,Z364⟩,⟨Z1414,(R Z5359 u86 86),Z1414,Z1414⟩,⟨(R (R Z2503 u108 108) u128 128),Z6718,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3463⟩,⟨⟨(R u15 Z620 15),(R (R Z4950 u76 76) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1815,Z5487,Z1815,Z1815⟩,⟨(R u120 Z2691 120),(R (R Z6966 u44 44) u108 108),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z3703⟩,⟨⟨(R u15 Z762 15),(R Z5076 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5785,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3003,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3003,Z3003⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4189 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,Z5101,Z940,Z940⟩,⟨Z2143,Z5817,Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z7495 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4769,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z5268 u102 102),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2356,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2356,Z2356⟩,⟨(R u127 Z3258 127),(R (R Z7789 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4879,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 (R u94 Z1529 94) 96),(R Z5393 u86 86),(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2544 49),(R Z6798 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3545⟩,⟨⟨Z693,(R Z4995 u76 76),Z693,Z693⟩,⟨Z1874,(R Z5618 u102 102),Z1874,Z1874⟩,⟨(R Z2774 u56 56),(R Z7068 u88 88),(R Z2774 u56 56),(R Z2774 u56 56)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4300 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,Z5150,Z990,Z990⟩,⟨Z2179,Z5864,Z2179,Z2179⟩,⟨Z3112,(R Z7538 u88 88),Z3112,Z3112⟩⟩,⟨⟨Z267,(R Z4792 u86 86),Z267,Z267⟩,⟨(R (R u26 (R Z1310 u18 18) 26) u30 30),Z5301,(R (R u26 (R Z1310 u18 18) 26) u30 30),(R (R u26 (R Z1310 u18 18) 26) u30 30)⟩,⟨Z2378,Z6555,Z2378,Z2378⟩,Z3351⟩,⟨⟨(R u26 Z476 26),(R Z4911 u76 76),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5434 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6877 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3594⟩,⟨⟨(R u94 Z716 94),(R (R Z5027 u76 76) u102 102),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1931,Z5671,Z1931,Z1931⟩,⟨(R u127 Z2852 127),(R (R Z7132 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4500,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1046,Z5176,Z1046,Z1046⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,⟨(R u127 Z3162 127),(R Z7566 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4826,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1390 u95 95),(R Z5342 u86 86),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6676 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3436⟩,⟨⟨(R u79 Z556 79),(R Z4935 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1771,Z5469,Z1771,Z1771⟩,⟨Z2671,Z6934,Z2671,Z2671⟩,Z3656⟩,⟨⟨(R u79 Z744 79),(R Z5052 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2009 104),Z5763,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2958 113),(R Z7310 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩,⟨⟨⟨Z173,(R Z4750 u76 76),Z173,Z173⟩,⟨Z1135,(R Z5204 u86 86),Z1135,Z1135⟩,⟨Z2329,(R (R Z6152 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u94 Z3221 94),(R (R Z7681 u44 44) u108 108),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R Z376 u40 40),Z4848,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1429,(R Z5374 u86 86),Z1429,Z1429⟩,⟨(R u49 Z2518 49),Z6732,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3498⟩,⟨⟨(R u15 Z631 15),(R Z4956 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1822,Z5493,Z1822,Z1822⟩,⟨Z2700,Z6980,Z2700,Z2700⟩,Z3710⟩,⟨⟨(R u79 Z786 79),(R Z5081 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2105,(R Z5791 u102 102),Z2105,Z2105⟩,⟨(R Z3013 u90 90),Z7415,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4057 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4215,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z952,Z5119,Z952,Z952⟩,⟨Z2153,Z5833,Z2153,Z2153⟩,⟨(R u127 Z3063 127),(R Z7503 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4776,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u26 Z1236 26),Z5273,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2360,Z6412,Z2360,Z2360⟩,⟨(R u63 Z3267 63),(R (R Z7811 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4888,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R Z5401 u86 86),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2568 113),(R Z6804 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3564⟩,⟨⟨(R Z697 u30 30),(R Z5001 u76 76),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1894,(R Z5624 u102 102),Z1894,Z1894⟩,⟨(R u120 Z2790 120),Z7081,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4320,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z1000 82),Z5155,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2183 u108 108),Z5960,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3122 u108 108) u128 128),(R Z7544 u88 88),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨Z284,(R Z4797 u86 86),Z284,Z284⟩,⟨Z1362,(R Z5314 u86 86),Z1362,Z1362⟩,⟨Z2386,Z6568,Z2386,Z2386⟩,Z3372⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4917 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1733,Z5441,Z1733,Z1733⟩,⟨(R u113 Z2622 113),Z6885,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩,⟨⟨(R u15 Z727 15),(R Z5034 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1941,Z5696,Z1941,Z1941⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R Z7147 u44 44) u108 108),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩,Z3860⟩⟩,⟨⟨⟨Z141,(R Z4734 u76 76),Z141,Z141⟩,⟨(R (R Z1072 u81 81) u86 86),Z5183,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z2240 u108 108),Z6080,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3177,(R (R Z7607 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z341 79),Z4832,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1396 26),(R Z5346 u86 86),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6684 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3451⟩,⟨⟨Z586,(R (R Z4940 u76 76) u86 86),Z586,Z586⟩,⟨Z1788,(R Z5474 u102 102),Z1788,Z1788⟩,⟨(R u120 Z2679 120),(R Z6949 u88 88),(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z3675⟩,⟨⟨(R u79 Z750 79),Z5058,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5769,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u26 Z2978 26),(R Z7317 u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3886⟩⟩,⟨⟨⟨Z183,Z4755,Z183,Z183⟩,⟨Z1154,Z5212,Z1154,Z1154⟩,⟨Z2343,(R (R Z6276 u44 44) u108 108),Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R (R Z7754 u44 44) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z380,Z4863,Z380,Z380⟩,⟨Z1464,(R Z5378 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z6764,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3517⟩,⟨⟨(R u79 Z646 79),(R Z4961 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5501,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2727 113),(R (R Z7004 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3722⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z5086 u86 86),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2112,(R Z5798 u102 102),Z2112,Z2112⟩,⟨(R Z3017 u90 90),(R (R Z7429 u44 44) u108 108),(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R Z4063 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4264 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u81 81),Z5123,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2159 u44 44),Z5843,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3086,(R Z7511 u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z238 65),Z4782,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5280 u102 102),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2364,(R (R Z6476 u44 44) u108 108),Z2364,Z2364⟩,⟨Z3319,(R (R Z7844 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z452 65),Z4899,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5408 u86 86),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2572 113),Z6816,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3574⟩,⟨⟨(R u94 Z707 94),(R Z5017 u76 76),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1912,Z5639,Z1912,Z1912⟩,⟨(R u127 (R u120 Z2834 120) 127),(R Z7091 u88 88),(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4352,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z1010 82),(R Z5159 u102 102),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2187,Z5991,Z2187,Z2187⟩,⟨(R u63 Z3126 63),(R Z7556 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4803,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1369,(R Z5319 u86 86),Z1369,Z1369⟩,⟨(R Z2395 u102 102),(R (R Z6612 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,Z3393⟩,⟨⟨Z512,(R Z4922 u76 76),Z512,Z512⟩,⟨Z1753,Z5447,Z1753,Z1753⟩,⟨(R u113 Z2633 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨(R u15 Z732 15),(R Z5038 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1946 u40 40),(R Z5754 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2940 113),(R (R Z7163 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3868⟩⟩,⟨⟨⟨Z152,(R Z4739 u76 76),Z152,Z152⟩,⟨Z1086,(R Z5195 u86 86),Z1086,Z1086⟩,⟨Z2315,Z6095,Z2315,Z2315⟩,⟨(R Z3201 u30 30),(R (R Z7626 u44 44) u108 108),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z353,Z4837,Z353,Z353⟩,⟨Z1404,(R Z5351 u86 86),Z1404,Z1404⟩,⟨(R Z2477 u44 44),Z6711,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3456⟩,⟨⟨(R Z590 u44 44),(R (R Z4945 u76 76) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1809,(R Z5480 u102 102),Z1809,Z1809⟩,⟨(R u120 Z2685 120),(R Z6956 u88 88),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z3683⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5071,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5774,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z2992,Z7367,Z2992,Z2992⟩,(R Z3985 u86 86)⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4760,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R (R Z1176 u88 88) u95 95),Z5217,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2348,(R (R Z6332 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R (R Z7760 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4868 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1471 u30 30),(R (R Z5383 u86 86) u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2530 113),Z6778,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3530⟩,⟨⟨(R u79 Z658 79),(R Z4981 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1854,Z5508,Z1854,Z1854⟩,⟨(R u113 Z2738 113),(R (R Z7029 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3739⟩,⟨⟨(R u82 Z906 82),Z5092,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z2130,(R Z5803 u102 102),Z2130,Z2130⟩,⟨(R u63 Z3024 63),Z7466,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4116 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z5097,Z917,Z917⟩,⟨Z2136,(R Z5812 u102 102),Z2136,Z2136⟩,⟨(R u127 Z3049 127),Z7488,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z201 1),Z4766,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1185,Z5248,Z1185,Z1185⟩,⟨Z2353,(R Z6364 u88 88),Z2353,Z2353⟩,⟨(R u127 Z3254 127),Z7766,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4874 u102 102),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u94 Z1481 94),(R Z5390 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2541,(R Z6793 u88 88),Z2541,Z2541⟩,Z3539⟩,⟨⟨Z680,(R Z4990 u76 76),Z680,Z680⟩,⟨(R Z1868 u108 108),Z5613,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2753,Z7036,Z2753,Z2753⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4292 u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,Z5134,Z977,Z977⟩,⟨Z2170,Z5852,Z2170,Z2170⟩,⟨Z3099,(R Z7529 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z261,(R Z4789 u86 86),Z261,Z261⟩,⟨(R u26 Z1298 26),Z5290,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2369,Z6548,Z2369,Z2369⟩,⟨Z3324,Z7849,Z3324,Z3324⟩⟩,⟨⟨Z472,(R Z4906 u76 76),Z472,Z472⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5417 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6851 u44 44) u108 108),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,Z3589⟩,⟨⟨(R u94 Z713 94),(R (R Z5023 u76 76) u102 102),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1923,(R Z5663 u102 102),Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R (R Z7113 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4456,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,Z5166,Z1023,Z1023⟩,⟨Z2229,Z6023,Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z7562 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4809,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R Z5325 u86 86),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6655 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3432⟩,⟨⟨(R u79 Z550 79),(R Z4930 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1763 u102 102),Z5466,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2647,Z6919,Z2647,Z2647⟩,Z3649⟩,⟨⟨(R u15 Z741 15),(R Z5047 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z2004 104),(R Z5760 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2953 113),Z7172,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3877⟩⟩,⟨⟨⟨Z161,(R Z4746 u76 76),Z161,Z161⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5201 u86 86),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z2326,Z6131,Z2326,Z2326⟩,⟨Z3211,(R (R Z7678 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z365,Z4844,Z365,Z365⟩,⟨(R Z1419 u32 32),(R Z5361 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u49 Z2509 49),Z6719,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3464⟩,⟨⟨(R u15 Z621 15),(R (R Z4951 u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1817,Z5489,Z1817,Z1817⟩,⟨(R u120 Z2692 120),Z6968,(R u120 Z2692 120),(R u120 Z2692 120)⟩,Z3704⟩,⟨⟨(R u15 Z763 15),(R Z5078 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨Z3005,(R Z7407 u88 88),Z3005,Z3005⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4191 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,Z5115,Z941,Z941⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4772,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1205 u56 56),Z5269,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2357,(R (R (R Z6384 u44 44) u88 88) u108 108),Z2357,Z2357⟩,⟨(R u127 Z3260 127),(R (R Z7808 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4881,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5395 u86 86),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2546 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3546⟩,⟨⟨(R Z694 u30 30),(R Z4997 u76 76),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1875,(R Z5620 u102 102),Z1875,Z1875⟩,⟨(R Z2775 u56 56),Z7070,(R Z2775 u56 56),(R Z2775 u56 56)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4308 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z991 u18 18),Z5151,(R Z991 u18 18),(R Z991 u18 18)⟩,⟨Z2180,Z5865,Z2180,Z2180⟩,⟨(R (R Z3118 u108 108) u128 128),(R (R (R Z7541 u44 44) u88 88) u108 108),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z268,(R Z4793 u86 86),Z268,Z268⟩,⟨(R (R u26 Z1311 26) u30 30),Z5308,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨Z2380,Z6559,Z2380,Z2380⟩,Z3352⟩,⟨⟨(R u26 Z478 26),(R (R Z4912 u76 76) u102 102),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2608 49),Z6879,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3595⟩,⟨⟨(R u94 Z717 94),(R (R Z5028 u76 76) u102 102),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1932,(R Z5675 u102 102),Z1932,Z1932⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7133,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1048,Z5177,Z1048,Z1048⟩,⟨(R Z2236 u108 108),Z6063,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4828,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1392 u95 95),(R (R Z5343 u86 86) u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6679 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3437⟩,⟨⟨(R u79 Z557 79),(R Z4936 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1783,Z5471,Z1783,Z1783⟩,⟨(R Z2672 u56 56),Z6943,(R Z2672 u56 56),(R Z2672 u56 56)⟩,Z3661⟩,⟨⟨(R u79 Z746 79),(R Z5053 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z2010 104),Z5764,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2961,(R Z7311 u88 88),Z2961,Z2961⟩,Z3881⟩⟩,⟨⟨⟨Z174,Z4751,Z174,Z174⟩,⟨Z1150,(R Z5206 u86 86),Z1150,Z1150⟩,⟨Z2330,Z6155,Z2330,Z2330⟩,⟨(R u94 Z3222 94),(R (R Z7736 u44 44) u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4859 u102 102),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u96 Z1438 96),(R Z5375 u86 86),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u49 Z2521 49),(R Z6734 u88 88),(R u49 Z2521 49),(R u49 Z2521 49)⟩,Z3500⟩,⟨⟨(R u15 Z634 15),(R (R Z4957 u76 76) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1828,Z5495,Z1828,Z1828⟩,⟨(R u49 Z2706 49),(R (R Z6996 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3716⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5082 u86 86),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2107,(R Z5792 u102 102),Z2107,Z2107⟩,⟨(R Z3014 u90 90),(R (R Z7418 u44 44) u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z4059 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,Z5120,Z961,Z961⟩,⟨Z2154,Z5834,Z2154,Z2154⟩,⟨Z3068,(R (R (R Z7507 u44 44) u88 88) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z232 65),Z4777,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1239 26),Z5275,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2361,Z6428,Z2361,Z2361⟩,⟨(R u63 Z3270 63),Z7815,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4893,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5402 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2569 113),(R Z6805 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3566⟩,⟨⟨(R u94 Z703 94),(R (R Z5012 u76 76) u102 102),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1896,Z5628,Z1896,Z1896⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7083 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4336 u102 102),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,Z5156,Z1004,Z1004⟩,⟨(R Z2184 u108 108),(R Z5975 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3123 u108 108) u128 128),(R Z7545 u88 88),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4798 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1363,(R Z5315 u86 86),Z1363,Z1363⟩,⟨Z2387,(R (R Z6583 u44 44) u108 108),Z2387,Z2387⟩,Z3375⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4919 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1735,Z5442,Z1735,Z1735⟩,⟨(R u113 Z2623 113),Z6886,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩,⟨⟨(R u15 Z728 15),(R Z5035 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1942,Z5698,Z1942,Z1942⟩,⟨Z2912,(R (R Z7158 u44 44) u108 108),Z2912,Z2912⟩,Z3861⟩⟩,⟨⟨⟨Z146,(R (R Z4735 u76 76) u86 86),Z146,Z146⟩,⟨(R (R Z1074 u81 81) u86 86),Z5189,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2241,(R (R Z6083 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3194,(R (R Z7618 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z343 79),Z4833,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1397 26),(R Z5347 u86 86),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2454,(R (R Z6687 u44 44) u108 108),Z2454,Z2454⟩,Z3452⟩,⟨⟨(R Z587 u44 44),(R (R Z4942 u76 76) u86 86),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1789,(R Z5476 u102 102),Z1789,Z1789⟩,⟨(R u120 Z2680 120),(R Z6951 u88 88),(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z3679⟩,⟨⟨(R u79 Z751 79),Z5063,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5770,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u26 Z2981 26),(R Z7319 u88 88),(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z186,Z4756,Z186,Z186⟩,⟨Z1155,(R Z5213 u102 102),Z1155,Z1155⟩,⟨Z2344,Z6292,Z2344,Z2344⟩,⟨(R u63 Z3233 63),Z7755,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4864,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1468 u30 30),(R Z5380 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2526 113),Z6766,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3519⟩,⟨⟨(R u79 Z647 79),(R Z4962 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 Z1845 104),Z5502,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2731 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5087 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2115,(R Z5800 u102 102),Z2115,Z2115⟩,⟨Z3018,Z7432,Z3018,Z3018⟩,(R Z4064 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4273 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u81 81),Z5125,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2162 u44 44),Z5845,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3094 u44 44),(R Z7523 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z239 65),Z4783,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z5281 u102 102),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2365,Z6535,Z2365,Z2365⟩,⟨Z3320,(R (R Z7845 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨Z459,Z4900,Z459,Z459⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5410 u86 86),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2573 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3575⟩,⟨⟨(R u94 Z709 94),(R Z5019 u76 76),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1918 u102 102),Z5643,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z7092 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4356,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1011 82),(R Z5160 u102 102),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z2188 u108 108),Z5992,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3127 63),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4804 u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1370,(R Z5320 u86 86),Z1370,Z1370⟩,⟨Z2397,Z6615,Z2397,Z2397⟩,Z3394⟩,⟨⟨(R u15 Z513 15),(R Z4924 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1759 u102 102),Z5450,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2634 113),Z6898,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R u15 Z734 15),(R Z5040 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1950 u40 40),(R Z5755 u102 102),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2943 113),(R (R Z7164 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3873⟩⟩,⟨⟨⟨Z156,(R Z4741 u76 76),Z156,Z156⟩,⟨Z1092,(R Z5196 u86 86),Z1092,Z1092⟩,⟨Z2316,Z6096,Z2316,Z2316⟩,⟨(R Z3203 u30 30),(R (R Z7647 u44 44) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z354,Z4839,Z354,Z354⟩,⟨(R u26 Z1408 26),(R Z5353 u86 86),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2478 u40 40),Z6712,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3458⟩,⟨⟨(R Z591 u44 44),(R (R Z4946 u76 76) u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1812,Z5481,Z1812,Z1812⟩,⟨(R u120 Z2686 120),(R Z6957 u88 88),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z3684⟩,⟨⟨Z758,Z5072,Z758,Z758⟩,⟨(R u104 Z2074 104),Z5775,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2994,(R (R Z7389 u44 44) u108 108),Z2994,Z2994⟩,(R Z3987 u86 86)⟩⟩,⟨⟨⟨(R Z192 u76 76),Z4761,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R (R Z1177 u88 88) u95 95),Z5218,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2349,Z6347,Z2349,Z2349⟩,⟨(R u63 Z3239 63),(R (R Z7761 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4869 u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1473,(R (R Z5384 u86 86) u102 102),Z1473,Z1473⟩,⟨(R u113 Z2531 113),(R Z6779 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3531⟩,⟨⟨(R u79 Z659 79),(R (R Z4982 u76 76) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z1856 104),(R Z5589 u102 102),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2739 113),(R (R Z7030 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3742⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R Z5093 u102 102),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨Z2131,(R Z5806 u102 102),Z2131,Z2131⟩,⟨(R u63 Z3025 63),(R (R Z7480 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4120 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4140,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,Z5098,Z922,Z922⟩,⟨Z2141,(R Z5813 u102 102),Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R Z7489 u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4767,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1188,Z5254,Z1188,Z1188⟩,⟨Z2354,(R Z6371 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3255 127),Z7774,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4875 u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u94 Z1482 94),(R Z5391 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2542 49),(R Z6794 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3540⟩,⟨⟨Z689,(R Z4992 u76 76),Z689,Z689⟩,⟨Z1871,Z5615,Z1871,Z1871⟩,⟨Z2770,(R Z7054 u88 88),Z2770,Z2770⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4297 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R Z5148 u102 102),Z980,Z980⟩,⟨Z2171,Z5853,Z2171,Z2171⟩,⟨Z3101,(R Z7530 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z262,(R (R Z4790 u86 86) u102 102),Z262,Z262⟩,⟨(R u26 Z1304 26),Z5296,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2375,(R (R Z6551 u44 44) u108 108),Z2375,Z2375⟩,Z3325⟩,⟨⟨(R u26 Z473 26),(R Z4908 u76 76),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5431,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3591⟩,⟨⟨(R u94 Z714 94),(R (R Z5024 u76 76) u102 102),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1929,Z5668,Z1929,Z1929⟩,⟨(R u127 Z2849 127),Z7117,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4468,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1025,Z5168,Z1025,Z1025⟩,⟨Z2230,Z6028,Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R Z7563 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4811,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1388 u95 95),(R Z5326 u86 86),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6656 u44 44) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3433⟩,⟨⟨(R u79 Z551 79),(R Z4932 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨Z2667,(R (R Z6927 u44 44) u108 108),Z2667,Z2667⟩,Z3651⟩,⟨⟨(R u79 Z742 79),(R Z5049 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2006 104),Z5761,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2955 113),(R (R Z7302 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩⟩,⟨⟨⟨Z164,(R Z4747 u76 76),Z164,Z164⟩,⟨Z1129,(R Z5202 u86 86),Z1129,Z1129⟩,⟨Z2327,Z6132,Z2327,Z2327⟩,⟨(R u94 Z3212 94),(R (R Z7679 u44 44) u108 108),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z374,Z4845,Z374,Z374⟩,⟨(R u96 Z1425 96),(R Z5362 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u49 Z2511 49),(R (R Z6726 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3465⟩,⟨⟨(R u15 Z622 15),(R Z4953 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1818,Z5490,Z1818,Z1818⟩,⟨Z2693,Z6969,Z2693,Z2693⟩,Z3706⟩,⟨⟨(R u15 Z765 15),(R (R Z5079 u86 86) u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2096,(R Z5789 u102 102),Z2096,Z2096⟩,⟨Z3008,(R Z7408 u88 88),Z3008,Z3008⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4196,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z948,Z5117,Z948,Z948⟩,⟨Z2145,Z5824,Z2145,Z2145⟩,⟨(R u127 Z3061 127),(R Z7499 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5270,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2358,(R Z6389 u88 88),Z2358,Z2358⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R Z7809 u44 44) u108 108),(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1536 94),(R Z5396 u86 86),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2547 49),(R Z6802 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3551⟩,⟨⟨(R Z695 u30 30),(R Z4998 u76 76),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1892,(R Z5621 u102 102),Z1892,Z1892⟩,⟨(R Z2776 u56 56),Z7072,(R Z2776 u56 56),(R Z2776 u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4309 u86 86),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z998 82),Z5152,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2181,Z5868,Z2181,Z2181⟩,⟨(R Z3119 u128 128),(R Z7542 u88 88),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z270,(R Z4794 u86 86),Z270,Z270⟩,⟨(R (R u26 (R Z1314 u18 18) 26) u30 30),Z5309,(R (R u26 (R Z1314 u18 18) 26) u30 30),(R (R u26 (R Z1314 u18 18) 26) u30 30)⟩,⟨Z2381,Z6563,Z2381,Z2381⟩,Z3357⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4914 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1712,Z5438,Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6881,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨Z719,(R Z5029 u76 76),Z719,Z719⟩,⟨Z1933,(R Z5676 u102 102),Z1933,Z1933⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7136,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4720,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5178,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z2237 u108 108),Z6064,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3164 127),(R (R Z7592 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4829 u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1393 u95 95),(R Z5344 u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6680 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3445⟩,⟨⟨(R Z562 u76 76),(R (R Z4937 u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1786,Z5472,Z1786,Z1786⟩,⟨(R Z2673 u56 56),(R Z6946 u88 88),(R Z2673 u56 56),(R Z2673 u56 56)⟩,Z3665⟩,⟨⟨(R u79 Z747 79),(R Z5056 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,Z5766,Z2029,Z2029⟩,⟨Z2965,(R (R (R Z7315 u44 44) u88 88) u108 108),Z2965,Z2965⟩,Z3882⟩⟩,⟨⟨⟨Z177,(R Z4752 u86 86),Z177,Z177⟩,⟨Z1151,(R Z5207 u86 86),Z1151,Z1151⟩,⟨Z2338,Z6163,Z2338,Z2338⟩,⟨(R u94 Z3223 94),Z7738,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z378 u40 40),Z4860,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5376 u86 86),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R u49 Z2522 49),Z6738,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3505⟩,⟨⟨Z643,(R Z4958 u76 76),Z643,Z643⟩,⟨Z1834,Z5497,Z1834,Z1834⟩,⟨(R u49 Z2707 49),Z6997,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨(R u79 Z788 79),(R Z5083 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2108,(R Z5794 u102 102),Z2108,Z2108⟩,⟨(R Z3015 u90 90),Z7421,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(R Z4253 u86 86),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z964 u81 81),Z5121,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2155,Z5838,Z2155,Z2155⟩,⟨Z3071,(R Z7509 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z233 65),Z4779,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1274,Z5276,Z1274,Z1274⟩,⟨Z2362,(R (R Z6432 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3317,(R (R Z7836 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z449 65),Z4894,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5404 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2570 113),Z6812,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3569⟩,⟨⟨(R u94 Z705 94),(R Z5013 u76 76),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1897,Z5631,Z1897,Z1897⟩,⟨Z2806,(R Z7085 u88 88),Z2806,Z2806⟩,Z3774⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4341,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1005,(R Z5157 u102 102),Z1005,Z1005⟩,⟨(R Z2185 u108 108),(R Z5976 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3124,(R (R (R Z7552 u44 44) u88 88) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z295 u102 102),Z4800,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1364,(R Z5317 u86 86),Z1364,Z1364⟩,⟨Z2390,(R (R Z6584 u44 44) u108 108),Z2390,Z2390⟩,Z3380⟩,⟨⟨(R Z510 u90 90),(R Z4920 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1736,Z5444,Z1736,Z1736⟩,⟨(R u113 Z2624 113),(R Z6887 u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3635⟩,⟨⟨(R u15 Z730 15),(R Z5036 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1943,Z5703,Z1943,Z1943⟩,⟨(R u49 Z2920 49),Z7159,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3863⟩⟩,⟨⟨⟨Z148,(R Z4736 u76 76),Z148,Z148⟩,⟨Z1079,Z5192,Z1079,Z1079⟩,⟨Z2295,(R (R Z6084 u44 44) u108 108),Z2295,Z2295⟩,⟨(R Z3199 u30 30),(R (R Z7623 u44 44) u108 108),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z346 79),Z4834,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1398 26),(R Z5348 u86 86),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6688 u44 44) u108 108),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3454⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4943 u76 76) u86 86) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1799,(R Z5477 u102 102),Z1799,Z1799⟩,⟨Z2681,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2681,Z2681⟩,Z3680⟩,⟨⟨(R u79 Z753 79),(R Z5064 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z2065 104),Z5772,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u26 Z2984 26),(R (R Z7338 u44 44) u108 108),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3980⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4758,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1168,Z5214,Z1168,Z1168⟩,⟨Z2345,Z6311,Z2345,Z2345⟩,⟨(R u63 Z3235 63),Z7758,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4866,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1469 u30 30),(R Z5381 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3525⟩,⟨⟨(R u79 Z648 79),(R Z4964 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 Z1850 104),Z5504,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2732 113),(R (R Z7027 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5089,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2121,(R Z5801 u102 102),Z2121,Z2121⟩,⟨(R u63 Z3019 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4275 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u81 81),Z5126,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2167,Z5846,Z2167,Z2167⟩,⟨(R Z3095 u44 44),(R (R (R Z7526 u44 44) u88 88) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z247,(R Z4784 u86 86),Z247,Z247⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5283 u102 102),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2366,Z6536,Z2366,Z2366⟩,⟨Z3321,(R (R Z7846 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u26 Z462 26),Z4903,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5411 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6843 u44 44) u108 108),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,Z3578⟩,⟨⟨Z710,(R Z5020 u76 76),Z710,Z710⟩,⟨(R Z1919 u102 102),Z5646,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 (R u120 Z2840 120) 127),(R Z7093 u88 88),(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4364,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1012 82),(R Z5161 u102 102),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2189,(R (R Z6011 u44 44) u108 108),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4805,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1371,(R Z5321 u86 86),Z1371,Z1371⟩,⟨(R Z2398 u102 102),Z6623,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3395⟩,⟨⟨(R u15 Z518 15),(R Z4925 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1760 u102 102),Z5452,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2635 113),Z6899,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R u15 Z735 15),(R Z5041 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1977,(R Z5756 u102 102),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R (R Z7165 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3874⟩⟩,⟨⟨⟨Z158,(R (R Z4742 u76 76) u102 102),Z158,Z158⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5198 u86 86),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2318,Z6100,Z2318,Z2318⟩,⟨Z3208,(R (R Z7655 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z356,(R Z4840 u102 102),Z356,Z356⟩,⟨(R u26 Z1409 26),(R (R Z5354 u86 86) u102 102),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6713,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,Z3460⟩,⟨⟨Z618,(R (R Z4947 u76 76) u86 86),Z618,Z618⟩,⟨Z1813,Z5484,Z1813,Z1813⟩,⟨Z2687,(R Z6958 u88 88),Z2687,Z2687⟩,Z3686⟩,⟨⟨(R u15 Z759 15),(R Z5073 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5779,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z2997,Z7396,Z2997,Z2997⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R Z193 u76 76),Z4762,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R (R Z1179 u88 88) u95 95),Z5220,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2350,Z6348,Z2350,Z2350⟩,⟨(R u63 Z3241 63),(R (R Z7762 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4870 u102 102),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u94 Z1478 94),(R (R Z5386 u86 86) u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2534 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3533⟩,⟨⟨(R u79 Z660 79),(R Z4984 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 Z1857 104),Z5594,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2743 113),Z7031,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3745⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),Z5094,(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨Z2133,(R Z5807 u102 102),Z2133,Z2133⟩,⟨(R u63 Z3031 63),(R (R Z7481 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4125 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26813 ok26813)
