import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s37063 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 129749620686884) (lf 57349)) (node (lf 221199) (lf 8264843985735028801552) (lf 221199) (lf 221199)) (node (lf 138551150198956) (lf 117659287601196) (lf 138551150198956) (lf 138551150198956)) (node (lf 1153045214564843680) (lf 6936642379230459625480) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 79790579942186610048679940) (lf 3391797) (lf 7231970454783723536440) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 774704900767711256) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514274869385) (lf 109963377180726) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 6272559594774731063308) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3318163) (lf 108864805060676) (lf 13892706439)) (node (lf 15973302438) (lf 7379472334386467536924) (lf 15973302438) (lf 15973302438)) (node (lf 50033618231379) (lf 138552827412566) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159669) (lf 6567806583544469602324) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5838921751) (lf 13087506460) (lf 5838921751) (lf 5838921751)) (node (lf 1107986675685179542) (lf 92366493351976) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1108007568553951382) (lf 1004410480183771174) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846119099) (lf 828755793682972708) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204363) (lf 3260685) (lf 9002812842170206535722) (lf 1204363)) (node (lf 2214830097) (lf 94567664025616) (lf 2214830097) (lf 2214830097)) (node (lf 1613893) (lf 9298122878036193493036) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1098953083654012936) (lf 1892547) (lf 1892547))) (node (node (lf 900812293645844612) (lf 3473729) (lf 7674737348549831868472) (lf 900812293645844612)) (node (lf 101166412513416) (lf 927836086473162776) (lf 101166412513416) (lf 101166412513416)) (node (lf 129207314800843) (lf 9298059835337991585850) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 936825693676011532) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 114908697043081) (lf 3309929) (lf 990899677141106756) (lf 114908697043081)) (node (lf 32439284441139) (lf 1134992876326256668) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 9298167932724164952142) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863572) (lf 7748461254658811691028) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3959660571) (lf 981891932693938220) (lf 3959660571) (lf 3959660571)) (node (lf 8120639513) (lf 113260972589096) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029609626) (lf 1004413779926663224) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 11945787428) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 4630814725) (lf 3490077) (lf 134151828045866) (lf 4630814725)) (node (lf 417827) (lf 102264245534736) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 1135009369000722484) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564549) (lf 9002839845076273135624) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624369291) (lf 3162443) (lf 129754720993336) (lf 13624369291)) (node (lf 3020251173) (lf 1116992771199516696) (lf 3020251173) (lf 3020251173)) (node (lf 131405666967751) (lf 117661166649416) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584211023) (lf 7674692288364302270476) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013707411) (lf 3424633) (lf 1062958370959196230) (lf 12013707411)) (node (lf 33538661834789) (lf 119857237147676) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045637) (lf 9298167939321234718810) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577781975) (lf 9002893894868871446548) (lf 16577781975) (lf 16577781975))) (node (node (lf 51129237020685) (lf 109964249923656) (lf 51129237020685) (lf 51129237020685)) (node (lf 103916399648939) (lf 900814488306352172) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 1004418179181199434) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 936852081955274788) (lf 1007727) (lf 1007727)))) (node (node (node (lf 9597689991) (lf 3309863) (lf 107764085456946) (lf 9597689991)) (node (lf 11342766215) (lf 927820695592353808) (lf 11342766215) (lf 11342766215)) (node (lf 8486430125394151096454) (lf 113257214492724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 108860778528776) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049477) (lf 3277139) (lf 114361826410556) (lf 95118293049477)) (node (lf 59926403915789) (lf 117655261069336) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 116562057658446) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896979) (lf 1062926485121990668) (lf 7986896979) (lf 7986896979))) (node (node (lf 83418980732527781374738436) (lf 756694357259911184) (lf 1098992666073170000) (lf 83418980732527781374738436)) (node (lf 93089501971846011145191444) (lf 7379472340983537303592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 1004410478975811604) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058410315284664) (lf 120956211920916) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638221) (lf 136352529055856) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 9297978762848117375020) (lf 33539064504349) (lf 33539064504349)) (node (lf 778331) (lf 1099000919389798492) (lf 778331) (lf 778331)) (node (lf 8658067569) (lf 13288128548) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 155655) (lf 3326211) (lf 7231970444888118886438) (lf 155655)) (node (lf 1319063) (lf 6715371526736136437776) (lf 1319063) (lf 1319063)) (node (lf 138551150084252) (lf 136350985551916) (lf 138551150084252) (lf 138551150084252)) (node (lf 942183) (lf 666607518621007880) (lf 942183) (lf 942183))) (node (node (lf 79791760605869320014209030) (lf 3424567) (lf 103366441533496) (lf 79791760605869320014209030)) (node (lf 7046766629) (lf 774711497837576216) (lf 7046766629) (lf 7046766629)) (node (lf 936859236700815496) (lf 119858981978166) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7181262891) (lf 7453151215494289850380) (lf 7181262891) (lf 7181262891))) (node (node (lf 1140973577) (lf 3473761) (lf 909834883848290372) (lf 1140973577)) (node (lf 368681) (lf 7895981168451274506268) (lf 368681) (lf 368681)) (node (lf 63228026183699) (lf 138553095848026) (lf 63228026183699) (lf 63228026183699)) (node (lf 68727329169461) (lf 9002776801278559600660) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 774711505823563816) (lf 14429642887) (lf 14429642887)) (node (lf 31339772813337) (lf 819747498674798632) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278219) (lf 14966636582) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 909820588183601188) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3178773) (lf 103365502009386) (lf 1597587)) (node (lf 270361) (lf 8264916043329066860560) (lf 270361) (lf 270361)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 9002758780282980319240) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3178821) (lf 7674755362948341383224) (lf 2885787659)) (node (lf 10994736873683535806474) (lf 94565516541976) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1053955576127045770) (lf 123157785346106) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13429788193594314407980) (lf 1098955282677268492) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7674566190327676371080) (lf 3309933) (lf 111063962566726) (lf 7674566190327676371080)) (node (lf 133603213631667) (lf 7822257242551085383708) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056162730178) (lf 9150566961834990714964) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 7674692292762348781588) (lf 2023543) (lf 2023543))) (node (node (lf 10537361547) (lf 1116987276527599660) (lf 10537361547) (lf 10537361547)) (node (lf 16644513974) (lf 123156577386536) (lf 16644513974) (lf 16644513974)) (node (lf 68725987057755) (lf 1004413780195098684) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664395965) (lf 1098976173398310948) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 10000375941) (lf 3440927) (lf 9003074050948594499626) (lf 10000375941)) (node (lf 29140078370853) (lf 900799097828081680) (lf 29140078370853) (lf 29140078370853)) (node (lf 47833655336967) (lf 1008916274136809524) (lf 47833655336967) (lf 47833655336967)) (node (lf 15906676933) (lf 103363220307976) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 3342667) (lf 7305793462074738245692) (lf 80999653353768227677749252)) (node (lf 33538124898341) (lf 1008916274136809496) (lf 33538124898341) (lf 33538124898341)) (node (lf 8191291231262545068174) (lf 136352864600136) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958119) (lf 882782499758440460) (lf 1958119) (lf 1958119))) (node (node (lf 12013756563) (lf 3539321) (lf 8707800062571324244042) (lf 12013756563)) (node (lf 64324987412517) (lf 138548935098396) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262509879364) (lf 666607518017028104) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 9002902902068126203924) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 14631329882) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102816351084699) (lf 1008900880973856812) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218709) (lf 1062960569982378058) (lf 139103322218709) (lf 139103322218709)) (node (lf 2105591) (lf 1062952873400696868) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208351879) (lf 3244331) (lf 9002902918560800620594) (lf 11208351879)) (node (lf 12282290311) (lf 8265096187314162008080) (lf 12282290311) (lf 12282290311)) (node (lf 44535120453701) (lf 1008922871206674484) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500754985) (lf 8707773004689676255240) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 774704907479523466) (lf 3490133) (lf 9002947960054632546364) (lf 774704907479523466)) (node (lf 130303739125901) (lf 136347495825432) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716465226540187664) (lf 13825343566) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577896691) (lf 882786895388770324) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108525670533) (lf 107212047810576) (lf 134154512400466) (lf 117108525670533)) (node (lf 1499191) (lf 8043555127638289121320) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 1099000914557960212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 9003001981259928535060) (lf 2056315) (lf 2056315))) (node (node (lf 121506572181645) (lf 774698303697911824) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 9150422824656682041388) (lf 4094074909) (lf 4094074909)) (node (lf 1827035) (lf 6936606350433440595976) (lf 1827035) (lf 1827035)) (node (lf 8658034785) (lf 1098989367538040868) (lf 8658034785) (lf 8658034785))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 882796793409601574) (lf 1138821)) (node (lf 1269903) (lf 7822176171160722800656) (lf 1269903) (lf 1269903)) (node (lf 565315) (lf 927836088755142700) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 765686706262540296) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 3391803) (lf 9002857885863061717048) (lf 110512261111943)) (node (lf 3825541129) (lf 11274616856) (lf 3825541129) (lf 3825541129)) (node (lf 1663051) (lf 138550679928886) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 8707529812508821061644) (lf 15906726059) (lf 15906726059))) (node (node (lf 5435957261) (lf 3162467) (lf 9002947964452679057476) (lf 5435957261)) (node (lf 925741) (lf 9297933718055750565916) (lf 925741) (lf 925741)) (node (lf 102158438020455122562727954) (lf 16643981424) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028083) (lf 7674647256766074994708) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143619751945) (lf 900814494413422636) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639543) (lf 837761897184313384) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 1099000916034355242) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 1062942977795899428) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1409359877) (lf 3375385) (lf 882798992432857130) (lf 1409359877)) (node (lf 794657) (lf 900799095143563280) (lf 794657) (lf 794657)) (node (lf 125907571875973) (lf 12214255668) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876069) (lf 8707628889501600137224) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3293509) (lf 8117504242315940200504) (lf 5033517067)) (node (lf 15772000427) (lf 109955995041816) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139655) (lf 8265096210403906191418) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127590573) (lf 7674611223571009454092) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1204243) (lf 3457393) (lf 8707800060372300988486) (lf 1204243)) (node (lf 1089973376620322978) (lf 9297996768450533867548) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056095482002) (lf 1117009263874408532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 8707709960891962720276) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 116561319460916) (lf 14698111123) (lf 14698111123)) (node (lf 1531963) (lf 927833889731887144) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1004411581708681284) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 12348489764) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1105927) (lf 3195173) (lf 9002839868166017318962) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 116557896908816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217785703672605851654) (lf 14227767348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 9002857859474782650376) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997285959254020) (lf 3490127) (lf 882808888037507132) (lf 9887652997285959254020)) (node (lf 4094009381) (lf 14362001432) (lf 4094009381) (lf 4094009381)) (node (lf 1712209) (lf 954873079682203720) (lf 1712209) (lf 1712209)) (node (lf 7584194665) (lf 114358605185036) (lf 7584194665) (lf 7584194665))) (node (node (lf 1220629) (lf 3416479) (lf 1062960569982451786) (lf 1220629)) (node (lf 64325524332597) (lf 9150539909450900865052) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510330785941) (lf 1099000913752653832) (lf 121510330785941) (lf 121510330785941)) (node (lf 13872528070710259515448) (lf 114359142055956) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 103914386186389) (lf 917571) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126003273486450842) (lf 7379517379178834346028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1135030266232520916) (lf 14966997074) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2056431) (lf 945863679390810148) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13356032135) (lf 3178801) (lf 115460666966066) (lf 13356032135)) (node (lf 2751782949) (lf 963849492611383312) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453641) (lf 117655261069364) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 9002947931467330224136) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5301739535) (lf 3473751) (lf 12617318460) (lf 5301739535)) (node (lf 129753983303820) (lf 6862945485923151052828) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085524113) (lf 123159530176596) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880275) (lf 945837291111481364) (lf 16577880275) (lf 16577880275))) (node (node (lf 116558232961156) (lf 89619862257680) (lf 129757136912476) (lf 116558232961156)) (node (lf 11437512781245968597014) (lf 9297933724652820332584) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12618104422856248672278) (lf 122608163455012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599027) (lf 765703198936973348) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117288054694580748428) (lf 79172353589264) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8389107741) (lf 7822320301741961707564) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450695200) (lf 76974940848136) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056865) (lf 1098992666072973348) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 1138823) (lf 3293449) (lf 936839988938145830) (lf 1138823)) (node (lf 1826959) (lf 774698304234946576) (lf 1826959) (lf 1826959)) (node (lf 1614019) (lf 9150539918246993887276) (lf 1614019) (lf 1614019)) (node (lf 1876163) (lf 936823494652755976) (lf 1876163) (lf 1876163))) (node (node (lf 110512261177481) (lf 3350935) (lf 107764488110136) (lf 110512261177481)) (node (lf 101716168335497) (lf 94561490010136) (lf 101716168335497) (lf 101716168335497)) (node (lf 12175328519692063694914) (lf 1008906379606097974) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16846250155) (lf 801717702841630732) (lf 16846250155) (lf 16846250155))) (node (node (lf 79724190736521) (lf 3342691) (lf 120959433146436) (lf 79724190736521)) (node (lf 7583637521) (lf 10469408796) (lf 7583637521) (lf 7583637521)) (node (lf 118211795902611) (lf 954876378217087054) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028053) (lf 9002812830075578630164) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10330428896601853558792) (lf 927836092177694764) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8120639541) (lf 8043681228427855724584) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 14966734898) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245757) (lf 882803388063301668) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 2483134469) (lf 3522841) (lf 8707800044979138199594) (lf 2483134469)) (node (lf 123156108116112) (lf 79172353818640) (lf 123156108116112) (lf 123156108116112)) (node (lf 1026930679425286276) (lf 900822184887795764) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258149) (lf 9002812823478508863496) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3293511) (lf 115461069619256) (lf 13624254603)) (node (lf 15772115115) (lf 7516618776) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 9298167921729048674362) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 138554371817644) (lf 101164465455116) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 5570256915) (lf 3309941) (lf 120959567364166) (lf 5570256915)) (node (lf 33538930286643) (lf 9298059818845317169180) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995624981) (lf 1008923971792142422) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130775) (lf 107762072190996) (lf 16712130775) (lf 16712130775))) (node (node (lf 8043618171440365453450) (lf 107214598438966) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11584825526706189451290) (lf 1116985074618597416) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 68725718556701) (lf 1062972120760156228) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 1098979471933243428) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2617368583) (lf 3326245) (lf 8117414167024857743410) (lf 2617368583)) (node (lf 10847144912192706764834) (lf 9664593936) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 127008023060679) (lf 917556) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911015) (lf 882780300735184904) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049483) (lf 3293521) (lf 8117459208518689669180) (lf 95118293049483)) (node (lf 7315365933) (lf 16643981336) (lf 7315365933) (lf 7315365933)) (node (lf 62128917192783) (lf 1008916275210747976) (lf 62128917192783) (lf 62128917192783)) (node (lf 1990771) (lf 9396092940) (lf 1990771) (lf 1990771))) (node (node (lf 46731190542357) (lf 3408255) (lf 13959495760) (lf 46731190542357)) (node (lf 33538661720085) (lf 1116978477548830748) (lf 33538661720085) (lf 33538661720085)) (node (lf 134705007206597) (lf 1099000914021089292) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775554745) (lf 9002947938064399990804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121508719730843) (lf 981901280086278228) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124085) (lf 7896026213243641315372) (lf 4094124085) (lf 4094124085)) (node (lf 1135028616763703452) (lf 14967079004) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958111) (lf 1062957271447273508) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541666230281) (lf 3162419) (lf 134152364916786) (lf 22541666230281)) (node (lf 3825541159) (lf 9150593946049359642640) (lf 3825541159) (lf 3825541159)) (node (lf 57729259970569) (lf 1135030259721961524) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 134149546344456) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13892722831) (lf 3490139) (lf 9003002003250161090620) (lf 13892722831)) (node (lf 16040419495) (lf 9297915703657241051164) (lf 16040419495) (lf 16040419495)) (node (lf 123159329751184) (lf 119861129461846) (lf 123159329751184) (lf 123159329751184)) (node (lf 16309182643) (lf 1062930883167944724) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910023) (lf 107213926793240) (lf 134156257230956) (lf 1677910023)) (node (lf 100617327796375) (lf 11274715176) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804116164759) (lf 1826852) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846315739) (lf 11140382756) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117414157133615890572) (lf 6862891436130552741904) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139100906021037) (lf 9150485875051465343020) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942032) (lf 6124985639985762959368) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 141304157634784) (lf 852004) (lf 141304157634784) (lf 141304157634784)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 134148204068900) (lf 90117)) (node (lf 188431) (lf 702640714223419408) (lf 188431) (lf 188431)) (node (lf 138551150198940) (lf 119858310889516) (lf 138551150198940) (lf 138551150198940)) (node (lf 876645) (lf 7453151213295266594824) (lf 876645) (lf 876645))) (node (node (lf 79791760533807327459983364) (lf 3424565) (lf 7305757431078695960632) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 10469212184) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614601) (lf 900819988549009462) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742795) (lf 6567707499954620760076) (lf 7315742795) (lf 7315742795))) (node (node (lf 1695887) (lf 3375457) (lf 891820485338775620) (lf 1695887)) (node (lf 15973302414) (lf 94568469331996) (lf 15973302414) (lf 15973302414)) (node (lf 63227757764691) (lf 123159932829786) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867093) (lf 7674611227969055965204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 954870333855924252) (lf 12282159251) (lf 12282159251)) (node (lf 1107986125593821334) (lf 1134999473396023336) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1108007568553853078) (lf 1004413778718703654) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298289549712696230074) (lf 846770192460890148) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335435) (lf 3293453) (lf 7674674290458467172394) (lf 1335435)) (node (lf 270365) (lf 7600833256674315042832) (lf 270365) (lf 270365)) (node (lf 11953940565910847266882) (lf 981879284283686956) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1892515) (lf 6789149491433807593480) (lf 1892515) (lf 1892515))) (node (node (lf 900812294115631238) (lf 3506497) (lf 108863999754296) (lf 900812294115631238)) (node (lf 12349415560) (lf 954857684640038936) (lf 12349415560) (lf 12349415560)) (node (lf 120410416439435) (lf 116560715481146) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930605) (lf 9395535884) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 114909770817677) (lf 3342697) (lf 9003002007648207601732) (lf 114909770817677)) (node (lf 92487031301390908245950482) (lf 100066027552796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 120410953375891) (lf 1117005965339525198) (lf 120410953375891) (lf 120410953375891)) (node (lf 1117027414004498644) (lf 101165002326036) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 6107144219) (lf 1008900885470511148) (lf 6107144219) (lf 6107144219)) (node (lf 136901614297257) (lf 116559507521576) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956382669815962) (lf 1004418177973239864) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224653501) (lf 990889780730806308) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 9463472261) (lf 3522845) (lf 990885383489945642) (lf 9463472261)) (node (lf 1368227) (lf 7822257235954015617040) (lf 1368227) (lf 1368227)) (node (lf 56630151028807) (lf 13422362676) (lf 56630151028807) (lf 56630151028807)) (node (lf 7852564517) (lf 7231970428395444469768) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624500363) (lf 3244363) (lf 134152767569976) (lf 13624500363)) (node (lf 4094009387) (lf 12482723864) (lf 4094009387) (lf 4094009387)) (node (lf 114912858267791) (lf 119860189937736) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 103363488743436) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161191059) (lf 3449251) (lf 9003074066341757288518) (lf 14161191059)) (node (lf 33538661834773) (lf 123155772080156) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995510293) (lf 1135026961187209306) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781943) (lf 7453376399873705295892) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569877) (lf 14227767331) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648923) (lf 11543150636) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 14966931530) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007711) (lf 12616957988) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10134560903) (lf 3326247) (lf 9002893911361545863218) (lf 10134560903)) (node (lf 15503532199) (lf 9150512881256066826256) (lf 15503532199) (lf 15503532199)) (node (lf 8486466154191170060422) (lf 1135020364117164084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 891787499989942280) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 6346382602072256233604) (lf 3293523) (lf 8117504244514963456060) (lf 6346382602072256233604)) (node (lf 90673421238057828838834188) (lf 119854284357656) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62127843385361) (lf 117661569302606) (lf 62127843385361) (lf 62127843385361)) (node (lf 8255332435) (lf 765693303332306964) (lf 8255332435) (lf 8255332435))) (node (node (lf 83418980840614172431630340) (lf 774708755769425936) (lf 120960372670546) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337380) (lf 94569274638376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 1004413777510744084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708437688) (lf 9932963860) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506840682637) (lf 138551552344176) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570860085) (lf 7379535393577343860780) (lf 68723570860085) (lf 68723570860085)) (node (lf 778327) (lf 1099008066416705644) (lf 778327) (lf 778327)) (node (lf 8658067553) (lf 1062958370958917668) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 103365233573926) (lf 155659)) (node (lf 1319055) (lf 6862945479326081286160) (lf 1319055) (lf 1319055)) (node (lf 499769) (lf 138550008840236) (lf 499769) (lf 499769)) (node (lf 942187) (lf 8707529810309797806088) (lf 942187) (lf 942187))) (node (node (lf 79791760605869320014209028) (lf 3506487) (lf 8117414170323392626744) (lf 79791760605869320014209028)) (node (lf 31338833158153) (lf 92362466721816) (lf 31338833158153) (lf 31338833158153)) (node (lf 110514207752328) (lf 123157516910646) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040960235) (lf 7674512144379207122956) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361898505) (lf 3490145) (lf 114362363281476) (lf 44531361898505)) (node (lf 3020234769) (lf 8264916049926136627228) (lf 3020234769) (lf 3020234769)) (node (lf 102158438020456222141603906) (lf 15033303136) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676557187077582389332) (lf 6936777493816350752788) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 14429905047) (lf 92369916395560) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136309) (lf 9150404808059149271080) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694859) (lf 1004423674323501094) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 936842186350477348) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 7158066364012550996100) (lf 3277077) (lf 8707709972986590625834) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 774698308261478416) (lf 6509830169) (lf 6509830169)) (node (lf 11953940565910645915652) (lf 1116987273641852972) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990851) (lf 7305676339897124077576) (lf 1990851) (lf 1990851))) (node (node (lf 5033271307) (lf 3195205) (lf 111063023042616) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 1116987273641295896) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053962173196812426) (lf 12483166266) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788191944845590572) (lf 7231871351402665394188) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 936828446616682632) (lf 3342701) (lf 8707773038774536716358) (lf 936828446616682632)) (node (lf 133602945163411) (lf 8264979100320919928860) (lf 133602945163411) (lf 133602945163411)) (node (lf 8043744303020015894674) (lf 1008922872280514644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121147507) (lf 103364025614356) (lf 8121147507) (lf 8121147507))) (node (node (lf 12550643867) (lf 1116999921515298860) (lf 12550643867) (lf 12550643867)) (node (lf 136351858475176) (lf 11275206696) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555816989) (lf 1004418178241675324) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104127525053) (lf 846777889042399268) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13221601413) (lf 3490079) (lf 6936804531906789441586) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 9150485859658302554128) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834057990151) (lf 109958679560244) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 8117414143935113560072) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887580933094851559428) (lf 3359055) (lf 7674728343549600366652) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 109958679560216) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297806) (lf 138551887888456) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958095) (lf 8707745985290935238668) (lf 1958095) (lf 1958095))) (node (node (lf 14161240211) (lf 3187075) (lf 120959835799626) (lf 14161240211)) (node (lf 64324987412501) (lf 8265069172313467502620) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509764628) (lf 1004418174752014344) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528440393833) (lf 111060607123476) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280076) (lf 15033983072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138001260044443) (lf 94565516607532) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890928797) (lf 1062972121162809418) (lf 123709890928797) (lf 123709890928797)) (node (lf 2105583) (lf 1098981670956531748) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 111062620389426) (lf 13355835527)) (node (lf 15503646887) (lf 954842293356625936) (lf 15503646887) (lf 15503646887)) (node (lf 57729259987013) (lf 116555749425204) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642341) (lf 114358336749576) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 774704907278172292) (lf 3359063) (lf 115461338054716) (lf 774704907278172292)) (node (lf 130304812884109) (lf 138546787516440) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573321) (lf 138552290541646) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 891794094777729044) (lf 16846332147) (lf 16846332147))) (node (node (lf 85771907383428) (lf 878301992559493136) (lf 8707854110164899299410) (lf 85771907383428)) (node (lf 11437233557518980268054) (lf 8264916056523206393896) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1098999269653250196) (lf 122606955348004) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389615707) (lf 1062930883168501780) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730837) (lf 79168327057424) (lf 121508719730837) (lf 121508719730837)) (node (lf 8389107765) (lf 9297996777246626889772) (lf 8389107765) (lf 8389107765)) (node (lf 1827031) (lf 7231754255613330292744) (lf 1827031) (lf 1827031)) (node (lf 1056889) (lf 13959299108) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1204357) (lf 3178761) (lf 8707745999584586399782) (lf 1204357)) (node (lf 1826971) (lf 756683909751963664) (lf 1826971) (lf 1826971)) (node (lf 581699) (lf 9150512896649229615148) (lf 581699) (lf 581699)) (node (lf 1892581) (lf 801715503818375176) (lf 1892581) (lf 1892581))) (node (node (lf 92918464454789) (lf 3440955) (lf 7305793459875714990136) (lf 92918464454789)) (node (lf 7046897705) (lf 927833887449874456) (lf 7046897705) (lf 7046897705)) (node (lf 58829979639883) (lf 927841586313281590) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 9002677717688710758412) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957257) (lf 3228003) (lf 115461874925636) (lf 5435957257)) (node (lf 7583670289) (lf 819740897712701468) (lf 7583670289) (lf 7583670289)) (node (lf 102158438020456222074355730) (lf 16912449648) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905641320661) (lf 97866467393556) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 31337759285257) (lf 900814488306475052) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136281) (lf 9297996775047603634216) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 1004410480989077554) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672121417788) (lf 1098971775351734308) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483101701) (lf 3408153) (lf 8707755008982864412714) (lf 2483101701)) (node (lf 10805813393) (lf 9664102416) (lf 10805813393) (lf 10805813393)) (node (lf 125908377182341) (lf 1008906378532012084) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 9002776794681489833992) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3342661) (lf 936849884542795832) (lf 9597722763)) (node (lf 102815948431499) (lf 426008) (lf 102815948431499) (lf 102815948431499)) (node (lf 43435743043599) (lf 954865383100809274) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554371817700) (lf 8707628891700623392780) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3422724115) (lf 3482023) (lf 9002947965552190685254) (lf 3422724115)) (node (lf 1089971177395601554) (lf 109961632350236) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1744981) (lf 1135023662652325972) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 9002857866071852417044) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627467) (lf 117660831105076) (lf 12550627467) (lf 12550627467)) (node (lf 33539064487979) (lf 954855487496159272) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057749) (lf 1004413780731969604) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513899808129212) (lf 990893079265738788) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1006706695) (lf 3227941) (lf 7231970451485188653106) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 117657408552976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217821732469624815622) (lf 14362001460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887652997286160605188) (lf 3539279) (lf 9002893916859104002108) (lf 9887652997286160605188)) (node (lf 3020201997) (lf 14630469656) (lf 3020201997) (lf 3020201997)) (node (lf 53331750412361) (lf 963880278936961096) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584194641) (lf 8707800028486463782924) (lf 7584194641) (lf 7584194641))) (node (node (lf 46730922074131) (lf 3539325) (lf 115462680232016) (lf 46730922074131)) (node (lf 31339638464533) (lf 9298113862040845713436) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319301) (lf 122604942032908) (lf 134704470319301) (lf 134704470319301)) (node (lf 13872496543863466164280) (lf 8117504222524730900500) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230805) (lf 1597552) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126003273486385306) (lf 100067101294636) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1008927827197329564) (lf 1004423677276291154) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056415) (lf 13153894436) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1122313) (lf 3211569) (lf 120958225186866) (lf 1122313)) (node (lf 31338833174565) (lf 8265123208911926280208) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259986953) (lf 1008926169741606964) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 120955406614536) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956875) (lf 3539287) (lf 129754989428796) (lf 9731956875)) (node (lf 1062952877763674252) (lf 7379454319987958022172) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123159329751240) (lf 14227996756) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577880243) (lf 9932406804) (lf 16577880243) (lf 16577880243))) (node (node (lf 954848892909928580) (lf 107212048302096) (lf 134155183489116) (lf 954848892909928580)) (node (lf 101717107957927) (lf 819747494782468136) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 122608700391460) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599019) (lf 828753594659684388) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939732) (lf 1116971880478343184) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810925) (lf 7896107278036934131756) (lf 68723570810925) (lf 68723570810925)) (node (lf 106390194929471084095471648) (lf 8117197971152999383048) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050873) (lf 14093533220) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 1204359) (lf 3326217) (lf 11140923430) (lf 1204359)) (node (lf 999887088542466190) (lf 6715389541134645952528) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1630403) (lf 8265105209906579554348) (lf 1630403) (lf 1630403)) (node (lf 1876131) (lf 9127100424) (lf 1876131) (lf 1876131))) (node (node (lf 756683911430455428) (lf 3375425) (lf 8117450199120411656248) (lf 756683911430455428)) (node (lf 101166412513416) (lf 819749693805658136) (lf 101166412513416) (lf 101166412513416)) (node (lf 12175256455500754599946) (lf 1116992771199991862) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15772246187) (lf 828739301008506892) (lf 15772246187) (lf 15772246187))) (node (node (lf 114908697059469) (lf 3178857) (lf 13154189380) (lf 114908697059469)) (node (lf 925713) (lf 981870486713958428) (lf 925713) (lf 925713)) (node (lf 133605361361107) (lf 963883577471844430) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641205973) (lf 6936804515414115024916) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10330428900450345598984) (lf 927848737165393964) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279119897) (lf 8265042157312772997160) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956933029675210) (lf 1062972119552196658) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 891810587452260388) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4630618117) (lf 3375389) (lf 120957688315946) (lf 4630618117)) (node (lf 303139) (lf 1134986279256490000) (lf 303139) (lf 303139)) (node (lf 8412670170696942895236) (lf 12482723892) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 6936804508817045258248) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476787339) (lf 3424585) (lf 9002956965054864048184) (lf 11476787339)) (node (lf 15771984011) (lf 136347495333912) (lf 15771984011) (lf 15771984011)) (node (lf 114912858300615) (lf 1135009369001164858) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135037413930598572) (lf 8707691942095406694412) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570453523) (lf 3342709) (lf 13288407110) (lf 5570453523)) (node (lf 31339638579237) (lf 113260167282716) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158341) (lf 1117010363386036310) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130743) (lf 8117450179329202356244) (lf 16712130743) (lf 16712130743))) (node (node (lf 1286173) (lf 13087752250) (lf 1286173) (lf 1286173)) (node (lf 11585104750433446281258) (lf 1134999473396514856) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 12839492372788973043740) (lf 1099000917779185732) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056887) (lf 882808885621522468) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4764852231) (lf 3162407) (lf 846774593460338738) (lf 4764852231)) (node (lf 10847144904496058220550) (lf 136349106503696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 118210990497927) (lf 16643981364) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781959) (lf 8707745983091911983112) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720901) (lf 3162451) (lf 891816087292264508) (lf 86321394720901)) (node (lf 7315234829) (lf 16912449560) (lf 7315234829) (lf 7315234829)) (node (lf 53331750412305) (lf 9298167929425630068808) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255348851) (lf 129751768203276) (lf 8255348851) (lf 8255348851))) (node (node (lf 29138736029701) (lf 3441023) (lf 129756331606096) (lf 29138736029701)) (node (lf 64325524299813) (lf 774711498374479912) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510330671253) (lf 122605478903828) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956283577) (lf 115458653700116) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 88521223348365) (lf 1008922877850550356) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124077) (lf 8264961094718503436332) (lf 4094124077) (lf 4094124077)) (node (lf 1135030266232471708) (lf 1826920) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1153058960071049438) (lf 1098986069003108388) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 40133852274697) (lf 3195187) (lf 9003001997752602951730) (lf 40133852274697)) (node (lf 2751782921) (lf 9298167898639304491024) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874249) (lf 138546787516468) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 1062924286098735112) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171595) (lf 3539291) (lf 1062952873401057340) (lf 1171595)) (node (lf 16040419471) (lf 774704901304713244) (lf 16040419471) (lf 16040419471)) (node (lf 1008921229322158224) (lf 123159664394326) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 9224480056519836713138) (lf 1098959680723779604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691192343) (lf 1335320) (lf 3691192343) (lf 3691192343)) (node (lf 828762948696850582) (lf 954855485616848936) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 135804116066455) (lf 122610311200804) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846315707) (lf 91266444738596) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 85771570872336) (lf 270359) (lf 270359)) (node (lf 139100906021021) (lf 9298059827641410191404) (lf 139100906021021) (lf 139100906021021)) (node (lf 1013431976714698912) (lf 6272559592575707807752) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162371) (lf 15838576676) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 101166210285606) (lf 286725)) (node (lf 10551960966120767406094) (lf 6346436645261274316816) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1135011022429847708) (lf 123156845821996) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942181) (lf 81372987424776) (lf 942181) (lf 942181))) (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 7453331383668640809016) (lf 79791760605864921497911300)) (node (lf 3825541157) (lf 1008892084880637976) (lf 3825541157) (lf 3825541157)) (node (lf 114912455598217) (lf 116560447045686) (lf 114912455598217) (lf 114912455598217)) (node (lf 7315742763) (lf 6936642381429482881036) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3408225) (lf 8707755023276515573828) (lf 1187857)) (node (lf 15973269646) (lf 7600833263271384809500) (lf 15973269646) (lf 15973269646)) (node (lf 63228026216531) (lf 14630649946) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867061) (lf 765693307493105684) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 1008913529384468508) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 100066832859176) (lf 1515577) (lf 1515577)) (node (lf 9076798001593970114710) (lf 1004417077253636134) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 882798990016725028) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3326221) (lf 101166478721066) (lf 1597579)) (node (lf 6509830173) (lf 7822194185559232315408) (lf 6509830173) (lf 6509830173)) (node (lf 11953868501719538221060) (lf 1008900882047959084) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1990891) (lf 747672311913824264) (lf 1990891) (lf 1990891))) (node (node (lf 900812294115631236) (lf 3522881) (lf 891813888269008952) (lf 900812294115631236)) (node (lf 1400875) (lf 963864884028997656) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 117660227125306) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623630630956) (lf 76972793561100) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114909770817673) (lf 3178861) (lf 1062957271447568452) (lf 114909770817673)) (node (lf 92487031319405306755432466) (lf 819740901605031964) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605092909203) (lf 1135020364117442638) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513980628) (lf 9002839851673342902292) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6107389979) (lf 1008913530458210348) (lf 6107389979) (lf 6107389979)) (node (lf 12416630952) (lf 117659019165736) (lf 12416630952) (lf 12416630952)) (node (lf 1810525) (lf 12348809272) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 97863514603556) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3359007) (lf 1062942977796407338) (lf 10000343173)) (node (lf 1400995) (lf 109960827043856) (lf 1400995) (lf 1400995)) (node (lf 43435608825863) (lf 954873077803057204) (lf 43435608825863) (lf 43435608825863)) (node (lf 6778560549) (lf 7305757404690416893960) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3260747) (lf 9003002001051137835064) (lf 7453250302387237781643)) (node (lf 3020251149) (lf 102262098051096) (lf 3020251149) (lf 3020251149)) (node (lf 113813078204559) (lf 123158724870216) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958123) (lf 7674728317161321299980) (lf 1958123) (lf 1958123))) (node (node (lf 12013723795) (lf 3473785) (lf 114362765934666) (lf 12013723795)) (node (lf 64325524299827) (lf 10469900316) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045589) (lf 1117015860944175200) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569869) (lf 14228676692) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399583387) (lf 954857684640104492) (lf 103916399583387) (lf 103916399583387)) (node (lf 121510733455517) (lf 1004423676739420234) (lf 121510733455517) (lf 121510733455517)) (node (lf 14093889000144529899614) (lf 990895278289027108) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 108863597101106) (lf 11208302727)) (node (lf 100616656707719) (lf 9298086833846011674640) (lf 100616656707719) (lf 100616656707719)) (node (lf 8486466157489704943750) (lf 963886874261880884) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 8707754990291166740488) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 702640716170477700) (lf 3342675) (lf 936852083566051388) (lf 702640716170477700)) (node (lf 103915460059277) (lf 123152819290136) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192721) (lf 119860592590926) (lf 62128917192721) (lf 62128917192721)) (node (lf 8255332403) (lf 801722100888141844) (lf 8255332403) (lf 8255332403))) (node (node (lf 83418980840616371454885892) (lf 774698305241579536) (lf 14093713490) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 7600833269868454576168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653364884) (lf 1004418175557320724) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140754200477880) (lf 129752305074196) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121508719763613) (lf 702640708586242064) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570860061) (lf 102266124582956) (lf 68723570860061) (lf 68723570860061)) (node (lf 778319) (lf 5460866824533992112136) (lf 778319) (lf 778319)) (node (lf 1056893) (lf 1098987168514752548) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 7674728331454972461094) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 7379454313390888255504) (lf 1826977) (lf 1826977)) (node (lf 1441222253529727008) (lf 7896134299634698403884) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 942147) (lf 9002677715489687502856) (lf 942147) (lf 942147))) (node (node (lf 92918464454791) (lf 3522871) (lf 846777891995222072) (lf 92918464454791)) (node (lf 57728185999397) (lf 819747494782369816) (lf 57728185999397) (lf 57728185999397)) (node (lf 114362699792520) (lf 12214730806) (lf 114362699792520) (lf 114362699792520)) (node (lf 16846266603) (lf 81373255860236) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957193) (lf 3514795) (lf 936856481612562500) (lf 1140957193)) (node (lf 7583670313) (lf 774704905331245084) (lf 7583670313) (lf 7583670313)) (node (lf 102157552558725185994768402) (lf 136354475212896) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434528969722038816768052) (lf 7231925398996240449556) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 963870385950048390) (lf 107213926858796) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655849) (lf 7379535391378320605224) (lf 3825655849) (lf 3825655849)) (node (lf 104576584825608357357961242) (lf 1004413778987139114) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 11408850980) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1089541) (lf 3293461) (lf 7674728333653995716650) (lf 1089541)) (node (lf 270353) (lf 9150359758868735950864) (lf 270353) (lf 270353)) (node (lf 125908377215173) (lf 1135001672419770412) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 93467615510536) (lf 1990819) (lf 1990819))) (node (node (lf 2885804043) (lf 3227973) (lf 7748569360841078079544) (lf 2885804043)) (node (lf 12550774955) (lf 1135001672419213336) (lf 12550774955) (lf 12550774955)) (node (lf 8634058124478159274122) (lf 136351925076026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429788193594314358828) (lf 8707610877302113878028) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 936836693155233932) (lf 3285391) (lf 114362497499206) (lf 936836693155233932)) (node (lf 133603213598867) (lf 837755300114546716) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929188018558074372242) (lf 9150593983432754987092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121147495) (lf 8117414150532183326740) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698127515) (lf 1597492) (lf 14698127515) (lf 14698127515)) (node (lf 136351858475176) (lf 136350717116456) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718605909) (lf 14966816828) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 891813885987192868) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 13221666949) (lf 3522847) (lf 7674674294856513683506) (lf 13221666949)) (node (lf 88255274414894044227608610) (lf 9298059812248247402512) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687883271) (lf 1135017065582231604) (lf 56630687883271) (lf 56630687883271)) (node (lf 134156258156740) (lf 846751503716155400) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 9887652990688889487364) (lf 3440975) (lf 107764756545596) (lf 9887652990688889487364)) (node (lf 59926403964965) (lf 13825064984) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125265038) (lf 8043708267617806041160) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211049) (lf 108861046964236) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161436819) (lf 3219847) (lf 13556842570) (lf 14161436819)) (node (lf 33538930286629) (lf 927827292662120476) (lf 33538930286629) (lf 33538930286629)) (node (lf 121510330785989) (lf 14966390792) (lf 121510330785989) (lf 121510330785989)) (node (lf 70926621122665) (lf 8707773011286746021908) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85837127663781805736230924) (lf 917539) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 846779546229620890) (lf 1135001672419278892) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139103322218653) (lf 1099000918181838922) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 909834881834975268) (lf 2105567) (lf 2105567)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 114361155321906) (lf 11208417415)) (node (lf 8486322021408760414342) (lf 9150539902853831098384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 40136939708425) (lf 1135023662652096564) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500738633) (lf 936823496263729160) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 774704907479523460) (lf 3408215) (lf 9002956967253887303740) (lf 774704907479523460)) (node (lf 103365704237196) (lf 6346436651858344083484) (lf 103365704237196) (lf 103365704237196)) (node (lf 114912858284177) (lf 117661971955796) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662547) (lf 909808493555646484) (lf 16443662547) (lf 16443662547))) (node (node (lf 954848892909928580) (lf 10939924496) (lf 9003002015344788996178) (lf 954848892909928580)) (node (lf 11437512781245968695334) (lf 774711502401011752) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1761367) (lf 122607492284452) (lf 1761367) (lf 1761367)) (node (lf 8389615675) (lf 1098959680724336660) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 9663873040) (lf 121508719730829) (lf 121508719730829)) (node (lf 4094009373) (lf 109962706092076) (lf 4094009373) (lf 4094009373)) (node (lf 1827023) (lf 7305541231908302716936) (lf 1827023) (lf 1827023)) (node (lf 8657969249) (lf 114356189265956) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1335429) (lf 3211529) (lf 111061815083046) (lf 1335429)) (node (lf 1237135) (lf 9150341744470226436112) (lf 1237135) (lf 1237135)) (node (lf 614467) (lf 8265096202707324796972) (lf 614467) (lf 614467)) (node (lf 1925349) (lf 828737101985251336) (lf 1925349) (lf 1925349))) (node (node (lf 110510650499205) (lf 3506491) (lf 7674728341350577111096) (lf 110510650499205)) (node (lf 7046766601) (lf 92366493253656) (lf 7046766601) (lf 7046766601)) (node (lf 58829174300683) (lf 954863184077553718) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943787) (lf 747674506507878412) (lf 16040943787) (lf 16040943787))) (node (node (lf 5436088337) (lf 3260771) (lf 8117513256112264724548) (lf 5436088337)) (node (lf 335889) (lf 837755296490618908) (lf 335889) (lf 335889)) (node (lf 120410953392339) (lf 138555109113976) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664576213) (lf 801722104512135188) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 84626873552489231146975240) (lf 900827139401121836) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3825639465) (lf 109962437656616) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139083) (lf 1004413779524010034) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 828760191729549348) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630585349) (lf 3424537) (lf 114360618450986) (lf 4630585349)) (node (lf 15100813469) (lf 954842291477315600) (lf 15100813469) (lf 15100813469)) (node (lf 1026937276696404162) (lf 100063074762804) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852597349) (lf 7674647250169005228040) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3162439) (lf 8707800052675719594040) (lf 10403029131)) (node (lf 129205167038635) (lf 116553870114840) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929465414) (lf 9298113878533520130106) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598572) (lf 9002776796880513089548) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5570207763) (lf 3178869) (lf 115462009143366) (lf 5570207763)) (node (lf 1089973376418857106) (lf 8265042150715703230492) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995625029) (lf 9298276022413756923988) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130803) (lf 7674728321559367811092) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698111115) (lf 119859854393396) (lf 14698111115) (lf 14698111115)) (node (lf 67624059232307) (lf 981877085260431400) (lf 67624059232307) (lf 67624059232307)) (node (lf 53332555767837) (lf 1004418178778546244) (lf 53332555767837) (lf 53332555767837)) (node (lf 9335178535360133824700) (lf 101162049536036) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2617319431) (lf 3260709) (lf 7674692309255023198258) (lf 2617319431)) (node (lf 1368103) (lf 119856431841296) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 14630469684) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 7674728314962298044424) (lf 6912794663) (lf 6912794663))) (node (node (lf 86321394720907) (lf 3211601) (lf 7674737350748855124028) (lf 86321394720907)) (node (lf 7315234853) (lf 15033171992) (lf 7315234853) (lf 7315234853)) (node (lf 62127843434569) (lf 8265123239698251857992) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584161873) (lf 115458116829196) (lf 7584161873) (lf 7584161873))) (node (node (lf 46732801122323) (lf 3359103) (lf 945870277937086544) (lf 46732801122323)) (node (lf 64325255864357) (lf 963856089681149980) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 1004400582834143244) (lf 117112149942421) (lf 117112149942421)) (node (lf 13872528070710259417144) (lf 936830093333495828) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 103914386186381) (lf 16913031292) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126002723126591642) (lf 7600878308063751618604) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9298167940976811344028) (lf 1062972121699680338) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023663) (lf 990899676335603748) (lf 2023663) (lf 2023663)))) (node (node (node (lf 40133315338247) (lf 3244337) (lf 11946229810) (lf 40133315338247)) (node (lf 22542605918217) (lf 9298140877041540218896) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 1135026961187029044) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 9127657480) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9731956871) (lf 3391835) (lf 134153036005436) (lf 9731956871)) (node (lf 129754989961356) (lf 92369446043676) (lf 129754989961356) (lf 129754989961356)) (node (lf 1008921229322158224) (lf 136353669906516) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846315731) (lf 990873288056274964) (lf 16846315731) (lf 16846315731))) (node (node (lf 116558702747780) (lf 1116999919636250640) (lf 15838576744) (lf 116558702747780)) (node (lf 101717107859607) (lf 837761893560385576) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 122609103093796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599003) (lf 846767993437601828) (lf 16980599003) (lf 16980599003))) (node (node (lf 8117414157133615939724) (lf 6346382602065745772560) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570810909) (lf 8265042159511796252716) (lf 68723570810909) (lf 68723570810909)) (node (lf 12987084341976450596896) (lf 8707493781512778776584) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17249050849) (lf 990907372917112868) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1335431) (lf 3178765) (lf 129753513033766) (lf 1335431)) (node (lf 1318945) (lf 6862963493724590800912) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 963864885774172204) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 74773770305544) (lf 1925351) (lf 1925351))) (node (node (lf 900799099506311300) (lf 3408193) (lf 882806689014251576) (lf 900799099506311300)) (node (lf 12349415590) (lf 900814488306286616) (lf 12349415590) (lf 12349415590)) (node (lf 12175328513094792527882) (lf 109963645616186) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9224444023324234301610) (lf 846753699786424332) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 114908697059465) (lf 3211625) (lf 129755526299716) (lf 114908697059465)) (node (lf 1369155862324903952) (lf 1008892084880834588) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 120410819158163) (lf 1008919573745631310) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664461525) (lf 7231952420594004721684) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10330428900450345582600) (lf 954870334929666092) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3825541145) (lf 900812291967615016) (lf 3825541145) (lf 3825541145)) (node (lf 8191345281055680184474) (lf 1099000916571226162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067180221) (lf 909824986230177828) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483200005) (lf 3391773) (lf 11409358890) (lf 2483200005)) (node (lf 319523) (lf 100065222246416) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 1008908577555300404) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693637) (lf 101164197019656) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3457353) (lf 120958627840056) (lf 13624270987)) (node (lf 8633913990596238000266) (lf 12214255640) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967755) (lf 113263120072776) (lf 131405666967755) (lf 131405666967755)) (node (lf 138554371768492) (lf 9002839847275296391180) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10134659219) (lf 3252619) (lf 129755660517446) (lf 10134659219)) (node (lf 31339638579221) (lf 116558702215196) (lf 31339638579221) (lf 31339638579221)) (node (lf 46734814781461) (lf 1135024762163953750) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880279) (lf 882786897804951572) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143888187405) (lf 13423108168) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104750433446281242) (lf 819749693805723692) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709890978005) (lf 1004413780866187334) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 891816085010481188) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 9002857882564526833714) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 138548129792016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486466157489772093634) (lf 16912449588) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 7453376393276635529224) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743109) (lf 3195219) (lf 8707755018878469062716) (lf 95117487743109)) (node (lf 33538124849165) (lf 113257214492696) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843434513) (lf 1117002666804641864) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 134149814779916) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801155093) (lf 3539327) (lf 134154378182736) (lf 46732801155093)) (node (lf 64325524299797) (lf 6715389554328785485864) (lf 64325524299797) (lf 64325524299797)) (node (lf 134705007206549) (lf 801722103908155412) (lf 134705007206549) (lf 134705007206549)) (node (lf 140754200477940) (lf 8117513229723985657876) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 103914654638229) (lf 1135023667417153620) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094124061) (lf 819749697698054188) (lf 4094124061) (lf 4094124061)) (node (lf 1826911) (lf 15839518828) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 909835981346619428) (lf 2105473) (lf 2105473)))) (node (node (node (lf 40134926016521) (lf 3277107) (lf 1098976173398753330) (lf 40134926016521)) (node (lf 7046766631) (lf 1116971880479064080) (lf 7046766631) (lf 7046766631)) (node (lf 12101532530700077023240) (lf 102266795671606) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 108807751456828358694338600) (lf 9003074032256896827400) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13892706443) (lf 3244381) (lf 9003074060844199149628) (lf 13892706443)) (node (lf 16040386703) (lf 6715389547731715719196) (lf 16040386703) (lf 16040386703)) (node (lf 123159329702032) (lf 14362214486) (lf 123159329702032) (lf 123159329702032)) (node (lf 2007157) (lf 7231871355800711905300) (lf 2007157) (lf 2007157))) (node (node (lf 5838675991) (lf 1597464) (lf 5838675991) (lf 5838675991)) (node (lf 1107986675685277862) (lf 963862685005807656) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1108007568553951430) (lf 129757338239012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846250203) (lf 1062940778772611108) (lf 16846250203) (lf 16846250203))) (node (node (lf 270351) (lf 7600761199080276983824) (lf 270351) (lf 270351)) (node (lf 139100905906333) (lf 113261241024556) (lf 139100905906333) (lf 139100905906333)) (node (lf 1153045214564941984) (lf 6567707497755597504520) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 16375513124) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 828753597881057318) (lf 90119)) (node (lf 1319067) (lf 756683905725431824) (lf 1319067) (lf 1319067)) (node (lf 1135011022429847708) (lf 11543642156) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 876647) (lf 8117233999950018412552) (lf 876647) (lf 876647))) (node (node (lf 79791760605869319544422404) (lf 3408183) (lf 7674692312553558081592) (lf 79791760605869319544422404)) (node (lf 2751766537) (lf 85769423388696) (lf 2751766537) (lf 2751766537)) (node (lf 114362699792580) (lf 117659958689846) (lf 114362699792580) (lf 114362699792580)) (node (lf 8255266891) (lf 7305577262904345001996) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140973581) (lf 3440993) (lf 111063828348996) (lf 1140973581)) (node (lf 130853293572238) (lf 7822194192156302082076) (lf 130853293572238) (lf 130853293572238)) (node (lf 50033618214931) (lf 136354072559706) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305913909) (lf 8707628896098669903892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 107212853608476) (lf 12282159239) (lf 12282159239)) (node (lf 3825655861) (lf 7600878305864728363048) (lf 3825655861) (lf 3825655861)) (node (lf 1794139) (lf 1004418176765280294) (lf 1794139) (lf 1794139)) (node (lf 68727732084797) (lf 891806189405683748) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1335443) (lf 3457297) (lf 8707691958588081111082) (lf 1335443)) (node (lf 2214797329) (lf 7895981161854204739600) (lf 2214797329) (lf 2214797329)) (node (lf 11953940559313576148996) (lf 9150593961442522431532) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925315) (lf 8707610875103090622472) (lf 1925315) (lf 1925315))) (node (node (lf 1138699) (lf 3547567) (lf 9002902921859335503928) (lf 1138699)) (node (lf 10994520700901422022666) (lf 1008900880973791256) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 981897982089117834) (lf 119859250413626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13429734148749317144620) (lf 1062926485121433612) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 720655664502898824) (lf 3244397) (lf 1098986069003403332) (lf 720655664502898824)) (node (lf 102816619585683) (lf 102265050841116) (lf 102816619585683) (lf 102816619585683)) (node (lf 133605361344659) (lf 963886876006727764) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982748884) (lf 7231970434992514236436) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10537361555) (lf 94568939651116) (lf 10537361555) (lf 10537361555)) (node (lf 136351858475176) (lf 119858042454056) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817045) (lf 14966784056) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527037) (lf 1062947375842476068) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13221568645) (lf 3408159) (lf 1098971775352242218) (lf 13221568645)) (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 56630687899719) (lf 981894675969933364) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443613413) (lf 7674692286165279014920) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3293515) (lf 1062950674377801784) (lf 1155085)) (node (lf 7315234859) (lf 13422362648) (lf 7315234859) (lf 7315234859)) (node (lf 8781650092566125297862) (lf 13422690376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911055) (lf 107761535320076) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161207443) (lf 3506553) (lf 936859780147445834) (lf 14161207443)) (node (lf 29140480991253) (lf 136349911810076) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 1135030259722092640) (lf 64327135043605) (lf 64327135043605)) (node (lf 9150697582724241866934) (lf 8707754996888236507156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85835946946058649289785356) (lf 14362894422) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001394393259) (lf 963864884029063212) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 111057654505546) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 103361072824356) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 8707755013380910923826) (lf 13355786375)) (node (lf 127005875314855) (lf 8043735258429244735504) (lf 127005875314855) (lf 127005875314855)) (node (lf 1646665) (lf 981901273039798324) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 909801898499457032) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 774698310208405636) (lf 3391829) (lf 8707800054874742849596) (lf 774698310208405636)) (node (lf 130304812884139) (lf 1117015860944044056) (lf 130304812884139) (lf 130304812884139)) (node (lf 12396716473473078771784) (lf 123159127523406) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7718199347) (lf 846758097832935444) (lf 7718199347) (lf 7718199347))) (node (node (lf 117108525670547) (lf 878296495001272336) (lf 129756465823826) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 7822194198753371848744) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098995421161226388) (lf 14966489108) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140754200461496) (lf 134150351650836) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 103914386137229) (lf 756683904919994384) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 837764096207568940) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 630578717038575624) (lf 1843423) (lf 1843423)) (node (lf 8658034801) (lf 13556596772) (lf 8658034801) (lf 8658034801))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 107763280150566) (lf 1106053)) (node (lf 1269911) (lf 92368640737296) (lf 1269911) (lf 1269911)) (node (lf 1597507) (lf 8265069181109560524844) (lf 1597507) (lf 1597507)) (node (lf 942115) (lf 747672307484622856) (lf 942115) (lf 942115))) (node (node (lf 110510650499207) (lf 3359035) (lf 8707709980683172020280) (lf 110510650499207)) (node (lf 57727112224777) (lf 900812289282998296) (lf 57727112224777) (lf 57727112224777)) (node (lf 114362699776136) (lf 136351656640566) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726091) (lf 666609717644263436) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361882121) (lf 3539297) (lf 8707800059272789360708) (lf 44531361882121)) (node (lf 368657) (lf 9150359765465805717532) (lf 368657) (lf 368657)) (node (lf 102158438002440724053245970) (lf 138553498501216) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676543674628493180980) (lf 7305712375291212873748) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13745439023113) (lf 878301994438541356) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 102265856147496) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 14966669354) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 93465468026916) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 872488965) (lf 3326229) (lf 107763548586026) (lf 872488965)) (node (lf 6509830161) (lf 9297933711458680799248) (lf 6509830161) (lf 6509830161)) (node (lf 117111478853765) (lf 9298276000423524368428) (lf 117111478853765) (lf 117111478853765)) (node (lf 8929278100447367282850) (lf 765686710423339016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033385995) (lf 3260741) (lf 114361557975096) (lf 5033385995)) (node (lf 11611234443) (lf 100059182432280) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 138550948364346) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 6789167508031340363788) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 936836693155233928) (lf 3441009) (lf 936857581124190278) (lf 936836693155233928)) (node (lf 837769598262853778) (lf 9150422815860589019164) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206032956583854226) (lf 9298167936022699835476) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 846758100785922068) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 113262784528436) (lf 12550627475) (lf 12550627475)) (node (lf 16644513960) (lf 138549740404776) (lf 16644513960) (lf 16644513960)) (node (lf 51133398294557) (lf 1004423675799896124) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 936849882931986468) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 882786900221427845) (lf 3178789) (lf 101167015591986) (lf 882786900221427845)) (node (lf 88255274378863047984037892) (lf 113259361976336) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848834) (lf 13825065012) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 8707709954294892953608) (lf 1892455) (lf 1892455))) (node (node (lf 9887652997286160605194) (lf 3457359) (lf 8117450201319434911804) (lf 9887652997286160605194)) (node (lf 59926403964941) (lf 14227767320) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092016033906830) (lf 8265096218100487585864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 8707754992490189996044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7748434236364146507923) (lf 3391869) (lf 134153975529546) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 954848890426392604) (lf 33538930286613) (lf 33538930286613)) (node (lf 134705007206611) (lf 1004423672310235144) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077753) (lf 9002920916466635718676) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 1335408) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450858) (lf 6863008545114027376684) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103053717661) (lf 14966980688) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056439) (lf 936856480001851428) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13355901063) (lf 3457325) (lf 9002947954557074407474) (lf 13355901063)) (node (lf 1384489) (lf 9298113855443775946768) (lf 1384489) (lf 1384489)) (node (lf 57729796874311) (lf 1008923970718318644) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 8707800026287440527368) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3424599) (lf 120958896275516) (lf 1171471)) (node (lf 129754989961386) (lf 756690502795198492) (lf 129754989961386) (lf 129754989961386)) (node (lf 123709085573265) (lf 119860995244116) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 936830091722522644) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558702747794) (lf 927848735286345744) (lf 14764802140) (lf 116558702747794)) (node (lf 11437512781245968695318) (lf 9150359772062875484200) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12617996332616565440534) (lf 122607894986788) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8255135803) (lf 9003074038853966594068) (lf 8255135803) (lf 8255135803))) (node (node (lf 6936696433977169445004) (lf 954842291477086224) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8389107757) (lf 7600959372857044434988) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297)) (node (lf 1056881) (lf 1062963868517138468) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 1597573) (lf 3260681) (lf 114360350015526) (lf 1597573)) (node (lf 1826967) (lf 9297915697060171284496) (lf 1826967) (lf 1826967)) (node (lf 680003) (lf 954857686519414828) (lf 680003) (lf 680003)) (node (lf 1990885) (lf 846751500763168776) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111941) (lf 3522875) (lf 7748515317645549535288) (lf 110512261111941)) (node (lf 57728185999369) (lf 1116985074618007576) (lf 57728185999369) (lf 57728185999369)) (node (lf 58829979607051) (lf 963870383332311094) (lf 58829979607051) (lf 58829979607051)) (node (lf 16846250187) (lf 765688905285795852) (lf 16846250187) (lf 16846250187))) (node (node (lf 82209907356971112272592904) (lf 3309923) (lf 9002956971651933814852) (lf 82209907356971112272592904)) (node (lf 925737) (lf 900805692213329948) (lf 925737) (lf 925737)) (node (lf 133605092925651) (lf 8265096221399022469198) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028069) (lf 8707664924895688933396) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10330428900450345598996) (lf 13087637548) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3825639449) (lf 7822320299542938452008) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 1004418177570586674) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245805) (lf 846774590507466788) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409392645) (lf 3490073) (lf 936842187961401386) (lf 1409392645)) (node (lf 15100813457) (lf 1008885487811067920) (lf 15100813457) (lf 15100813457)) (node (lf 954873085387358340) (lf 1116992771199516724) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047258181) (lf 97865662087176) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3211591) (lf 9002947957855609290808) (lf 11476770955)) (node (lf 12550758539) (lf 123151745187864) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 1008908578629353530) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307833233580) (lf 97865930522636) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 5570224147) (lf 3277173) (lf 8707809067571555745862) (lf 5570224147)) (node (lf 8929061901273685835922) (lf 900805694897848348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 8265123247394833252438) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130791) (lf 7748515297854340235284) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698373275) (lf 13087146036) (lf 14698373275) (lf 14698373275)) (node (lf 32439015923739) (lf 1008898683024703528) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057693) (lf 14966882372) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872510601273245884) (lf 1062950674377408548) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764803079) (lf 3309861) (lf 103366038880306) (lf 4764803079)) (node (lf 10846928731713944436742) (lf 123154966773776) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 113812943986823) (lf 15033172020) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047))) (node (node (lf 95117487743115) (lf 3244369) (lf 108864268189756) (lf 95117487743115)) (node (lf 4094009357) (lf 917528) (lf 4094009357) (lf 4094009357)) (node (lf 44535523123217) (lf 981894677446475848) (lf 44535523123217) (lf 44535523123217)) (node (lf 111225898279995991999184976) (lf 120955675049996) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 29139004497941) (lf 3383707) (lf 120960238452816) (lf 29139004497941)) (node (lf 64325255864341) (lf 1008892085954936860) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470319253) (lf 14966423564) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710125199416) (lf 8707800032884510294036) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506572230797) (lf 113262784806990) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 7822239236948668891180) (lf 1548349) (lf 1548349)) (node (lf 1135030266232520860) (lf 1099000918718709842) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2023647) (lf 107759119400996) (lf 2023647) (lf 2023647)))) (node (node (node (lf 40133852209159) (lf 3326257) (lf 129754318340146) (lf 40133852209159)) (node (lf 57727112241189) (lf 1008885488885170192) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 123152819290164) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820872) (lf 129751499767816) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1187983) (lf 3440987) (lf 990895279094595644) (lf 1187983)) (node (lf 11476983951) (lf 756690506821730332) (lf 11476983951) (lf 11476983951)) (node (lf 114912791167120) (lf 138552693194836) (lf 114912791167120) (lf 114912791167120)) (node (lf 16846315699) (lf 81370840072212) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 94568939094040) (lf 16375513192) (lf 1237015)) (node (lf 135802102669479) (lf 900812289283096616) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 122609640030244) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980598971) (lf 891803990382395428) (lf 16980598971) (lf 16980598971))) (node (node (lf 8117414155484147122316) (lf 702640710196887568) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103916399599773) (lf 900814490990870572) (lf 103916399599773) (lf 103916399599773)) (node (lf 123709890896033) (lf 666607514057605128) (lf 123709890896033) (lf 123709890896033)) (node (lf 17249018081) (lf 14764703780) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1597575) (lf 3244301) (lf 8707664936990316838954) (lf 1597575)) (node (lf 2214830105) (lf 7379472327789397770256) (lf 2214830105) (lf 2214830105)) (node (lf 1728707) (lf 9150548925446248644652) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 1062924286098178056) (lf 1990887) (lf 1990887))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 9002893914660080746552) (lf 7379454313395251101828)) (node (lf 11342758024) (lf 11543085080) (lf 11342758024) (lf 11342758024)) (node (lf 12175328519691862294538) (lf 8265042167208377647162) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1941613) (lf 882782497342259212) (lf 1941613) (lf 1941613))) (node (node (lf 88520417976457) (lf 3228009) (lf 134153572876356) (lf 88520417976457)) (node (lf 1466419) (lf 85769423585308) (lf 1466419) (lf 1466419)) (node (lf 133604958691475) (lf 9150593980134220103758) (lf 133604958691475) (lf 133604958691475)) (node (lf 1135043461982863588) (lf 7674674278363839266836) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 963877534184423468) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 9298059825442386935848) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675162) (lf 846777891391242296) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719085) (lf 936846584397053988) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630683653) (lf 3440925) (lf 129753781469226) (lf 4630683653)) (node (lf 352291) (lf 819734304535265296) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 102262098051124) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 828737105206640648) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3539273) (lf 12348883000) (lf 11476885643)) (node (lf 1417261) (lf 100063074762776) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 116561655005256) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 7231970430594467725324) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3375481) (lf 134153707094086) (lf 10403094675)) (node (lf 64325255864371) (lf 117658213859356) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 1008926170815397978) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880247) (lf 8707745989688981749780) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537050976269) (lf 13423370312) (lf 33537050976269) (lf 33537050976269)) (node (lf 11585104750433446215706) (lf 837764092583641132) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139103322218715) (lf 14966898758) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 909830483788398628) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4765048839) (lf 3260711) (lf 7674728338052042227762) (lf 4765048839)) (node (lf 12282306727) (lf 7822347307946563190800) (lf 12282306727) (lf 12282306727)) (node (lf 7896134315035445444742) (lf 1008919572671742004) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 7674737322161552801800) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293082253) (lf 3227987) (lf 111063291478076) (lf 95118293082253)) (node (lf 59927477723173) (lf 116555749425176) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192777) (lf 1135017065582559304) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 990868890815528972) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 107212047581200) (lf 1062963868517335120) (lf 46732801187861)) (node (lf 64324987297813) (lf 6862963506918730334248) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 1004400583371014164) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315284664) (lf 9002956945263654748180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506840682645) (lf 117660831318102) (lf 121506840682645) (lf 121506840682645)) (node (lf 8389107771) (lf 9150404810258172526636) (lf 8389107771) (lf 8389107771)) (node (lf 794719) (lf 16376389748) (lf 794719) (lf 794719)) (node (lf 8658067577) (lf 936857579513495588) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40134926082057) (lf 3309875) (lf 9003074055346641010738) (lf 40134926082057)) (node (lf 31338833174537) (lf 1134986279256981520) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455614661) (lf 837769593765707830) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751488355205353373736) (lf 666609713080860684) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171591) (lf 3277149) (lf 7674737355146901635140) (lf 1171591)) (node (lf 11409866894) (lf 6862963500321660567580) (lf 11409866894) (lf 11409866894)) (node (lf 1728595) (lf 136353804124246) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 91269397528596) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838659603) (lf 13087146008) (lf 5838659603) (lf 5838659603)) (node (lf 1107986675685277846) (lf 1008898681950601256) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 999917328870719638) (lf 134155384815652) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846250171) (lf 801734195516096548) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 7822122127965194256400) (lf 221207) (lf 221207)) (node (lf 103916332482716) (lf 116559775957036) (lf 103916332482716) (lf 103916332482716)) (node (lf 9445746397716005126304) (lf 6789068426640514777096) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3219847) (lf 1098999263142838308) (lf 3219847) (lf 3219847)))))))
set_option maxRecDepth 524288 in
private def p37063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10443189223084e027e233809ea4473ec432390c1240e192c84c80410c6222c4403885724430a248c851fb90ae201c4588fb10c96426402084110c6247ec791921d084d487e25784bb2146194402b8450a43b192c84c90bf0c3618643098da708ce11d42358479215e428c71e806708c20114261802b239a049404e51fb90ae201c458884f0ffa23047d8864b2132010420890bf0c621864309921d2156109c233847508d611e485790a31c7a019c23084af093a02ac75c804323f5487632590990c32185490f921d0955487e7d8864b2132010420886310855487629e85432435238647085450a7e486e85e859121712386470893723da1c3c3c490bca4330d7c01e823b057e0b948f9908910aa1e2c90bc803126e1c3a90ad0bf047618c430d86190c2e369c8f9919104a63c8c147827706b601340a08e3d200a0cd4199908900ca0de41e1802b01f6086c0ee816aa4271d140c5837ea4230f0419a520b85963ec204fc09f241642aa04fd0bf2426484445487fd1182104430980a7004a006423590a308c212bc24e8689204a02dc75c8fb105a61a2481280b71d7222b4400881f0c62029c04f80cca42701047d85211882218c430980a7004a006490890c30c8e430485f8fb10d0611ac90390a308c212bc24e88c10ffa213c49291910ce61a9a908c4110c6210ac29991f70a8214ec79190bd217248440128617004214bc0da852d0c2600640088da708c215dc07e821b03be05ca905d20b2423428c23590bea41f42e4906c5910a5d482e30980250032118425d90af08ea42fa04fc8b1100e215c7d88105003200448c8826f013e043471e520989761182901c6170046008432590c31f6200e41298349066a413a8fec64921823ec490390bf0c62184c053841523fa42bc36792030d4e46cc24e5207859a0b8481280b71d71480e0128019095e12c423090a2a3fb19248608fb1014e009400892031e4647f475c82e1086e19248608683082a192c86186310ab6155485e90b90f1216248ea91b3093d47f67d892031e4619248608683082a08ec85f8631014e009400880b723fa409471e8437059a00cc147855b0aaa093c85e90b9109e16243fe88c1093d480e32490c10c96430c85f8631047600f49018eb9016e409416691f310a620044938683240b1b4435352038c92430434180a70022106417091e3086d480600c8011013947fe01d823f0596191412751fd803200448fdc121013947e620891f71e4600840088423084e150401d90bd1d7207a40b651f78c8200fc2a3842a906718ac30b843c901b05940b1800d043e05e40e5883b107a2044406884510660814029819aa3eb14fc09a8164a3e7190c1af8252a3e31d140c58580a3df089410285f1108a255c48151ed8b0e164485c84170dba04d428851eb847614cc2ac854d218642e41af813504a647a60b291e790aa4796496882aa3c718fc01c823b082a478c861835f04a6213c42987fd10022304488881f124e127424f80d1019a1aac35384af0b62041426e90bd215e153427b847f217242fc85186dd0ca218428f1c4150aa6156485c90bd0b12070424f80d11182252c40e51e1809610e28efc17d0e5e47760cd875523b720dc4868946a3b3082c10483050faa0e028e9c17b0e620dc43aa888512ae24fa0bac7750b3d05be0ba801302dd379e6f382d505a637d26f3cde705b6387a052c0b701c5028e052800f014518062f386008d5b10748e946a98d5a180c35451d7a39a05aa8eac6830d55474e34d80c3095147463bf83cea39f1a94303867aa39b04fc09e821aa3970b1c8df51c3a386216a8e4c6cb0995460e2f686cb099d1ede0e781db01b2086c09e91828f6b1ed43e387b6a307090c072802b039e076c8c1519b848e466a431c5ed0995202e40588629173240445c51c7929623028e2c7fd1169001600280010ca6096a8e1c94b123546be20c91ae9f131a143418f88a383252c43251bf800a000c34282a8a37b200c47051bb8ca211428dcc7ff123946de33e86090e1521f6401887c916f1ffc45b487b918624f446f485d90ba253443d51b5918e21aa8d9c8c1129624928d6d1ad04b546c64a6885ca35f192c2af843c918f201c46351ad90ba253443351ab9296216a434c93d10d1209e49988268d7b06140c4802a8d731af430a86b8a353061c0c1802aa34f1dd40d6859ea34b01c413651a382820cca8d0c08d012600aa393c2af06051c8639386170e41467e1cc8387072e2b02759c2d505a60b04759519d9ff60b6c75150c78daa1b4c863519b82821bbc19950518412083c0fa504d835606a48284339a3360ce48268345216d0ce61a8833920dd466e82a9087067e43a28ccc20b042207d2730c46b08f239828cac3730751464611d824e9f2b3e548ca9190a30f461c8cc8339069a3e7a8ccd05506763f028cad1951f960cec82e4f959f2a0d4419c834d1f51465e0d583d0a32b0cfc1aa8f96a32716244e451919f2a4642828c141005618ac19a4f95a0a20d141ad8f94a0a33ee41a09050a3233eac82583492121463e36986d521f546268c4918b231b33142728a44a317137c26a8ce6a313342c52c84e1198d461e8268faf0682421a8c2c7cd00d2460e036821aa303012c21e517f809205ca8bed17d22fe00bc0198e7ea2ff45f46fb80391bc945f60188037007a379a8bdc2310819) (ReplayFast.packedGroup 6 0x30c812920b0c6222c440388571f6218261479190889f027c71e80b91d7200bc0619025241608fc0538021003247ec86186310c32184c3248fb121820a3c3429191109e214c3fe88011222207c493824f215e113c85e86092172105c36e86110ca2428c23f92088c13186430b854d2419113e3c486aa849f00bc08780cc813f47ec861824f239e1b7c827809f213219247d890c1240e113c85580b91d7200e490a884f0ffa2194470444f849e027c84c864921823ec490391fb2186473c36e90b90c1a182c05380210c62186430b91fd085a121429790af0b0e1b3c24f91b30d4d027e8fd90c3239e18341278631089e42f42a0809f084622a445887fd100e219442b923d1d7202dc812923b246a490a227d1fb2186473c36e90b90c1a182c12780210c62186430b92492156030c05c920f0b22409475c8531241600ec2b6844f215e11d49088423218222b43678801124e1a9a227d1fb21861b7485c85910c1a182431886190c2a129425784bb214611ac214844f238a22a2925c1ed05d603b2924c24f247a3ae405b902523f6430c8e786dd2172183430580a7004218c430c8617013e47e445488b10ffa201c4608857093e161c29785511e4600fc921d2191f6148ee8fd90c3239e1b7c827860f0c16093c053802121820b1c30d8617247548f621091fb2422193291dc2ab07620cd2907c6190c2e14cc29d920ea44f1eac35c51cfa39e430432490991f6248d412791fb218618c404f91f91162201c42b92111d7202dc812921985120b048c852118c6247ec861824f0c92426404f91f91162201c42b88ad1002207c7d8823b246a008430d8617243242ac91390250512464412882dd06924224908904ea44f22a43fe88651f6208ec05382cb0d120aa290cc23b014e008400880c3204a0b2c06891f3037605ac79151cfa39e3ec28fcc411084614cc8fc52058c32184c2418460a39f1a7c12791fb0c6208ec903864d239e105434191fd090a120485790a30d9e194435392038c2224944a58910a3fb1a0c8fe51cf8d3e47ec326824f240e430c31890ab01723ae401c88e110ca1ff44279215248a0d2482748e1849e42ac05c8eb901864094342869f23f61934903823b014e18c415583b12406214c40089272409216e20a86830c21093e8fd90c3049e186c30c8fb124764264023802b11c20a2442d48e18dba1b7c85c814d209d21ce3c485450e1d216e7d8885b1e4600f48fd90c3049e48f411d863104a2213c3fe886510aa200c91d90990c92430443990250d0a0b3447090ab235b02c415448e18c62186430a88e1095521ce7d8885b1e4600f48fd90c3049e48f411d863104a2214c400892710a21ffc48e88732476426402391ad23f6430c1278fb1247a48ec84c864921823ae4170885b1e4600f411d863104a221443ff8873249946b632490c105aa192486091ad01ce0414368831ca35b192486091fb218618c430c921905ca14cc84484370f161b4423391ce90b7093c30d861923f6430c7d8923d24764264023802b02621924860823b0c62369c0a0904f0dbe491c8d6884f10a21ff43ff887910e60c941d892272496409442d900505ee49348e68eb9023e076c072485ba3f6430c1278fb1247a186c30c923b2132011c0158141209e04c411d86df0c6219248609247235a213c3fe81432172490c42d85330ca6096c02f9248a49b011c368831d020a044404e8485215d492e7d8823b23f6430c127861b0c3248f491d9099008e00ac0a0904f0dbe04c431886492182491c8d6884f0ffa050c85c9243122214cc20b86850c221944924d0a3090210da913c61b0c2a0afc1669226a35b08ec6d392451d72093415f82df235a4222923c2891f61491611d803905c2094a921c417109e21543fe880311b624dc288870f244a161c3c28789211242f42ad81eb0bb1490634186a6a47b186c30c835f06923c8c8278045028200aa91dcfb10082104411d91fb218618c491d80451e460d7c8fb88b1100e215c1448250a4773ec4020823b049e47ec86186310c361864015923b1162201c42b828904a20d7c1a4923d1e4548fe11d835b0592094a91ec141209d48ee20891f708563c8c29d8143217148e634282cf0d4d48de23190a2a44f0af481251ada456079c8e6811901c5093e12792272112186c30a8da71f6200e475c91ad204a0b9491982bca35b093c7d88065200a09dc91a90c1047a019c851865100a246b48e552358c923ec40209098a44f093c0329005047a47ec86186311f6209dc020835b21321924860922705be0932914c0e3039e076c10d424fa452093c7d8523380c60184007922b24630f1410d522f915a48b649e8926a457078408f80e2849f0194802823d003647ec86186310c36185c13b824f04a20d6c1a49089209e0cd41e082c1204948a67d8922780ce428c3288065200a213c3fe885b00a208f413b825aa44b0d6c90ec78b0e1d47ee318864b1f624264208804123f64874911c857100e22c4213521d9f62192c84c80410c6248847d8864705aa43028fdd2231f62192c84c8041082208ec32390c10c62186c30c86150c26119c23a846b08f2487485790a31c7a3c8c0338461095e12ec855868323f648948128289049e094415f82df068e0af484483c1209d489634180b1059a12748c888c10ce61ff449286a6a4473ec432590990082)) (q (ReplayFast.packedGroup 6 0x20b449c528d8c9210f2945c06500e2122a17ec7db05fa086a944c0710cbe1192943c0ff01f600aa942cda524dd10a62088428a507177c3f885f0a50317242fe527f8fe216d40ac926f1b4a49ea93ed27d0a7e14ec79c527d9eb6151c889452d883e14b293dc22307ba06840e451158a7e445293cc1b501e6086a421c8a710853f560d2876f0a0216327e8c777079d3bc67788fd11dd214e47ea45f58bbe17d221dc047087549de88d8f630a8645ba93ac9071283250c4a0526f8bbe08942da85f0951b0e7c1d08391151945b603280450135448e7b491230a7a45b2560c411007e058c90a84288a5b1be42964a9795822a5a597d26f165e0f6c5875273835203640f750ed9e6643b429e90d28a5b05342965271883a1a6c317526f87da0f745f44b8b80ca026a436c89910d92b061ce838f17152a5e560838d152d49b60a1852ea4d7005c00f809aa4d3497493052678036026a932cff30a6a3f4a931c33700560adc0d983d2a4c30194136525f8bd217ac294525d8cba19643ed525b855a0f3a191c24106453fd620f81430a593bd63bb83d09de33fd477885351de93fd62a1853d1fe9496620f852ca4af194402b867d010e4956490881992022062929c61104ba202c48c52518eee0f4a927c1ab03e9493634d80c3057949263ef87050f21490e11980df025948f631b867ca4770c0461bc6c90d8a18ba212c41108490aae11f80a905552aee55d911b08e6440255dc47908da44ea557d19f155e0e3c1d08c36955f467c55d8391155d48de3e787c70ec948d66828d130b52342a90fc03b243d488e11f80b10555487e31e842a91632404458482d920220b290dc6470f4e1c7a90ac8b3105f226441752118c2a185c3c149278cbe249a907c15f0391483607b812ca4171f9420647b781be03643db8069005548268e0884ea40f33043f987daa3ff106c2f685eb08c903b611b80eca3fb0abc15884aa90f3252c43c51fb980a1a8c68751f98c5e1c4435951ed829a14c28f5c2df1155478e01a84269b0b106c035810308c9230620d85ed118236128e7c373124d472601591a906560dfa8d9c0b9094d46962f586bd0056069c10d50bd89ca13645274da5920a20f64a8883c99831dcc3b8862e81db03dc09740e981d2004407649d1817212a2493c243234924763ba85c70f65242e2f681032391238605c84aa8997106c18284cb118301c4232451b8ef2146c2cf48b58b8e0ff43da48658d1e1ada095c0f70255216e451882b921a242a40ac049239a00aa408c76f034a0ef2407c5e70b9617f2406c5e90f021f6a403c04d0871200e38c87b090031be40a6833283f31ba431787370e4507de0fb820703f11ff61a585470266059237fc63904a1199e32a805f08a51666042885105bf253440a402f805e42fa04fc35b05be094a041c04902d500be04f8e3d1f620a3c041802f215618c42cc864921821a0c16a919110a6200449386670da21a92333c667013e38f47d8828f010618c42cc864921820b548c88855100620ac4298801103e213c3fe88db118221943fd802f21561a0c11d91fb21861e2c84486ff1d720b948d690248dff1e2485e87850d06105405586ff093e03442c387ff837617623b3c4f10c011bfe2998683047610546d287890f1642f42a6855b21723c8c36e813523d6478c1af880d03461442333c09f1c7a3ec414780830c62166432490c105aa46444298801124e213c3fe8911005e42ac341823b23f605fc86182a30da22dbc35287030dfe2d9c42d842d0cce2d822ccc09f1c7a3ec4147823b010647ec86186310c36185c84c859904a20d7c1ad83491e4642248278141066a0f0481291ff1d7201243b1c1e702d5166604f8e3d213211e4041802f215610543189222898b08f4329828300aa096a0bfc7670f921d8a041c0331f6100be01786190c2a020c20884132132428c32490c1095212ec85786cf13a1020e017809f1c7a47ec86186310c32185404190990c923ec4860828f0952131475c804b0ffe213c3fe88b50b3205fc85747ff8476464412882bf05be0d7c075908903ce3c8a2ccc6cf013e38f423d86190c2a00bc25484af0c62214442987ff1002235448e89270cf6181c2cc460d857e03aa2ccc6a709d20afc08280e6898b12bc14782e12322213c42887fd0ffe22d446a817f215e113e23d880682ff487c25d84732145020e01786190c2a020c255410b91d6255c4184083810647ec861860d005e027c71e8479089e22a43fe88b50842186430a86130952487c2478cbf0ac215ac27f85990a2a0544660810b00a2015c91b410b8842027c8fd90c3005e38f423c844f11521ff445a921f091e12bc45587ff102a186430991bb2146042c231817d00e2021c14190048217027c71e86190c26369c6d290a30ade118c26288eb00de01c4408821b200a20c410e8283032e021a041d1fb21861834017809f1c7a11e422788ab0ffe205445487fd11b622d421086190c2a369447085870b2247b485c86dd0a22142c004817f027212a490f90af091e169465f85c50b8616f45998ccb198a08943f185f123de241c085880f010620d40cb48e1805e186430a84aa900f043c36784e88c1b151c2a0853b1e4642f485c8143241d113e31886190c2a10a42a0853b243612aa017c09f1c7a47ec8618631089e426423c91f9013e38f405c8eb9005e) (q (ReplayFast.packedGroup 6 0x5c299ec2370fea180299dc84111454ce697d8428a59f1fd496753378fa24b7299ac8eb120617d2999c269064e00aa95cc7f525714cc60d381a923414cbe1569250a65b036c8d2530b83424c2a995c1a7035200aa994c1af04354c2e1f2930aa64f06ac9285325834e059c0f953238bea4a7694e819ca6431f243e787b2a63f1cf43ed46f38de61f6a98ec67d263746e4428531183564c4298cc74510194c5e3fd884f04a54c5615692dd04224942989c5b70fc617ca988c2ad25ba4c3e3e883d2a61b0684985c76d077d3ac61698eb0a61308c43f885f4a60f1e4c982c93711394c0e45188990b1903be077820125814c062fa929d03354bfe0258436a5fb0bfc18286c505794bee42c88b2a5f316fc2fe52f785621a7297ac09301ba04aa979c40d254e066a978d1a907014bbe3c085a2a5db05640cb52eb81ba035c01552e98b46168428a85daa5cf110439981810ae54b9630b8332a5c7012407252e18ef606bc19683d4a5bf03dc96ec2ad06054b6e40083d492a720d40cb48439086254a96cc1a525af1dbc1df52d582ee086a969c0f7248549a693485f2a5a3192421a52cf846a17342ff52cd846a1802965c1ad0b414b2632f84628b1f1dac2c752c7836e1e042d052c582b20722961c7d50b054b061df82a506054afe45192bd905617d295dc0f706054ae62e692a4a56f21bc4504da59b4a072a95ac85b0be54a6e3f8929aa56702e407552b18eea1682957c6c1088212e2956c2370bf94aae27892a9846e1802953c83711454a9611a85fc88fb110423e529b873a45ea948c6cb06054a068de88aea4f31dac2c652698f26498e49b8904a4af21b4426523f82fa065a919c06100c6086a915c019013548a63209290a44b11542c152198b6e17c28fec0fb05fd47e644b890ea3e7053437c8334a3df003c00d8172a3c7031c09551d3848e498a3dbc0490f6d46ee0249228a36f191c8fc51ad8bbe47ba826c01924653f5631a91b6952f090c94d4a8d88e6495a4aec24324d121ce12192868c7718ec439495b8c8648924acc39323a5255e123904c92ab179c94049518bd249e24a7c5e11fa925365468a96918317ac460494b8822478a4a1c689235924f620e91fc9267104c8dd490d807a47ca480c643247d1bfe11d86fe91f3010c91547fd807e1ff2401c7f31005229e31c9218849708ec12542a9847e0aa22f9c5df0be5114e209845284bb08f412e4259847a096212dc23d04b5095e11e8256893b105424e425184760942126c23b04990a9e11f82a684a708ec129432584820c92213c411084d108e208842288571044215450f882e143a228c41308a1142e20b850a8a27105c289450d882e14322c7c5e10b1d12de2f284b69093229c42448a5914e229244bc8a7112d2236453888c9073229c41c4205921a0812474c90d11d12106486884091a324344684899921a23e241bc90d106d003644c800c90ef226443b485991322162412c8991049206e44c881a900b240440248d992022362411c9011045238e48088e2926324cc49848cf9266233a45ec933117921be499886e9107250c44148ef928623ba45dc943117524de4a8894e91eb254447a48e792a2239a448c951112122064a88880922b255c48a480992ae2022475c95711d5232e4ab88ca911f255c447488592ae2212496c92d126d23fe49688fe91fb24f447e48d7927a235a461c93d118521d649e8874903f24f440f48d5929a2352488c94b12211fee4a587fa91b7252c46d47c592ba1f1248cc9590f89245e4ad87c4922b25543e24611922a1842489c9130c2124464888610909b2464308484b922e1842102c84b040921264268204908b21241024809908a0812006c80900192016402800c8ff71fec006409f847618ec04f52a3809a156c21e458d8bc216322b8c5e30ae115be2f1856e8ae7178c2b944b58bca12d225cc5e50971126e20a849a893f105424f4499882a1262288c4170a2117c62ef85f0a51b1064946528384624a0a21dc419087505d62f48174a4c3090c930518188324602938c24524e149b620f926ca39f197c8e752238d12488a8d9c41d236547b637c91ec91c3107447051f7882247da922c63f2489203e11a880ea40b019c90249d1883a2742333c4130ccd20ce0258832900f106440351e18832478228dc5e90a35469e2e391a6899f17b42674439883210e22cdc5e90b3510de20c8436887b106421e4435883210d2256c41d0959129e20e84a6894b107425251a3848e468a264c5ed0991131e2f684c6899b17b42664529883e14a2136c24304d90af612282bc865f091c1974333848e0cca298c41f0a6114ae20f852a88c7106c23145858bd616122c1c5eb0b0516062f58580866f091c19b4331848e0cc219ac2470669119620d846488c3106c230445d8836117222fc41b08bd12a620e84a889571074255452f883e14ba2bec5eb0af915fe2f5857e8bfb179c2fe45a38bd2168a2cfc5e90b3d16762f4859c8b4317a42d045fb8bce17ea2fcc5e70bf117fe2f385fea513106c944525f883e497a926c245249947c62f591f09003091c40051af809a46ba950c04301354a7e0cb929d920e20d64a18834a53709b432c8302a5330bfc07f80f70135211e4238204a52f16942b05295807e10a2444c94311114a4e15683cca5231c3421488b112712b060998ac0a51f) (ReplayFast.packedGroup 6 0x3b5a714ce291db9390632884730cf938ce27784609c5345e430b8631005a004ca588e2118a20b841a383591c72394472083351c520ec41e08277294a38ca720c35306660dcc72054b1826a18c40168417295a3ff411d82e1051e46444278857104601d4a58915c80eb02ac3fd80cd00ea32faa58ccbf08e6453ca57d4a3227d52b623d8cbea9570dcc199493388e624caa54cf6322ee04d4318802d0dba45d47fc8ed91cea08ec170835f294e2434288885710aa161c416892d23ea1c3c31d81bb0f0a17648b754a786be2394417885902c6094403f8cbea94b1a148c8920905554f163a293c4a947185430984bb08c2006425454a188ba1194033848ea93f0104129539b87f64e6a6f5c039006637aa159c2b303660f32a4ec02101d54a06940842aa36346c4428549b8fd6103402c8750a9330084073549782761b9c28854958f4a02b6323872480b322944a4400d847a02b402c800ca92716242885491901622ca8fbc8b123ed523e8d5825aa91b1a14353548b8032039aa44c01300420392a43c42b245e1a9a90ec53f0dba4872a42c74f0e19520e1709190a903162424f547f88f6194402b867b010a1374228547d81a216c48ea547b810a495433d54798daa19eaa3bc91b0cf551d6328867aa8e7094497d8426a8e31bb4317546f83ce03aa8f5c035085247ac042546d8d12495c911546b8c3a1aeaa34c61d0d65519e0f5816ca8cb05f49e191dba3b6065aa31c68f13a1504ea098b729583151c560408780ae021aa30c74f18b5517e32386b2a8bb189438f545b8dda050c2ab9258a83b21448dc941ca8b34ce4128545780ae064c043545582e60ff4392545381520332a22d4450a1d514601983490dfd513e98d867aa89b1a14488544b802610f2a24c61d09514af695e888aa63b18e498e86fea88f190c1a48250a3cf04cc1a391e6a88b238c42b5443900a215aa20c68f11c150fe00c80e4a87b215c41180d0a87712ec356543980ce118aa1bc0b10d12127aa1ac0ab01a150ce3258559230150c634786b2a85f011c21c542da45a1a92a15c38f17bd50a63688a3898830f746205427804205c240fc81f10a550960f4917ea8471924a0a542190a246e4429922d0c720b543689420a3cf058c8f386fea8431a9c3038678a83f192c3ae541d88d6194491e541b8dce04ec2875419828605c2a0bc92d10a95056023843ca8270e341c78a8aa8230fac905540f8eda2452a06c3eb07be30e2a05d2fb2321502630f84610ded501e122824306011bde29285848de71bdc37954058e620c841c5836ca8071db43c954019e3e42dc1af8fae8e4f00ac9438726a7ff00f412553fd8c9647829fdc7150e3a30da9fcc303060a0ac4131862ea7ef13bc9fac7cb0c014fce27c848ea7e306dc3c0859ea7df1fcc38c8760a4c71f8c93153ed81e603d401553eb8b964fa63fb92a4a7cf0fe492853e58fe24f928c2c7cb230a0c129f2c22f09c217d29f1c73303020dc29f0c17d0e5e15c29efc85910994f7626c8aa0a7b716a468353d9a7b20a541438fb4a7b338fc1448e14a7af17d49e8888d121d4f5635e8582902b02dc1228814a7a702dc0754da5844a068c2d58da50be14efe1c993bea7a30e4c0bd873106e13a9616d82d51d494f3e16d82d51d353aee75d82d31f6d4f3680082d31dc147ee8fd8d0aa79722241b5519da33a4f2616a82d31db54f1e3b686c112294f160c58584a7871cbc3a853c182f605f45ec53bf82f64ec29dec1a703dd051e0a5814704354eee0be93b0a7732e445dd930d15ed4ede242804701414ed65d78b8f261a2bd29d9c17b02fa321a9d8c7e9260308ac98053af801e006407553ad84520fac3f283970819347e0d5821a94f306ac1e94a6394c6351453e84db1a45298e53184e509ba347a531ca7909b2298a9d5c6cb020613329d4c481053d4dc60c09370a74f120415153a583ba47329d1d3811f294e86448889ca64f0fec993539f9a22137c664539d83563bd29cdc5cd046a493a997c1a30b5e483a49ec1ab265d2116365929102060c1449e826104c6118c267483f83021ccc102888b06dd20ee07f82690609202602180e2821314542c041078342088408481c7020e043442288350329042641f883b106a20240848194a733191c38f425d80aa09729cbc7d10b3d4e5617386b8a6eb1b2c9ba539385fe08541c153918d320af244ac89503914e3e022809ca71b1f54182437b83060dea9c5c2ff056e46a29c4d23301394e1e1939286a70b069c0b381f090230c8440853838b6608ac93147c583021f129c0c141065d4dfe0c58582a4c717c493187908f8b178c399832106de22343e252698fc649a29bec30504c209a41d5537ba50e0c129bcc41f083a16729bbc6bf01dd4dd60818304a6e71bbc90d53718e660dba9b7c90b249a4a429b6c01b02d54dae384815f1ed1234e42488d2a6d306c410d53678f921f2c9ae53659086072a44ac84111294d8e02480e2a6c309541528300a6bf097c18082ff0faa4d6a9aec25f060a4d6e10a8380a523040c9485359a37222aa9abc07326ab0954150535383ee46640fa8129008a023c995535180964a329a7c045246600aa9a6d0f51e56151c866534ba466026a9a4d2630be14d1e108812ea68b011c21b4767846e1fd43b353438cb6118a94ec22502b24a749375341835a17040fa533f8282)))) (q (q (ReplayFast.packedGroup 6 0x174a499c1430a55230e20f91ec90f717a42f6882d8d1e1292414c06708bd1e563f1879490431e040db83d28fff0bac07447898d0618f4a4346e58dca1db419246a184860a72334c0712591199602f825a8c2302aca4045d98bb20d241a58df68bb337f41af8e128b0f4794410450b89fe169428545138eea166a285c59b0a131624677444f8d220b9c35d44338d221ada20bc68f0951020634d84aa80eb4c6c8c8400b8096011c026802d00260044007864b0c9210c42198075001614fc73c800f0022004c016800b0a7e020476e424187fa0bd2040c00f0022004c016800b0a7e3ff40078011002600b400580810a7e45e2040c00f0022004c016800b0a7e45dc147863105c246444278857238a2064411853f0c2a090425484af10fe043420b815d02be020400380c8882f0434a57812b285109068a7810d037b02ac066400b9ec6381430b86150c62184c74681bd0482002c77d8f4f051e0b842549191095e213c42b91c511b221fc7a484bb089e3d62005c6150c62184c779800b1e95093e2e881ad0bb5002e25584a9051e0b848c8884f238a12bc43f858711b61b7400585130ada118c7a2400b851e0b848c8884f238a12bc43f800b1e8a0a3c170919110ae208c12784bb1ea109067b78ef91e9a1b741478241095612a442788570b0e12bc8e288db103221fc7a38463097615b47ab851308f6043c0048084837b06f47b24241851e1424a288f16837b3bcc34180ab051e0b848c8884f10ae214c8e38823245a1d2c24f824f019a034435584af0b0e16b408281bb0f0a13dc2ec8f52831f1a0c04fc6cf0d4d01d630b86150c62184c01680130022003c20b84ff2952063c0de80751d2239fc749823b0dba027c42788552382471446d892d12b63a1416a82411d121a0c48886511d0e118c2b686111d06142c740922323e20ec419b450b8c2e004c1e091f1066d090625584a90b0e12bc285887f0ada118c743409f851e185c318809f28a246447428e83059a0904740407580ea3d92308c28f0dba04eca2294508a13464416e82cb1e623c1c120c3c1066901d630b86150c62184c1208ef3295a0a3c1709191109e47143088f5900ea3d3c25484bb095e21fc7a44075851e0b848c88853245a215c411884f238e08ec20b80ab0d0601d43328509093d184614782e12322214c916884f0476105c36e86110cca529433446658d0624443538665197d19a627f8f4308c647c419946118dba0a3c1709191109e236c8e284ab0952161c25785110a1600242b6846312663d12120c6150c62184c120884f0c220a3ca414611a95a3bec7778ee50dba04ec3088eed095612a425d8587095e3baca4b865108e6015c46e88b708a118460558683197e11cc775846108c612bc2b6849d10f6143a120c6150c26105c46d86111df63b9436e82410276525c28785870ada12ac2318eed1dd602ac02b87fa8c2318c430a82e1051e464442b882304763c4c46d84170276525c03a858709563d2a0dec6170c2a18c420b8e0b1bee38346f282e10dba06f4922884f10ae21548e088db104624b4387895b0f0a1e247008e070c2237f4a4b858709561764701863b837650d2308c33507620f04a5a8dfa837b08ec30b863106920d6c1aa8dfd1c0237fc199833506e60ec41e08df91bf6194c34292572969063e30a86310c2600b40098011001e38a40c78e1b0dba04d420b823b06be06f46fa863b0a1e14442b6858708c612ac6f68def0ca21a0c2c486111be624b48f2870f23ea1e143ff463b86be08ec47291bd11b6216449a86ff121a1c3c38686690d4218420dece7706be1b7409a9245109e215c42a88db105a24b428891f50e1e18ec2c381bb0f0a1764739418f8dba04d430b86150c62105c72889c3031e08ec1af828f04a2213c42b885511b620b4411892d0a2247d43878587037607043c284ab0bb245c48a582e100e9063e36e81350c62184c7fd81bd0696063c47194b0837b184c0de88df118620a243fc65108e6015c2284829a95a3e7c3098cbf08e63e6c23094a3095e3e743a5c0ab0d0612720dec50f0ada118ca528f9a831f063c41488db2965063e49c86dd0e1a1d2c3a78ffb0e1e3dc409a91f502c606f40c78fa110fe0c8c7bb8675197d3dde3ef88611eee194c02a825a9eef0dc474ac885113610324e1c6131d2a3ddc13782970506270c7db94a71ef9270e36e81350c2e185431886131ee24b9419a8283052e52944e14f7186ba48740df8939105a47d24e1c4171ee221ac471850f0a2215b42c384630956270a7b8cf7106e64f627bbc6130c623a5436e81350c2e185420b8c5106ba0d5c1998335296e239428785110ada161c23184ab294a270e1d88fad1f7a3f8c7ee837307823ddc7c389c30ca60b3ca3654b787620da4436880b24a63dc41b98fb71f5652d41e08f809ee30ec47be94b51eea0f047b854b58d0a0b3c15554b38dba04d4a58c50f0ada118c7f094a588e632fa74ac35f18a1394636e8135082e529474a8ea3051e0944427885710aa236c416892d0a2247d4387858703761e142d88e50a94f0dcc13652538ca6097274ac35f06ba0d5c19983351d4e3a7474d836906e60f0474a8e97047a194c14180550d0a494aa52d4a506960d7c74c54a5852a1b7409a8edb1d463adca538251292e215c42a8587105a24b48fa870f0c7606ec3c28e518bb2) (q (ReplayFast.packedGroup 6 0x36dca39c04128e551e62ab8932a8db46bc6b3546b8512376aa27c3730661513632491e0a88b18e41449478895b17a42f680b9095950d665583d918b150a647d80eaa6b311ac6db530d8252355a982c23f0c665132972c3972593065c91fd2a7081948f62a7895aa44347b4488521fa6b248f28f6c6530ca2353a6e5c02102e523ee010816a8dff513c8c841298252394431dc7d904320c0a094cddb0bce17a40948d671af218e401c91ed05a645b442b882311f61bfc6e5863b0ba538a60dd80d08dff376c11d863900720b4c8b686ff1b8523ee42b88b1126a156c2ae88fa8dff1a0c05589351c5214cc2ad855d0dfd47b601c8ddb0c7245b442b88b11d2224d47a188faa37b05040b5516d807218e416992209d0f098c18246ff882a213c42b88b1085636d46dd86ff0dba24423a5c925238e1d2a714c5e70bd2215c4298823245a03443558df583761e142ea4de5808a499c0b84dc588f2252a304c6390c11370631c91909b7b18dc6d04db983d6179c2f4855d1c5136c634882bc9b43109c6c1c4751b9d24d62a8893291f736dc6ef8dd10a7610aa3a6c5e70bd2156447d8934825304a46b3450b968e16ac68641378bd217b423784b1199904a609b8dd90a16370c0948e870f9a1f5c3ae85e91ba2162468341299bb204dc2858dc31d0e376c2f585e91b06377c3a68dd10b1236846d8812919f236e42fa41298bd217b467284b109a636fc0948cc29b7317a46d88385120e20d491f8ad29b6308ac5694129818e086410685e91e9a11fc6a68dcf0252043c52a4da18bce17a46814d839bbe1d3c6d34d818bd617b432986511b064a246de48d391a612da694c50708961fea385c8eb0ae51bfe2f585ed0ca619446c092891b61142e6db87d7026e1f343ae8dd91bb6179c2f68637007634a421588a91166471441288591bbe1c2c3a78da71b421bfc6a6828300aa142c6f691eb020a043c27ac4f51b9d142e6a68ddb0c6e119c285848e8dff01146bc82770dfe0d246cc8e01028215840b84da19b8602ac01d8ddb0bd617b46c492891b42122c14c916d020a03346d7c2d31af136866a78d891b8634d46a6887f0962373c14a8d8b80ae11ac31b85e70bda13d408291ea9a9f17ac2f68d89251236fa69ac045053234b603280a09a5315046ef470b8e16377a5a8c5eb0bd23792385c03b0c6e1f4c3e685e70bd2150421588af125a353c2b08d291a5a16a42d5870b1a6a2d4436c86df0dba1ec41fd81c51b2d353e2a086370bd617a420f91ed028614c436c870d1af223161a48d988a17179c2f691eb020a13e216ec04d251904de09b8d67235e376416e87d3118a142c46448478bce17a42d788469193256c6e8450b8a6a142a462c95b018e1f4c2f3820d042617a46da85890a16340c2d985b51a122d040fa87a707fa36e460182e11ae521b634886b485bb256c0638dc11b8a36cc29a82dd1b96179c10682130bd233bc67885a90b5633dc4368b3c85bb256c6e08dc51b6614d43e987cd0bce17a434f82dd19de33c45ff85a90b5633dc6fa8b3c90db1e9c0fa48478b6a340a09bc1371acd0aae2c49496826f37646ed85330abe155c09b8d8f1b861a244238db50b12184446488c510da46f4a4b8d9308220ec415582cb1ae5211e3448637007610ac45488b3238e216430888a71aed104637781c582820cd209bc5570abe14cc09b8ddd1b6e3764208921f115a48b445988251152471c01d8ddb0c6607146e142dd85c235d20e2c0ab0d06184424f81c505c235da0e2c0ab28f904de2ab855f0a66031c6ed820d042617a409b8d731af635dc6ba8637007610ac2c480ab115222cc45788db104a23fca4b8d6d0dde050419a83c103ea35c40e280d10b760fcc58d41378c8e376c92b85330abe155c16e8db7007218e421580390c7222a445991c711b6209442c949f232209bc1468277051e04e405580d1019a04146a78daf1b56162409b41399b520d0409c41378dfa525c09b81399b0636846ca8373233504dea4b80ab0936034424f80cd0c16041411080f10a2204dc09c88471a9f07146a7916d1b15211e2ee83651102211a16ec2dd1b5a4a3e32392578f4e113a90ec645293d47960dd816aa2f317a42f691b29bf7250448b4935a866179c10682130bd246bc49a48fb8f52174247bc05f0caa114244bc6dd1bf647d2424d2750ea9003636f882f0c8210441a587fd02661c3c386821f03461b9419283230b6216341f2817b11ee23ec444889710924f44006930ca2e305f411587e3253e17c27eec7d30f9a179c2f485d10ba607b43d744998d06162424c4f778a56497c30b944a9ee3154c4ad4f4d8bd617b47a64f538c2651aa7a7cc57163216ac62a4f4d80ce120422f4f438f4a179c2f4855d0ba13a4632492a29d131214a174e878aaa24ca742c42b25f6527a741c6250a6139462f485ed01861a6c2564e298f521752709c6ef0669382e2f485ed094e129400886150879381e26c8ad69c074c143c74e018bd617a44614dff8b562b4a6fec383075137ee947870e9bf317ac2f48cf90b5234026fbc5eb14a617ac2f68df709b6338a6fbc5e70bd633ea6fac3fd0f6537ce11887f10ed616a41f594111bdf4c143c84ded88ce17ac2f68ddb1a9a11e42398db71b7e117c22e800f0c2610e26f2c1430a61270e1b983a4926717ac2f4893292b71bb492f493583de) (ReplayFast.packedGroup 6 0x37841a3835f20dd37867ac83491e21374e6e98349068e3d226e9cf0f06be41a26dacdb520fa0d7c78a4db586920d1c7b64db388f211b48974da388f611c48814d919b2239b42358e5e9b2311d42348e629b1b17b407c821a9b1708a40cb4d878486106c32f8cc09a53088c116822913c9237e2c482ab0b7623f446f4ae7846208a457349178b6a3d82474c3d907ba2c72472c32106c9238e361862e91bb03c426e86c1097122de0208e84912f02dc15e483f8fe61d72402c5e926d11d2e0cf821125811b8e0d1822503951b86188831b14511b363f493c28c1f12c4674460b8bd617a46ec854d1eed181601e835f112d14366e68e511b210c8e36f832289671fa4115933527c112661af834b1ad9032e2359294815f353c209820d042617a42f680cb1ee202bc6ab8dd1025200dc0a8874d03e237640e081370932370c72884a710f6363c0538ddd047e0b3c0688b41167634a440e44998b122d02229c5eb0bd216ac67c41378bd62cfa057c0cb0096192c21e80af0c7235e2057c0cb1a9e45e46e18f711ba202bc20991ed026e1b8c343884b047635e209bc0cb0abe359c3258d4f286637648bc8dc31ee237442c481371b9e3a246a6803100ae4ff423380af1242215c09a85330dfa47b42ee84990a22239446e8295103622dc33e867b28ae114c39787e70ea21b346fd44999ee2374437186e10c0a157c6b394331bb245e46e185890c961bf48f685dd27fa119c09b8dcf1d12353401882950cfa19ec3f386cd122e25043a8874b1af104de2f485ed096502be0658f711ba2157c6b381350a6650cc6ec91791b8616243258d891a9e17a42f688e3118e04dc155850d0c16183c0578ddd27fa119c24c8dcf096712c46724499903245e46e1804b08263a246a6805700620a544028085014e02c40828d8f03270ba407340af9b3245e46e185890bba17a424c849f096212cc0578dcf1d1235345698191032620fc6d38373191104de09a94928197353c20991ed26b236dc31b80cb0252359c09b947911d2355c6bc8ddd1ba2366411d80410dce12b448888a9084d36068d98dc2895b1a0434184ad1b8523a60658d671a9e4d6409b8db71b12466c20883730c6e35e46ee8da700820a3421388b310b209448c8834d059a36b41e08d8e819723a46db80871a9e4d646c0923d0c6e00fc21488ab237222cc4128dd91b0e1b540658dcf151a04846ab80a90156363c7288dc2819700fc36a8dcf151a04140908d570382032a6c0cdb7010e353c9ac8637007e10a445591b91b02361e8f6867b051235e26c0cdd11b6e05446c085631bb217a43688ddd0a1221ec6e14d818fb208643688ddd0c8e1e943598d518d220c0a6a5c4f31b9d2a362f385ed09f123a66a7843f091636dc04393590c6e00fc21488ab237222cc40d88a9238a00fc04386371a9e353414a8d8b28fe373a464c6ef0e3d21fe01e91e904a11d2e1a982508a93346469584db14d512569a88fdc85c308ec48692091285055615693e6810f021c0aa8db70a8e377a0aac1550a6623220aac0870a7a36da043c53302aa185c325925f010e35fc29f8d76810f353c0aa85330c2e497c3258d870c923f7404380471c1610dc24282e082ab14cc6a781550876011c242928d2302382c6bc82e18c72370c6ab8dcf1bba12c43a582e082ab14cc6a785eb0bd236048c08087289614aa043c0871a9614fc3a68d50810f05448be85331c1610846bc805708e6169420991ed047618e41478d8d010e2a34409881b05be4714491885110fe114c33d8d6f0e5e1f9c1af835302aa1d443fd894711d215242818911092a370a6c6c28f0c7208ec0ae815304a2213c3fd8dc30156355a6c3cd871bc214fc6e94d878a8a14e46eb4d818a6636044ad8dd90a8a377a6c0cdd90a723742170c2e1031d35ee5db84d3176135c631c8289288a4c6c1284d6f851e094266ac1e90ba5330e14794508d770a649304623a356204a227c6250c2e1aea09cc04128b104de6b381291bb617a4a3c81371aee354ca2091af1e8635d46b98d7b0c6e14d421188a911b60aac6b6813923360dcc66a41398dde35bc09c840b1ae104e63e687d7089d04de6b381370271113e3b2921a82733d0c6ec4137a8d6376c31c8d67025217a4a368d572882188c09b8d811b66010429a8429115222cc45591ab10b246e4661844f027236a413b83411b2a466c1b48258889f17a4a2086470f4e229c2278d8c9987360431c828d06760d3433e8d951b521d249b946239bb618e4a3c87cd0fae36d40208427115246ac31187651b460cec1a68d9726e636aa311c0491bb6188c0f382eb2851188ea3c8dab0682365c8cd836906e6361c329827704b104dea36813709a21624a358ddb0c46330c66a82890b1201cc3e685e70bd61f5c2f48cf91a062e9c14c876515a6341c1cd93ba99ab1f64666c2190609330e6ed85eb0bd217b42459289053e0a245d346238bd2330a09bc589025251b46ab8ddb0c72359c2f385eb0bd217b4a3e862319aa333409b845f1b4201446db8dcf1a9a136c14791ea826f16246e781371b7d36862f585ed1051188e6ed85eb0bda121c247841b087e5284033861f0c46193ca3e80490c721f4c1098db71a9e01046d08277115222ac46d91b9055619f46cc87490282104490d802b016e0f4aa3ec5351b6d142629a8508a8d751ac6ed863928da))) (q (ReplayFast.packedGroup 6 0x2f2c18f815d02ae0d8c60b8b0d0dfa1c1461685cf0f595476a81951d1ef954b6008801901414a663ec804301363f7c94c552b9ff209f47bc55298452134c95f551daa3a0ebaa93c06500c60e0aa92c7e92a4708ac2fa552189da04baa68cf7d2a06534414f951d2a3f097c1d4551d87ae546e5e583850f961f54554875d0dfa1c5c38d8c2d182e4eb40ae889f11060d9aa68c3af2a063df41eb8b6d062a28ac1c287cb155208a4a8d94c10c96123c95584d129a1546e5fb807f1c35546650c839728fd545e1e08896aa2b044c5105513903221aa071c1d501c5531e02494c6a46301bc97e923105fd395672f845d003203fc72a92fd078a0bfa45cc8611172199aa88c6cb09ed541e05087d9003248cca839068aa1f0dd413654ffaa1e1b4ca7f550fa0021b547f7550d8f961f543ae83a8aa1713040388460aa1302d40ea80eaaa0f0f1497e5505862e2d82a81cffb0da23fe2a78d00129e2387aa80c31b143d53fe3688fec86332d8418c8a1ea9fb386c7e9846d1fc153ee02b91eaa9f30e845fc4e959d2a4f42a7bc38f04be2f7aa7ac3911535251627880ec917b1d5445e8944a9e70f1405f92fca9e311cc7f154ef84524afaa76c8a5081953ae3ec833306620f0ca74c1450435539e0f5816e83c302dc17f40a58416078405282fea9cb08cc11b8b0aa9c74a7c2fa54e1888215caa3fc31b13d112f625e86ad28fd537e11892bea9bb2f2c1cd8aa8a9b7316c1d08a98a9b347044a154d787f603aa50cc31b1431535618d8a24a9a70854093485ba506216c8bd54d1984a4afe3f892bf22f5495692a8084a99f17243d6514993a24522a66c6cb09f128b618d8a2ca8ef078407442fd85f21f443ec87cb0faa100420481ab03c251dc17e54cb8b9613e2a64cc5b0cde2f02a63c1e702d600840715477a8ee0f52a62c1ed01d128be18d8a2ea987051c29854c18f961f543ae54bf8eba0eba7becf7d1ff1212642485f4a97b062ca5dc25f07012c1e0ae8b06a97312f435654b781ee049aa5ac12101a70c6c51040cf8e621d52001c0d30006033aa59c4db182152c618d8317140952be18b8b62a4eb49d42fa54ad8dae1d544a0892ea0d303dc17f4931921224c436b4f7d9efa3fec368906905b20b1c7d58f8305260be414e8baaa93f527c1cc839715d1527e62d83a11571524e3828d10a7f32ee49e6c3a1152941a636890691f564fe49e6829ca7f341a47d58b6d04fa3dcc9e6c2f9290a524c5e5506997960e5c5544fbf86222ee25f5d3f907d60f645f54f7d9efa3fec368949f05b20b1c9e68f83016e1b2c17c86ad053e3efca3590691f82183c7de54a981ce03aca52c0f7046604baa4fc6d1180d524e3e88a7907d22c32a43c0b701cd52165e583d917cd520e090946b00320272a40c2070422049aa3fd1fd095151de0a28332a7f32f341ef8bbe9efb3df43688fa7a8a22eaa7becf7d27f21b545d54f7d9f921f443e5827d052a3df417c8f9105863e9a9fccfef1f9218c43e887cb16c64f341618f9105f202dc7be865327f21ebc3258fd928d6387c23c84c528fa46ac1899476a8fb00d423c946d80aa13143118084a7f34fe47e4546b8242516602180e6a8af08cc0f754518612301aa25c4bd13a14fe618893f8a88305f4980542980ce1182a10c65308ea19ec48d8921235622c40028426a70721e41924fa7a7063e9ca04c7170f5d4dfe30b87d105f24dfc1e9837302920cca9fcc3ef07ce31ea9e6d3cd05b20b5c75353cd9d3a0b6c7e45205898248127d3c6131c3e0194a5382f926fe3e9c7c883b317ce19c45f453838c26387c03294a726fe0c5c9c153bb8466049a191c13306454e0e61683df17cd4dfe3e882f9079d1ede12187b6899736142654727a80e1c9a9becc3727f14c8e1159322a6e703fc9be5333848e4cca8e4c62b2391116e39e845aa6d718d4a4248df8a6a237a04fc633013d4da61449420a3cf00f48f34ea59d4a4f329a9c7e327054d062dc936a916f191445b46e38b561b8a6b7c6391add4cd601c9482819718dc0655313807610aa8eac63d23a9063e319818ea30b03fc8c2531187ee4c42957c4d5255d4b063f48958a3d319148f44df1830e37c2304c0330c11494e14192529bd701046f546f78e7a1bda49ec3f912794a5611a9340a4bf089498952098fea25524a1c23f1285243611d890ca2f71fc48bd51a78bd2469a8f4c041084d466e1038211025946062378fe0a207100487fc40903560f526e2c6371b89181629f8604a0fb4f6414282931c3941a630d86190c26010c03380eb01ce119408f8119234941362c884aa9fbf02dc172806100ca413497e445b8c5a18ac35e802b08b6160a7eed1cd02e53dde2d392829ee308cc9a94f6d8e8a4dfa7a4c73106dd3d0e05b80b306053c460d6859e9e1f44e489a858922513a16107820903e1398e00d81852811397e32b84609cab1f542f581890b06394e035821a89c3138452b84d719cd138627084d3149d382e70584e109be2962705ca5709c6342a6f8c26507010a46039829127b136ce6d98113022237c26d9ce6b021a3b426d1cda31e260d047794da386b20d0c7d040f5846603d410d4d919c1636446d984731b4536467058d911caa11bc72c4e0b9ca636cc7058da29ca736447294e0b9b6611ec87f4da39b4644326d9c4771b6537ee23584751fbd096e329825a9bc3) (q (ReplayFast.packedGroup 6 0x9bc365829f05f203c43e887cb054e03a427c92a5298a075c2e6902b07a62faa153c26f0d960a7c17c80f104be0954151861513a2134450d86cb070a119c31886bf28fe135c01982a723224544a6c884e89af18c473489432382213c8c880410752396c1dbc64b29810a9e0198609109e215c8e0881912863724116c31b128605ec51180850452001c02982a711a612dc1db93cb119903c611684d701e240e226bc6d52a2a39ea116c6150c621b4c08bc6d11cda40dc0199191109e47044a189d1228d03c630a8e6f22be00cc453884f2382250c8a4405180a254fc188805081c70be414f4051a7ea507c02880e305321b2c6088bf7145603c426b822d00e6031c08b882712121f6427193e518490146a0f93f5014a014407146658caa1992071c0430c2e1f443ea80e3013a480400d806104c237c440492fd03560ccc1e840518d9613dc02844e380860274900806100c6202497e82351a3d014614c95010d96138c021826f0c2e18c43e887d901c60274900805100360184031880925fa46ec0d583d11eaa00f48c8884f23560ccc1b483a304ae28b43379018a83f507c5158bf70d9613dc3658c111552135c03d8e6aa83f1b2c27b93f52a02507c516866f0d964564271c4e309aa288a50dc31b1435507e36595010f961f5414f82611cbe507c6c8556fa0ea3d8c1a38bc2a71705249c5556d84460fc4905556b82ee160aa6ec12729ba04aaab4c8f51139559ea0591e8aabb13645b5545380725534a2955598072000caa6c81f2321545e819847320894fd60fd8e39861238e2713ce3105f2389a71cc1fb06222eaa706c157032917662ec8e0d068e38e283fc7cb0bf909a611b93f483f752bc603419d8fb246a468f821b25fa069c134802a833306740fd81989edf07fc0e44f179e2e0d7c1a390492a2e41fa78bcf6f1e0e0d2444b83c11e2d52c65b083131419284e50994b116da0c54515554597022eec57b934117653e3e9448d8505fd3dce23080ff05fd31866308a3909b631da616c31119b9029661680a51ee63e3c14e5231835e46827efcaaf005d3ed60f684089efb010caae8043290e0bfa7b9cc2d233a3df461680a52a9a010c30c86151426048408c811f29fe3dcc7da906929e6225c9c392f304f30a4c13c8f7a9f6b53fc17c9545052655627b9c0430c3218c430987d91f6e3ed41638f8105f202dc7ef94f31ee6086c13e86530d7a028491884671f5a19ec02f891b2356096aab2c7eb2349558eab18c5b186a0e4c55c5563aac60e6c1c58abeaac7326c1c48ae8aa9b0294616954d1f1e0a6a85ad0c7216a1b44859556180e21b2c72f5559952a0e5c5c053cd86124f32aa8c06d04d9551ea788e3f04fa388aa78c29504f6401a979ca95071e2e227dfd0011c3e11e47ec4e2d957638b2753c3091f7d3a5e74b8ea6a34b08a497940a5985a02948ce518180be096a7f2c34b1dc502967be9551014a0484a7f8119023e46940498099053201cc1c286150c261f64a7990691caa086c44b80b702ee535c7cdcfeb23023fe2775cfe51dd60d2c7cd54d787ae2b2c114819b106a227c90594d719bd029661680a5233923e6aac8fd8814b3df4aa888f9185a4694aa380970532186430a94f3014a53c41d49387112e3e1aa78c6cb0f9653c40f6955fa54a13e2aa3c0e3233954e61889538aa0f02e40735389861e29f247ccc2d29fe54fa071d2010086038c90087d9008623e49c4529985b63a7a8d2cc2d234a554494c81212339284e1888a12a34b4a647be9551185a03dca8391a5025a08cc1d794f18f961f54a78875ca34b025407b86cb0c321f6408f91a5075a542410d8375235202dc83451a5823e023c04a86190c261f2c3ea875d0c961c5c2438409294203548d2550781ee1b2c1c283d72a8e047c0218f8f2a0d551e07b94ff025a087411b83092a8d4a667be8c2d2aa246740218b8b2531557607d80e6aab73fbc16d8ea0aab30b1c7c255578d46332aaaace1b1fd611dc7e9555386220c245ce5551985a55347c7829eaa9f06dc1ea554daa0630b4aa5c30917555516aa29000aa93383c13e8e1caa8f54d46bdcd7b1739543e036950ea9e31c5c2044f8f85f23e1e7fd82c71f19384670894f1058e3e3c2398f869d4f3e441628ea6aa8b0b1c7c7554381ce078607d81e0a387470c33d4e119c3e0b1c7084e9785b60b1c74b4e218bb2388274ac7eb04523a52aa0cfef058e3e2aa9fc30f14b154f6a6f8d2aa99f1f443e594ce992f05f40bd8c969cc339d47308e56a9e70844a7982fe880f06dc0d68406a7170f0c19a430b973a0c2c5245387a70e08549c553878fb21f5410d9387070554ee1878a38aa730c3c5245537989631dc55c952918c154ce115873102f61fa4a995535a57e2eda509c30f0612284aa99c5f5120e443e41a88891282443aa36c03128d948c636587d908ca361400c9230a21f3d240cb834b0ea13d5e368910e9eab3d5c7aa55318d9613caa97d1590da2456a72ac6cb1ca93dae27780ec9eaf1b543698f6a9eab3d5c3688f54aa3b08cc279812e86cf05743838366a9bb08dc2794c2daa0630b483e8c2b29ba3ec2a68c6751f6941f63e587d50ec90a46148907c985b540c7be94d1185a5472a8dc7df0e0a1d42616c3d72a3630ac14c807315521fac1c287d10f961f54114840d113e20d4441819b033a05dc0bd8bdd0706) (ReplayFast.packedGroup 6 0x18c43098e31053250a483482691cfa3ab47708ecf1be251d273ec09300e6186c30c86150fa21f6408f80b7112e46840d7821b02ee0514a6b83d084d3186c05293f500a2045c16882d505820b4c5ee8e7b1c623b6c14c90690c261b2ca148093011a01cc07b83850c36186430a87d10fb2048408f80b7112e20548d08147035e086c9c381770d7a05141e883a904d254dc78b8717081207b478889d11cd2347469c8d3f08823c3a718c6cb020a09bc318829f04aa098417c8e271cbe411426b80332066015c92a947489af184c718904508e6135c819950b207139ee5ee861b014a045c16082d500a24fd430986cb054650a414e82f904be3acc81390452066048481c846f071e320a737d1cd0319399e17c903e9cbb0f2410d4bdd8622045a17ec2c105aa0b4417c825f1d660bf4815494589de4aa245ec7ed126217d208bc8bd1552045c30d805127ea02644a288bd184a02941518385053e09541158e6707462f2c72e8bdd0fe210340bd889f106a222473d48bd8c3601449fa811701320a8c1c2829f128a39f47338aa71cde22f273ec61b014a01449fa811701320a8c1c2829f04aa251473383a31cde08a43f7840d113e222441a88bd17922f6c0bd8e7b86d60d1c6c548bda9be136445e4e6f8fa21f2c1eb937f28122faa733c61b00a24fd408b80991c5f0a7ca8f82a2985313645fe49098bea241c4818889119612e44848c12917f39d43688e76914f1fc49804117822e301a0ccc22902ae0fa491f81988cf308dc9fb41798292086a08bc1170c3601449fa80a51c5e05e43f7829920d22a74114838500e61f2c3ea867907462f045e8817b0eba1c6c38b8bf117f605749d692a7032919e6365861328521f545fc83a9153a08a41c2807304ae2f045f9817d234a0d6c1ac946482f3045c30d93f51c5e0e14028809300e6041413780a502f222fc33c83a304d204849028a9f0faa1f2c3ae864b18521b444534c298c6230a45e18ed91cce0fa4aac4e678fde46940be8c0098531f2c3ea85830afa1d740c288010e3605c4ab748bf89aa22f63658bfc8cf3186c02893f5022e38bc3f782990c2622fc55586790d9641a4a14866f070a01cc3ea83a904ae2a9439788bd08f922fe30d805127ea045c71783a90c261b2ca14829920d20e1403987d504ae1b2c42486d10cde304c60f84412279212636582291092304c60f817d08fa22fc0cd48498fde08a48ef8c0082f30e14039817907461b2c4248c29154e2a64a6f87d10f960f5c1f59409155930a63f78e6717922f6c0bd91a50fa21f2c1eb83eb281230a2733c7ef29be4c8c72d835902f62ef20bcc6130faa1b2ca1481791093135426f8c0e82f30a6483487ef070a05e45558aa70cde08c442487310e5e2a6c12b8aa482f31fbc14c838500e608a40bc8c270cde477c60d825717b61cc40bd91dc84af0a6430d8619278a062c1c1814d23e60adc8d041798fde0e14137863129be4c8c72d803d06b205ec0bc9191109e46ac12b94c92035396e3f684df260138be3e587d50eca21da715c397071e2ef243bc02f27ea21c614e8e2f1556097ca7a486789b24efa33cc6cb1541045e30d8051020a4fd413780a50c2a18c430987cb022e39641c28e5b1cce1d241d1829f155239745ee817b1cd2309411b8f6b01da52dca25950b05f20c74433887110ee470449186791c5539a63f891a49ccf39649fa8e65aa3e0a7a72ec3d726fe521272dc1170c36014408293f504de0294318803323221c0642988750639045e08b84d10c36014436580f70e02537272cc2a327e938ae71589431cb9045e30d805127ea029409580ed1c12045a717c3a129ed382670484d509be1b2c6074e0997ea264e26c86cb17dd244e1b483a8917f20e445f4869836e06bc2974701814a4fd40288117853e0414137811702461854a2586132a16095431887cb0d960be438086d110ce00cc8c8884f238240f44a1914c90cf38bc73389432382213c8c8802d008200f472c8e09086e13cc2ad85fc8e031854a25823b0c6240dc4c98e6f1c4e399473d8e690d1219444a18867238221a48dc884f122646440208e5b0c9619f412687011cf940de30a944b0c6239dc0199191109e470481b89432a2d40de8a88473225539be0199191109e215c8e08819010a015c81989432255045e082829f04de185431886cb04c20be472f811722be39bc89888278066182423980570b31014605280512792209a303c85310a248b48dc86069be3246c8d586648c0f19ec30386a6904f01444138c069b93062c1c04dc7906a066233cc6510cf1304677086d51da5252e8d8866492134f445ea48d38fce2562466c01b0139229e88e846b2279209e8ce80d289c70c6c51144d788f641121dbc29f05f240e436a904480a30edca9f8050876f0c44028d3f500a20edc603422d8d0a08b435343b7a96a010c07381e10532546485a40f18082559a028d3f500a202940788c06854f50b4429422d924a24ac8e08859237e4642078c29f08ce09bc31886cb05f203c415386d1045a38bc019919110ae22c407484f9129640c4325842d2982411ca6a92b9145a1c0c517422d854e1b4413786cb053e0be4078825f04aa0a8c30a89d109a2286c365838508ce18c435f947f045a399c4a191c1109e464402083a9076e3962116c0332322213c42b91c11032250c6e3822c854f))))) (q (q (q (ReplayFast.packedGroup 6 0x95e14a828704ad254646786d5125f36d412bcdd304ae400a467cde11fe23bbc1a58f9e9173309c60f87ed288117662ec8e208f1f1e3c3df875086330c6474d82c11d5d0c6616982c51f010c3618c830d296121c603384c884af0d2c1af8fa4833b22e4332405184ae01440ce892f06122a52028c0510c8e1f2c3ea875d04ae0674aa58b6d073a0ebc0174257925e2f3c12b819d013254fa12bc257033a2b5a385c30f13e1095e02886470f961f543ae825689c305ec8d24257845224bc187819d179e01cc02886490c8e184c3ea825714924e24365949f285229844788a7109c21c2cab595648e170fbc7838a7e89c30c3c5308a4914ee13ec270952905a221c212bc92f033a2f3c03980510c8e184c3e887cb0d9603dca148c7f046e1ae412b949f0e161ec42e6802f053241a44a882b7119e2cbc66e8d231a76110486b495181ee186c30c87d10fb2468497e81af29d20f42467c7d915ce02fc96a470b8d9608a41eb88cf19ba348c69d817d0882066c8d288310f761c2a467c3d70fd65594467825f192d095e3e582370c261b2ca1486470faa095c4aa8dfb046e184c365942901ee024c046807312a205dc10781851a3a55946884dfb87420e3c64d4d1d8c32185c3e887cb07ae0f6c1f687b123a617341e88b2c92a3186c30c86170fb21f542c28147234225442974c7f8d9624bc0ce8bcf00e61f5463f8d1d1a8a4e7c69d87f102fa527c9804d1d8faa2f3c0ce892f0d9631fc309942901ee01cc3f583a1005e0a648348d1d19a639f40be91a505af0b4416b8ea29a3b0e841148cc31a3a23c469c4cc3874231c426884d31f36346c168817d1cd131c61d094ef114e0f9c0be8c7098ff184ca14809300e6186c30c82570b0605dc35e8ae71a8a4e7c64d838f114d2b9e03987eb0742469401782d105ae0a640f08ea293270e84a7788a7277e0f6c0bb8e3118fe08cc68f487190e23fb2497c19d180d23c60be8e610216066a424c5b707e2216a36bc5cf0f6119e63e592aa833b0c440ce94ae888717242b5419d8622110c0ce8bcf00e60144a8c84d5062251fc18d89f50fde066450c44d5a5721ae2221c19d179e014432387cb0faa19e435c875d0622110c26a809917d913563f78613013250a434f86bf0faa13544248aa1155619bc36b892f11762504039847d019e2a9412b8a9a89ab13545fe48498c260264a14869f0d7e2124604866f19861cc45e948498f9608dc3f780f7013201cc32387d10faa097c12b88cf0f621734424866f2992066458748cf8fb20f5ca7992d5234912e60c2852e83fb05ec22087330ae623c447988cf10724abc0fe819a833b0c440ce425784be095c14e419d979e014432387cb0d7e1f540ce86cb09c61b843ae84d928fe08a418d8073145a110c9df93b11be2286c101817d1206289c46584b9087e3db20cecbcf01323824a98819c917b137c4c9419d80a2191c3e587d50eba0672438cdfb1f9d0676028869f179e01cc04c87ef0c92184c35f87d50d9650a40ce8aab15ce2fe46138c13117a37c448188cb08864c04101817b02fa12e45ef8c1f08d6097c84a825784ae41a2221c38510e106763098bcf0132014436594290c62110c0ce501987e24afa221c69f0885067634f8099033a2fd4222c66f22b1067607b8093013201cc30d86190d7e3c3c54e8b01277e08cc5e8812d04be07840ce44438d7e1b2c80f87ef04de01cc8138bf5154e19bc1d081991fda44bc859824d0886111414c884f291e4062813c7ef00e61afc7878a9d29f206645e0501f97de3c3c6074e6182fa39825e7d02706122f3c80f8baaa04f014432387cb0faa1d7480f8bcf16da30ac1cf83af27b139b673682950512386280fc311179e52ba7a3c20f07053c5e0bd8f489e2316842cd81b124b139b67f682871cd93c3e337823111793c1e3e887cb07ae0fb43d885cd14053bde61a8c991dd70f9ca6f4ee187da2c7a767c7f1256a45ea756c7e91c4d39ee9538d8a9ccf191ca604e6188821cbc2b94e31957e326459283ed29dd389e11593d69be31fb42fa4dd39b6a3bda6b7cdd31dd5330e3f394ac97bb16fc2d04bcf80a20a7c12f86470f961f543ae8aba95c34af49f14abb87520a8a469cbbd07b22f3a33fcbbd07d22bf226bc3e929bd0ede5ed8bd509b2537a17ecabb1cc10b7e33788d284d313b424741179c323f3c23c8fec814b0c44565405180a2186c05293c9022d014630982df0c3601449fa80990d9650a407b8093011a09a4052811705820b5413786190c2a1f64090811f05fa0be405b8897102a0a748d081af070a051c10d81450d7a0edc1888e7c876f0b541888add15c211048a0913120ce3d1c89b91e708ea14fc882864b22850bf6822903320721b542378aca85bf09a430d80a5022e0b0416a8051020a4fd413784d708ce0a7c12a8e270066022c40d82df1246214416a829f04aa0b0471382f9208a0b448158eb304be03dc151826f0c2e18c417e8bdd02460ea41db87490cfd2f760198d6f0c36186430b87d929d6407c661834720923c1c9fd804903ce3f7226bc61b014a4fd408b826900a20a7c16a82c10d960414137863104aa098417c8e271cbe411426b80332066022c40d8923062251d2134c61b014a045c16082d500a24fd413480991cce0a7a134c61b00a203dc3658e7b070a2f74052811705a60b0416a93f504de) (ReplayFast.packedGroup 6 0x308231aca9d046237c44838941120651fc3f685df03f61b1402886bf178e2f7c5ec872f122a1adc31a839929b518d63e887cb29be1d441eb86fd0f0e12ce3d78be08267014c36593dd00a651fc0fd8051153a1f543f68aab046237c44838903128204cc1c28391297a2a6a099c6c51556177c3e887cb0d7e537c1eb8bc715361cc448a87510dfa1e1c8ee8aac80a7014c09984b303f61b2c028866b0c6a13447048099053e4a24246463584561fb46f88907111220d48a386d7186e38ac9e0822b0fa2538ca6f83d70c6a530236dc3d702a22ef433f88d302ba4eb411981ab03e62f5c2e78be08daf4f044cf898f071e537c6c5937106862632335c1332782286c3358389143119ae11586cb09c613646f8890711121fb4a71831b29be289c9b88343143112d628b81898b0215f40c4846083871b1436480510f961f54a6a81c30eb912ce0fd8053026619ac3658051096630a425a44b38d96138c26c84b28cd70e1483e44b5a28e08ac3f686c50d9212d40bd866b29c51a1e38886d68cd71f443e587d50eba537c1eb856d0c5e18d637787110e262fac8cb8a768adb107c20d857c896b2f44a6f80990d0d12ce099822b0fda1b1436480510f961f5450d907d02f60e143ae94e314320574a6a81c38e26067618d8962826707ec12f83a30539014e11587ed0d9618d44b284b52782014c26886d509b230342718c1317aa01cc07b80cf025e251c4a48233105620dc4528b052506065c0e1917a80a712d431a93c112ca08ac3f685df03f609bc36286c90d96014435f8df129c6241c4818889033a28b460f8bdf13360c6ca6f873326e21b640298867122a04cc1da93831025067625a822b1be2241c4a0863527821fb44b2930103f609bc36286c90d96014435f819d020a451c029881329be46ac2598e27098a033a259c22b131e2f545ec92b50c5d06761158df1120e250444488ef12061fb44b294e30bbe286c0ce8e270e6254cc0678f4909664f0c8ed8573122a19ac8c081330dba217c496887d0dca1c3a25ac635096a15b43f681fb17a222f44d48bf88adb1afc36581fb04de18d42b6819d096a259404c86db0daa13646099355135525961d0942a8db708ac35f86cb03f609bc31a856d033a1fb436d8bdf29be05eca7188dd98b6219e0a883d707d60f6457e815d185e2fa411981ab03e6173c60c46db8d7e1b2c0fd826f0c6a15b40ce8099096a1fb47cd868726aa389a343c3d7228e03dc3e887d9131e19fc46982331a3e29e415b812701b61af20ceca2d14360e4c0ce44b58c6a0ea211eca71019d067611587ed0bbe28b42718a1b0e62219c26c817b1be2389ca718907120608f40ce805500622504465891511ba12d404280cf0ea21b6c3438965102619ac33189108c6b08ac3f681fb04de1b1436486cb00a21afc3ea825f1d2e26544c88bef29f222f418d8bf91f3618bc68e86d9120e25045f1863517e52f8e0c5838306522f041ec8be29d2f07ec12f87d5254e372474b92bd81320a6a74bca2d1d2e4af2953c1fb070a4a9c95e8bc784be026414f4b099612135c5e352bd84561fb40fd826f0d8a1b2436580510d7e28b427184d91be2241c4a0831b29be258c51392b58db218d68ed8634a54f07ec12f86c50d9201443ea929f83160e0c8f88909848e107c37c862e80a708ac9e0930129c600c4042805300ae015448449ab8fce1364550895917a926a67139357277d25de4bb89790c5d266e4d489ab0c5d26664cc899b0c5d49be4d189a50c5d095e12b85d8a4ab1bbc3af52478722033a91fc04301414816a828bf6a2831ccc0c087d10faa23bc4449140a2870d747fe481786963e8231acd1d120e250448185df02fa1cbc8a193c329c61d5448a88170c6a1e1c1ae9216a40308ac0ac929f24dd479e92390bea3bb1adc3d751db82fa12cc9e1853f29c546fea6c88a8a36315f44cf48eb8e5e23ac49f8754a2bf19bc33a8b6ca2a3119424551498e261d728a3c245048641a280dd01b2a55303611587ed0daa136460991df1819450e1158d1d120e23bc41a872f02fa15cc9d88197089600c4042501b8512406a8a0c57126e213fc18f86faa03709c480d4e7d8dda1c8a3abce7d22ed1d4e3ab87bb0ea5259e3d4872092c7259c4b1862ea26f1b14898c0510d6d44be317912b8a2e47c27c3cf872a81419e1ca9410a093241c4828941126e1d44823c7bf249140fe1cb8c5a8973160c25c857ca07b34543838c5c9fdf4564885846b22592bf60ab8b0f2a662bf27c3c2d51fdd39ee73d8f86a0731dac0d187911086072281bc17d234940ce3848c5a9fdf40e41608feea0571db41dd50278c8e1d7280fc941126e1e3a7d2c3ef1f370e84a77478f8e0a1e3a708ce111cf70b0416a903e97e32fc45e0815d1cf64eb27c0c3eb10b53c1e14482711c493ace3f193009d5f1d3c8ac4e9ba166428423590949d2f0e841cc8a989d270a1c7fc4e7d85123ff2734c29504f60a1c7bd4e2187ae53b26f0ceb31d2d374e41a83d7113e103269dc39707ce53ba2e3c5c72595348e8ed87509a3b1fa42fa4c7f83160e0a3cad3490f292f3e0c08570965f078497e4b07965e2c1c58f4b2f82ae05646354ae78e0e05745734b0782ba2d3a573cefb05a63a4a53bca77160e2bea53bc15702b22f12538d46d29c529862d58b6892ab13944aa4a2384be0a724aac4d91445)) (q (ReplayFast.packedGroup 6 0x26da4a4c31312d625bc4af894912d1258e188830f12e1252626c9532928f1f544a38c3706220c3c4b94947848a090c123939292070c444f148eb8faa062c47593c5083630dc1218247070523ae36286c90faa107c4848c3704860e0a471d4a1090d23761cb88b891a70504a1248cb84460fa4206422f845e136c2fa48bd9042174a45cc5b31f011b1e0ab83e9043e1b1c206447d84521fac3e887cb02f622e46c586fd08f922ee0ac822907e216e490586c7913e228c41a88410d8d210e0e48843249122e60bd87311a45223608593e090fb170c28d486790ce2bec1ee8bbe90cf0fa41ec8afe8daf1f8c0ab86d690bb0854097483d842a04b23c3c787070520e63f489a8906f136ca9946878fbe0894343481380e654723f3c1a107c2483a3c5c16f1e551e1e10783d48daf16dc36b46e58d161ad2370c243048e0df2343c3f50d0d1b6e8f991f08daf087c2f88907120a20d441e86c79ede065a343c5b70e0a41242f8466b8d161ada31ac6c711c5070e38994c080a7014c60341338fbe1c0c3a8405380a204cc02981c30f961f548a38997229230da0e1c13300a614cc0e14053953e07ec02980d3228e04cc02887cb0faa18d433587110eb919fe79c8f4508da381231ac1fd0f9608dc2fe86c90d9619fc22e863518022ffc343844117f91a1e5e1815d18163d141f594e721ad18d631a8bf28cff1f2c0fe91470d921b2c3ea856d186e0624376875c8cd71b1436489970c5d19961cb819c8c6b05f45fd8bc1072e2fc228bcf650da23d8a099c05103f6014c069813318122a7c3e581fd046e451c259880f0cde1f9c36286b70d921b2c3e587d517fa265c58183a1186e0edc0d48c0b18020fc428b86010afa43c4a858e548267302454f87e70d9201440fd805301a607f436286cb0faa12cc3378bff17fa08a41d081a9180208045e9873102f604cc5e144d79d92274488444b383fa2fb223ecdd30f5d0ede9fd94ce83fb13c404c80ec835323ac730419d845218d2099c15d0e0e348a029c1fb00a2014c0ce86e1154e11f43f786c90d8a49bc3658c0f08ce1f540d48c1b08ba05f4220813300e60edc5ed838f03f90ede12f83a306fa2f2437783971f5a46941ad90a6826705f411486cb181e04cc5ed838f0e665384479888d114a20e49b8840d076e362a0d4c7ef134a268c36486cb0faa19ac25a8e6317b605ec1c784b300e6024c8d091a507ae2f240b88199161653940d444b3982a08a407b86cb2a3a2c2c0ac8197106a227c20683e9179111f65538c270cde1b2423387ef0d961b143ea8229074211f410082a1183601cc8ef447d874208a43f78bdb02f6138c4a3893f129220dc44288a51b163d2420683b786862f220cec19d228e014c2338e0903f61b1436486cb00a21f541db847d046237c448388ef096619940498979154225dc9738aa5096a398c8d08a9902e20e1c26b94df15020f5c11981a981aa06a40f746658d9612cc07b84672a3a2a0454c84d7870e135a259c6c50d921f2c3ea897709662a6a23ec3b7033a451c07b87ed00a6119c70481fb0d8a1b2436580510faa08ac6f88907106a23bc23e817b0cca0e3c9808d8b00e6547433f8a7716121c4c8a0467f8d9603dca8e86c90faa12d453b4665933218bc973841f083646c223ec22b1be2243c452914701ee1fb423386cb08fa30dc332867f0d0e547233fce2b0cfe537a343c0731c56537c36d93228ccb1f2c3ea84b384be0e8c92a837c88fb107c20d898f278a097c1d1899f02fa26341cb829b00e6396a1dbc7ed00a6119c70481fb0d8a1b2436580510faa08c46f88907117625041db847d09c62aaa23eca9b08ce0a841008aa1155601cc552866f08f90ede02984671c1208c46f88907128206743f686cb096625941db94df02f6538c46e84e38cde491a259c0510d961b24362805308ce38240fd87d50542080403984b3207e22e2259c2311be2241c4a087ed0fa21f2c35f866f1e1e0e847cd91df0ea61a7c1eb86fd0f161ebc61043b7846237c448389410fa21f2c35f896517be0edc3378f0f07ae1d4c34f86fd0f1612ca100c25f0542062ca14838312124f120ced47f0d960c6c02984671c1208c46f887d50d9207ec27d80510d8a0674481888f119619941008a1b121e229427187ed071e05eca9494e314320f5c18d87d10f9650440ae83e9145e535434389f48403138c233825f074619ac1be935f08ba289c18f86ef06520a9422092af2266287450c90a104020d441dc466b84be0e8c6e446658d96014c23384fb1c121114516463582ae0fa4964405380a630121dac25f070641a419488968543097c14f41538e6205ec1d08229120e240c48788351112250448a88a5032e066c1b8836f248e10340ae815300aa0ed412d885d0649060612f929e8267097c1d182a080a704cc02987ed0d8a1b2402887cb0faa18d44bb82310302228c3ae882b0e261c442f98aa30b662ab20c0c7cb0faa41f43ae838515321c44a088aac8267014c09981810c6b1b2c9ee418180a21b2436289770c6a08c46f8890712061fb42ef81fb04de1b1402886bf0cd6307c399891503020e1c62d41818e6623bc0c085730ae2222436c87d129be45049f1937107ae1bbc332813b076a217c5f4887d07a20c940d583e9161d19ae4a085df0fa21f2c35f873107222454a6f875107ae1bf43c3914123ba) (q (ReplayFast.packedGroup 6 0x49d43664aa59e922a8e0ff83bc9543170c3d64a858b824a9202cc705275a01643a94a8180b2546a53bc5b925891f7e3ef921894e317243d84a2f8b824b2a513c04301c906061fa8180839b055c0e64a1d85460dd414f49f987be0fc44fc4a1ba08e546a4fac3591eb127ce3908f6693c742bc757915c93c31a2c35949df9e36412c1a38faa93af0a7403289a893a71ac4317498f931e00aa4e0d489010526e60a6852e936f16fc3d649ab93560e5c1cc89f29357316c1d089ea9353010c04e49a5840e17fa4d1cf6d0751267e0a1856093371b549604999801e50fa4cac46b1add264e85190bf08d642624c8c7a52559263e3ec814502f126360d99230930f08dc07c84ef025925fe3f7840c92f30dfc14c838292ef010401e8f3892eb47c41d449738fd610324b7c96f12e32d241ef8b2692df21241ee8cae92d741bc1a08ff092cb3f0482a834921d10dae0bd836a92c705bc0a7495f8cae11924a4d0e70da243924a3c373053d24ee8d592528a3f147c2d149038dde0cca264c0f90991147e2d0851d0bb50ed63e887d50a3e0ed242fd5030a2e0d1c42f48f38066166412548f18a321602343c39b0d0d23bea9786d50da645d2236d4fd1ade1764236911f06924182475d0f1219a11e4724485fa0ea1b4483b485d9cd6442c23c9158908708cc06f8126907b195c22e48138412534a405d0911e360d2c825478f910222723aac56d27a91d461ec83e907d62cc236cc20910b919e64748cb916560fd461e466d8452088c1188a84833b05f40ce44458dde11120e6c3e911964cec0e643398672316a2fac88f0771177e11183e911964cec0e345738ae62c7c1ee8c3e8ae70fa41ec8b2c8a371a4c25444d381f213ca262c7d9061b02d4059821a86170c34185406b80d6118225ac1cf01d511f61039346888b24242b343b7841220f21dac7150df50e4607c80992a4106063b585b10346210a099c5a918a9033e2d581a3235901de03b895f15ad01de36580510fa21f2c3ea895f0266251c8a380770cd60e4406783b70b9227841da87b304521fac1d08e2111e5033e4af8d1112be0e440288947026601dc33591470d8a1b2436580530faa552c22280cf08fa4ae40c0447d8cd608dc3e582a101261804a41919c83030e840c08b25160e11f20c0c3a102b211f464640cf8f0a334406783e718d5033e68c86d907421fac114840d113e23bc4a08e611a4e060464a873102f63a544a480cf0ea25594336870f098a202c49d444593a630da1c8c9470cf201de4af80771a1506a600c80ff25f904ce4af8d1100a2014c4af86e50722251c114914701ee1b2436587cb0faa1fac1d092ab026611144818d2519be30dc25a845d1a7a398422088f1035223cc0398479114a537420691e105b24412222c3a104521b2436587d507de482c44f88ef076a30dc25a83a107de08a4905889f128223bc3f58cc719fa1cbc0be85730eaa11cc8d243b59382275c730856d13bd04ce028805312be0c245d58d1307421fac11486c50d921f541f7920b113e2504679870302664f0c3988c8d030233f21c8c95f00ee014c6a28d470fbe0fbc1d08229081a227c44e893723f625043ef878f18ed0c4e04c84f284931a8c62e42018bca503a0a9c21f25d901de029807702a60c44574415380ee0c4c365805312be2b2c56e84d312c901de189805300ee4e7c4af8ea7040237ec0a9420194460e140a9ceeb18b501de18986cb00a601441c8895f02a609bc1008077198e08f62698ce880ef0e848a380f70d961f6435f85f500ee1b6461b4077820a08f42f78076847b320c1c9823c8403054c222895f0722451c02883130d8a1b2436580530faa092428d84d313ae30dc1da820100e650a4661451b94460e148a386c50d921b2c3ea89c1189630dc1f383b5040201cc669817d2ac909260a9805106260e44222895f0d8a1b2436580530faa09241da82010a350926029895f00a2054c15088eb0a35054e4af83130d96014c0a985ef061235ea0a9c95f0456092203bc0771c62204c4c940778456347448389410fd2177c3989533277e389c067875100ee096c336885f1f4a054c90b423d847a320a2fac5ef1f36264c1f680732a3a261a28dc07318e1092618980532aa64f342f786cb075e258ca9a953704925342222c3130bde54c21c8c3130bde1b2c029918909f654e4222953b07363baa189c6c500a61f54189894701ee257c2fa8ae90fd20c2454a809912d60ed4097812b157e081c11980c707222a1c1f68da510b62b8c2d285b50a362b7a4b5c4d112cb2ae41cc8eea8beb257c4a380f706261b1402987d512ca3a9c04c896b193637ec0bd8c5b0fe20f9c8bd88a3105617d40978233033a2d622fac22b09a217d24b5c09904560ed462d84d1072e0f9c95f423d8456347448389410fd205ec9eb823d277d25964af894700a6259404c954a92d34f3c75d496592be251c18986c500a61f544b2896909a20ed455d49698bde0a84ab183a910723bda4b2c95f075e0a445d543b581ee04bc09582090769258e029805105b20b443358fb692bf0c44029494982f61cc4887494780a60c44a9f805286270c4c0289147186e014c41bc31113a50c4e0298051128e258c61b8949106e257c18989b9072625fa4afc96b0726257a41bc0530d9620da4a4c9e1062625d241bc949137225cc4bf89d7106e) (ReplayFast.packedGroup 6 0x11bc8644e6f9cde086a95aced920c60d1c7a042979fa618dc14b44b9a68a10f42408617097145de31b864122ed4abe84c90b90a7a3c8a953d0d721c212c486f46298c52186c35952a3a3e2249a941c39907d61c141b24179830605e493ac73b06fd49be01b81bf01a1497e329867aa4ab47348b3c04502e13d967b2911d0a7a459a355c6850d55161e59e8cf70b6e33c20b1c58702c5491e024946ea03f1f941cc920b113e407c44e47958fc61e52918c02f218642e429d853f21324a8c79152298c9250c290cc1b1029d2a9631c828f0c124c6c720493f952a2bdc0ab8b8087170e2c19087310eda2a9449f951a954b22144478aa4a42f040c786520f8b6e089493151fb835a08d42e081f2929f16b44a751f99be206ac92781f300924cfa8efc7ef175523d639c857c91db23d447651dd82ba08ac0cb51db8e361c4c31751b18d921f6a8d6c23301be07d2899c7f50b7e17e20dac1b5226502e602180b8a32f1894392518ba6ca1e422fdc2370bf546063bc862f094216828a4c1b70f020f420e6c3970399450624394150919429620e8647214944fe026843ca26706c401548fb802223ea887d3070819442699d840c9e771fd479d5105a85e04aa4d2c1b725dd1df63fa85bf134a2f723bcc7790efa18ba873c0f90999030606084aaa17703e49214dcb8022372a853c7f70bf14296347862ea1430354119812c8c3b187435b509f8fee3c9284ec0670902028284bc2bf01d1424e08f8d8c817302e40155077816e00aa837c26f014141260a1802a98bf139426e8c5e9d9f08c476750478e221c5c31a50338e761f6a803c7290faa0dc412a83048103030c0404f0d80e2401a774c01329313b66774835f06923c32766cec71d9a11ac76c50078cbe1182801c7410b053e661e393909dd33ba41a58f989fcb1bcc1984895834222549854fb781fe09b2381c70320651bc637a86f10fb5161639e87db0dea16127d6ccf718a21c1467a4fa585d653127c0c4170d5a03ec18148d791ae22b2374c6eb0dd21f6a7bfc77707a93dee1e8814f0f021dec2944da79b4e086a2b8c159032e042c2b84f6f8e6e1cd431749d38d5e274a7aed0b9218614ec84c4f3b8b9217e2792c7390eb93c8638c883e9d331fcc3d64e7f9cfe0d2c74c4f1d9fca3dfa78bc23328ae1eac0f84f0f8e2220fa783c57700de118a77bc7390b053b4e29385a281170e1c3e240898116000404448fd91fa16ea0ccc397033120f622e883d1d77196c3ed4ca1a81a3282757c669060a1b2c41e4ea78fee17f25dcd40700564a1c0328304942b285418d8bb89d3709c4142900699430f646504bcb86420dba50cca1917953a5e3768528944b289418d830f182d39a6a9c8a1f06362fda615ca7d061e30aa512ca6b06222892731c3112a7501ae30f806a9cc3013421b4def87d61f946f793ac9547227c44d8889111e2a8c1b74e558e3238fe2e787b49c631f1c3e7875c815f02bc6ed4e2b8fee1802713cc6b063628d2712c23b04ea0154a21824a9417015c3688633052a1944239947a93f31fbc18d8a17141627e4a014e23a2ee11cc89f4af187be2bc2710c24f28ae176a70ec6490d65351620d8d449c2b34fc6a385b116ad383e2a38c0c96b33a6c5ac909d08d24292302c6430c092fce3228bf297bb1dd45ee439387263c5a704c63f26691256a1984949bf71fdc95545c78eea171a6e4c7451b911bde0c286f69be30fec9ce4dd38982397a6a2c6570c5d0a2e145839f873e35126d2c121090d35ee2858d069a8b0e7456c4d3d8026006c0504d2382420bd268ecbfd180a13646034cbd95ea0f745c7423d997a462c11e401d802a00740504d19a1e211d48664cc3a19a330c6388fc299c3019c72f4cc3a1e2402c13b8fc2997b462c6854c9b88d211d486d4c958c9250ba47ec8fd115931c632294729837306c5b64c2f87da2cf25d0cba1175530a685f827d200924c63f689310be5309e31c847300ae1662610ca91071e2e1260fca8907422dba60dd55d16c92e865d484d9174130668578e3d08f642fa58fcb1f198d30566798cf109b23382609ce691e0e5522606d21d0c8a010499c4befaa26021214bc64120050a2e54883a117590a0678e8f250a763c8213fd21d25f647a2139c27f04e6387470782811c2909ce145828d04e63892145cbef1c7d09fea78829704fe0a2c7bd4bf38c7a18dc8004bf18c7218fc322912497df09dc7114283850651f25f5cbeb0a8e14f485d4beba13e14fc84b4bd784ea2f5a5f4c6df0e1d2f8e009949c97c31b743874bdf97220f7457b4bdb8faa20fa361c6c311c21322339c6750ce634425eccbd91c9a390c23a8e4697b32f6423d847921952f66868847721c92f5e02a859980661664128498f848e263a5eac03f0a8e48a24dcc6f913710b2e32182ca97a3556c16a8ed305a6556a5e3cde100a52efe2d58cee96b33a6c23a846f21252cc63ec81470a552b26118822915912cb67ae853b1e752c9632280f0963f136465e491782b2245a165c2cb28a52c3e87a874f21e12c2e1658ff69613106c20c848a960f0abc06b82f0960b05342b34aff855a06ac1fb83d295fb0ab41fc82ee862703dc969831310852ba620f8017083200a4571c16b0ac52aee92f91f926152ab608485d68a3f06c428f4aab8bae15aa553c7a50bf9247632388c88fd30ff448e46cd8fd2)))) (q (q (ReplayFast.packedGroup 6 0xaf404a9333235249d234ec17f246e41f405e80230d3a148a350c7f30e491a7632f83048a4741f4181907d0906218c182806708ca05fc20d89272546484c0a6802b012a384c1568a128047120c033841b00220084011807504aa197c49380af10e61c9c18182b72066030c05f82bb26de1fcc26592e923b64a8c376852e817b41f491b817f08361a8414e865f0a46476c4789371017602f434e48f1853a197c0bf86a10836148c8ed8099012e1204033802b02fe1c6412a80af047241f491b88f1239a051c2b183030d364e7a478c21502064a2439c88f08a470a743508099012e09bc240848308ce019c20d8dcb042a2fcc01580e502062fc494487390b021d9429181430fe6175c57c4dcb82fe0a7412a80af04721a8483e92371b9639ec704865f083600ac0a3830325f61a6c0d8859f186a176a73dcdcb20fa1ab41814dcb82fe0a7412a80af04721a84137907d17e2119c20d886325121ce43b287f30bb62fcc01580e5239a2be25f9c29d04de119c5f98dca9c13030c9484dcb883605fc350829d0cbe30d42ed8dcb04de2fc4233907d1c112fce6e58bf117e61d943e587f30bb638267a18af897e7197c3ea87391b0a4dc25f8cbf117e63f643198fd6986b1c4438b862e95f330aca7f8b5515f203c2615ccf315ae342c48b8b44982301046084b5596aa1b547ab4c11a81610a25aad10d0da6449257cc2d505a6304255fd09921823ec45f993c8950f120c4774a7d870e2ae2535c73b25e128b618a8b80942b285418b831514f9235e615831114591a165358315176515be9ba86ac89d33b0c87090cd21e213a431b88d70d09042e0be819b021615ba4d3ca87206e2d52363c9a718f61b1c57549a7912a30fc65b86d7158925260a38923831e04b248fcaf912370fc44b848f9a31e252246ccc35072e2afa116c483203612047f588d91fa502e615f80e680eb08b405c86372036120c23388ef11f2456c7f5925f05aa010403a48f9890623bc11680b90c6e406c23388f91ff6407402086530cf60b6c4918edb10b2063c73d919091f318dc80d846727922366a108f788e03196c39c84648d0b00ec21342dba88a4c6c8b642a99236248c8d58859000a464205cc0b90902447205cc4810e0202e416d88f909023b1c0c7c24500ce106c021907681731c0411686d10c66120c80d848108ce4f04329867b1242247c46c922d055209147e780b9031e3f32154d01b045a1b449e0863308ce194c33d891b238246ac1548481205d0aa6342825b000e0aa205cc48109063f3c2338067083602e474f948d02223e1427484af0d591c0611686d10c66406c240846705aa1c048c88851237219ec329900e8e0300f420d806708ce1204241901b045a1c0402182d50da218cc704900d1e6a194c4d3867b0056246c05b91c1239640b2704c03d0836019c23384810906406c116870100860b543688e091dfa269c015816b01b2301a4d3c043048a269c3b182ee9c13119c704470185aa18cc380916d23223aac7628e098ca6511448d91ab00091c0636886330c0d08b680d84830902119c7fc8bf1045a3a94078910d224a3b2408886d30e023822116c4811ff2406c241846700ce106c02190110056091411682452089404605b9045045b44348089125045a40c2822cbf12792411416080f0a7930b5407853c38e920eba9d8d3b1075d4f06240900ea7630e9439d83828a430edc8cd8520a73f147c2eb539d860a014437253938aba539a983c625260d44be20d8459225d4e467a180e6a71303e407984a88a43106c22c84550c5e1cf49c3858127da00ac290882d01894e1e20d8459030a1604292862e9d370a2474d53839e8603aa9bfc6ed2149497e8ac925f202d4dc615d8302a6cb36c405d8304a6af3d0c5dc53558d220ba435a41398c8a04e2054c03b0152033440e8825238222cc1548603084d4d26493929124264a229a3c7a528bd4d161429339052631c4885533ba15e1b5485f53399fd61b547fc42938daa31c488d428585260a147fc5335a3e6484a95ac7f70e721d92823c7f30f5e2a763e7883e943f03dc182400b886e002c21a4a058e72160203fc07f107d27a634882e9112d01fe8238717240d01f68ed8f2480f301e403e8a0500fe27a203ec07d00f62a2203ccb61143e01e454e4c7f8e8a31fa90fc479243e37127edd2b51fb54c8e15a931f8efe0f52983c2b124754a8e9519288a603153c97646978436049405145958d2e165425552fd89763c3297dc0812522129a730c55b1cc14bbea5184bb0872003c008944908c14bb637685910a5d4b9e1a4835b06be3c2a78ccf19068e0d6482e4f199e660d0478c519784be0c1250bc615232d209e147882684e30c5c18d8a16845b0b3431f82710da608b2714ce2902e5412e190904aa5ab02bc37452cb8bd64c7a964c6170d650eee15283baa3d715ac8268566a093062c3a29213070640f612f83ae9c0f1564325843c8c4714d4703427b846607ca12ec05704f61954042862304b9381e3229312920b011482448e795aa381c56645f19fee15147fe454b8be2152c47389049f5b1efc1de4b93854a0ee21f1c63708f247aa1c5c3e307152be657c83dd055a2e4a5f5c73b0ec90a065f5828092fb3eb4381903c92f725f44bd802aa07f4b2481f8ad8a5930e641d08ab2a58b14ec60652c18d1e12aa864d0d12196) (q (ReplayFast.packedGroup 6 0x90c20d84d702fe01dc95d82a9242647c437c814d00560adc19a44d78c0e191c35a42a9a576197c8ff824308364a24265936f01864acc999802b2352466c37f40238002026430380f7124e019c32f91ff0486120c240841b239e543c1bb802300420aa495d8db1035e086c11984d7099619ec0a7937f063a47ac37fc4091ef517c693b82890be23bca2eac5910ba919ee4938377075e05bc79086b889af0264011800109ae181e34586912575135e493837704864e1c32386b9063b20fc1d740238132249c1bb809500ce197c8ff82430002120c20d802b05760aa495d80c30046132a154c7cb00ee01443728c350eb9008e04c892723e2106c0338095048600ac1bb865f2a1e0e1407b91ff090601cc95d82a5056e252411b823300460aa4184831117be45ec3f88a9517222bdc44d929d0342223c5d983bf02121dbc5da42a986120c445db425b9f860b4c76140bda1e20a247e1402388aa0e1405e8022831f16ac42d40bd8fde0c5c5448b6b16ca2d7c576929d09b20f745b38ecf02122982011cb6d15522f9c5868c2507ba068493f929b182e226c084888f25ae308a000c067083602f40c78001012a0264543802300562c1ca288b6c8217019c32f91ff004203dc04c8483023e20140a382a880eb242c9514023804201d400080990046120c12d865f239e543c085921905534a8c97d890a8217096c011865f0d760ddc03391ff150e000407b8099031e0e1405e843f083601cc27f8147043a08dc08f8233075e0aa495d822d1552309458687f102164a7460e8519182d08b696e82f5056208b420142a985f20bc4029425b80ea2a1c00080f70132063c2408bf10906119c80d8e9f25a624fc69340758002026401180bd00ea050c0a0813d027e4ec404c84830902106c32f86bb25460ddc48592911b1a1a6c11983af02de476c3ae864d0f8e1bec9384075800203dc04c8095004602f4033841b00ea05ac32f950f265608cc8ff821a845b30d441f4115805642840b64001890623bc154818f0046019c000804501360a649ba822d022a03c2116c48300460004033804501360a6403a8141027a08b453592cd07521f244bc422d8906008c000818f00ce011404d829900ea301c01080e505ea0bc4156816f1e76100a08ac023055200040a88067008a026c14c8075027a050c9ba838500e6296408a822d106220d4442889f04b6008c14c8075028204fc1eb92932869096e1c2840d22f625cc90587bb15ca298c6a383a3140a2bf464c8c77192e2f2c65b422d845a136c572819502fa05ec69c8a7d193108b656e819502fa05ec68d8a7d192503c651594b31849000652c83150046000414c8baa80030aa40c7848117e2119c000822d1ff100069ba80f100023cf4892803d2322214c43a922d063a1a9c08886810d06135a000c0f10cf6181c8c88001007a3bf432991c304b519ee809867b1e7d13169ba851b157d0aa60118483098a09bc14c88ef055119ee329803d0dfd0aa60c7848117e2120c2338bd101e240348868653055219ea5e8c48117e2120c1168fec898b13140118483075e1d248ad8feb22b23b449b4916c91831854a2e44c580ce4a820c7c483057e13147c38bd1031e3ba424184c51f0e2f440c78dcb057e008c07b811f1d3e095432f950f1182086c0a381af26de4a8a262cdcb057e008c05e848300ce106c73d809501ee3a7c32f950f098a1b2c9b788632522030c01581af21264672262c2bf1cf603dc74f865f0046372ca878095017a019c20d8eab005613140c78ea50daa3e9a262d2bb1bc2047c26242bb85761b1495d4eab9b960afc73d80f71d3e4a8c033865f23fe051c08f919c9d3f02f4033807526ea0c143ea895f0d8a01449c34e7b9b96019c950919c9b970afc0118099053201d4774919c9a4f3bcc0788f3894fb31fc0a691f08047008c1378d270539008e53e84551b964a8c4939213029a008c03391f31cf6284c15692a105e139ee05e8067083602540158b07056e01dc95d4dcb94fa120c240901b1b92372a5f9c6cb12bd2afe356830094fb29f403a802100260a7480d80bd09061204233806708364dd4232865b25e22fca53ec023090612042338a7d11de2afc704c28527f12afe8f38abe9a4f097c011848108ce2abc55f4a6b8fee4b32011c02314d629f623384810906097c13788ef157e236646c838f14f921ce6938adf18d60e5c08545239fa63fcc29e8ef2804705fc5358255015e197c83e9237017a120c24084670836249c81987f710e600440098043008a025450982f105ee0ac415691db0a46008c70992751d0a4bb473d8e0893e30c544f84e7b91de1a1414292ae9c13248c4778b81072e2afa491c9e706362a52439ca6b124e05fc12a80af20fa120c033809b01ee4aec439823302f2248a439ca6b20fa019c04d80f702fe09540579237124e40cc3fb887294d7106c05e80750042004c535829d2036120c2408dcb88ce2fca439c0bd00451a7628c88f0817b090c0138074804705fc91b907d017a008c34e8dcb0cbe21ca6e5c17f246e41f405e80230902120c233841b203601d40098a6b17e723bc9798abe91e30614502487380ce47fc83e92370836249c18190330d361fcc43992dd11e22be657c804308060bd257cc40301ca0bd2478d07d246e40cc3f980670836025401581790806047c17a48739426) (ReplayFast.packedGroup 6 0x2aa444d82ad05ea223c56284030eda08cc3a5821a8be3000480d8669124e062c4a4858109fe3c340518067247e261c05080452a5a4a44ab092171b421a4418b85f10cea16948268a2b272a1acc48582331a3e515c30b84d123e6067c2c9878306fe1f6c1c287dd116e08c42f9890f114a28e44fc941115d528e661f8c7b07be3b3a4fccecf275a0f6465d48b7996e2b9463b8d3f1a8e4eb43b793028ceb000480d89271292028c033923f0142011402383170be23c3494889f90836090c90b865f0cd2062c2c089df0ad6261c61545f1862e106c80d82430002485c32f8669124e062c4a4858113be019c0508047008a55846d0883f145a15ac14285f119a234c433a8309217e3fe488d91cf1b6a22da516c7a10f361f6a515caad0bb527e69ca81f693bf1bb44c5c64702292586142802e92bf1bc4297484995ea21245d749498cb61d14a1c4923a21645742a38f5090e716dc11292688a4f196c39c943884f33a6c13c8c28866f2e8c5d78b7926822bd2138ced91fb5008e11b8e2a80030004138852700ce008c9ba8701107e1e5c3238f0f0fe6406c20d833701ee21cc18243379426257c4e98c37199a46c2138c5270046406c4a4833704e22eea19bc0232036149c4a483371245257e4b0898a866f019c293802326ea1c044a48a1320360004240809b00260054021804510e60c0418282e70422082c0f78229042a284c15682e7054a1a7c4af87dd066e05fc1c289df07e22bc24efd34d081a226c44e888f126e4ee44fc831b0b4a15ac5084337842a284c15682e70d22191c3ad8a2b0702361430f833709d2247c1cb89de92bf1d743b283a51c260e0a439c7d50f961a2c83e895f0eba191c43983a49293000407b8607273a0c1473389489457106c22c94711409281e345868d0fb5149e293802320362eaa4f8c61328d1149e0118527090625341d6933a934f19146084961863625824a4d37500ce106c04a914720d203dc157830500561f549c3895e90eb284c03b8a1e8a4f019c1d7852690e711643cac745253d149e9ba8dc912be1194182865b26b5042e384810a8047008c18ac52714b20c545d54527862e0c6c50744e989d2149a3abc31712451b1e37687248a4f28b451c45219ece3bcc1a48f1289d30c5c18d8a06895f0d541a690f486f30bdc9948db08527100c1764115986e3544317410b8b661e52064c3791cb902a64f88a948047019c32f91ff04860004241848108ce106c08280950132249c07b86070552008c15f810b23360edc0968237052600ac39382af0faa1b2c06292a325124dfc25781150192175405484d7050a17c45a78d2b109234ca26bcbb717662a5448b8af681931ac429040a9a546175426b80c922ae1b548218edf01524482064d2a30baa029c06486d524ee161a064ced1038200dc06488251166442c2a1842489af135c7458f3501523c0a26bc6d51d1e3c140548f3c895f042441642938906026407b8023021604b411b821d076e106c03382430cbe47fc04a892705520004303848100e6008426b92bb25ba0a941738527254647c4257890b0eae0a4c2b091eb0b4a05440a092fb0b8613a40bf873b0eba0e143ee86c7129225fc18b889b111e4ed2363c5730d8e269a274c099020a119c1d78f9510e615cc2744873a68a4cea3abd0a50e7e1bbc374837f0eb60eba149c0990a4e4a8c25789270002008c26b92bb05ce025424180f702160edc8cd82bf0836019c121865f23fe0aa4082848108ce1d5c274887305260ebc99d8fc306aa43d2439c17f239e258a3abc099124e149c000802309ae4aec04a80f725ba120c08583b72336106c03382430cbe47fc154816f10e50a4e3ab93390526454c8ae92c522151d5e99c875705124594962911a90e7181c04c8243029e0cac31785730d622522293c48100020264303848310ea242c03380210486106c482865f26fe47ac01184d725760b9c0a6809508aa13fc07b92dd021604b410e919b23fe249c154843f209a4bec29391810d6221cc515934c90e70264039887312a2298618b8b7a90eb053403380210486106c48280010046026426b92bb05ce025407b92dd0906042c09682370cbe47fc49382a90c0e120494487450a324e1c32386b11c4221d44a88c2a90eb026443a8a2b8ae6252618b891e90eb4d3462844d78132090c00086070faa1f2c17c86cb25464a240a693872692191ca5f44cba2ba3d448a28feb05c240d2085c099124e090c033841b25d6060c08540238836019c24182430cbe47fc04a8099124e03dc01182a9a65608cc10d812d01aa46a2011c2a902de0aa40118099124e0254121800109061204033841b10ea135c03b92bb0996030c92692b3120a4ccc3bb919b07a21e9c3d5856089970264493802310ea135c03b82a9012a019c26548758d720002265c65f23fe120c26591bd24250aa601180010132249c033865f23fe090c241848105521ae4303841b09ae01dc95d887512921f6c39f87450c5e132c32380c323d525263cb879b0ad521d63cf87a10ad5135e39d93ee8553008c0008099124e025424180670552135c429c73b0cf71fcc3b244d780ce120c00080950132008c30389270cbe47fc121841b00ee4aec26b91a91b624ccc1bf873f0c5e00bc33d86ff850a307a33dc28506224fe226bc9270cbe0adc061936f09964cd495142a9924e))) (q (ReplayFast.packedGroup 6 0x8fc37e92630b4a16a43a889c8847f265c1fe89d5135a0f5c20c841f047e0e1445c885b252e271211fc62b0052106420e823f06aa0cec83c914f223e0cd48f483b1078222a45549040847f18ac0148419083a108c84c833523d20ec41e088a9238208fa211d04f0692430a11fd0ab244640920b0c0d1047e106486691e91166216490e88ad245a20bc45491c5164a09bc020841f21d6106c86b8029003e009431080170846058487a83550a7624341a49089138a415ca5385610b9e402c4bd85a50b9627543339171139505863158619084e2754392871f27d6272c0b0875112a243ba0b0c5330dfa06ec20f90eb083a437c2d2855d0b8a3cac4e4813502c2162c115926288471064866921d0c5600a400f8619004a005c4c0842321ea109c3928ae90aba3cac0ab897a884f107c875841d21be1064866878523aa43cc3d290ef0a26464a211c029002e24340b58f2a847f08fc4d683e91301033e3f180ce8767106400b9061237a3ce211fc0d1155a00a400f8419002e107421183b3220e2c948f4826f1166216490e835b06820d648a7906b047e3d2a211caad0052007c20c8017083e444c59291e904de22cc42c921d06b60d041ac916920e23d6c11fc95702e249ac2ae823e876703441d989ad047618ac014840f0832106c20e841f069a0d6c1a0835908463ce46d18f231e8a19148f48335066622a445889a5278a0dcc8e289c9138e3bfc282865511ee124c42544238b4a18ac014801f004a005c20d841f02e225ec2e7855d0b96275483c89cb066645c49e289c687671d448c98aad003e106400b9119164a47a413788b310b248741a0835920e63d844ab926b047f46b44cb40d1932e0ecc2118fc3083a3f9c20c8fd30052005c11f8ea30156034441288b315ca109a068d26f01a24794779423f847e3e34211841d1fce10647e982e91ff618f43418427115a48b4a8186a6884710647e98029002e00ec01f8ea31de605ac0e781e926f23fdc56289c8876710647e98029002e127c1d9823f1f1a10747f384191fa6108c173899688473feca818788876700a420c8017083e14cc932852302e607ac7fb423f88363f8420f8ff3083a3f9c20c8fd30c5600a4207823f01621a24211886b24460ec419a8fa107663f0c3b1844b0a6649947fb85230052005ca33444b8276109445491c711b61fec24e844b28351d8e20c8fd30052005c24fc03b007e3a8c3b18ef2884710747f386890162107c7f984191fa600a445888c7093e16247fb8ae5084e108c01d85330a4650947514ae58c6e3fe256ec40b21992b1620e841f1fce16247f94abf850e3922556cb09137e106c20c82fc955347049114a958c8a4642543c0292849298e20c841f13f349f488f8f670a7a45a24efc75f13b71f3c3d749858b7e144a4c1d2e71e3125c61bb826c92c31f5418049518b522722289c41d083e144a439c76d10e5247e48f85b90b6e276a48fc9830b662612487c53d22d5242615682ec916f1b2c20d841d0206133a452c20f041207ca2b6c7390ad921268b191190a7645ca3eec419083e458c88c853d1ec11d460d693788e97040c8c1467586b63e822f9ce1323e605240ba45d590922ea226bc92726e90cde4b8875118810c2685b8ff1069a43a2116d3a12ad901f6334937510510006000806700fa19d407b80a280fb01f400080a280ff3cc47e4835f21f901f626b91cf00023c34033841b1b42090c90b86692ac2249c9488949247e261c0508047008a54b40c5865f0612160403e8337025a218c9b782330d360ebc116807f13be47ac173891f0baa55149a6895116f50cde000830909ae01f43348927031625242c091cf1e1a019c20d8da10486485cab09291247e261c0508047008a00b4a96865f209201fc2f98db108020af45f886990fb61d6c8ce83368d2f554c5b045f389a217cc3a58d228be70ac415f89df272a1acc31883368be30d0c1ad8f1886870d0c77d83451dc90d0e1a1835d1f510cde19b919110ae22c42f8934d219a4c4c76145f19b462dd41ef8b82866f3f0c6d18b7880fb19a4493818b129216048e78f0d00ce106c6d08243242e5584948923f130e028402380451a7a197c03e81250d2e347c1e587db0be601fc3ad8a2b0ad60cda03ed29105724b7c8cd812d10c608cc1d7807f08120f443e3859700fa257a26bc0011e1a019c12192170cd255844939291129248fc4c380a1008e011469e818b0cbe0c2490985f11b1a049411988630d3616048f9890925be0f0426b802f183e554c16b8d1921c1135e0bf871b26024dfc47784d68be30004334892724263c346d092172522081c2f891f08e970f5c5d48b79152208c41cb92be8ceb4dd472f8304861300046d0841b2036090c90b8f0d0cd2197cab08927252225240c580a30b020c2403f85f3024a41241d788630df2258493845f3a09217c606491f286130c5c000901b1e1a028c033923f130e342c2f88001203619a4493818b12923c340518067247e261c05080452a5a558490b8da1061217cc0968863046628ac97d8109185517ce4a48da109a2049433a86690316086c78689871a3e06b43a58669031616048f9837f070a08ac78692910b4a076417a82bd0d321f6c3ee85f3121e22944fc8a388e9707dc91a83d7073a3b3a33ac22b1a262d141ce90188613028c9488ab915d608c4184906707d6) (q (ReplayFast.packedGroup 6 0x17c61eb85f08eaf17ac37446558eea2a820cec7eb033918b63168654864f06bc193475180822a520d8c1b11da51c7e39a8f0e883702dc20d46e788fe4bba2f0c0030b164a1a006c5e10019111630f84448daf16c481c46c38d86439a0cec3a103391a9e10f8a76839b08a40e6430b857e0c2a271c7eb09c51a161fa86d686cf0e6c1b346678742559232ac73f239118ae1478c268c4f087c3ef4621871e3a5230cd2911f1d184607c88628b370f642cd4603806638922cdc3872095162e2c5914712d9162e18d89ce8adb3dfc1ff42bd8e660af2291d0f91f8a0d2482c451b8eea1ec200fc5b1003d144e1908f968a233eb41b7450f8d8a0c1a283c533005e10f495744b9808e12e2282c73b0749140e2b79068864f0c9c1ea45018d96146a24fc719153912762ac928c892f194c31c82770cf9124e39b866088970fac5a444498b5e16e42da8d40888f1a1418d8317142102a63ab80a88847000c389871b26f9000e41b8002883f1904214441d84e22654497441b85ca3e6220cc5b50fcd103e3e887b087671cec1c043378f9e1ec215ec2bd11da253a192c23724190af62808bce855708cc06f94b6851b3b8c78083491e11094e07b9196847f0a9418f902a8393082c96e416d874255b209dc0f9099d03464d285d280bf1bf43c840258446068c0e4401f8ed61f943c840178082191494082aa80072ab400b80d108ce007c050826f013a041400184190836107401286450082464442b8823027611a42358fef00be453209dc003083603440128041020a2ab420c841d225244ec23a8fef00bf04840de8ecc80533fbc2348475227500967f0846b1ff1000e00180290832005c20e91071fa60094299805f027608fc7638039015605b431584190c7e190c88e9495223d08fe012813b000614cc543416d84a6215c4118e288277034400184190836440420e9107083e444c7e9802500be25dc53185330c5618642078419083e1c8ca4a856d1eca26cc2238503084d017e299841900be3ce4531823f06b21ea4866405f8052005c0b8402588323f4c001816d051a447c0128341068e43349c98f38804b1064146911f02da3f4c00180d100be18fc88e80250aba26c2012c4190476119c556801f002e25dc79c8025109e41bc9ff4025883e1064889813b0dce1074883841b22020094313840f10f2236c192850f076211243fd80b1015640bc76382e90579017e20f8419222605b409d86e71fa608ec20e910708364404068840f00be25dc129884f11b6525c287844708920cdc488405f88320a3488f841f222605b409d8fd30006034431580290c32005c2ae805f133a4264a2a8adc851b107c20c911302da04ec7e9841d220e106c88080d1081e190c1a484231e72017c84c83b3049a0a3488d43b3883e106488986e710aa24b49b5911a80bf106420e9107083644042338aad003e103c00b8d35013a403c02f911b076611bc763812122150ece11d849282db10647e9841f22261074883841b2202000c068840f20c205b488f84231e72112c1ad90cd03d60eca225c419081e034420d9101083a441c20f91131fa641840b6911f0846190c11d80030c5600a41998335278a26944d989b50892141c2258ec7092700e40559316889710640148f39002e07a40b544238dba190c11d803d121a04d4427885911b6143c28884470892213419bc4970ff505b620c800302da3ce47e9897701a2119c556862b0052007c30c80170836107420f8333066a4f144d2842311920cdc1a990990746028219bc419083644044d98441066d109e11d863f0d064f7c129442388323f4c11d841f22261074883841b2202000c068840f0f521e94866911d06b218fc34189b51366094c282844727bd05b62ae89c4800703442338aad003e005c04e842301a22ab420c841b083a107c08280031fa63f9c7f0926508d23fac0908ea3007602ac066882511662b949894003820a108c0688467155a00a400f8419002e107420f80a104de05b488391130b12109c225856302d606ec3a889a101be3b1caac80030c0620748e386108897107420f89d90a264de43a8859b13ba081c3e385fd123d109e20f8419222600a400b85330a7205c479c416d955a005c233801f014209bc08280290836107c32280412322215c458842b0a6614d42a191351eb611a40b6915303760484aac8ed4884703442338aad0052106400b841b083a3fdc88c913922961914020846922ae108c08281211dae02ac0668825116610ac29981710fb9108e556801f002e027219bc8b7135d08fe31586190a661c94531417386b60d647b3416192360cda068c0d10052106400b841f02c208fc2118427139605cc57189cb0dfa26041eb841d083e1ea44ea85d7241e26943b689ba82e726044d6862b0052186400b89c502e61c940af85b50f523d82213c423047e26044d6862b0052186420c8017083a107c21389c502e61c940af89850f523d8479c8f5b0a123d2a213c981135a26fc556862b0052007c30c80250832005c20f84270ac6172438f8dfb12f649ac0ab826f164a3ce2213c029002e05aa211c23f0052106400b841f084605ac2b344238052005c4e2817314c508fe4cb8029002e0ff411f89cb0846109c4e2817114c5109e20c841f0b961582211c62b0c321c7c9f58724847f265c1fe89d507ee26ec3b683d70462) (ReplayFast.packedGroup 6 0x2ab46fc80410b4a1b040458c910fb208641068213060620ec17281f1270a05a439341a5834a005c2d287d90fa608643e684530fae2b120d2c3d70bce17a40d28d7b01de29dc4ea85e90732298ca6f41a587ae03bc00b82190bd217b41fe8df9155a0b34118872f07320454a6f8ceb09a2136c9218a5c81df06942c485e718ae085c65483d901de17a468185a5041a084c2f681f51b5646cc31141a58b12179c10b8ca918ae005c31d85e707fa343c1ec85e91a0606943b782a5077e223c56a889b275916262f382171952315c00b85a50fb21f4c10c87cd08a62b145a182230b1217743eb8d0c8bbb0f642f585e719f61cbc1cc87eb12e6177444d45898bce315c10b8ca907b203bc2f48d030b4a1f4c3e685ed1b561ecc2c4882d1b51188e2c48da8842f005c3e9821315fe0ab49f38ac481df179c70086231952315c2f58cfb042e0f640778d0d0e5e1fac2ee889b081a23161148ad48bbb179c2f48d030ede17b467385dd122a1b0468540ef9c02179c3118ca918ae16943e987cd0bd617a40778d0f118a1ec44018e96918b179c00b8c571c02188c65480ef1a1e16943ec87d304321f341fe84530faf1c643d682e7060503be1ec85e70bd2340c0d2876f0bd633ec3ec85dd15aa05f411493ad1146226c102888f01dd188e00b87d304260f441fc83f71589085e10b85e70fae0e141bf8c8b070e315a2ddc6fd0e321b3468345ab825e2952284cdff15051266a3c8dc30b1237421f9c20d04264d4416e81f0859b4f6c68a4017893205442f38ae9002e17a42d58a9c802f12640a885e70bd2005c91a82cd13b21fc456e8aad1bf205f42f683f319d6136469d43f384560fcc97242cd8bce0c4460240418bce17a454a8d031a1e16b467840178f0a2b9424c85a50bd617a42f685090a66231400b945b0e3235e46db8dd10082191421588af11fe16ec2c48dc310f639442528ddd059a363a00bc5a509322b9428488c502ce14cc3c287d30f9a17a42f687ad0f6220b44ee81e707f62a045a88335002e35dc6b68d7311be35d200bc6230692375c6dd80171b99188e6aa8d971b2a364c311858911f923160b387d30f9a46bc3d687b11bbe35e44ee83fb15020cd446245098932142424c85a515d605443e987cd0bd617a43d883d715022bb42d38a9c95db33cc6768acf0fda05f411592e4926735e46db8d991ba2005c6e14509926637442f485ed235e36dc28485351b862ffc43d8e5123663782575c1510bce2ba66028d0b18ae179c56a82290bd633ec0be87ef07ce4b9254aca950b66169c6844a9599ee16a467744998b4a0834109849903e22a54572cb0306222d12571c299143d1b36115839b0d992a562d28213041a12640f885e915c616ac6b38a9514ed2b8e6b385a50426083424c81f10bce2d0c53b815715a92b162f385e915432a1c6878d030b622d0a543cac5169216a45a044999ace12645438aa095bb2b6c2d48ad2958b16ac2db8d08955b179c2f4813318b92a1e7008ddd1af22a1c6cc8aa9868e35e2550caa10bd217b46c04aa19ba217a42c48a9d9a0a0c446014a9582ae2b4a543c2d5178529de2f385e91e9d276660185a9181512662f485ed236617ac4ec8a810932230c53b9351150e2a7454a8dcd06be35d254ecdd706be35da54ac5890a7233ba543c5e91ac635942848d60893312646b48d5b0692357a540cc5906222f0a24cc4991b3a0d1c6bf4a778b4a27642b24a6389b22d142d58d0488a717a42298a11942216d45df4a119682169c59e49dd8c4a185c35b49d98fb2086432386b70d2202bc12a830693ab179c2f485ed19ca339c2d58b3a93a7192435b405580aa015c6a749cf9b7e11fc6db4847801e522a229c5e71686179c4238cf0826f114c09b47918e1216e43c84059873601624e5c01124552726021934a938f0a74051457f8aaa0b722bec57d030a15fa099c13318ad271658e85b118e526fe0be92e48d5716c435549bb80de394a4dac96d03e126ce0d583fb04f524e608184ed1d5d21967e5834b1f2d0406080802a8e7b038406c86bc8d57068c93c95692ad9064e05b81928afb15f47b6873d066512d63248864859b0b3431f88ad245a1aac3c288c0879739dc88e847722b506e61e581b8816b02d425a470d8c821c348fb893893631f543e5875e935f16f42fe8209021126b61fe81f6934b01340a1855502e1268632b8eba822b0e6454094108007000c08a42a980060aa24c5c003131526760018c34932f000c4e9499580064dea4c7c003260d24160018904931b000c8ed4985800646023bcc0030ef106d600181b49303000c5dc497b80064cb24b6c0032655255e0018f6e92a3000c978494f8006263a48fc0031319246e00193308c6b000c31a490d80063dc247bc00327f51c9e001872691db000c9f648db80064df240ac003102923260018c36918f000c99948b780064d3a453c00325d521ae00191d290ab000c91d47b780061eda426c003240d212e00191b683f3000c0fc483780063302412c00323511af600186bc903b000c8d0402b800600aa317c0030c5d144644f889b1112223c28842c5858a0b0475842c59f160b1475047e79d020d7c75a47e39cfe3aa23efc003012a4d5c09647dd82fa229a3c4c2f905e22f1a222c2d305aa3b2a20cc6170889007e1f8801e844b089420c40178a6a005a3b1c3f92629)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x85e00386e8841b001c41e41eb800e40ca0d2c0071fb903d600380f48337001c3794197800e4e920b2c0071a3d051e0038814826f001c0a34129800e22da087c0072465033e00391ba819b001c92e40cb800e2572058c0070f6d02be003884c814f001c8eb409f800e4732043c0070fb50176003821a80b7088c1ee910924f5015600386f12985005e2e7856b0aca14c425a85c6801b255c3b04009800e073c8eb4007800e04a40048d570a66001c00b8dd90bce17a466a8d66801300246ed8d79013e00342688d83014e353c21f8137027209bc6c48055008610842438d2c80134c34003c0b1013e00fc00684d11bb636f4456922d000e394443d9179001209dc04f8637001a35ac6a9805b1af90026003917910f6124400684d1013e00fc6ed8dbd115a48b431b80af0012378c6ac850d00b71b3c91c40099bb6021c0578d4f000e45e443d8e51001a134404f803f1b7a22b491686370162032c00486711bba363c91c8d568013001c43d800d09a2027c01f8ddb1b7a22ac8dc863723da033409b86770e1a1b3c36f82cc800f065c0878ddb016209f400684d1013e00fc6ed8dbd11562354457892d1152471c8e2863723da02c406681371a9e02bc04384b11afe114411780070012017402d8bd50e1e126c0b28671019e139a0cbcd75021f376c00684d1013e00fc6de88ab237247b40669444816302c46bc40cd813e003402a85eb0bda0332058c00d013e01542f585ed016203362338469105236fa058c13718e2027a006c00d08ce0332006c09f00aa03346e784831b7e376c0068dd1016214f408780af014e35e2087c0cb1bbd02c602a80171bb2359c0948d571af204840f480b08197027c29d8637019622cc457882f125a065a006c0cd00aa373c6ed84831b7e027c0398137002e37642f385eb0bd213fc91e89351c02377c6b38d99007e151c065810f0dbe22a445988af17aa21e4417892d0e9e003419187fd277e05ec10f8d37111a066a0cbc09f0a8e00fc0a88421026e005c6ec85e70bd213fc8fa8be10ace37d2087c09f002e376491e8e011bbe06946cc40cd8bce17b46a540b1813e04dc00b8dd90bce17a42e980e90a660afc60640a7813e04dc13b8138813f36dc0588dcf1af2005c6ec8db700aa011c04f8ddb23da192421c84671d22359c09b8196813f36dc02a8ddb23da02c47a680a7002e17a42f6860b1bbe36fc6e88ddd1b9e104c36e86cf0c1e370c7289179094a363c6ab8681059e027a058c0550bce17b424284f2813f4c14492809e814f16246db4055843208340f5812f00aa07ac10b8db71b9e37b46a68d79006604dc2f485ed0162355c087823b1b86394443d84a71bc2377405380cd103e491211dc10f026e005c6ec85ed0e9a293c6ef84b10c862f5c6a740b180aa07ac10b8db71b9e35346bc8033047604dc00b8dd9009645e424a94331bee182c6e1855b1bbe374420a8d670c861b7409a80b11bba12b41438d4f04ea09446ed9221109d0a1e0f591791b8635346e785ed0962044c52740b18c861054019823b026e005c6ec8fa5032636b46c7868901622404164884f0c0624443fd844d1a9d085e6f68d4d1af204dc2108489087e353c13a8c7083d72a3402a8d4d1af204dc08281eb139e18ac6ed41eb820a37b46a68d79026e19145eb8d4f00ae07aa02acded1a9a35e402a8dda83d70a1c2cc4055826e179c2f68055051e18e42cc8105042d06963208452826f13d46cc81371ace05042d580171bb207ac041930c826f04dc6ef835f1af104de6bc8ddb034a142c09b8db708f2353209bc1371b6d06960d28db70a1716ac00b8dd90f5213d42ac864b0e4a1bbc6cc41a59bb6108409b846726b2069209bc0af1bb609dc28585bb002e376491e8dd10a7a04dc4d3450b8a1616aa2ddc5ab002e37646dc8d668b5716ac00b8dd90bba15746d685bb1af1177627a80171bb235e42ee81291ace36644698d568bbb0d646d645bb86b2359a2d5cddf1b5a0d6c6bc403b807610a227ac4f5068235e227acaa909e9162600b874d1bb1142e00b8dd90f52179c2f481ed0bad13d66d684f51acd1426007936c89eb005c6ec8db91af20d246ef4499808a46f2229c34b158110ae4e285b70b522c6a212c395072e2a3a208c04502d5059601f8165242a10921f9c64306922fa2117c6dd0dbe08bc6bb42cd8bd617a46cd88c31ba908be7008d6c842f462427a42138c6e00fc21541a59b4236fa0cbc03d1ae104de6d78d5681df08a44df408b94ce16cc53a404189ba345a00bc5e901de04dc284801701161f4c02087cd0b4a1ecc3ec8219041a084c0fa82e9060504de2f485ed0fa601043e685a501161ecc41687b1041a084c09b845312b647e41f981f3082224ca09bc5a501de010404587d30f9a1ec437e87b30bd217b441685e7041a084c4018197093207cc4ea813714ee298c366850a832f17ac2f485ed19f2339462a8d0509b216ea045c04101de005c2d2820d042617a42f68a871bf22ab48d681f302a22b74115817d0116065c41a889f120e4eb49848ceb09b62972020c0ef002e086410685e90bda0f5c0d283fd1bf208c43f8804119ca085c20688a310562b740be91a529be08bc03984d10b55085e00b81a507fa022e55685e901de0e5c56e4041802e06941fe85e90bce48d400b81a507ee0ff407785a9195e1dbc2f68ceb0fe2) (ReplayFast.packedGroup 6 0x47c95d89e9059a06bc0a28ef50d710b661f783ed1671045e05c825b289a1a7c06380cf057e44dc08b8e171f823f1c5ec8113052a1b545248b9d01ee4aec076812f05460a9466c821d070a0b8c3f892b70819045e05c825b289a033c15f86b905b203a49678e691c16045a16cc2bf04b644dc7a194a901b602e4a2680cf2aaa4ce441442d79e8652a2064c2d10f5102e60678fc305ae032405c82bf058e0a7c50942c781ee181c38640c98172096c06782bf0de6041407b80c900960b4416b8e171f920b1c7c180b701d608cc09782c308fe0b647e38fbd0062282a16bc0cf05ad0b4630389d2819303243eb42c382460b42064c0cf05ae033c7e1825b0de603dc15f9137060627a430386b70c8e1ae47a189dd019e162c1618123035603ac5f1831100920d0c064833286870d0c77041ab81ee036c0d58df102ca231c25a86bd03811bce12d82bf0de61d34025874f01ce4a440748f4309f21f2c028880f08791d363a6887b819e0b5c7e142d9819e3be416c8ee68e9b0afc12d80e90de602e42c586b9226e27745098f4304c6039c024874d05ee262c00bc9dd0d723ba4074848b257250ec27c85c708aa14c400b887193f228923a6d291060613e4108820b0b9a07ca036c0b700da4d8a379c25b0b160afc161804b01ce3d0c0288077038723240e1843c8ad30c4452c432d9de215a2161c48f01731f5c16c82c304b6010c06782bf01720484432874c8173096c021858b057e1bcc0f080b901ee023c597802b035e0cb205cc25b0de6078405c432d8b162cbc18287d100a20f4419688c88de71f5c16c825b019e0afc438809910f61bcc7fd487b90e21f5c16c82c3019e0afc7c892bb0c0e44c2438c25b00860afca43887090f302ac77748718fae0b64161825b0086033c2c582bf1f222e2c131829927221d7e3ea87cb00a201dc34586e5133a1d7a432c12100861ae407494872572213694884f88173010c05c483d9e86516241dc311105120be1888cc690530fb459b481f8c8e262c3ed86b48faf033c7e142d18092113405a84b4827340f41d440cf85aa0b4409c90f280db02dc06781db00da051a3e9c18d00b91ba63108a3e8617361424541b7a1220d7c78d41398dd21a4415f830b01ee1c340db825b289a1ba44f4830b01ee1a4416882bf0fae048435c81230d6e2afc30986470fa60984151844d219a0b4409c8e4908f243c209cc777057e277416881390fea1ec42e4934d102b0c4466847d7836e096c37489e9061603dc16882bf0fae1b7440a847d025e0a8c77a823313ba2f8ca554815816e27a42c5811f123e207416681451de91f5ea2687d717b2554a3ebc065247d06de18580f70dd21a4415f81b70e1b44c418241b78dd2119c18580f70d220b4415f825b13d21c3404c81fd04c20a8c40a86b902461adc22689dd0c8e1924866813984de04e41e4805d028a52aa09ccef51be2260c0db81390a6621a42e987d721d92056131809901ee162c4ee850b091d1fee196862e8e1b1ba412d89e9061603dc34882d1057e1c3409086b902461adc55f86130c8e1f4e3e9820f2aa2032477a47d3816e0afc0b2805d01d60f24024898306222e02386c0b701ee1a44379812f04662afc38686b701d6192402490d121963c9c36a893e8c07180c87446f3816e27a417c80f70b16010c08f87df035e0b3441281452aa23bd47a9430b8dd20b4415f87d304b651343fd937509ee1bcc14f8bd906151ff64ab80ae8ff70afc12d86e913d2284c12f86b901d23ba46f889dd066515a62b48a248fb71e7c10b47d3857e096c37480b713d21f4c35c946b142627740748ee91be20a8ca55829e8fb3133c27c47d3857e096c37480b70f521f4c24747d78a8e126a3e9c2bf04b61bcc37447cd8c0e1ada3dbc7a90cd63d0a3d4c04b01cd1d3e02594868e9b521c7c8470f9f8e11e470b46e985a21ba2386c421091d1bce02194868de30d5c7e546e9858240a236ec2bf0d710b5e16c8ffa84b70b5c12d46cf828200aa366c1a30ed6462a363c06110e11a2632585530d8d1a06340868913d6057c4f2468982b205744fb468193de28d40ab89fe8cef08cc0d581f08cb708540a7424b836a167a0e0c145031902ae1a983571fe100de7689157228a3fac01b81c101560d4ca1e824a8c8b014c1824641829e0f4c198463785a6044401c954d0c6d18ee0a2805c8c6f00e40de46238e720622305cfeb22ba0d24836460386be3ca22f6c35f21e917ae0cd83328bd3480c9204163806e058c0de45e78a420d7c1a390788bbb0d1c1a9904e8b7715ec9a145ab871e0e8464740f581ea4eba2ccd44d0c9244122c4c183029d137e26f93088b0b43fc1e7453d84660592286c98310ca3b9a0d9c2b703664c3c181450b8c92000a27ac3c123e5139e3fa92f8897712ec94444b580da01a402e44ad829a1be4a5544a58792017224dc49b094a3d7c2a08f36894b14d429b8f4089372cb47b44495817e0172248c223072e3832228c45117d9114e1af8e0e88a3555c663444d8246051a21fc05d12da029a209c4830b050de63ea865b0c221182003c00713750c8e00389c8861b001c4d042cf800e3f92166c00706f10b260038a068553001c4af4287800e28b2064c007019109f600382a884eb001c7374251800e46c211dc00724a905e60038178845f001c2c2421b800e0c3210cc0070de1)) (q (ReplayFast.packedGroup 6 0xb4415f80890b1606a417192bb017e0a7407b819104c2097c00b84670dba1e743d187ab010e2abc162812500ba01bc4c942c5810e4aec2338b5900fa0de42ba81750101096e7fc8fd308d63f820d4c191002e119c64a81910532005c04482bf04b60b1c1d18e630dba1e743d187ab0f4e0b14030806703520bfc1fd83c10a121072162ce6326ea119c04482bf013a26a40098045058a338420e8801065e0cb41e0874c858b0114009937508ce0c142f58087041609c42fe852709f600a212dc19105320afc03b83010112107c1e083c7060a03fc50f801708ce027402286dd0f461e9c04383a91cc6252420e4191853e0984131801708ce022415f8e2f03221924a26825b05a20b1433587f70606082c91385fc8323022416081910db9078623392911e1a07820c8c79d0f460642160c46705f21b2c72f81e1a9fa0b04716419188ce021c39c866905f9005e00b81910c9250bc16980170322120415f864903c21edc04483190dba1d7c3d38bda86330afc131825f0d76096c0f9c1f306311d7e2c583010dba124c34887fc883f4d9418042d3857e01dc04481910c9207843db86dd0f3a1e8c0438017083e0b4c2c5829907520c043a1873f0b771a4431741e183220afc1684191857e064473485bb002e162c15f80f70c0e0b1c14e82e304c60782163c2bf05320b1a374c31119b116ee0c882bf1cd20afc03b8191002e287c131825f0d7616ec15f858b00ee03dc303881f011219b45578c2d0dd21c1c38288150ebe1e8c3d58561005e0864001475f8622337a2ddc2bf0b1601dc50f826301ee181c40f825f002e095404692bb03220224090811f13d2051c1e0808907ae19b4616892f119e1b542dd8c82858b4a448c484fb05890b4e7d882d31d711b9634882f703c3207c0bf4191802e07840c880890dba1e9c0bf44f5804206320c8c0890dba1e9c044809905321b743d580970b1613d40c8856b298215840a1899489eb0afc89b83008323064415f80890dba1eaca6084f526ca0fec0b741e1802e02640f0829d04be1b92374cebd05a63ee2372c255061f0afc46b830f0321078615f8077002e0a64180808926ca0f0418280fb042a162c04b899503c2024404c88d703220ea473183830e7e486c3728ae7144a489c2b546e581120afc48286e50ac2059c3d584088dcb022415f816f07f61ae20f0c0170132025c2c582bf0dd20784171939083c30afc04b80990112492c2c5829903c20644a63875f0dca0c023afc08913d20fec9aa864709e91ba615f8017012e026403b9390802f0afc00b86e905a239a2374c0170c920a7c130826301120afc1688e2f0d721e8c3d587a704b65304374474d85820b4c3f346e9a522162c05783030e02082c2fe84f90919096e2c5869105f2096a1a1d0bd146d0c3e04483d7061e0c443744017802e0d0a372c05111921c7c372470d8fee1c043ae44f59cc6022415f856b144a05744fc84f50a4115e60cb81dd03a21f4a0d5c3c507fd02fe1e280bf1b61005e00b82a3053e097c131826f0b16022415f80f70c0e4eec0d583a9081226743d194c10af11bce1888eeb19b115e6336808901ee4eec15f840907fe1ddc1d487492576021c1e087390cd215e41698edd06923ada336c311189515e67fc8fe11c363f4c328921e8357005c04482bf0256181c14f826104be0a8c27686b70d7201443ce87a3010e1bcc2454017857e005c32482d10f6d005e15f9137057e005c734860701ee0a7c13082630b1602247a192bb103e106c4f483c50cda1ae49138123089a1e8c0d589dd17c60174043856b102a27e42bc92588cdb0afc00b8e69053e03dc06386d901da52943368269862202e2036c99b1d59005e14f8089057e09a438680172522123c7d2806c8e1f1e743d18086802f1c340449257002d1c3615f87cc84d30a7c130825f0546022415f80510c8e09a47d280172522123c036c6b90f46557c3ff4017857e0bdc0368017091d09a624592bb08364e543d1808704d21bce38083a88b771884565406f80de16ea371d0c91936439423590d488e311c472686f31c8d11c637190db08e24392371c6f30dc51c2e18895628de711bc23d8e448dc711cc86a465d961e42222b4c661106d107e18789aa859b0b347604343861e15a2171c6c90ebd07860f08808859b04440868e46858719744b8425b8ffa1ad20f9c31111b10646188870a82cb0afc71c4117a512122a074c7f30f5d034600d89808113022443d40b984aa554c66c882915962cdc12f82a30fe2320c1c2840d02f6227c45192011112210466893e3200e1b8c669810919ad022605c825b057e02240f082c71efa03a408b408984b60afc16688650111033e108820b03e5022612d82cd0172513434f80c7019e0afc89b86b91e861e14074810501ee181c95d82c301a21adc1528ee71c2e3eec7e3870f0c8e0b8c01f82952aa63f2c43782a30a8e107c4508385116622bc455881b125a46e40448fd5032225ca074c6b909fa13dc07380e9046a17349488103009222940b289e881a3096c15f91371e860b3435c80b9289a033c2c580f70c0e4aec09182c30d6e27a4309864703561bcca7e92fd0cd23c3427780d10f420d0c1e4805d1e0e15ac4fc8c2e8687033c188834281a31ddc04387b10aea159c06846f3817220ea166c11704b60afc89b8f4328b23d0c0218981057e) (q (ReplayFast.packedGroup 6 0x16cc2da8b48903742fc851802f132611cc7448e3c88d342bc85190991f6211a459247e7824a047402e47d795122dc45ad8b6711ba2daa3bdc7e70ef5070e0e1808687971f5c5e6427d87d6407a096c12d04fa0f2a40cc9571e41205e4ab883e902b255c2268797010d14f606a80db00550a5614a82891c351006204853d0801202660583f129bd1ffe1ce838d15351f9e58083e917811f5e1f88afa8f671f443d947d397f60fc458047cd87d60fa458847b79c9243c423d90e08f5342347d5828f1c7515b62b684088f132a241c78b5c8ef7537c5fa4427882a109a3afcb9f173616dc579474f8b1607d40fb804512d91d367e28e4b051e43da215d2a721de10ac63140c5841e031441243ef87ce0fbc59047418a5a27e239fd0831c763eac315908c87b70f6c1f68b148e170f4c0d785eb079d1bce412802b00ba05241c141b18056105c0d840c1836a0302374c021082d1416282875c8b2715ac2b381d90b26175a372c10f0fa516165088d0319e216bc5a1446fa8021612014cfef00524404237911a845f08bc801862e8dbb011c84e41458e82051235dd03b16163b5a35ac17723be4694548466b8b1626743d7460d8e3210f22fdc09f026e159a2f3c58b0055161662d8b7f1f362a2a2bece7722ea3fec315913c8a871ce40c64527933a5302290cadb15860e2c55e44f595b234347598d14890323b49dd40ab90f202ac1aa8f5888db0f041988625112d116e22d93870ded11ae41283aa84e335bc13885d908da53ea10bc2170432159a22cc2c90d6d02d602480b4889b255c3ae4445a44e4ab220ec0d512f5106e3c0954e880b191c46086b48797086c07543c594120e244f34019803213d20c0c15703010de610c9258865b1ff41d44319950e3852188c23303e10c3e380883e85c7048c08d805c85af00c4043406986020c0c034822a801f006400742d5901e13e20b2c7010915005e00b816485a703dc18283a520f90b1e17c81eb01950b1617c808685831fcc0f5426d95ea2aec5c742698002121a115c0cd04d907ce400857c83c3150c24d41d58936151c89140d18f9e409c346877b0c5d003e00780d083874b2c3a0862e832316dc58c41478a42179c40b8ffc828b1164330410b8456042a045c08b0b4e16a45374131a5c20f543bf862e81730c346c240a594be13645344089826e496203bc3c503aa1012018c7430e7e18ba00bc031002e4672037c58b0d921b144c694c080a31fcc2c5875904a22672018c03100a201bc03b82bf008641f49c84077857e00c402880430532550a037c017233a0afc03b8051006220f2028c017233a0a7c0188017057e38bc84b80511cd206443a782bf1cd202240f693e909fa01ba028c08900620a7c12f82611c5e425c0f682bf014a02e49f480510e9e2132028c031053e097c7178261014a02e4025858b057e52a47a18051038502e6044909703da075415f93e90916123c77484f9020611543e940a58062022415f947680df555416a83ca8063005c8ce806f0062026405280b927fa05fa05cc099057e0a6450f8051285d02960188017057e01dc50f826304be1aec09088ef2ac6430416a8fb080df005c8ce803100de04c4046809901ee162c0448121023e02dc05280b903da25ec03e93ab0bf608f47f741318b16022415f90692576098c12f86bb0fa2014446489b10dde1c4488140b98062026441740a5816e024c306406f8062005c15f8077143e098c12f86bb00de2abc4b4406f857e01dc50f825f0062098c35d82552576005c5f8808d013203dc137858b0112048408f80b7028e2074098813700de02940dd81ed12f601f45ac9563233e2d54a7f8f5505aa21fc2a1890e814b0afc03b92bb016e00c404980ea80df02241eb870b014a30b485a806e80630a7c00b80310322119c13082a301120afc05c8e2f233a0be407b858b009602dc20d802b010a051411981e703da10dc09b85648323119c9488f0d1c21051602593d2817300c4233829f04c20a8c07b80170b16022415f81e105820bf433480b91e86106c71780850e7220fc204823312f502e67528de708f2111494c8fbe80630a7c13080f7002e162c04482bf00621f44028807705f21e2446480b900961c7c20084090b0a08cc0a240b9853e005c0188789018e0afc03b858b00a2232417c87d104c203dc04480b902461c7c20084090b0a036c0a2c0d5129d02e607b812f0db203b4a52848f043a09a2018c017233a02e404492bb08360a8c14f826104be09bc1d480850b163d0c025802b01124aec07b82bf0322048c22680eb2a1204dc0f6805d0aca051497f847f0061064615f8190810b1d643ad80868063022415f804b01d607b43a481050aca10f431881f30bb235bc49780571c82248440c8085006214820f9c31118b1064602582d68173022495d829f04be0a8c00b82bf01720ea420d858b0fee021c956875903da19341ff82b912ad02e614f826104be0a8c00b80892576106c7a180c7070a0afc1d481910cda02e426886f281730294374822b01ee1b64a5288ef017106a639c8086832303dc2c5848f0916048c27687012512021c4bd87f3081101be3108c82802f0b1403781a9053a098412f82630322005c23382c7135207ca163c2bf0b160b8c37242c583520a7415f858b05c6098c07b8607103e05fc037c1a9053a097c12a830f057e) (ReplayFast.packedGroup 6 0xbc434d846881432aa402386dd01420e6c34792290c92325421e86b71e760ecc486808f2486162c26680210186104417683d70f461e9c22683af051622ec23744cda582105c01585c30a3a28b21d9c3b3073511a64e58a9b09510f162348fea8767272c54d841681430f143068aa9008e0ecc8cd80a0878b2aa436e93ab078a466c55480470736234c2c592290c9220b421e887d11923e021e2caa9008e18341cd89cb0136019413c896f218e2eaa050c0a10dba239c873907d0515028611b828b021e37ec05043b39552183436e80470136019413c806100c60a2c4f2907d076613344d5941309ba0f124b7d229258244cc4b74aa9953609a455488d307351a4e349869b25752aa6a96841707352a7617889e6953700049d545978b2e158a54bc741028d273e4e289ce937f0cac1c1460d875e000430680a300464eac11e460d80020e941d7839b152e121c023864b0c1a26fc8a0864b0b161c4c9fa82f112ba140a4dfc949137e284a54bc001075e0e9439d839b04d2011ca60883f132a439c91488d391a64fd2306c64b0c1a48a254ac8c128bd271685e8a5909b633a211ec23d13892a266278c5909b2315a1a1cc6118be0d0a53bc39715112986029800e93530d141ad8f9e90db2df45bf87dd15151b865308c6a8ccf199c21286e0873f285ca2f439b87360c94436839b073e26a43f98a7505e20bd454682c714ed2a4ea6082c1074929de50f82b12982014483e4a758fe6162c029800f2576287c11592370d3238c41d2826b133926a61cd93f510da0bc453b82f490db26a43248047073e0e6c2c5886d14ea1fcc357860d089921b62c580532576181c50a886c951b1e64718422b83d608aa53bd2d3055a100a53ac9a90c920e6c30386b294c71c640bf4a158e3e232440a49a98002121c4a5c029135113260a18410815f1c5c057439f87360004264894b073e011c696846700020ebc14582da917722ec7d74469964a442a1cfc001090e00a400b83af073e260c23446c782822c121cdc0a3000229d402386c714c60e6a4dfca67137d0e6e27480a908ce28541d7839b05b51b1e53a804701361b1c023809b00ca252e000901b1742456480b8feb1da244b44a5916c8a5714ac4fc4a7584d2028a531c7f70bf2381c71894c114c605fa34ac6990d2a0212533c8d51c25298e0f583a494bf139452f46d782ae1b5a524c5cf0ac128fe39d82c8946f316451984e518ad219e3ad8866946b1ae43f984590eb908be961822e945b466c9cb84cc8c0b18147a84a118d620032507c7f70eb9282e24187d894131fcc0064a078faa2652501c71f132d27de358881489af135c9d549e780a64aea4aec2b112b91ffe948924d0e951e263ff878893cb018c03283b304f24bca307d0830c1e42124ecc0531301239e473839d1741275656b8317152124966688317172d19463288924939f295c67384dd1a1527263a584f2938b2c7c66249bf9292272c04d89810faa549a4ddc53522d126ae549838f170d26a65ca8317198d2686348945e871b0e34610499b8e9613e24cac9cb129226024c7c3171a1524b660a892c902b1fcc40a498b96520f7c5a9404189ca01024c1c28523cd25ee5a68a0309b62d5a4b8c8c9060925be5d58a0f09ca2ea24b4cb95199219c466344598c8e1e7c22c461d8c26187216dd0bf2146194416d495f80ca03dc54b495d84d618ba4adcb4507e2344a4a8c625259125260099266926b1f541c147418a661d02499c93306b20d0478a4933a0b60d1c797492d99e233b43ee8ace924b0a2498e4921928646d4a1b491598a6315c3ee8ab290cf1d64164898c8f9b08240f7450b8b16142a3c8c3f50f21108e2c584228007162c0014571843e15c2124c24917850f6e1ed886687cf0f9c3e643db87ce0f6a03bc2e500ed11b6172846c9223501c4ca490f8c2a263a20cc6250831236e2c588da90ab162c42a490d8d1e4e220d9c0fb036502fe17380be9203121464a45e7812e02442f3457182fa15c244ac3e5112923fe2c5890c80a7005c029432395220e5c5bc41e383c6075c19148fd8086522c04d42b5835e0ad2055c0ab280109b61368ba891d32a445d68ba515ea06745bc438d873a0e320c0c21f0301237ea9386f291bb0d6c1a28fa28d6b01cc80d86b48dc30e74558437f86fe1b84412481b9d2639d2342cc5b156a0e8440d453999e22b3c59e868519ed078629c81e1222d235e14585d491ab0bc41e082f491a71ab417848c39f5e269c84a48bb851242ca16dd0af217e3ae416d8fb0873f0e7c333c42516ed13d627a94df0cce2b5245bc6e112a11a9691786a491670c840d08510915f192c74445218a422b6240dc81b1f62303484c48ada9be2ea215ac58b056a0f4a455c0c100b91d7e3af8ecf173519e64b7867884db09b45d7438d871a2af2454ca871d9d228657983f1173d225e0178e88911b223447483e9187922364748b2a90ff06bc453486599b6333c64f8ac918921db4384886490f7343c5a188bb19e120f63f2910e845b336c59a822d107921e68788fc31c9218ac86b486f9a5e0f7c65848658fca380c905483d966a4c2c64f47fb99b62cd46249341199d0ad615a87fb07a120ee0b0885a905f1af42c04827a2de3fdc89c88271ce5207e013938683ab448c0ea9115093517be2f7881e90532c5c1f88c4c855304dc154481f8b0e)))) (q (q (ReplayFast.packedGroup 6 0x23c0ea84850b16028443a80df114e0ebc0f0894d013e078c13c8f23216a24fa0f1c2e90c190786254837a8143015400c808f03aa121436e80a101be0ebc0f0894d12be135c15682e905ca1ab485a85730c1e421a0f0c019023e04642c588a70952035c021862d06fe1f5495d844712b9028600b801900aa046408f808f03aa121402180530dfe3d0c06480a103b342d44c18b6c8143162c05083ac80ab0064021809b00c201940ea84850dba284c4ca8a9b0d8a0bfc4e882e9075e015413c894d216a2ec485790a3096242aa0eac1d50032048413441d583aa0eac14581d91396006402180e5132a1f2c36581e32abd076600c8043013601940308a13129213a417f82ad05d20b941978279216a2e242cd8b9083ab00640008da5075e01520e8ca7f1a8e136c692412d895200aa065c24301430dd409640558032010c04d806500c6281c1c0401d91fa006600e80a10b1600644808485276e028ca968d3d0a1229840928d2303a204a200cc0a100aa049408e801d008a19cc0658019003a011469681a700a900660658055003a000404781d502fe155c47a81a7003a028402a8125023a162c022809f087e00ac15d801883ab015404780a10196049408e858b003a01141d2843f06ea069e0378a1e8197028402a8125023a007402283af05161a6c0b8813f027a369a02ac01d008a37944ca853300de0ebc34c401d8142015424280cb0876185c325801d02fe069a00ec0a1276e298403184851a7a54b400e80a3008e34b448083af05e60e92065c0a100aa032c31d81a78516225a065c0a100aa240424280a3276e2984691812500c2018c69e952d003a011c69683af074a043c39d82f31e42237c38986f903b21592054c1d5093615140f040958f2e03344254055812a02a402a81a706b24ab405084f1003a4fd414483a50196287c487907d268e259c69143598fee1fd43904289a7ea069c05480a1012a13c40008289058e0a2c4c985911e46260c1e1815d151d0b1e3fb8bea851302842788d3d003a04941c283af0eb21d6c2cb8d2305e2299c1eb869507660b1c35a8382834f025412d817f034d096e1d783a50fee06e639d875c8197032c0dc825b0f2e348a12dc25524c219640dc92d5015a348a0dcc25524c2196496a92610196184c3124095812a06e42a3805501520e9491b907d143e498406586130c3e1a8204ac0010a8e1d240dc80a900aa0a2439d80a1024a047400b840b06b241f433d81791306003c18187d7055a1c9c70980950bba3ec412d842486b302a402a8547037200043a4828908160d640ae89d486b30e1405480550a8e06e400087491eda0a24205858b0142049426880730a9e1b8469e892504b60d64a9e859714ce217a370c38509da24b22a7c01714ea1f5c18b8c16881700047b6873b0dfa028408e801709a201cc370854f20fa19ec4c1830316b621b45bf8b8315160ab420593530eda2dd22a7c0011eda0e142688073122906e60dc8547074a05fa0dcc54702fe0e1402a80011eda02842688073037224522a3c0550a8e0eac0d3828b0b2200bc73e92ae8a8f028402a800109a201cc7b683af13060a2c43685911e463ec42ee852d255d06e60a383730e82406c5d141a7875e0a2c2c890c32132151c79140558f06069c34d80a90fee4ab42de80a109e234f4a96801d024a4fac08e800100aa1c6c389854f11ea18344b886e50372032a02ac7f70ace530479280548f0702a434d80a1034e13c439d87f7003a04743b2875d08d31c4c38d8971119209ac2b18302834f069c2348533071a1642375c801028d11a634d8469015202840d3811d0e261c6c2c58533002e25c4464830312ba16444c18a7716b511a605080010152047434d81a7024a05e4375952d1eda26c423484f28dd7049408e81790b160254047817f20fa00ac488858b057709ac15d898c8daf3c747c943c398960c5c5bb41d987860764201446f989a30e455d8b1688d311a426741a7834e34f4a968001074a3db434d80a10152047427986cb08dd158e34a898c88df13cc23784cf010a11a20d3c0a9012a023c2c580a1023a04941d2869b0e763c840d393f500de1c9a0d3c021026e069c2b1469b875e14cc34cc28b0b2300044c98698888f0a2c017421796c22fe43388bf68153000434d80a90e921642054c69b042e02a4274828b088e0574791469b8146085c2998467015213a41cb8699a17e3ec43499098842f085c1d787490002164605484e9088e0574144cf391d1a3d147b18ef322da0a24a0e4217875e000410b858b14260e94037808509262634433869905e1124e1358492842f0ebc4a494c10ad6159c2c887f70b7a3c9410b85308b2302844a489cb00020e947b6859113350d2e7768fe906963e72349c0170512269a339c09f02e118ee457817e8c4b1e64392460d92be41a22cbc6470eb628fc9a3945f0bfa1c7c3cb82c10c6a13ca179c125023a1cec46f82f30fcd0e7654c839d16b50bce9c5833507920bca2c8c5670ad647ac2c88e82834f2094402805d034e175a2cac69d18a5133648184a9829218ea250c9690ce62eac3378bac88df1d2c97d85950b2d11a68f585670c4a128429843b38dd60f1c54684030f0617049f4439b84521b5a050c39b01420ecc23480c3153911a61cd8aa907661a4c36e93ab09510ece1cd80a1155225244e5804713b2) (q (ReplayFast.packedGroup 6 0x4e62291d0510a461f246fe463b94620c6c625403b86d21a6431d8fc71eea3eec70b9253292200ea31dcdeb0c4a18ea36bc4eb022d124e43383a50cbe124a15dc9510d420aec62146b5924e44bc9444101899e03f607e81008d4b269c88546a19c164634663463ba322269c42790d1201224ec721432986523f4215dc2bb038a151a1a0c341164a18ea207c7cb081d0fcea0b83f28d370fa459946999d3a269c75f43378f920cda34ac4d913f91a3e29492590dd23c4233ec0cd132d19d60f183a88a8f151c4b24659a3120aea261c1df03a6017222bc011284d093e27c824f08ae115426182748c9f070c212464593fe0f74521453ba21a455429d91608c7b334418d8a468a83455c8ae8541221516762ce90ee8c773eec829834921a515a62c586b10ad1183e30787051a620c6c536462d904a0e0a2b4c7b10fa215a2312d1770c8618e4893460f9a660c6c537460d9f962c94869458784ee161c301460984323fd2301c74d0be33f144d390ce89af135c42445a998da16a463345dd87d60f6465a44d78bba150426b45dd9376447a2e9c5a70b6631d22dacc550b4e315a1bdc37b07d60f6465c459da1ea1504866450d8f9214322cbc8211372165a2cdcc570b6a2c622cbc3cf079a1bd4434459189ca350a2c4c5ad14e60c6c69f4575835a16722a2ccf306362942291c1f7249e07121adc5450a450d061a0835b164a418a2b8c2c9268d00ee8bb803a8aaf191c35788f70191153e2b38801026109fe7fe827f223d151e4d4896a8a8b23747ff834120f50d162a28547068a19d22a3d07906823ff22a2d0f520ae0d247e1453792f6280426e8b4a8a1b1f3c3ea81c289b712a419944d78a6e444a25fc68f097e22aa263c74102610b4e186862e85770b4c15d44b1986631bc55b8b1d0e6615c2257d4c10bd604c2169c2d31fe20d7477744a5a69a432c7e082bb1819126e62d8bc9177a20e454c449596ea0f74577435797362e345cf8abb15e50cfe3bc85a2867b22843af42cd859a0d5c19f8f0a859b3ccc19e905c822720dc3d74111859a04440898de8817702ec24a42d985b21f4a15ecc311876314c62a82bd18b9125e00b864486b30d6441440c5842a03120e0c1c10949001e0b381cf000e00aa242c7150e3a18ba23dc5670aee10aa1d5c0e101b222da10dc21b01c90b1e5638c810c423322160c41b0bad0a9e0b38726842f18f43528428841b0a9c8c841bda1322c947d84079858201e43fb817f058e11ec10680170f120eac0de92ac841b121403c8017042e1fdc16392370eca1e2439c83ab128a08344c99204842f005c37f8216890b01e4242848e88f701e423d848589e2284a23dc07901da284a23cca0d06362e7223bc7f50f5617e223ac9a721010fc61f883c2842f38f485f909908f2085a234c03107010c1e3658306889721742258e7508ea395a225c47b08ee446a223ce1b08e63f82183c103060d10ae2b3856b0aea28aa212c087061a1d1a205c4b50a7901d603a848c880f027c8bf439586b6421a03cc0790583005c37f93d916c501e603c84670e92102c0bf907d246e005c1ca802f217e38f47d886390c122a9442890a3237219f424b864f200a249c16086fd16d62d6c4c48b7111720fac6f98b672112216ca6f8b690e26169460d84071309102e00b839527b106f63258559086901e603c80170dfe4f642124079881601e400b93d916c101e62058749002e00bc71e8fb1217e306403c84790066182455281052132215c85186e723c2208c85581bd1d7110965b78b6122be42fa205c01707290fc62578fc306a23ff20dbc1b71f550f0e7d8908906b6430a1cec4a906690e561ce839514ed0ece0bf8446875701e471e437f8c6a131a1bdcc3d07be31e21bac3d907d632ba146c28d0dae0d1c1af902086b30fac1f48b3885e750346508c4c85a70d6c4fa42bb8c063f02144c87b15a909de4c583f107ba32d2126c277049907460e8828914f61374690428989b21394532426990de09a42a44279a2220d2482f415f82be0574541411f823e2c641f88c5c84d3136452f41e39406195c40a41d98d5e27da0eac4a910d504c62f8850c823f0fa4225411992663f1a065c8c9050d03263cf879705ad0286a2f87f90591023e10787cc803302840478019003a028c97f80431a5a069a050c01d0032023c8f083af00320074051944d024200bc4778e08811f00740518019247e019c090894a80ab06d42d1401d80aa007400c8119023e023c05080430b16026c06b82d30e761bca04dc053143d018e0d78130803b015400e907d0032010c4ca401d874a00644e5804301ca015404d8063003a01844a480a10e760e0c06493111c25032602a8019008653044ca40a18032010c032809b023e046412180a1114e037c02a8dfb0242032483e923702f208ac4af89270fe64eac15682e905ca1ab428f939f071a42d42b98319211503261d2806505860064021809b048602844538055023e046409b84a9013e035c06f8dfb02420dd42c48805035e4bec03a84870d860324065830326a2174c8a082e511de192c2b9883f028e10aa065c4691e421594718939e8193121c03794c10c964502050c0190086019404d811f0232048402987df1e86000400b8055090e032405081790f120762050c0190086019404d81210232047c06583a480ab006402a8119023e) (ReplayFast.packedGroup 6 0x112a356ca7d075119e618084c30c321f5440f45ff841617fa314c31b169e0f74659400783b6001a304c60909ad180e4cf856a8b3b0ba4834459b85ae0ea22c3c2e906011226244845b0c31095e609837304ad15a65778b7f170621cc5ba452390aa1bdc26145138b363142261c5e105fd11be5348a7b0b5a29ca143c25500d90726143856881731fdca60875d1c620c1439c80b882233614182403b8df218a434c811105d600ec1ab803b03920a7c12d41c98076096c237825f02220b9c94884f70076072453583a883930444173929109ee1be401d83a9080653040e48e2a88df0444173803b04c2097c94883a90e1a122a1a0cadf063627ba088c46f0682044414f4493846a4fac40785cb0a451206299816f26990446088846f8df210a63148698875b3f0c60690cc86af08dca5b411182220d0612d803a82231be431486990076097c1d481110fee1d74a6090a70bfa1ce436b820b25ba0b3c1a28c42822300ec12f83a90df20442161c1310c7504463fb875d29821ce4161811125224aec19ec30309ee082c715411184be098417482ad05ee0b3c179833d0b7a2114a6e84f70222291219ec33d02de130c09e818c867b4d340988c4485871b5c247403fa2ee00fc161431984da0b0c7e9911f205e0b8488342c3934e10a47f391bf1f1909b677989a71e71093e9ba8a1f09ed08b635691fc82734a44040874a817b1b2c16b404f948a0c6c663403b809e0e1412282e705d204e4127846f045a0d0409584d100760ab40b080bd067900ee0278139045a093c1a082ad05ce0ba415f869128be04ac276824508de14cc268881304da304c0d3816100760eb2136c48b0a660a9494592a325120b0c0b085151456180c18c831704d90d063588691048a0aee40c83ae849f013c1568139055608b4174812b09a20b9c152824f05760d5c0b080bc849f013c156813905561a4417382bf049e517c2ed8586849f013c245822d0d220914358871a845b013c09c824f0b3a0d04116446fa9021204a2b422d85d204ac26882a5070a0aac07b82ad045a0b9c156829f04be0a941d4846f0846153c9c08344868304e402782e9025613b4356824f0d22517c4a8859d0a660a7c137881329020b9c15f82ab055a098412f83a902c2513c2458e3109261c049748a2b0c062a1c7a783411916144c654458782de05849a685868b3b013c1738139049e1a44a2f82bf070a0aac15685db0b0e19e42ce432d848a098c17c87fc849f013c14f82f90d620a7c348824504be098c19641398272013c17382ad05761a4412742bb83ca013c34882450d622852127c4fd28be0aea09cc48f009e04e4a1d848a82730c54027829f0916197c12781390d220b9c12282ad04be0ea44c6895106620d1432c42a782d20a9a127c04f053e04e434882e71cca0e8c156824e8e670c6c4f5424f89162544a2f84f9289e38c422a824f1e2214a426b8544849f122c12786fb82621962127c24f03be176a09cc139091d1b9626191ee827313e49ba804f048a1ac434881388cb3316418d8a328c9f091417b8261055e04b223cc0e100550d66064864e809f013c1ac80df0cb20a7c60986fb08f1196602783590dca037c175858b0d321ccc3a384fd0cb11d1e06f80b103d2050c0b384d70c791b96027835901be1d1c372829f182611e23a3c0df0e6721342474659a522196431d435986b20a7c6098b950df71bec2474359809e0bac2c586f90d32254439983590e8e1d3234cc95113e21a641cf474d98864d340988cbf0d8e52aa3a3c08302de27040a192910c0e4aeca31945f0fa24e7c2b047338b16123c245928b109a13b4091811b114e4a2409b88f112e91c7604189c1027a04fc17146f98e3a1b9437c471d8d5e1ac42c5848b0dca0a7c38dc1e3075d1bee948906909f11be614f8c1317291b9635786b10b1604e650a81388b270dcc09844fba9be31a2035d2911e1a215403582fe874f265c41b86fa8617173c4d6426b8422082c0f7410b92c21b92027c10b074e013c13581e5073e5304181820b05564a4415f830a892727c48a884f28217013c176826b03ba0e9c1fb83d7070a4a44a5b869f09f2123c4328cbf19962b1c0858c4284d70e9c0f282ed009e05bc1eb838508060e7ca6092df04720e7c2ed92910dba3e0424792c70ff6462445441e58272028614f83ae809f0e9c027826b014239941768629057e27c4433856b2982079494894b706171b747c0848f2312132a050c26b009e0bb41d3862901420e8c20189f110ce164c37c40a184d6013c14f82ed074e0ea41b983770806106c0508aaa84d709ac38e804f04d60bb41d3862908060e8c14f806f04c60c0c43382111c620f544a891a284d73994027c04f0e660eba027c71b009e0e941d78493055601bc948826b0dd20c0c27d869d0615124e1d783a506e60bb41d3862909251c6e17683a70c520ebc38d873380de0c02240c16702d2120238dc71b0e3b059c0b486e88e37270c249c40300de0c0c24982110de91bfe48e88010acd1be62b38e3125b51bd671883d489f711e427d91891cd91ba603785e106051b9e22b8171104a05041c146e590aa0bfc10a89bf0bc11b8635786b1142a0eba1d3c2ed0f461e743d386af0d621b841d3829f048611341d443a7874e530403446e185da0a843d3879d0f460ebca6081ea8dbb52dc426469990ce))) (q (ReplayFast.packedGroup 6 0x9bc23382bf045a060c4bc8741063209b44bb803f1fa5056e01d800100ce09e4345945f13c218c417d82e702b6006404b82990faa162c1d480c512f21b1c116415b890e006404b829904de1f542b8858b08ce0afca7394cd09d60bfc07d81c9042a1d541d489790e820c64136834102b6389a17dc067090e00ec13c857105da533400c809701220a643ea858b0bee0abc085c2fb02150af6264856084f300ec13c82e70e8e006213fc301060a0ba413542798076006413f803b04f200044a889f10b160a641d182bd0ae20c044a886fb055a0cc215ec867015909fe01d801904fe0b9c3a3427f8076006414c8301007615c42c5804500320244000806704f20a644a883a3234609fc4b6848705d21a4421f945f1c620f449ba84f92996283c94a8739068a0af4713427f84de15c423382bf138205bc20882ed0a6604fc348945f1c620f440b0827e84f300ec00c8299078a00044a8939906b200ec00c80970532019c243857108ce0ea47b6844d04f225449cc856b26ea0c0448882ad29961b1c0b08131198509e64a89399057e14b413c444d8ace27e47138301055a177430790f486b300044a8939906b110fe0488571089a1d3c8cc82350fb10d6601d80190532161c01d843f06b111362b782ec887f006404b809102821c9a1acc03b00320a641ac83c585ce0c021acc03b00320a641378067000225442b8848708ce0afc9ba84f904f214cc249811f04ff43344d38fc284f325f41a2827e80fb09e47e7406780fa00ec0338358867f06d419f40678076006414c807d0d160004a2f94c100ce1ab4116c0970bce078e15784c2839308b4280406780fa00ec0338bf28317019c2418dd280fb00ec00c8299143e01f205cc18b087d01f601d800100320a6403e806713e24dd4230407d800210a401d801900fa0a640e4800103c6119c15f80b926ea0c0418282ad139e0b9c174826b02c212920f1c00113e201f401d8019012e0a640f189110d3a04420f1c03b0032025c14c941922ce23c4088407d8076078c1d4807d00d60ab436d904883df1a947f540078b16270406c800683c7000401d80190532025c48883a914fa27c408841c98076120c00c8299049d028e24184fc8003078c0e4800108ce1ac401d83590052028c0f7871f09e6162c31a40a38076049405143598d963382117c3a9237a25e20f1c75f039300ec00c82990002119c2c586af0d62078c3fa81c90fa208bc0148067061a118c3ca8674845f119ca8841c9800200ec00c829903c61fd42c586af0d62076406481c908ce17fc01441e38b16119c35786b109fa382c014806703c60274022867908ce117411787970f3e1f6c1ac422f8ad615048ac8cf30cde33d20f7c7f3132253020d8c23b03dd00062c580010fe61abc358844d0f2e0142085c6f30751028e00c87d50789000608580a3000206c43e587d50d5e1ac401d858b0d9608bc11b8019078b03dc2c582990126023483483a9055e1bca117c4f7226617e43008f3b0f4a0824105822f0c7a0f1404e801b0dca14aa1e2c013008a14aa0d8c10b014600ec00c86cb09e60afc137823d0789042e01d86b100320a6404b81b105d2042a0d8c03b0e9a000424380a30032025c14c858b0d62232429181b105ce042a0d8c091012e162c3e887cb05da0bec15785e7036223dc53841b189d61ac446487d103621b2495c87cb0b3617f43d8820704121bbc74b89628b371f5435887a50bee2cc44a783a68217042c1d44523812e148c37b845f855e179a064c6af0d621e742cd40a38146000401d858b08be1fd400c829901920ea2051c0a30ebf00ec571801881471d3435084fd00760afc051826f07891d36000803b003215c4243870d89f2195e14c93748bff1fd42fc845d8b1611722b8c0990031117e35786b10f3a1e8c2cd445b85320062000c03b0d5e1ac4000829908be116c33c87f50b16117412785ff0609116e3fa800100ce1abc3588097090617e42c5857108b6195a2b8c4830d5e1ac49ba857088bf00ec00082990e1a19e450f845e8cf34dd4670445f8d42117c01d800104de0afc1e246578cae19e23a3c29906011c3601d80010132117c14c826f0e19116e3ea8d45055e116c5f9470d857e4dd44e783c48ae31e6c3d081c3061a238a22fc03b00020a64033848309fa374c50f445d8f361e840e1830d287100ee01d845e83cb1fd495641a9838a31fa01dc1a903ca0bac173803b08ce1be20f2c1e5035200ec233870d02461d344f8874709de15c422e82fc8ae31fdc39c85fd0ae21d723a6c1a90e1a048c2c581e50d621abc3a387f3154e11323a3c70d05d200ec233871ba52213ca386c70d05da162c0f286b10d222852386c1a9290200ec15586e10e351be607b929129b91b8696f82ad261d06a601d86e10352119c173806b1b211b860d482e70076119c37c46d78ac2180c29841c988ce1c32064c6af0d6200c406481c880d74a4403541a98352117e225803a83531b5c0d486e10b161a6412d40ff9d5e03fc081845e8dc3162c37041a98dae1d1c01d84670e1a254427b929126ea1b2c08182e9055a097c46d9295242221141d487f703511d1e01d84670dae1c3427b9291055a1c6e0b088ea8e1b162c35886af0fea13dc9ba86cb0206098c46d88370fb61ec40e185bf10891be694884f680d701ac78686131ee51b5e01d846709fa) (q (ReplayFast.packedGroup 6 0xc241a883551f8106fe18483951f5d02ae0e2832a805300a400183f109d100c623a8faa8053000c51180310472000c0148f95037e02ac9488103055a05ca055c4f9139e02aa0dfc9c112124e8a014c031146e316c5578003005206dc17482ad1e46422475c82c3111a06fc41c8b12836f0afc176929128c613e48548f1f1f5e408c17090b680532abc0db853304de000c4e082ed055a4e04014878521863ae48278fb100720fcca2342cd86a60d341aa8f32836f2abc001816f000e0b3a018c031003a00c4179800305220a2c00184e915ea0fa40db42b38cba316c166880a8063000c5118031067e000c4a8834100520acc513434186660cc4a448908867f000c15142f3806227044a8802905da0ab40e2402980063e541768c5b00521972159cf9505660bca195cf9505e7058432e8c5a80c3018452d403180620cac179433da18642241ae8f228657000c1e143198c521912179c4e90062000c358858b059e4824085820b0d923a1a167c16f1c4e430c79182970a7e0ab42cb90b885871ccc55c429782de4224791857306361a02018c0030d621abc2c58aaf051600c49af825f055e0a6c1c0809710490a3678f90b71f5e114c84a417389520cba003c00702e6450c779427f92020a7a12ec649100e0c2a116cf2d1f8a0d7c87c41d994f222f2034cfeb22ba18148a940079e5617b47e1400384ba01d400081d905ce000c11692910c92278419e400380ea0004324822d04ba1fdc00385fd041627c44a88002800f01d412e87f7000208b470e8a3f0d1a19244f0922908ce076417382eb0e92001c2c5869f070a4a44487830300d20b2412a829904c2084413787290e02169415f827f07ee0b3c32c917d051a24bc2ec8d6f154a015c3f1834b021a2fbc4a1426784ce28ea13fc3d708064c7c18f88010b4609b4694920b107a227c3b5888906da3222136ca5d0636344a133c31b18f5097600081d905ce08b4426826724520972133c22d0002001c0ec82e7109a48a417382bf0995097648589ce84b71abc324858b102d08be289834321c507660008649045e1acc34889e103b2001c176804b049f3d0c18180cf01c908be0ec8075041f1fcc71887b083b3083c0008075000e192411689e10d6625443468691045e1fdc51f83a503b24d44025854d1c561c2c103824e845f0004324822d0d661a44346895113e248a403a800705da4d44025854d045e29e40eb824f00021924359869112a2001c2c584e90412164c42a424f87460cc446d865b0dd108be2c58999067e175a116c0010c9201d42c586af102d083e000807503b24d44174804b109a172ca4486e883b3000403a858b0c9253040ec86b30d220bb2104c6b313e225444878fb7000500fe01f84fc83df00840a7851d095503f607e863510c507263218636829b13fc35540cb9b661a0477f8e0504ba3d1203ac3af00ea001c2c580010c920ea412f829f121e325411686b30062060c1c1814d0656032c2b2410b8fea20dc5384075875e0004324843d008e3992003c0010216001c03a83af074a1cec7908167009a192435986910dd104062c5847f020213e203ac1c9000e0064000810b0aaa01342c594c103b2096c1d2816b237a08e439d813d07060134914864908721acc4e080750d221b720e4c007075d042e16e80008193388c73c408b84c21c9a033c08b08dd018618d8d10807f11fc3ec4007800e0b9c000804d0c9210f42c5803f0d662544487951f0746019c8d1806080cf059c374406182d6100c09f931e807f1abc3d183fd103203240b591bd076a2322003c0010c92001c359858b009a10f4348890f00770bb44e081670161001e2c58001009a192421e86af10323a44207857f075200fc00381411221001e19b858b070600ec1078209042a001c0fa80a6807f0ea48ca8267066e0e9a01dc40f066e19841d3401b8b162544a18837f139d00060008019007500060008429003500a615681608037042c01d803f0532006c173906905fe01849c7821506021f5403381c907ee530401483a912f247cc2c187410ace18f20e4c10b00ce00a401d829900360b9c18087d105fe0844000840307aa042c01f906900c24e3c10a820b0f961f549ba8067057e180413791890b061d040f7410b807600fc14c801b05ce0724180401b80760a6401f801b00860ba4261906905f5006e01d8299007e019c00082bf05da0ab400d822f25a6093ca60810a849f003c9c7827e821709bc01482f3021508be14c824f0126287c1db87d502c21b8ca60826f045e4d3413690f51f860d7c1d6424f849e0a5c1d1816105f61b8c19782c2852f09bc0b086e30215093e284938e8217183431d83190e0a292c18d8cdc803700ec14c93750b1600fc127829709ee5304009801b024a042a18cca4d0636337a17dc01311990a5e36581c909ee09e6157881c84ef189414b41c9a0d2544201fc279007e000401d857100ce00641378299012e08b401086cb0d16517c4a887d10f961f542c58467057e121c301875509f21a3c2fe92a509ae082c17f82e7055a09dc8668b251f8500fe00082790d16517ca60803e82b74dd40e4410b80421f5408582ec807f00ec00c829904f21a2c0338487097a056c01f857126ea08b4a659488807f09e434580010076006414c8067090e12f40ad82e913c218c4a2f87d507523db404b858b0dce) (ReplayFast.packedGroup 6 0x3874460800280cf0b042014047821a209a020c5db03de4e7a01dc7a7000500c68d78002805b162c1a5864700761abc3cb879f005a014418a80670e461f6c01883b5087a0be4023829a8063162c016834b0c8e00ec35787970f3e014418a823900ce1c8c3ed86cb0dda09bc3d282bf08ce00c40b792b909f2273c02088c28063162c016834b0c8e00ec35787970f3e014418a823900ce1c8c377925b0dda09bc3d282bf014a025c1ac84670a0e00c2052c58b005a0d2c323803b0d5e1e5c3cf8051062a08e403387230c3e1f6c36586ef24b607e414d82f905da0a5c95c80d901c213e42444031863200c2033c6af07861212028c99d12ae0942020c4f9139e0102016c03b069600048d787970d5e01443d2864708ce162c03383a906d2155c12f9351087a09fc9d481f7005a011c06540678f2e1abc02883ae80ab255c33d4041a162425429a90ac807708241ca834b0c8e1bf42c58a23078a00ec21092290d120e9c1e182a3053a48dc83e890b0122025c02a8727093a0ad48538103015a4d4437782ed05ee04cc0a8809f043a064c8778067014a461c020833f03a1064e1bd819300ce02948c383350bb9064e134837a826707dc0b08341032608ba081c42305ee108c38986e90abe084410a92370c8100ee10483c5072a0a8c04b829d07860d2c323858b12a227841cf803b11b6077c099820b042a040c176869d11c6086ca65824e8077191c4a8839f03be00ea0c9c33b03261124020420986960e7c1a5864704121564217855f12a227c44f081df049e0bb2104c019078a162c1a586470e2627c4359820903be28fc94887f727e50f1654a834a8787098c14e43b5a6a20bb21d6cad7063627b21d3c90105450e56214834a84d31fc48ab854b04d10dfe12a82f925a90d763b6876b194d0d6604881f7114a25b406c814f0bcd0d4e0b090ee86a314342c042898bde0a22086ce73021a3b5a0dfc9e3037e316a1a7c97d21210d3622b9419105d0d2e00e800302fd0d1e62b8c510b6631721a1c9570ec90cee7e290590676422a1a0d0e31e523f0482a83470a250cfe19a8588806f00dc7a8433d8e2a1e5c3cf867c866b169c2d98590814b02942e98c790b5a31ca198cfb3164a426a195c6af0f42284207ac0f5108d0c269d182c2849b18e412642f38fea29c2031c58b12e1009e013806285c3091c36741df848a16ea068c7c701a1076e2d886cc8013081c00441d38fe619aa052c5a918d101062a48041014906de16191a31f2903c6078895514521374607419392f614dc272897b0d2a14da0b4c62b1c95059e182841f04223bd20a4c16902ce00aa069c0d3180d0506029841e805304e48a487fe803b00a4509801d00520b7205cd1a30689007605c801d028212641a24141803a02e40a0829f232a0d120a0cf9509320a8a094c48f091613e426084550849040619983310292494207ec7f50b7e146a073c017178902e6014800705b902ce2da8c50803b00a435c8129003a076c0248ee902e248244ee8193264e0714a8381e9081e162c0598649020203f44e7854705b902ce32c8129003a012401489dd0d72064ca839327038a3e540ed80491dd205c407380b30b8e211c2c583a9017214c4524401d8052050400e83af00f105060948029028204c416e41419dd2277435c8333066a4c9c0c98097054104a60148a130052050409482dd0d720cdc8288f950752097c1c141418252466401486b9036e27740e293272736284c01489dd234605040e286b9081e074c02282a083a7077c0e982dd802e28620efc0c3118e13120e9c1d314160a820e9c863139e06fca558910825300a435c81b70b16074c0ef85cf08ae284c0948017068a2862094c9dd0282468c09482a0859f097c6e441b7836e0ea40db80290d7207dc2e68a13058628dc0148017093506de0db83af005209ac140c25f092d086612f82fe836f00a45118a12826717844648302816344347f6853b134d00a6001821912a200a40db80b1026608d414084e9059e0ba402480d9039e4a4420b82dd145e15d43e3880f28310b7611a85fd0f96461415382dd24da135c71342cf85da466415182af013e179a140c23503d2172c176845709d20a0404f82f7053904ce01480b1047206dc10c8a370266099c16782e9252213e485b90870f1a42c2167c4e912a227c42c582ed23320a8c157850b0122179c48281671eba389a099c029026602c40db81e903be171417684e905460a7417b823a826702c451b8029047206dc10c84e904ce04cc16790b1218a13e438186cb26ea389c13082a6859f07a42e882ed0546059c22f40b1836e08644a880291f2a07140a091a3055a02c2140c5e7054502c61768a7901621f3c1d541b7843225444f88029058608e40db823505020ba40708267059e41fc12742cf8b96389c146c70321850a068fd8235058607dc13593bd0b96142c29782811c4d06de1618951057e119c2c58a3709d2288c0db82e90d220ab415782a303ee09ac04783310122179c04b8e1d053a25b40a7828d05f2413450542cd98ba0f7c61d42c3867a0b3416186f11dcd0b0e1a8834f1df508660018659043200a449e93a314460c5210cc0290432173420789ad05d203841274219805208e435883f1146e06dc17481f7061609ac3d084e911b6389c857923109f21b2c10c42398516288c55741bf837e))))) (q (q (q (ReplayFast.packedGroup 6 0x90c27680e3036a01c432f8465083a10241878e64836b038c1eb800b0246046c14f824309a20e14245804b2a120b8c25a8a1d075238c4a6092bb1e864e0c10e802b03da04dc74c8565020a051c2be834704920a5a071c4ed0016048c08d829f0486037406b80e300e2197c23281bd0d7a04dc502897481c7002c1eb80e305ca0a02071c00b01ba037c15f8467053e090c268826f070a0ea48ca8a1d04ca0b8c0da8105028e3d3c071829680170d5c005829f05ea5204a2b88131cca0ae471880e900720adc33492fd0e724ba4515827e85730a7c17a80171cca5204a2b881309da38c4074803904c2098c15b847f08ca10ac2408bfe856f041415ac00710f1038e2be88bf2a061b4447980572275002e14f800b232a038c07b93bb07fe0f04140d4c12575038e14f919505e20aac46a8403289e1fcc071819a8017204ca40829f050239941d180f7296e09849dd8401046e0ffc2b687f3078e0ae415b82f9065a021c326873900161954216819109e50a0615582811cca0ac6178829f01ee0ac415684030fe60cb432a8f250c9a10b40c894dc852f3b3c63b42958bae209a140c2ab05e20a7c1408e6507462c1c1ab826105620ab4201832d00170f5c121800b08fe03fc146c739107d002e409948109a20e1414a800b09e604e43ba8e991dee051c2d2828c852b13442188e311dee00ac74c814f0b4a13fc0a3828d89f63b3c25842818c9a0bc414f82431cca098c15882ad05f21ff4201427f954243ba134c4ed22a1099e11994b684a31bd41d44239947231da117c4ed09161874232422d8f961f443d7421d878205ca0e4c10508a20b640e48fc8843719b45e0421591920212105c30d08c5044e2c5864d022507ce65e8ba1115907be3d2832a83bf1a6c62141dd8cde1d4a0e4ce4f21f618ac86e41bd848601c40154169a1b243dc0b48fc483273f048728e470c5643520c8c0ff0271059e1e4817280730f9c01c414598ba064462b41419ce238641a48e34807300e41e54111893e03a2086cf210f921f3c990855d0f5d040e17e877a81e352042b640d18422133201dc03b0255032614a881a812f032406880971ff1034622383491c6e11cc8324097869241d201dc4d3024d00c671881d2803700ec0868031053200342c58053028a006c04b87390eb6050406881bc812f006c323810d00620a6401d800d00a60514202879f0eae077a00dc00d00a6005c01d810d0062025c14c858b0206006c1d187390eba4dd418289110fee03c410a869d11e2104c1a68801119d006e08680310206005c01d8097001a007400d8111090e07bc22a8a2501e2248c99f860a822300c401d84831345040e00682dc81fb008428c882e81973db40f9403b801a043401882990076014c30e81108123128c2e3401b821a00c400d8299001a00743d580cb07f6050201dc487001a006c01d80910eb21162054cc69156a1f746324091821a00c414c8091012e006c01d83a302061c7c0068167257205bc07e9227015103f607e852910e1059e018870d0219040e38f87f3001a162c79087190faa02e40b392270ac215ac30186d7099206342e381dd097e557a01dc1c9001a040c0e4801b001a00ec16e8a2503262a5a104c16f002e001c5e141c98036043400681c92412082c14083a881970af406541c9803600c40868299001a0824323879f0f2e0722104c00d0062006c241801d019600ec2b084c907f61ffc27c41df83be0c02081c647020507be23b86b883a3097c9ba40318062123a0e4c3a90b16014c16b8691060104ce1a291a3000d02e636385ea80730fb41f74031801a006c05c86470062040c3cb879f001a1d640de4031803602e4323800d0e3200c490483a90d6e10cc10581330a1d00c600d80b9001a00e438c87970f3e00c20dec053010d04ce1bb84588173006c086800d02660e8c3f9883f2982122c39c80b9037a289430480a8837b20fc19b87390e6e1c7c36b829f0976186405f92b08173006c3d58133021a20fc39c871f0746003416e81bd144a02e426341bd8f5602e42a740a9944a0b7437580a88327014c51282dd09ae050c29683790f460d12099ce65021900c60068030825308b4628410d80320ebc08681290e3e1e5c3ac875b0c8e162c24582c905a504a6006844f021a191c39283af021a00342c58f5310cd04361d7801b0fe61412081c9dd0e45032e2b5803b8f56007201cc64709f210cc22c8377060d00de3a1825080632774094401b8d7200362c5802d00361e9c35786b10f4600ec006802d003600ec3d187ab062a0b9c01883a70bf24a444e781028063119c15f802d062a09bc00d803b0195006e0168315007204349d38133006248a40bf82a3012e1274853864904de0bac15f8467235e006c01b82da826700e418a83a7021b162c34c800280730c54000826f057e00e4056c659072e0eb201cc467037900c654a802d062a0294056922904de0bac01882391d723ec485581c9218500c60168315014a02b49d3803105d642bc8ae8feb06aa00e2081c239215d00e62338ed11fd644b401c89e30ca24562056c0a504720afc23380a5062a09bc0de4031815a00c418a83a708ce0afc18a826f019708e40de403180620002056c0a5152a02b4065823921863ec41af8f228197389c1338239051902b618a80a5074e2a5418a8659028e288c37f40a58002) (ReplayFast.packedGroup 6 0x1f62b884f280cf0124559404d8ae208f2024c38f072e30c201cc7e50f2500d63e587b28063006c9c7402789aa13f2011cb99172e16bc5794009804604ac0058e650012008ca52804911f603ac17482808047002c2c5802704ce399400588fb0012008c2c58027074600c44ee91a300621ae4a408ef51b620222018c00100520bb4348825b0d65009e08d81230e3a073c04f840b053d008e005802304ce002c0048e650046032c30e83ff074627748d180270d721e8c792850909a20e14a5b8237045e118c00b8102804f274c02686490d22009c0b5402383ce1c72004c02300125292011c0091cca002c03f812b02de00c408680310092020c09f91bd018e123c01180350b4a019c2258161198a310c47c87f11596073459b403582de180c041403191f6012407582bf0106050c8de816f091e008c29983a304de0414172806b1b2200e43c287f30caa310c36184a7047a01f405881410d2600c401a94ff1f12085a01cc8fb009203ac041813f237a00e203fc00902563994004800b02de008c2ad8e311d322694026816b027e167c55091bd11f60e8c075803907a20d4a01cc2e501cd002601c8267007208cc00580490236002406a809f0b1600ac25a829e8073002c73280b700fe02e438e80e902de0444718803901c613b4076855110260a7c502811681db002c73280b700fe02e4074816f022238c401c80e309da1584233853304de005c14f85f1022e145455040e38b1614240b78105134a01342ad847f237a092c55080e281d305bc718810d007203a4475845121e503a62c5850902de04144d2804d0ab610e40b591bd0496184c34e8aa108c6038e1ad81688173002c73283a3016e01fc0b7871d0a1210241ff87f30eee3c943d686550ab6530441f80b90e6e09a4279820b0276020407840b780161c7417a800b0e3a399400582b102dd01fe38e835680cf3bd48a485d68083312458b818f188d002e005812b0082002ca5240418016010473283a3016e019c9d78be301c6123c07687f308fa0a7c131811313ba0ccc0988ef507b64dbc03f40e397c60a7c2c5804b11da012c1319383045a277428540b79cca0e8c05b846d050102de020806707fe002c05b804b091e112c0a3821a816f542407580b71efd019e020829f0486019c7328e310fe61c7c33e80e880cf0b94044404181c6019c020800b053e12b48ca94c100721ae408088f90896123c2b389f919a1038e14f8041232a002c01194c100ce0e1496f92bb02c20ba447c8007028a20ec63b40678812010414f91950806530496f40418082019c005813105420ea4a6080e30203012c9c1404180ce002c97a80d7053e11f436c82a102620ea40118e31028a0f440b090ef0082038e225848f188501062ed80410a9a038c246404187a205840a284391886185423890ef008206f2033c409001611f417284032646106c1ea88e10f8e1f44954861100ce2a840a38a8922ad039e128840281c7053c0de407f820a118411e819280ef166400040298c920002005c029128e002c07180e7053e00a409480f707521ae44ee87f3020201fc17c823301720822014c02907463992014c29f01c604a4073807700160ea401484ed146a1ce408b40298d7213cc014828d0cd104a600582d101cf038c005800101ce096c73240e7853e000470e89510d220bb408d812301be513423f807f23a2058415b40b3828e02cc35d40e381ce0a7c130800b01c6181c4e982a10d720ea409c84ed025104e607b93bb07fe1be41e081471501039e14f82610016038c30389d3054201dc35c80e709e60ea4094c05302ca1c3a073c0f70d72048c4ee84db25221b2c05f89e90e1e0b8c6f883a917c6150a071c00b01970b9c044c2a12a1a4aea03fc37309b501de005807700fe18744ee86b9046e03dc150850b09b60ea4098909f241202244fc80e680ff13c411b8001289a52da03bc00b00ee1ae43d1844480ef08dc17594b680e32ffc60185ad1815015e2788e32806340047f18e1f00ae0f8a005c00b0246046c14f824304de041403884f109de3c340188e65074601dc06d93eb086e09dc130853d026e12a44fc827105fa311203bc7f709e213bc78693af17c601dc71894c1095e03a49c181c900960bf203bc4092982063495d4031853e01c427884ef1e1a002c08d810501be39943fb8e3129821d74066873511b64aec96f861505ca00c409c40718016048c08d829f04860e1403b80e31cca0e8c71894c101d204a4065807101fe3d0c20e803901d6012c475934d08f6114403f8c44819738c4a6080e90252048c08d829f09e64a4406580288253048c08d829f04861344276816700e211fc944841d007211ec9a685db051204a20b3c29f04860414245804b02ce098495d896d019609ec1e881310b4a08e4124857c82cf00e415b40e380ee002c091811b053e037c06e80d71cca0e8c07180710cbe06f409b88f112721192071c2ef053e032c071413982c20ad2071c2bf1c6203a40988145020a0adc0b091490529032e0b38173019612d40e040778016048c08d829f0486038c0da807700e219a420e8409051a399203bc1b501c6002c091811b053e090c73283a31c62530413092bb031a10247da80772a3a14f409c81370b3d0636718883f1d321ce40f681ab17c6063417141b581c6002c172871a81c7002c091811b053e)) (q (ReplayFast.packedGroup 6 0x4aac5d440db801a020c01a85710f961e8c3fa92df257601f417487a9025613b40f94031806203fc06d4031800200c462186b10872004c0798807086a26f435781010f4e1e5c3cf848511ee046401b85ea8203000464a8cc70006002418b8b94806300046218c950d62201c4de8031000600245ca8257074900c664a86b1086a1c6419e803081b7331c3f789bd0d621abc01d8b3304460c5c18d8b95148a288c07b8c81158e236c0bd80db0c3e1dc4206889f106a040484686d5020633243f980511411040e4de8f9b02a6331465f8485021504066638317172a288c4de86b10d5e1e9c504829d04aa0b1a07fc0f3000200ec0ef40f3800e077a078c0f711b5036e1cb8c4281b31fbc3f28d12807f1b1401f40d58c5a0e0c06e8812816f03dc05b40c58c92002c24740bd80120a8a058c571016200240368337063902c606c806d05d2103c95d406d81aa162c3d0879b0ae2031406d86af0d6201b424682a30d6a02f4493406d8f56162c3cd87a101aa033406d89970d621abc0628a6304aa173c2e48571020a13b407982a30d6a260c07882e901620b0c62d8b7f0e7e2e04545849500da0ca45b940f185da0ab4176898305f2066c7ca80f081e72abc12f828a81b7031406cc5711cb103562b880d901aa03142b8807881ab1e8406d80c50d621eac2c586af068603542e78571020a09cc2ce828b10260bb423482ad061203c624a873e81db1e8404c40db8ae2036600492bc81ab031495e80c514c60a2c2b8810501aa11fc71e90bf200a0a0c84c40d58f5603142e785c90ae2298c06a845504e62e840df40d58516551c47440c58f4215c404c40bf848e030c09640a39c260b0a04ed2850449025e28a85bd27e1025699b925a80fb01f459383d9163101f61ee83e9187501a633493aa80ab070c105403b800e00ec84c8035218242fc15f87850da21aa4494892b116221646e28e3d003209bc3a88fb0807700d41fe803b155e1fcc4ef803b155e00d41c687110e2e236c07d83fd0b16232472a87f30fd24bec01f81f90cf500fe3b992f68077214c81f403587fa162c95c80350076015401f84f309fa03e411980df123602343a794570b9e08ea01fc07d00aa00ec01a80070002275c03e92b9006a0154034803b000e000435786b107fa162c04a8045138e07dc01f9347037d0256000809d00ca0a7203ed2b9006a0154034803b000e000435783fd0b16037c48d92f5011a490c8d6945701e64d1c0f782e113c60ce2034c4d1047a42ec3504055803200ee0038001054600ea01fc7f3012a282201dd2b9006a00ec00380010d5e1ac42c5805509fa1a842509158807700d495c823301be00ea01ac00d0ae20aac006400787fa001c051800d01be00d474888ff235a2404a404035800e028c00680df07fa09ac18594231085001e1fe8241000e192c8f0803f00d250cc06780970aa6469c45293210b02036423f803500fa4bec431407da5120c1201fc3fd00d2001c1209433019e192c04b871523c200fc24688db003100fe003864b0482025c2a991a707fa01a4a19803501c2037c01f8081049d00fe120800707fa01a4a1980cf006a037c95c803e80d346bc003c3fd05ea0ff405f883f018a22d471f80970c2a23843da883325fe07a406f858b057e4ae43c281bb000e01a439e8581244a12e44dc89cf1cd641b48ac915d1fd6456c8a2803318b61b7c147868300fa198c2134069800e14a451b8068818b22d41fe8e3f012e185447092ff01be4ae423f899a8147028c96840bf8f92276a05ac00d05e902ce1ec88108147513412e409781c210f203ec63f041900c614f84a0805b328c1ec8c50803b13c4016401b853a0062005c64900fa007400d800b0c8e185c05185090062284c73482dd05420ea48d1809701fe1ce441f84090265028e35c86470c9201f400e801b05ba051c02984fd0fea110c0768a24803b191c0bf801c8133002428283ae80fb026403e864700120ebc1d2873b1469026603e809180320a6404d407d8c8e00ae0bf80f0803b40fc017400b8d7202d4080801d04661924323861b0c2e4ae401581f703e219dc05f879d042206b4013839d00fa002c54983ae80fb15ac0bf80b310ed00ae05a801d0c36028c95c80b50202007411986490c8e186c30b81f507f61e8c0e2802b00fa06e41d78e650132024c14c811d0fce13cc4128c7f0476024436b407d87520e9441f87390012023408e82748057007408080b5046607d41fd8617038a4ae43248647005636c492680f708ae171c02e85610dae15dca5b874b00f900ae0bf861b0c2e3f7c909823303ea396408e87e7021e01142b88197018a05c401584f309461b5a05ac101003a191c30d86b90242036c06a8e59020602d49238337107e0484004846b05c5040e00e86b9020226cc4f489e68203007432386130202075c09082e31cb20024a87809a8203007407b86b9003a173c0808f17046608ec0934101803a08cc30d8211004e049a051d481004f246c00c401d8c92007400d8026803b396426a864702fe1ae427e84f9014600741fd87fe81e3005c43b40ed93f21d0440091f3263226e2075cf231ece3d8c0bf946081d31b6c63f40e7a25606a2057c243015d038e39d935c819705ec1c491dc817300640954047802e011a05bc019025d02c60f4871c811324040004083850a0c8a03fc2311189) (q (ReplayFast.packedGroup 6 0x1d2414580b70132005415693e700aa216a00ac01907ae4fd400a8315018611f4370401589a2006405b80470e92030423380c50d3e003400a80f71086030c96f805512b6235c04c807f0d7e19c449840c587ae006417782ad062a030e07b884300f9030605b84f309fa03e49488843055a01f205bc083062a08dc05b84f1008e1d24250828b217d020e9e1804680ab026402a85b70105015602a8af48133263c5d440839a260c5c5d74047808e030a02ac3171689011e02a804700320322023c315003203dc082801716c62ebc5d58a9110861f8457a821f01060d5c6fd8f6b018e02640238ba700de069c2d892bb25ba3c3415282e5171e0f9444a81db10f20d7c7e140999bf62e5400c801716c60d5c11b80f710862bd45488bab1746101c97f81590cfe01ac005851681070c5400c80f7002e2d8c42180830ba9015606080c3062a005c0fd92bb054a006407b87f30ec6210c041807d00aa2eac5488af5171e1fbc10f81a1081a226c44783bf07721da40f58b8506422de202ac019143e4aec14880990e221c5c02a83a481330a443f9809881830304061cd11062e2eb2060c6c50d92162c29340bfa4ea323205ec1bb02de02ec4be89f2817706ec05d8acf02be2aca05dc15702b23142058c15707d219940cc94df03fe01cc26891e30bbd02ae0be87f10cc902a63f987191e49028600b8a210016279a043c157010d025607b82ad043100e6156830305fe09843e8890910fe0f4a012c5b10ed6068c11188a3113a210444c8937004a072c2c7858d0072492409a86a302c5024615683cd04220252043c3971e350106550811f21c5008e3f98f250082021c10785c90046411c64a86e32872000430e4023853213f409080230135021e02087f3041e17243db809909f902063588001000650bc00440418fe61d743e782f3066e173c2e1873507460e1409980408037037c00d831080ef1364a92406d8ab605ba009c01301f900763fa801c80d3081c068406587ea0e6a031c23308390156122895c80a30dd4166404d846e139a023c2370b7a3a9a011c02305e9009e2d28a1a8047002c176401d8eea26da00dc91b2901002e005801b004608dc17494b68037008c11b801d0ae2002c15f82e705d2261c00c8093192a000400d817f05f23c3401392b9267a139c3fa9209023a0aa40d289f905861a12013c00b0ae2325400d80010032023401182e705d208dc00e824512a20c9408e8047004e1d3c2e581b0808f05fc00c8093055a193c02a400b80461ae4005933c805700241d24023803a1a4401180470ae232540158077003605fc02686b31fbe288c00c404d85d20edc17386910d62006497a806502fe15c40df804d01f2091446d82f90e4e01a429283508057011c0488433003a00aa023c02300a210cc324844b018a1ae400e847d02561b6405e8e5913d203d43bb83af008e1fcca60822a80a30ba40954023803a1a4400580510d6600a401180bd0765008e011800b05ce1a4402886b3005200740bf8e1d12a209142b8801901260234092811d003613cc050813b0cd2021c2bd87cf0e8a1f9c0ea8027123e01560b080ab0565008ea5c805500161a4402886b3005200744c1895105d2204c05e87d5003a0b9c268869f05f20ab4011838102c206dc2b4405180160b9c00e803500a252e4207805500c601b417c94c10102002414e408182de0ebc60982c316f62a2c577815901d5018ea98805080ab15c40c589c880a3002c35882e7003a1a441228051102e018c2b8808d285e0224279801b0102028409d8d8700a902862b884f3023a0494046809300e6134412280c3017e12fc40e8f950d7a20942fd8137027a2abc28380a881030474092808d01261a4412287c90f42021c26780c30102030440e813702e9021e09280930ae219a404387e7017616040a58980810f091415786bc80c7007405e805180161ac43488245102a006402883af052101461d7800b05ce0074156828b07e2002c1739089001600d424a400b801610ca023cc130d2d008e07b8233048a0ba442182af0032207404f93bc803b1a4432386b30c8e1a44122879f004618bc1bf801d0ae2191c12286910046121421d801b0865008e3cf8797003a15c40668051192a006a00ec6470866191c3488245057e0ba40959481003a0a8c4c1804700c626843d287970f3e00d421a81f9010e52e4958802305fa13041ab84f28047199c011833080c7191c34886b30c8e091438a833d01ee018a023c69108ce0054a2f401d85d25204095928f0c8e1a441228001268e517c0038797014210d421e801d09da11fc00884170b42161402340a18f2e200c19e80a080a3191c219401b8002006a018c01701a500560288031002a00de01b86b10d5e162c15d4037801a15c400487970f3e1c6438a858b075200dc4cb401580a20004018800d0ae21ac4357843d002a02c414f80090f4e1e5c3cf83b503f20b12058c031001a02c42b880c88163014400086b1227e00c45d1800d006a2bd454885710ece2ea448b87a501d90146018800d0ae20a8c01886b10d5e02c43f9858b14121e5c02840b1801a020c01a857101620bac1fc82e713060d5c94881f28163003407b858b01b600d42b886b101e601f43bb8763012a0ab446493e70dde11f4a4087b1003a02c40ec40f3810615c484687a917562a445d686d51f36) (ReplayFast.packedGroup 6 0x287c15282af0faa0ee418f80d5012618b201bc03704460e1c027803f06420f840d0801700c6019c52d87311e9225cca028aa30406228c44d82550f821dbc468888f26ea29541dc8a4f054a248425b830109a2273c0ad877c80cf06841f080630642005c08280671146226c28888d1111e080c1dc8811077a0a9449087bf0f824a441b6825506020bfc0ad8211063634146748bdd139e12da033c3e1009e25cc56c40638642221c442889111360ef43dc840c809f0c841f081a1002a09bc10f815702f60e3c2888063110e013c44881070f860ef2031c36f0f76232a01bc32107c2068400a826f006e0034082803f043e055c0bd8389009e0dbc3df83bd12a6224a027c32107c2068444588871082220444881c711ca0d8416583b8807f0c841f081a115ae088c1c3897f113e226c444888f07720ef415287bf20d209541b6403786420da41f081a1070a00dc111803f15ae0eb44bf802b1136116c4478b9320d100fe00a87170e2203c41d64037870a0c841b483e10342162c0ab817b0a22008c01b803f0f321c5c3888214807f087c1c281a1007e013c015807308b606548348831054a17d2027c21f0762013c031807b020e35246ae82fb065d00fe10f8385007e018c08387bd0819018e4bf8a58807f15c40154037802a05bc38c8037010223ec011816f0e321fcc32a92fb007e00dc2c58063151a3a62031c7191cc2018a01bc71911f61fcc2c58037093e195474c92fb00da00fc031c64d1031008e00a8f2b02de1c640118037022100ee1f081a10076345402b8c91070e0c8456d817b0a2203644654057802a0e8c12f91d90036003201dc2230762100c1f080150e921fac1cc840d113e222401d8c9104be2b6c05e8157033a3cac0738d0080771d241d8836906420e4c0454039802e00ec00a8031013603dc130826308b6002401c8063294a4eec0fe805727fa0bf45f64039802e00e201dc3d7002a005c006801900fa00bc01ccb0307d22f0a017c0f70b1600e200dc0f70b164d7c12f81e100f1006600680f7002a162c119803b011e00bc031884325a60c4c98885710126246c3f392910d964dd40b980190016098c04f8185026e50e400d81910b8a10dc033809880c701fc11980f7002a162c00b8c07153e301404d8bd30fda0954130838f01462fb42b88391296e34740318ae11801028e0bd838f046603dc2c580171cb6137c0398907296e222403193e3180100be006803b011e005407b8105002e07f40178053180e2a7c04d80a117a60984131838f216a08cc277805717fa2fb43fb93eb150a428c15484410c463002017d2b900761fdc9f58015001a023c11980f70b16210c06f9311011a246c0d892b502e615e40bf8765142e517c01789568133264c9578cbe805f003401d808f005e019e46c885f00cd023e00a823301ee162c9af825f02f2026c03cc279016d00ee00680f7002a162c01d81fd2572036403c884325a64c44039809312361f9c0bb808f26be0abc412408fa572014481f91a5011501e600a8017180e2a7c6048bed013619bc12a825f12b22f4a01dc00d002a00ec029825300d500ee07b80150b1600ec42192d3262201cc48d87e709a205dc81f805109e901ae00b8053180e2a7c5e98c0518120a1c50f400d801a1962007c31b19190036035800d0f961f5400783d7075a023c12a8079191a18843b28d1080f30c6c062406b94460052006c0151446003c1eb83ad006202b4006806b007609b404c8a59147a2904114807912fd0266018806b007609b400680ad001e0f5c1d682270636021a047c29d0029021e6468cab282201e6190889f11362224447836b26c240aa035c00d015a003c1eb83ad0182055c035831b191a32ac0bd81a10642041c28887bd119501ae0608d29015a003c1eb83ad14b2030c51e8a41116625fa006c0ad001e00c415683f725ba03ec0068098808b0c7c20d400da52200c451382f1001a013c27b806b192a2d62007c3ad0062026403c80c102ae01140078087023e1d8c03e40879e56270405a938e808b00c404c80150faa021c12f935f06fa52ec06682ad030601140514087815a0eb403c80c102ae0314018831b07d232340438d9f02f627040838909195501e601880c50132005401d826d063601e43ea87d115fe32ac0478c8d071641f4688408f84be52ec1d580cd008a023a03cc3ad072e00c401d826d018a089ca08889f106a0c6c06480d9013201cc00a858b001e01e4795815d0a8a02e42708c8d03a24d9c4e782d5210d01e6007803b00e6054402282a7032a4cfc03c817702f602fa066c25f26be0abc45b40c9806200ec1f5826c818b00c406283eb07d2297401d89fa818b0eb4061809900e60e5c52c87ef2349030e00a817b02fa28f41678a5281832d1418d89fa817308d42e59273264a11e40fb40b78536005203cd03f00f10266151801481171484559408399522d0c9858d0e80f31c841a740218042078a02ad49318b1011e1f483d9168a24f465540198116244200ac083003201e402a84d1008e1d2414580b701320054a6f4055802a006404180470e920c5414580f71086015405c90870182002c84787a90da62eaa060c0470e920a2c00a8019016e020c94887a9018102e602a83150172006407b8843008e1d2405b808305ca4a4414880c1851607ca02ac019062a11f407b8843008e)))) (q (q (ReplayFast.packedGroup 6 0xbc00f80250016003c001800101b200540158229081a2c8c44d825f18fe223c11f9068805700bc00f80250016003c0158002805f0004011c02318b900ae0d080152ada228c44d882b1082223c353930b054a4a4495d90690faa1f2c364825f191e32143138c8b03fa26bc644814d0311009600a8385059e16aa00fc00b0006000406c801515062b5c55e8adb03a2097c02b8acd20d22b642f286c1054a0ab4561876d2616223c448889b123255b43978385059e2b42005c00f0006000406c8105002a002c5418ad715b6088c5598387119600fc44f88a31586220c4448841055a4b7c83487d50f9609549f18ad1003e14cc00e8ad90e6200941b88ad302ee042200fcab301762b3c384932f06ca0114569401d81ee108c792400b82f60da400780030002036407b801504520e3c206800b113e226c41a8889111e004c00f82a5003a100c0178423006e1244039802b061100de61d930b18b900be05d878a803f0054001838f00020364114800f081a227c444801305260e3c001800101b208a4007840d113e2224834801504c2004c2c580dd01ae229c00f929125761b144e880c7071e0364114840d113e2224834825527c61f4407b858b003a100c01782370246147c9cf804115420734544402f814e017479586bd02ae314a00fc38f0006000406c8229001e103444f888920d209549f180150026002c09f84031e5600740ab85950175004e2c582ad25be41a43e8825504c20dac18f83d5123e06bc4539480801f000c00a83d7005e01f2005c38f0452000c00080d9081a227c451889b128220ac447800b26ea41a450f82a5055a1afc00787310026007c59382011675007e00a8627261632a465581fd09c63272009c01519d6344c03b84e3010607f4665400f968e34549858cac80170e3c00180f702f6000406c8229081a227c4449007106a00542c5825504c218841b593e3168e0c7c67f8c5b017a013c2488cad00e6004c15692df114e1f44a4083d48003003c1b48015000601ec03e8785003a000462c8ab304461fbc024817b081a227c41a88890016095431093e318b6314c05480bb1b15002e1b48ab30092088c62c87ef081a226c44788a31056227c4a0801500f630ec9ba9069143e313c152800b0f961f4496c8c55003e316c271807718864aac62b401f802a01a474c86550b4a02ec02d401d86d201f45418b45164e2c64114804902f625fc190889f11362224447836b06de09543df83bb20d1003e00a800300f601f400781d104be015c8348a1f0a0640fc152800b0faa007c5418b45168e2c9c59d822912fe228c44d882b111e01dc96c8b4316822f7400e85bf0be63d1a00fc003002a003c12f9069054a015c81f81d100f601f43c2800118b2316c5598c4f1876088c4bf88a3113620ac447807725b2315c0268c54801f0054001807b18fa2c8c55e80671861000e06080030f0a000432c4003808601540608221023e196406c826d001a0e1400a858b2ada0c6c44e8937001e000c1d687690fa21e44043854500961dfc131898d1c61003e060800d070a09b4ab6889d126e015418d8043001e19640148d11003e0e2c68280371955015602a83ac806f1e0401b4055818200341c2826d2ada227c4418043147a047c32c80d902ae0ea40018e310dfa01944728a550f022902025c0c1055a0c043e88003006d010e00680150746029412f82a100860bfc17880fb144d010e15782ad15f1008e0008b48800700041fa8785001a0eb400181570086008c2018f2b13820bd2011c7852982008a021c3ad02ae00043c2800d000603641fa808500de15140b785b91e56100c15682f1018e073201bc0010f0a008c0068003002a00dc1d487d5055a097c19387870986299c021829e806f00043c282ad001a000c02582ff01f600dc97182f080970054a8f800c806f00a47b38157075900a638280550636296a011c00d00060ab400a92dd0602084407d825f07aa200417892e3291203942f594ab1206012c1d483850fee10644fc853880070294014800313c20212000c063004600dc1fc81b312120394006804b00022bf201bc023006e01b60368a408047018c011903f006e005403d807d195a32ac561822312e6227c4a08079195207f411b9209193a328c38381dc80f31fac0584063806e005408f8caf055a09b4834807904be3242011c03700c6008c08f8caf04da01e6156838704464b7c8348d1301b22b6c3e8825512fe055c0bd889f106a2224248836b00e60c7c1ea819f2902031c2ef402380ae00543f9802300d201e403dc3f9005d01e607b807d19562b0c111838712fe05ec44f883511121244803807300561d82034c7170e2203c2011c057001a008c034806d863632aa034c2ad07f21d8c3bb8155079e1b2436280690006074a011c00d075a055c52083f907d2008a031c057002a31f464883f9005e00ee0078a3c806f00ec01b806300ae2af4033c06300ae003c51e8c8d0fde055c024805b0b4a0794645809d015632140548c8680c7068481f806302ae019c64783a90fd6177c063800d0fd60664058807306ae322a033d03f076200540e8825f01d2055c1f080671a2233fc3f780ee80cf055c10f83e10fd606744b9805b19fa338c45185a5063620ac529807703ca33ea031c223207e0f840d080150b162af456c825f12e6226c44783ad20d2) (q (ReplayFast.packedGroup 5 0x3dc119884325a6037c00d9311011a024c48d829901124ae49f580510ce626d43f38a1f160e03642e086bd0d7e10341148abd15662b6c5618ad106ba1f12007c00b070a000c00083ad0cb208a49d6826d257224f400783d90027011c18d8a40801f25fc8bd8d0a8017006400040039136223c001800b0002005400c83ad01ee210c96980df00362acc988808905e24ae41ba8ac3054a2b6c190902a8017000c44e8937113e22244418001002a162c0bd800b001e1f9400e8019003e03dc119884301be004c00d9007011a024c11d8051136a16942e08a0f06ba017a00fc5450cb20fac0ae8709003e0d9200ec00127d6005400c801b003a342c18d8a56803b227c4448003002a00049f580190036196400f836b04aa003c3f288a31056007200fc001063e0c8403683f70121007600a800100324fac00d9375138a548a007c003001608a444f883500020054007801904da006e07b88430cae0c4a007c17b00024fac67b800104da03dc4218c5d00e605740ca400b9136223c00092b907fa24f401a87f30fd239540058ca918ae02cc681400b913e20d40058c55019633ba005c89b111e228c4158f77005a328c4088c508007228c415805700022af40018c9125720ff401a87f319161fa472a8c891eee3212001c7e50f0a015c01d889b111e228c4158001002a03dc42192d301be006498884d101120a640288c7d2a460bc450f850319160a943e88a2f25b23222000c0010016006c02b8b231922003cab6889b111e000a007c01b00ae012400f4003803e002c00d80571646087c0008c91001e000c00a889f1146220c420802318fa0ab496f87cb009230c40ab8025003a3214384932f06ca011464440258016006c02b8c311646007c00080d927661992011c8410002002c00d80571922000c591801f001e036400a81a126161a9c1528c8525761f2c00e93b30cca30c200dc01f0016003c00080d9004a00ac017821f0342006c6488c8f2766321c3b6816d0bc61cbc451889b040a503c44793768037007c0018001001e002c012802b005e087c06c801504be008c447889b081a0e148ec801a806f0e844b940238006005412f9069054a00ac000800f0016007c012802f2616008a017c0d9002a2d145a48b23168e2cfc11481d1074225cc2f1872f16764f1c44d402b8016000c00a802b164e0254591402b804a007c00180150056097c83482ad195a32940ce8c3a8057009400f800b191e321c0ce8c30804b007c005800100060054017802b004a0ab4834825f1646323c61880bd0d0e06046458097191100960128015164e32b463e956d04be31fc44f831f110630ec0ab92828057) (ReplayFast.packedGroup 4 0xe3c4bf889f11124f8c60092b5180a48045ff80a9218e2022001c01700022a7c0298015181200346038a1f04aa097c5e9806b05be12ca000c0150002006400183a904be0044262800b0cb2003c0028061075a08a400b900b202a0ff420a826d022a09f402c872d0e561b443198683139a17a2002c005000600540008019001601841d68229070a19640078037113e25043a980590dfa1c1c13680750a8a0ff471f4005800600540008019001601841d68229070a09bc00b8007002600f401980052356213c126800f006e371c44f4007802a000400180190016095400d85450ca6004403083ad04520e14137858b075219641b4800f04b200dc430889f113a22c44418941126e007400383fd04da00a41b1831f004e007c394949a803f0e0c31680e11d0900761c2858b02a205241b09373030e0c7c49a4007802a000400c800b26ea3cac109801d04da4ae400384f9139e432a00ec01500020064005838500520d8c18f8027114a033c9c6838280230044010401b800600540008019001601841d682290cb2003c1b3878f006d004e32980150002006413780171b82213c8d5891304b1003e00a80010006006400583d907d609b449e80128017162c07b884325a6024c48d808907521f9c58388248007000400a858b00ae002c1c28003001e))) (q (ReplayFast.packedGroup 2 0x302c0028bd300060e1402980150b1600c454f80391786287c95d8229241609541318299113e002444486fd0eb21d6c042856306d61da41908def17ca203403840058002005412f809b0061000e0008053002a000c071801700022a7c5e9817b0006014c00c800d180e00e45818105143e087c05082550fde) (q (ReplayFast.packedGroup 1 0x2a7c0bd80070072301c001838500a60054018822912fe03dc50f889f04aa098c14c88890c42002480380af1811001e00380050752000a003c0170002) (ReplayFast.packedGroup 0 0x400b800517a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37063 : (runProg 6 (evenMask 217) (s37063,get4 s37063 0) p37063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h76 h82 h87 h88 h90 h96 h102 h108 h116 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s37063 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3322,(R (R Z7290 u82 82) u116 116),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),Z4764,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5384 u38 38) u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2505 u108 108),Z6737,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z162,Z3564,Z7633,Z162⟩,⟨Z979,(R Z4905 u76 76),Z979,Z979⟩,⟨Z1848,(R (R Z5608 u38 38) u102 102),Z1848,Z1848⟩,⟨Z2700,Z6886,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R (R Z7736 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5078,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2084,(R (R Z5806 u38 38) u102 102),Z2084,Z2084⟩,⟨Z2969,Z7069,Z2969,Z2969⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4156 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1392 u95 95),(R (R Z5232 u90 90) u120 120),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2238 u108 108),Z6256,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3166 127),(R Z7190 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3376,Z7422,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R (R Z4790 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨(R u113 Z2532 113),(R Z6763 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3617,Z7653,(R Z191 u76 76)⟩,⟨(R (R Z1021 u88 88) u116 116),(R Z4944 u76 76),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z1911,Z5671,Z1911,Z1911⟩,⟨Z2762,(R Z6910 u82 82),Z2762,Z2762⟩⟩,⟨⟨Z392,Z3799,(R Z7763 u116 116),Z392⟩,⟨Z1236,(R Z5114 u90 90),Z1236,Z1236⟩,⟨Z2121,Z5834,Z2121,Z2121⟩,⟨(R Z3014 u90 90),Z7112,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),Z4296,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1413 32),(R (R Z5277 u38 38) u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2345,Z6464,Z2345,Z2345⟩,⟨Z3217,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3456,(R (R Z7482 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4840 u38 38) u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1770,(R Z5531 u90 90),Z1770,Z1770⟩,⟨(R u49 Z2549 49),Z6828,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,(R (R Z7680 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u24 Z1077 24),(R Z4989 u76 76),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2009,(R (R Z5755 u38 38) u102 102),Z2009,Z2009⟩,⟨(R u63 Z2814 63),Z6985,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3860,(R Z7794 u116 116),(R u65 Z440 65)⟩,⟨Z1293,(R (R Z5160 u38 38) u102 102),Z1293,Z1293⟩,⟨Z2153,Z5865,Z2153,Z2153⟩,⟨(R u127 Z3061 127),Z7136,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z689,(R Z4580 u120 120),Z689,Z689⟩,⟨Z1478,(R Z5330 u90 90),Z1478,Z1478⟩,⟨Z2378,Z6608,Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z7241 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3505,(R (R Z7592 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R u87 Z949 87),(R Z4880 u120 120),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z1814,(R (R Z5563 u90 90) u120 120),Z1814,Z1814⟩,⟨(R Z2645 u116 116),(R (R Z6851 u44 44) u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z290,Z3703,(R (R Z7713 u44 44) u108 108),Z290⟩,⟨Z1095,(R (R Z5044 u76 76) u120 120),Z1095,Z1095⟩,⟨Z2048,(R (R Z5789 u38 38) u102 102),Z2048,Z2048⟩,⟨(R u49 Z2926 49),(R Z7034 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z481,Z3982,(R Z7831 u116 116),Z481⟩,⟨Z1309,Z5198,Z1309,Z1309⟩,⟨(R Z2183 u108 108),Z6132,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7163 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z711,(R Z4724 u120 120),Z711,Z711⟩,⟨Z1506,Z5351,Z1506,Z1506⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6700,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3266 63),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3327,Z7343,(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z4771,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5388 u38 38) u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2515 49),(R Z6745 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z166,Z3575,(R (R Z7638 u44 44) u108 108),Z166⟩,⟨(R u24 Z983 24),(R Z4921 u76 76),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R Z1866 u108 108),(R (R Z5620 u38 38) u102 102),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2719 49),Z6893,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u24 Z359 24),Z3761,(R Z7745 u116 116),(R u24 Z359 24)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5082,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2102,(R (R Z5810 u38 38) u102 102),Z2102,Z2102⟩,⟨Z2984,Z7081,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z556 79),Z4190,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1397,(R Z5244 u120 120),Z1397,Z1397⟩,⟨Z2300,(R (R Z6276 u44 44) u108 108),Z2300,Z2300⟩,⟨Z3194,(R Z7194 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R (R Z7439 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4795,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1736,Z5414,Z1736,Z1736⟩,⟨(R u113 Z2536 113),Z6778,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3632,Z7660,(R u1 Z200 1)⟩,⟨(R Z1046 u23 23),(R (R Z4949 u76 76) u120 120),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z1920 u102 102),(R (R Z5676 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2777 u38 38),(R Z6916 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z401,Z3816,(R (R Z7771 u44 44) u108 108),Z401⟩,⟨Z1274,Z5131,Z1274,Z1274⟩,⟨Z2130,Z5845,Z2130,Z2130⟩,⟨Z3018,Z7121,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z646 79),Z4306,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5281 u38 38) u102 102),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2351,Z6504,Z2351,Z2351⟩,⟨Z3222,(R Z7226 u82 82),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3463,Z7488,(R u65 Z66 65)⟩,⟨Z875,(R Z4865 u120 120),Z875,Z875⟩,⟨Z1774,(R Z5547 u90 90),Z1774,Z1774⟩,⟨(R u113 Z2573 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z268,Z3670,Z7688,Z268⟩,⟨Z1081,(R Z5017 u76 76),Z1081,Z1081⟩,⟨Z2025,(R (R Z5759 u38 38) u102 102),Z2025,Z2025⟩,⟨(R u127 (R u87 Z2850 87) 127),(R Z6998 u116 116),(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3864,Z7801,(R u65 Z449 65)⟩,⟨Z1297,(R (R Z5164 u38 38) u102 102),Z1297,Z1297⟩,⟨(R Z2157 u44 44),Z5959,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,Z7144,Z3071,Z3071⟩⟩,⟨⟨Z694,(R (R Z4604 u38 38) u102 102),Z694,Z694⟩,⟨Z1490,(R Z5336 u90 90),Z1490,Z1490⟩,⟨Z2386,Z6623,Z2386,Z2386⟩,⟨(R u127 Z3249 127),(R Z7246 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3521,Z7604,(R u65 Z126 65)⟩,⟨(R u87 Z960 87),Z4885,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1819,(R Z5568 u90 90),Z1819,Z1819⟩,⟨Z2656,Z6861,Z2656,Z2656⟩⟩,⟨⟨(R Z297 u102 102),Z3713,Z7717,(R Z297 u102 102)⟩,⟨Z1112,(R (R Z5054 u76 76) u120 120),Z1112,Z1112⟩,⟨(R Z2053 u38 38),(R (R (R Z5793 u38 38) u102 102) u120 120),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2940 113),(R Z7043 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z503,(R Z3996 u90 90),(R (R Z7836 u44 44) u108 108),Z503⟩,⟨Z1341,Z5203,Z1341,Z1341⟩,⟨Z2187,Z6168,Z2187,Z2187⟩,⟨Z3124,Z7169,Z3124,Z3124⟩⟩,⟨⟨Z715,(R Z4735 u76 76),Z715,Z715⟩,⟨(R u32 Z1512 32),Z5361,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6720,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3270 63),(R Z7271 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3341,(R Z7359 u116 116),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z4777,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5394 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6749 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z177,Z3591,Z7642,Z177⟩,⟨(R u24 Z987 24),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z1871,(R (R Z5624 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6899,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3765,Z7753,(R u24 Z369 24)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5087,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2108,(R (R (R Z5814 u38 38) u102 102) u120 120),Z2108,Z2108⟩,⟨Z2992,Z7100,Z2992,Z2992⟩⟩,⟨⟨Z576,Z4274,Z576,Z576⟩,⟨(R u32 Z1401 32),(R Z5255 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2326,Z6348,Z2326,Z2326⟩,⟨Z3200,(R Z7200 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3432,(R Z7450 u116 116),(R u1 Z37 1)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4816 u90 90),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1754,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1754,Z1754⟩,⟨Z2541,Z6791,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z213 1),Z3639,Z7669,(R u1 Z213 1)⟩,⟨(R u87 Z1053 87),(R (R Z4969 u76 76) u90 90),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z1978,Z5689,Z1978,Z1978⟩,⟨Z2797,Z6939,Z2797,Z2797⟩⟩,⟨⟨Z406,Z3829,Z7780,Z406⟩,⟨(R Z1283 u90 90),Z5137,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2135,(R Z5850 u120 120),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z7126,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4396 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1447,(R Z5289 u120 120),Z1447,Z1447⟩,⟨Z2358,Z6536,Z2358,Z2358⟩,⟨Z3226,(R (R (R Z7233 u44 44) u82 82) u108 108),Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7577,Z88⟩,⟨Z888,(R (R Z4869 u38 38) u102 102),Z888,Z888⟩,⟨Z1788,(R (R (R Z5552 u38 38) u90 90) u102 102),Z1788,Z1788⟩,⟨(R u49 Z2597 49),Z6838,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z272 u38 38),Z3686,(R Z7694 u116 116),(R Z272 u38 38)⟩,⟨(R u24 Z1087 24),(R (R (R Z5023 u38 38) u76 76) u102 102),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2030,(R Z5771 u120 120),Z2030,Z2030⟩,⟨(R u24 Z2872 24),(R (R Z7017 u44 44) u108 108),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z459,Z3875,(R Z7815 u116 116),Z459⟩,⟨Z1301,Z5176,Z1301,Z1301⟩,⟨Z2169,Z6028,Z2169,Z2169⟩,⟨(R Z3094 u44 44),(R (R Z7153 u44 44) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z703,(R (R (R Z4611 u38 38) u102 102) u120 120),Z703,Z703⟩,⟨(R Z1496 u95 95),Z5342,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2395 u102 102),(R (R Z6656 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3254 127),(R Z7251 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3545,(R (R Z7618 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u24 Z971 24),(R Z4891 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1825,(R (R Z5574 u90 90) u120 120),Z1825,Z1825⟩,⟨Z2665,Z6868,Z2665,Z2665⟩⟩,⟨⟨(R u15 Z309 15),Z3721,(R (R (R Z7724 u44 44) u108 108) u116 116),(R u15 Z309 15)⟩,⟨(R (R Z1125 u82 82) u88 88),Z5061,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2074,(R (R Z5798 u38 38) u102 102),Z2074,Z2074⟩,⟨(R u113 Z2952 113),(R Z7047 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4038 u120 120),(R (R Z7844 u44 44) u108 108),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1366 u31 31),Z5207,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2212 u44 44),(R Z6192 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3151 127),(R Z7173 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z719,(R (R Z4748 u76 76) u120 120),Z719,Z719⟩,⟨(R u32 Z1516 32),Z5375,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R Z2477 u44 44),(R (R Z6726 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7277 u82 82),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3357,(R Z7380 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),(R Z4785 u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5401,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6757 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z186,Z3613,(R (R Z7647 u44 44) u108 108),Z186⟩,⟨Z1004,(R (R Z4938 u76 76) u90 90),Z1004,Z1004⟩,⟨(R Z1892 u38 38),(R Z5647 u120 120),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2744 113),(R Z6904 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z380,Z3774,(R (R Z7759 u44 44) u108 108),Z380⟩,⟨(R u24 Z1201 24),(R (R (R Z5106 u38 38) u90 90) u102 102),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2113,(R Z5820 u120 120),Z2113,Z2113⟩,⟨Z3003,Z7106,Z3003,Z3003⟩⟩,⟨⟨(R Z589 u44 44),Z4282,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u32 Z1407 32),Z5272,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2339,(R (R Z6432 u44 44) u108 108),Z2339,Z2339⟩,⟨Z3210,(R Z7217 u82 82),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3439,Z7472,(R u1 Z41 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z4823 u90 90) u120 120),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1761 u102 102),(R Z5522 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2545 49),Z6817,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R (R Z7673 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u87 Z1064 87),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2002,Z5704,Z2002,Z2002⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R Z6977 u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z3848,(R (R Z7787 u44 44) u108 108),(R u1 Z424 1)⟩,⟨Z1289,Z5156,Z1289,Z1289⟩,⟨Z2143,(R Z5857 u120 120),Z2143,Z2143⟩,⟨(R u127 Z3050 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z669,(R Z4460 u120 120),Z669,Z669⟩,⟨(R Z1468 u31 31),(R Z5310 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2367,Z6564,Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z7237 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3496,Z7584,(R u1 Z100 1)⟩,⟨(R Z939 u23 23),(R (R (R Z4873 u38 38) u102 102) u120 120),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨Z1799,(R (R (R (R Z5556 u38 38) u90 90) u102 102) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2633 113),(R Z6845 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z281,Z3694,Z7701,Z281⟩,⟨(R u24 Z1091 24),(R (R (R Z5027 u38 38) u76 76) u102 102),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2038,(R Z5783 u120 120),Z2038,Z2038⟩,⟨Z2912,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2912,Z2912⟩⟩,⟨⟨Z472,Z3882,(R (R (R Z7824 u44 44) u108 108) u116 116),Z472⟩,⟨Z1305,(R Z5190 u120 120),Z1305,Z1305⟩,⟨Z2179,Z6100,Z2179,Z2179⟩,⟨Z3101,Z7157,Z3101,Z3101⟩⟩,⟨⟨Z707,Z4656,Z707,Z707⟩,⟨(R u32 Z1501 32),Z5346,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2399 u102 102),(R (R Z6676 u44 44) u108 108),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3260 127),(R Z7255 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z158,Z3553,(R (R Z7626 u44 44) u108 108),Z158⟩,⟨(R u24 Z975 24),Z4899,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1834,(R Z5583 u90 90),Z1834,Z1834⟩,⟨Z2669,(R (R Z6877 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z335 79),Z3739,Z7729,(R u79 Z335 79)⟩,⟨(R u87 Z1168 87),Z5072,(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z5802 u38 38) u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2958 113),(R Z7051 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4060 u76 76),(R (R Z7848 u44 44) u108 108),(R u15 Z517 15)⟩,⟨Z1381,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1381,Z1381⟩,⟨Z2231,(R (R (R Z6216 u44 44) u82 82) u108 108),Z2231,Z2231⟩,⟨(R u127 Z3162 127),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z723,Z4756,Z723,Z723⟩,⟨Z1535,Z5380,Z1535,Z1535⟩,⟨(R Z2501 u108 108),Z6732,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R (R Z3316 u96 96) u120 120),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,(R (R Z7291 u82 82) u116 116),(R u1 Z4 1)⟩,⟨(R u15 Z735 15),(R Z4765 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5385 u38 38) u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2510 49),Z6740,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z163,Z3566,Z7634,Z163⟩,⟨Z980,(R (R (R Z4912 u38 38) u76 76) u102 102),Z980,Z980⟩,⟨Z1851,(R Z5614 u120 120),Z1851,Z1851⟩,⟨(R u49 Z2706 49),Z6888,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3758,(R Z7738 u116 116),(R u87 (R u79 Z346 79) 87)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5079 u38 38) u102 102),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2086,(R (R Z5807 u38 38) u102 102),Z2086,Z2086⟩,⟨Z2977,Z7075,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z4164,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1393 u95 95),(R Z5234 u90 90),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2240 u108 108),Z6264,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3175,(R Z7191 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,Z7427,(R u65 Z29 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4791,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1733 u38 38),(R Z5409 u120 120),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2533 113),Z6767,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3618,(R (R Z7655 u44 44) u108 108),(R Z192 u76 76)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R Z4945 u76 76),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z1912,(R (R Z5673 u38 38) u102 102),Z1912,Z1912⟩,⟨Z2768,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2768,Z2768⟩⟩,⟨⟨Z394,Z3800,Z7765,Z394⟩,⟨Z1259,(R (R Z5118 u38 38) u102 102),Z1259,Z1259⟩,⟨Z2122,(R Z5835 u120 120),Z2122,Z2122⟩,⟨(R Z3015 u90 90),(R (R Z7113 u44 44) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),Z4298,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1429,(R (R Z5278 u38 38) u102 102),Z1429,Z1429⟩,⟨Z2347,Z6472,Z2347,Z2347⟩,⟨Z3218,(R Z7223 u82 82),Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3458,(R Z7483 u116 116),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4842,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1771,(R (R (R Z5542 u38 38) u90 90) u102 102),Z1771,Z1771⟩,⟨(R u49 Z2550 49),Z6829,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R (R Z7681 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R u24 Z1078 24),(R (R (R Z4993 u38 38) u76 76) u102 102),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2010,(R (R Z5756 u38 38) u102 102),Z2010,Z2010⟩,⟨(R u127 Z2846 127),(R (R Z6987 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7796,(R u65 Z441 65)⟩,⟨Z1294,(R (R Z5161 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2154,(R Z5867 u120 120),Z2154,Z2154⟩,⟨(R u127 Z3062 127),Z7137,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z690,(R (R Z4593 u38 38) u102 102),Z690,Z690⟩,⟨Z1479,(R (R (R Z5331 u38 38) u90 90) u102 102),Z1479,Z1479⟩,⟨Z2380,(R (R Z6612 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u63 Z3239 63),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3506,Z7596,(R u65 Z116 65)⟩,⟨(R u87 Z950 87),Z4881,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1815,(R Z5565 u90 90),Z1815,Z1815⟩,⟨Z2652,(R Z6853 u116 116),Z2652,Z2652⟩⟩,⟨⟨Z294,Z3704,Z7714,Z294⟩,⟨Z1101,(R (R Z5048 u76 76) u120 120),Z1101,Z1101⟩,⟨Z2049,(R (R Z5790 u38 38) u102 102),Z2049,Z2049⟩,⟨(R u49 Z2929 49),(R Z7038 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z483,Z3986,(R (R Z7833 u44 44) u108 108),Z483⟩,⟨Z1310,(R (R Z5199 u38 38) u102 102),Z1310,Z1310⟩,⟨(R Z2184 u108 108),Z6140,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7164 u44 44) u108 108) u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z712,(R Z4728 u120 120),Z712,Z712⟩,⟨Z1507,Z5353,Z1507,Z1507⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6712,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3267 63),(R Z7263 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3328,(R (R Z7348 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u79 Z744 79),Z4772,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5389 u38 38) u102 102),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u49 Z2518 49),Z6746,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z167,Z3578,Z7639,Z167⟩,⟨Z984,(R (R Z4923 u76 76) u90 90),Z984,Z984⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5621 u38 38) u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u113 Z2727 113),Z6894,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z360,Z3762,(R (R Z7749 u44 44) u108 108),Z360⟩,⟨(R u24 Z1194 24),Z5084,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2104,(R (R (R Z5811 u38 38) u102 102) u120 120),Z2104,Z2104⟩,⟨Z2986,Z7096,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z557 79),(R Z4242 u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1398,Z5245,Z1398,Z1398⟩,⟨Z2312,Z6280,Z2312,Z2312⟩,⟨Z3195,(R Z7195 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3417,Z7442,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),(R Z4796 u120 120),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1737 u38 38),(R Z5415 u120 120),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2537 113),Z6784,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3633,(R (R Z7662 u44 44) u108 108),(R u1 Z201 1)⟩,⟨Z1048,(R Z4950 u76 76),Z1048,Z1048⟩,⟨(R Z1922 u102 102),(R (R (R Z5677 u38 38) u102 102) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2778 u38 38),Z6922,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z402 u88 88),Z3817,Z7774,(R Z402 u88 88)⟩,⟨Z1277,Z5134,Z1277,Z1277⟩,⟨Z2131,(R Z5847 u120 120),Z2131,Z2131⟩,⟨(R u63 Z3019 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4308,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5282 u38 38) u102 102) u120 120),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2352,Z6512,Z2352,Z2352⟩,⟨Z3223,(R Z7227 u82 82),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3465,Z7567,(R u65 Z68 65)⟩,⟨Z885,Z4866,Z885,Z885⟩,⟨Z1783,(R (R Z5548 u90 90) u120 120),Z1783,Z1783⟩,⟨(R u113 Z2575 113),Z6835,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3680,Z7690,(R Z269 u38 38)⟩,⟨Z1082,(R (R Z5018 u76 76) u120 120),Z1082,Z1082⟩,⟨Z2027,(R (R Z5760 u38 38) u102 102),Z2027,Z2027⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6999,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R (R Z7808 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1298,Z5168,Z1298,Z1298⟩,⟨(R Z2162 u44 44),Z6008,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3073,(R (R Z7147 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z695,(R (R Z4608 u38 38) u102 102),Z695,Z695⟩,⟨Z1493,(R (R Z5337 u90 90) u120 120),Z1493,Z1493⟩,⟨Z2387,Z6624,Z2387,Z2387⟩,⟨(R u127 Z3250 127),(R Z7247 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,(R (R Z7607 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u87 Z961 87),(R Z4886 u120 120),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1821,(R (R Z5569 u90 90) u120 120),Z1821,Z1821⟩,⟨Z2658,(R (R Z6864 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R Z298 u102 102),Z3716,(R (R Z7718 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1122,(R (R Z5055 u76 76) u120 120),Z1122,Z1122⟩,⟨Z2061,(R (R Z5795 u38 38) u102 102),Z2061,Z2061⟩,⟨(R u113 Z2943 113),(R Z7044 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4000,Z7838,(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1362 u31 31),Z5204,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2188 u108 108),(R Z6176 u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u63 Z3127 63),(R Z7170 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z716,(R (R Z4737 u76 76) u90 90),Z716,Z716⟩,⟨(R u32 Z1513 32),Z5362,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6721,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3351,Z7360,(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z4781 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5395,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6751 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z179,Z3593,Z7643,Z179⟩,⟨(R u24 Z988 24),(R Z4929 u76 76),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z1885,(R Z5629 u120 120),Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6900,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3769,(R (R Z7754 u44 44) u108 108),(R u24 Z372 24)⟩,⟨(R u24 Z1198 24),(R Z5102 u90 90),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2109,(R (R (R Z5815 u38 38) u102 102) u120 120),Z2109,Z2109⟩,⟨Z2994,(R (R Z7102 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨Z579,Z4275,Z579,Z579⟩,⟨Z1404,Z5257,Z1404,Z1404⟩,⟨Z2328,Z6412,Z2328,Z2328⟩,⟨Z3201,(R Z7201 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3433,Z7459,(R u1 Z38 1)⟩,⟨(R u79 Z786 79),(R (R (R Z4817 u38 38) u90 90) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1758,(R Z5517 u90 90),Z1758,Z1758⟩,⟨(R u49 Z2542 49),Z6792,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R Z7670 u116 116),(R u65 Z221 65)⟩,⟨Z1057,(R (R (R (R Z4970 u38 38) u76 76) u90 90) u102 102),Z1057,Z1057⟩,⟨Z1990,(R Z5690 u120 120),Z1990,Z1990⟩,⟨(R (R Z2800 u102 102) u120 120),Z6944,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z3830,Z7781,(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),(R (R Z5148 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2136,(R Z5851 u120 120),Z2136,Z2136⟩,⟨(R u63 Z3037 63),Z7127,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4400 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1452,(R Z5295 u120 120),Z1452,Z1452⟩,⟨Z2360,Z6540,Z2360,Z2360⟩,⟨Z3227,(R Z7234 u82 82),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3491,Z7578,(R u1 Z89 1)⟩,⟨Z889,(R (R Z4870 u38 38) u102 102),Z889,Z889⟩,⟨Z1789,(R (R (R Z5553 u38 38) u90 90) u102 102),Z1789,Z1789⟩,⟨(R u49 Z2598 49),Z6839,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3688,Z7696,(R Z273 u38 38)⟩,⟨(R u24 Z1088 24),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2035,(R Z5776 u120 120),Z2035,Z2035⟩,⟨(R u24 Z2875 24),Z7020,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z463,Z3879,(R (R Z7818 u44 44) u108 108),Z463⟩,⟨Z1302,Z5177,Z1302,Z1302⟩,⟨Z2170,(R Z6036 u82 82),Z2170,Z2170⟩,⟨(R Z3095 u44 44),Z7154,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z704,(R (R (R Z4612 u38 38) u102 102) u120 120),Z704,Z704⟩,⟨(R Z1497 u95 95),(R (R Z5343 u38 38) u102 102),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2396 u102 102),Z6660,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3255 127),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z141,Z3546,(R (R Z7623 u44 44) u108 108),Z141⟩,⟨Z972,Z4894,Z972,Z972⟩,⟨Z1828,(R Z5577 u90 90),Z1828,Z1828⟩,⟨Z2666,(R (R Z6874 u44 44) u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u79 Z328 79),Z3724,(R (R Z7725 u44 44) u108 108),(R u79 Z328 79)⟩,⟨(R Z1126 u88 88),Z5063,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R (R Z5799 u38 38) u102 102) u120 120),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u113 Z2953 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4040 u120 120),(R (R Z7845 u44 44) u108 108),(R Z510 u90 90)⟩,⟨Z1369,(R Z5222 u90 90),Z1369,Z1369⟩,⟨(R Z2214 u44 44),(R Z6196 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3152 127),(R Z7176 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z720,(R Z4749 u76 76),Z720,Z720⟩,⟨Z1518,Z5376,Z1518,Z1518⟩,⟨Z2478,Z6727,Z2478,Z2478⟩,⟨(R u127 Z3291 127),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3359,(R (R (R Z7389 u44 44) u108 108) u116 116),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4786,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5404,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2529 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3614,Z7648,(R Z188 u76 76)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4939 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z1893 u38 38),(R Z5650 u120 120),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2745 113),(R Z6905 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z383,Z3793,(R (R (R Z7760 u44 44) u108 108) u116 116),Z383⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5110 u90 90),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2115,(R Z5825 u120 120),Z2115,Z2115⟩,⟨Z3005,Z7107,Z3005,Z3005⟩⟩,⟨⟨(R Z590 u44 44),Z4284,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1410,Z5273,Z1410,Z1410⟩,⟨Z2342,Z6444,Z2342,Z2342⟩,⟨Z3211,(R Z7218 u82 82),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3451,(R (R Z7479 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4825 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1762,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1762,Z1762⟩,⟨(R u49 Z2546 49),Z6818,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,Z7677,(R u65 Z232 65)⟩,⟨(R u87 Z1065 87),(R (R Z4977 u76 76) u90 90),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2004,(R Z5706 u120 120),Z2004,Z2004⟩,⟨(R Z2804 u102 102),Z6980,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u1 Z426 1)⟩,⟨Z1290,(R (R Z5157 u38 38) u102 102),Z1290,Z1290⟩,⟨Z2144,(R Z5860 u120 120),Z2144,Z2144⟩,⟨(R u127 Z3051 127),Z7133,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z671,(R (R Z4480 u38 38) u102 102),Z671,Z671⟩,⟨(R Z1469 u31 31),(R Z5311 u120 120),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R Z2373 u38 38),Z6568,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3233 63),(R Z7238 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3498,(R Z7585 u116 116),(R u1 Z101 1)⟩,⟨(R Z940 u23 23),(R (R Z4874 u38 38) u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1800,(R (R (R Z5557 u38 38) u90 90) u102 102),Z1800,Z1800⟩,⟨(R u113 Z2634 113),Z6846,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z284,Z3697,(R Z7702 u116 116),Z284⟩,⟨(R u24 Z1092 24),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2039,Z5785,Z2039,Z2039⟩,⟨(R u49 Z2917 49),(R (R Z7029 u44 44) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z473,Z3883,(R (R Z7825 u44 44) u108 108),Z473⟩,⟨Z1306,(R Z5194 u90 90),Z1306,Z1306⟩,⟨Z2180,(R Z6104 u82 82),Z2180,Z2180⟩,⟨Z3110,(R (R Z7158 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z708,Z4660,Z708,Z708⟩,⟨(R u32 Z1502 32),Z5348,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2400 u102 102),(R (R (R Z6680 u44 44) u108 108) u116 116),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7256 u82 82),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z159,Z3555,Z7629,Z159⟩,⟨(R u24 Z976 24),Z4900,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1837,(R (R Z5585 u90 90) u120 120),Z1837,Z1837⟩,⟨Z2670,(R Z6881 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3741,(R Z7730 u116 116),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u87 Z1171 87),(R Z5074 u90 90),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R Z2081 u120 120),(R (R Z5803 u38 38) u102 102),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2961,(R Z7052 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1388 u95 95),(R Z5228 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2235,(R Z6220 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3163 127),(R (R Z7185 u82 82) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4759 u38 38) u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1536,Z5381,Z1536,Z1536⟩,⟨(R Z2502 u108 108),Z6733,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3317,(R (R (R Z7285 u44 44) u82 82) u108 108),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R (R Z7338 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R (R u15 Z741 15) u31 31),Z4768,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1550 u96 96),(R (R Z5386 u38 38) u102 102),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2511 49),(R (R Z6743 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨Z164,Z3572,Z7635,Z164⟩,⟨(R u24 Z981 24),(R Z4917 u76 76),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1857,(R (R Z5618 u38 38) u102 102),Z1857,Z1857⟩,⟨(R u49 Z2707 49),Z6890,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3759,Z7739,Z353⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5080,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2095,(R (R (R Z5808 u38 38) u102 102) u120 120),Z2095,Z2095⟩,⟨Z2978,(R Z7079 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z4176,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,(R (R Z5238 u38 38) u102 102),Z1394,Z1394⟩,⟨Z2241,Z6268,Z2241,Z2241⟩,⟨Z3177,(R Z7192 u82 82),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,(R (R Z7429 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4792,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1734 u38 38),(R Z5412 u120 120),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2534 113),(R Z6776 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3619,(R Z7657 u116 116),(R Z193 u76 76)⟩,⟨Z1023,(R Z4946 u76 76),Z1023,Z1023⟩,⟨(R Z1918 u102 102),(R (R Z5674 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2775,(R (R Z6914 u82 82) u116 116),Z2775,Z2775⟩⟩,⟨⟨Z397,Z3810,(R Z7766 u116 116),Z397⟩,⟨Z1260,(R Z5124 u120 120),Z1260,Z1260⟩,⟨Z2125,(R Z5836 u120 120),Z2125,Z2125⟩,⟨(R Z3016 u90 90),Z7117,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z634 15),Z4300,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R Z5279 u38 38) u102 102),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨Z2348,(R (R Z6475 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3220,(R (R Z7224 u82 82) u116 116),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3460,(R Z7486 u116 116),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4859 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1772,(R Z5544 u90 90),Z1772,Z1772⟩,⟨(R u49 Z2551 49),Z6830,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z244,Z3666,Z7684,Z244⟩,⟨(R u24 Z1079 24),(R (R Z4999 u76 76) u120 120),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2016,(R (R Z5757 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6994,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3862,(R (R Z7798 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1295,(R (R (R Z5162 u38 38) u102 102) u120 120),Z1295,Z1295⟩,⟨Z2155,(R Z5869 u120 120),Z2155,Z2155⟩,⟨(R u127 Z3063 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z691,(R (R Z4596 u38 38) u102 102),Z691,Z691⟩,⟨Z1481,(R Z5333 u90 90),Z1481,Z1481⟩,⟨Z2381,Z6616,Z2381,Z2381⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7244 u82 82),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,(R (R Z7600 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z951,Z4882,Z951,Z951⟩,⟨Z1817,(R Z5566 u90 90),Z1817,Z1817⟩,⟨Z2653,Z6854,Z2653,Z2653⟩⟩,⟨⟨(R Z295 u102 102),Z3706,(R Z7715 u116 116),(R Z295 u102 102)⟩,⟨Z1110,(R (R Z5051 u76 76) u120 120),Z1110,Z1110⟩,⟨Z2050,(R (R Z5791 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u49 Z2930 49),(R Z7040 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z484,Z3987,(R (R (R Z7834 u44 44) u108 108) u116 116),Z484⟩,⟨Z1311,Z5200,Z1311,Z1311⟩,⟨(R Z2185 u108 108),Z6148,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7165 u44 44) u108 108),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z713,(R Z4733 u76 76),Z713,Z713⟩,⟨Z1510,(R (R Z5354 u38 38) u102 102),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6713,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7264 u82 82),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3331,Z7355,(R u1 Z18 1)⟩,⟨(R u79 Z746 79),Z4774,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5391,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2521 49),Z6747,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨Z173,Z3579,(R Z7640 u116 116),Z173⟩,⟨Z985,(R Z4924 u76 76),Z985,Z985⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R (R Z5622 u38 38) u102 102) u120 120),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u113 Z2731 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3763,(R Z7751 u116 116),(R u24 Z365 24)⟩,⟨(R u24 Z1195 24),(R Z5085 u120 120),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2105,(R (R Z5812 u38 38) u102 102),Z2105,Z2105⟩,⟨Z2989,Z7097,Z2989,Z2989⟩⟩,⟨⟨(R Z562 u76 76),(R Z4260 u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u32 Z1399 32),Z5248,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2318,Z6320,Z2318,Z2318⟩,⟨Z3196,(R (R (R Z7197 u44 44) u82 82) u108 108),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z35,Z3418,Z7446,Z35⟩,⟨(R u32 (R u15 Z766 15) 32),Z4797,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1752,(R Z5416 u120 120),Z1752,Z1752⟩,⟨(R u113 Z2538 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,Z7667,(R u1 Z206 1)⟩,⟨(R u87 Z1051 87),(R Z4951 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z1923,(R (R Z5678 u38 38) u102 102),Z1923,Z1923⟩,⟨(R Z2779 u38 38),Z6930,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z403 u88 88),Z3823,(R (R Z7777 u44 44) u108 108),(R Z403 u88 88)⟩,⟨Z1280,(R Z5135 u120 120),Z1280,Z1280⟩,⟨Z2133,Z5848,Z2133,Z2133⟩,⟨(R u63 Z3023 63),Z7124,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5283 u38 38) u102 102),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨Z2354,(R (R Z6516 u44 44) u108 108),Z2354,Z2354⟩,⟨Z3224,(R Z7229 u82 82),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3467,Z7571,(R u65 Z70 65)⟩,⟨Z886,Z4867,Z886,Z886⟩,⟨Z1785,(R Z5550 u90 90),Z1785,Z1785⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6836 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3683,(R (R Z7692 u44 44) u108 108),(R Z270 u38 38)⟩,⟨Z1083,(R (R (R Z5021 u38 38) u76 76) u102 102),Z1083,Z1083⟩,⟨Z2028,Z5763,Z2028,Z2028⟩,⟨(R u24 Z2866 24),(R (R Z7004 u44 44) u108 108),(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3868,(R (R (R Z7809 u44 44) u108 108) u116 116),(R u65 Z452 65)⟩,⟨Z1299,(R Z5169 u120 120),Z1299,Z1299⟩,⟨Z2167,(R (R Z6012 u44 44) u108 108),Z2167,Z2167⟩,⟨Z3082,Z7150,Z3082,Z3082⟩⟩,⟨⟨Z697,(R (R (R Z4609 u38 38) u102 102) u120 120),Z697,Z697⟩,⟨(R Z1494 u95 95),(R Z5339 u90 90),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2390,Z6628,Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R Z7249 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,(R (R Z7613 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z967,Z4887,Z967,Z967⟩,⟨Z1822,(R Z5571 u90 90),Z1822,Z1822⟩,⟨Z2661,(R Z6866 u116 116),Z2661,Z2661⟩⟩,⟨⟨(R Z299 u102 102),Z3718,Z7722,(R Z299 u102 102)⟩,⟨(R (R Z1123 u82 82) u88 88),Z5057,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2063,(R (R Z5796 u38 38) u102 102),Z2063,Z2063⟩,⟨(R u113 Z2946 113),(R Z7045 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4014 u38 38) u102 102),Z7839,(R Z507 u76 76)⟩,⟨(R Z1363 u31 31),(R Z5205 u120 120),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2189,(R Z6184 u82 82),Z2189,Z2189⟩,⟨(R u63 Z3128 63),(R Z7171 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z717,(R (R (R Z4742 u38 38) u76 76) u102 102),Z717,Z717⟩,⟨(R u32 Z1514 32),(R (R Z5373 u38 38) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6722,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3272 63),(R (R Z7275 u82 82) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3352,(R (R Z7372 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4782,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5399,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6752 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z180,Z3595,Z7645,Z180⟩,⟨(R u24 Z989 24),(R (R Z4934 u76 76) u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z1887,(R Z5635 u120 120),Z1887,Z1887⟩,⟨(R u113 Z2739 113),(R Z6901 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z373 24),Z3771,Z7755,(R u24 Z373 24)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5103 u90 90),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2110,(R (R Z5816 u38 38) u102 102),Z2110,Z2110⟩,⟨Z2997,(R Z7104 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z586,Z4276,Z586,Z586⟩,⟨(R u32 Z1405 32),(R (R Z5268 u38 38) u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2329,Z6420,Z2329,Z2329⟩,⟨Z3203,(R Z7215 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3434,(R (R Z7469 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z788 79),(R Z4819 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1759 u102 102),(R (R Z5518 u90 90) u120 120),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2543 49),Z6811,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3642,Z7671,(R u65 Z225 65)⟩,⟨Z1058,(R (R Z4972 u76 76) u90 90),Z1058,Z1058⟩,⟨Z1998,Z5692,Z1998,Z1998⟩,⟨(R Z2801 u120 120),Z6945,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3842,(R (R Z7782 u44 44) u108 108),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),Z5153,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2141,Z5852,Z2141,Z2141⟩,⟨(R u127 Z3045 127),Z7130,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4404 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1454,(R Z5304 u120 120),Z1454,Z1454⟩,⟨Z2361,Z6548,Z2361,Z2361⟩,⟨Z3228,(R (R Z7235 u82 82) u116 116),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3493,Z7581,(R u1 Z91 1)⟩,⟨Z917,(R (R Z4871 u38 38) u102 102),Z917,Z917⟩,⟨Z1796,(R (R (R Z5554 u38 38) u90 90) u102 102),Z1796,Z1796⟩,⟨(R u49 Z2610 49),Z6841,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z275,Z3690,Z7698,Z275⟩,⟨(R u24 Z1089 24),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2036,Z5779,Z2036,Z2036⟩,⟨(R u24 Z2878 24),(R (R Z7022 u44 44) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z469,Z3880,(R Z7820 u116 116),Z469⟩,⟨Z1303,(R Z5180 u120 120),Z1303,Z1303⟩,⟨Z2171,Z6052,Z2171,Z2171⟩,⟨(R Z3096 u44 44),(R Z7155 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z705,(R (R Z4620 u38 38) u102 102),Z705,Z705⟩,⟨(R Z1499 u95 95),Z5344,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2397,Z6668,Z2397,Z2397⟩,⟨(R u127 Z3257 127),(R Z7253 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z148,Z3547,(R (R (R Z7624 u44 44) u108 108) u116 116),Z148⟩,⟨Z973,Z4897,Z973,Z973⟩,⟨Z1830,(R Z5580 u90 90),Z1830,Z1830⟩,⟨Z2667,(R (R (R Z6875 u44 44) u108 108) u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u79 Z331 79),Z3735,(R (R Z7726 u44 44) u108 108),(R u79 Z331 79)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5064 u38 38) u102 102),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R Z2078 u102 102),(R (R Z5800 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u113 Z2955 113),(R Z7049 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4044,(R (R (R Z7846 u44 44) u108 108) u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1375,(R Z5223 u90 90),Z1375,Z1375⟩,⟨Z2229,(R Z6204 u82 82),Z2229,Z2229⟩,⟨(R u127 Z3153 127),(R Z7177 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z721,Z4752,Z721,Z721⟩,⟨Z1519,Z5378,Z1519,Z1519⟩,⟨(R Z2479 u44 44),Z6729,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3293 127),(R Z7279 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3372,(R (R Z7390 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z758,Z4787,Z758,Z758⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5405 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2530 113),(R (R Z6761 u82 82) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3615,(R Z7649 u116 116),(R Z189 u76 76)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4942 u76 76),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z1894 u38 38),(R (R Z5663 u38 38) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2750,(R Z6906 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z386,Z3794,(R (R Z7761 u44 44) u108 108),Z386⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5111 u90 90),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2116,(R Z5832 u120 120),Z2116,Z2116⟩,⟨Z3008,Z7108,Z3008,Z3008⟩⟩,⟨⟨(R Z591 u44 44),Z4288,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u32 Z1411 32),(R Z5274 u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2343,Z6448,Z2343,Z2343⟩,⟨Z3212,(R Z7219 u82 82),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3452,(R (R (R Z7480 u44 44) u108 108) u116 116),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4829 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5528 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2547 49),(R (R Z6824 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R (R Z7678 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1074,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1074,Z1074⟩,⟨Z2006,(R (R Z5753 u38 38) u102 102),Z2006,Z2006⟩,⟨(R (R Z2805 u102 102) u120 120),Z6981,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R (R Z7789 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1291,(R (R Z5158 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2145,(R Z5861 u120 120),Z2145,Z2145⟩,⟨(R u127 Z3056 127),(R Z7134 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z682,(R (R Z4554 u38 38) u102 102),Z682,Z682⟩,⟨(R Z1470 u31 31),(R Z5327 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2375,Z6572,Z2375,Z2375⟩,⟨(R u63 Z3235 63),(R Z7239 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,Z7587,(R u1 Z103 1)⟩,⟨Z941,(R (R Z4875 u38 38) u102 102),Z941,Z941⟩,⟨Z1812,(R (R (R Z5558 u38 38) u90 90) u102 102),Z1812,Z1812⟩,⟨(R u113 Z2635 113),Z6848,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z285,Z3699,Z7703,Z285⟩,⟨Z1093,(R (R Z5033 u76 76) u120 120),Z1093,Z1093⟩,⟨Z2040,(R Z5786 u120 120),Z2040,Z2040⟩,⟨(R u49 Z2920 49),(R (R Z7030 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z475,Z3886,(R (R Z7826 u44 44) u108 108),Z475⟩,⟨Z1307,Z5195,Z1307,Z1307⟩,⟨Z2181,Z6119,Z2181,Z2181⟩,⟨(R (R Z3118 u108 108) u116 116),Z7159,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z709,Z4672,Z709,Z709⟩,⟨(R u32 Z1503 32),(R Z5349 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2401,(R (R Z6684 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3264,(R Z7257 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z160,Z3559,(R Z7631 u116 116),Z160⟩,⟨(R u24 Z977 24),(R Z4901 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z1843 u44 44),(R (R Z5589 u38 38) u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2671,Z6883,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z341 79),Z3745,Z7732,(R u79 Z341 79)⟩,⟨(R u87 Z1174 87),Z5075,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z5804 u38 38) u102 102) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2965,Z7058,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1389 u95 95),(R Z5229 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2236 u108 108),(R Z6228 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3164 127),(R Z7186 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4760,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1546,(R (R Z5382 u38 38) u102 102),Z1546,Z1546⟩,⟨(R Z2503 u108 108),Z6735,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3318,(R (R (R Z7286 u44 44) u82 82) u108 108),Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3326,(R Z7340 u116 116),(R u1 Z8 1)⟩,⟨(R u79 Z742 79),(R Z4770 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1551 u90 90),(R (R (R Z5387 u38 38) u102 102) u120 120),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2514 49),Z6744,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z165,Z3574,Z7636,Z165⟩,⟨(R u24 Z982 24),(R (R Z4918 u76 76) u120 120),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R (R Z1865 u108 108) u116 116),(R (R Z5619 u38 38) u102 102),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2717 49),Z6892,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u24 Z356 24),Z3760,(R (R Z7743 u44 44) u108 108),(R u24 Z356 24)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5081,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2096,(R (R Z5809 u38 38) u102 102),Z2096,Z2096⟩,⟨Z2981,Z7080,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z555 79),(R Z4180 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1395 32),Z5239,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2295,Z6272,Z2295,Z2295⟩,⟨Z3184,(R Z7193 u82 82),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3395,Z7432,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4793,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1735 u38 38),Z5413,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2535 113),Z6777,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨Z194,Z3620,Z7659,Z194⟩,⟨(R Z1044 u23 23),(R Z4948 u76 76),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z1919 u102 102),(R (R Z5675 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2776 u38 38),(R Z6915 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R Z400 u88 88),Z3813,(R Z7767 u116 116),(R Z400 u88 88)⟩,⟨Z1273,(R (R Z5129 u38 38) u102 102),Z1273,Z1273⟩,⟨Z2128,(R Z5840 u120 120),Z2128,Z2128⟩,⟨(R Z3017 u90 90),Z7118,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4302 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5280 u38 38) u102 102),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2349,(R (R Z6476 u44 44) u108 108),Z2349,Z2349⟩,⟨Z3221,(R Z7225 u82 82),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3462,(R Z7487 u116 116),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4861,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1773,(R Z5546 u90 90),Z1773,Z1773⟩,⟨(R u113 Z2572 113),Z6832,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z247,Z3668,(R Z7685 u116 116),Z247⟩,⟨(R u24 Z1080 24),(R (R (R Z5012 u38 38) u76 76) u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2024,(R (R (R Z5758 u38 38) u102 102) u120 120),Z2024,Z2024⟩,⟨(R u127 Z2849 127),(R (R Z6996 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3863,(R Z7800 u116 116),(R u65 Z447 65)⟩,⟨Z1296,(R (R Z5163 u38 38) u102 102),Z1296,Z1296⟩,⟨Z2156,(R Z5870 u120 120),Z2156,Z2156⟩,⟨Z3068,Z7143,Z3068,Z3068⟩⟩,⟨⟨Z692,(R (R Z4600 u38 38) u102 102),Z692,Z692⟩,⟨Z1482,(R Z5334 u90 90),Z1482,Z1482⟩,⟨Z2384,(R Z6619 u116 116),Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,Z7603,(R u65 Z118 65)⟩,⟨Z952,Z4884,Z952,Z952⟩,⟨Z1818,(R Z5567 u90 90),Z1818,Z1818⟩,⟨Z2655,(R Z6860 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R Z296 u102 102),Z3708,Z7716,(R Z296 u102 102)⟩,⟨Z1111,(R Z5052 u76 76),Z1111,Z1111⟩,⟨(R Z2051 u38 38),(R (R Z5792 u38 38) u102 102),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u49 Z2932 49),(R Z7042 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z492,Z3988,(R (R Z7835 u44 44) u108 108),Z492⟩,⟨Z1314,Z5201,Z1314,Z1314⟩,⟨(R Z2186 u108 108),(R (R Z6152 u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7166 u44 44) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z714,(R Z4734 u76 76),Z714,Z714⟩,⟨(R u32 Z1511 32),(R Z5360 u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6714 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3269 63),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3333,(R (R Z7357 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R (R Z4775 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1659,Z5393,Z1659,Z1659⟩,⟨(R u49 Z2522 49),(R Z6748 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z174,Z3589,Z7641,Z174⟩,⟨Z986,(R Z4927 u76 76),Z986,Z986⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R Z5623 u38 38) u102 102),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u113 Z2732 113),(R Z6898 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z366,Z3764,Z7752,Z366⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5086,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2107,(R (R Z5813 u38 38) u102 102),Z2107,Z2107⟩,⟨Z2990,Z7098,Z2990,Z2990⟩⟩,⟨⟨Z567,Z4264,Z567,Z567⟩,⟨(R u32 Z1400 32),(R (R Z5249 u38 38) u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2319,(R (R Z6332 u44 44) u108 108),Z2319,Z2319⟩,⟨Z3199,(R (R Z7199 u82 82) u116 116),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3420,(R (R Z7448 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4798,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1753,Z5417,Z1753,Z1753⟩,⟨(R u113 Z2540 113),(R Z6790 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3637,(R (R Z7668 u44 44) u108 108),(R u1 Z212 1)⟩,⟨(R u87 Z1052 87),(R (R Z4966 u76 76) u90 90),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z1977,(R (R Z5679 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2788,Z6934,Z2788,Z2788⟩⟩,⟨⟨(R Z404 u88 88),Z3828,(R Z7779 u116 116),(R Z404 u88 88)⟩,⟨(R Z1282 u90 90),Z5136,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2134,Z5849,Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z7125 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4392 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5284 u38 38) u102 102),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2355,Z6520,Z2355,Z2355⟩,⟨Z3225,(R Z7231 u82 82),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3488,(R (R Z7573 u44 44) u108 108),(R Z87 u82 82)⟩,⟨Z887,(R (R Z4868 u38 38) u102 102),Z887,Z887⟩,⟨Z1786,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1786,Z1786⟩,⟨Z2594,Z6837,Z2594,Z2594⟩⟩,⟨⟨(R Z271 u38 38),Z3684,Z7693,(R Z271 u38 38)⟩,⟨Z1086,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1086,Z1086⟩,⟨Z2029,Z5770,Z2029,Z2029⟩,⟨Z2871,Z7007,Z2871,Z2871⟩⟩,⟨⟨Z455,Z3874,(R (R Z7811 u44 44) u108 108),Z455⟩,⟨Z1300,(R Z5175 u120 120),Z1300,Z1300⟩,⟨Z2168,Z6016,Z2168,Z2168⟩,⟨Z3086,Z7151,Z3086,Z3086⟩⟩,⟨⟨Z702,(R (R (R Z4610 u38 38) u102 102) u120 120),Z702,Z702⟩,⟨(R Z1495 u95 95),Z5340,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2393,(R (R Z6636 u44 44) u108 108),Z2393,Z2393⟩,⟨(R u127 Z3253 127),(R Z7250 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3531,Z7617,(R u65 Z129 65)⟩,⟨Z970,Z4888,Z970,Z970⟩,⟨Z1824,(R Z5573 u90 90),Z1824,Z1824⟩,⟨Z2664,Z6867,Z2664,Z2664⟩⟩,⟨⟨Z300,Z3719,(R (R Z7723 u44 44) u108 108),Z300⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5059 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2065,(R (R Z5797 u38 38) u102 102),Z2065,Z2065⟩,⟨(R u113 Z2947 113),(R Z7046 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4020,(R (R (R Z7843 u44 44) u108 108) u116 116),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1364 u31 31),Z5206,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2211 u44 44),(R Z6188 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u63 Z3140 63),Z7172,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z718,(R Z4744 u76 76),Z718,Z718⟩,⟨(R u32 Z1515 32),Z5374,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2454,Z6723,Z2454,Z2454⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z7276 u82 82),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3355,(R (R Z7378 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4783,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5400 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2527 113),(R Z6753 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z183,Z3596,Z7646,Z183⟩,⟨Z990,(R Z4935 u76 76),Z990,Z990⟩,⟨Z1891,(R Z5640 u120 120),Z1891,Z1891⟩,⟨(R u113 Z2743 113),(R Z6902 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z375,Z3773,Z7758,Z375⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5105 u90 90),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2112,Z5819,Z2112,Z2112⟩,⟨Z3002,Z7105,Z3002,Z3002⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4280 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u32 Z1406 32),Z5270,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2338,Z6428,Z2338,Z2338⟩,⟨Z3208,(R Z7216 u82 82),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3437,(R Z7471 u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),(R Z4822 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1760 u102 102),(R Z5519 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2544 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3644,Z7672,(R u65 Z226 65)⟩,⟨(R u87 Z1063 87),(R (R Z4975 u76 76) u90 90),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2001,(R Z5702 u120 120),Z2001,Z2001⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R Z6966 u44 44) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z3847,Z7785,(R u1 Z421 1)⟩,⟨Z1287,(R Z5154 u120 120),Z1287,Z1287⟩,⟨Z2142,Z5853,Z2142,Z2142⟩,⟨(R u127 Z3049 127),Z7131,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4412 u90 90) u120 120),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1464,(R Z5307 u120 120),Z1464,Z1464⟩,⟨Z2364,(R (R Z6552 u44 44) u108 108),Z2364,Z2364⟩,⟨Z3229,(R Z7236 u82 82),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3495,(R (R Z7583 u44 44) u108 108),(R u1 Z92 1)⟩,⟨(R Z938 u23 23),(R (R Z4872 u38 38) u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z1798,(R (R (R Z5555 u38 38) u90 90) u102 102),Z1798,Z1798⟩,⟨(R u113 Z2632 113),(R (R Z6843 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z276,Z3691,(R (R Z7700 u44 44) u108 108),Z276⟩,⟨(R u24 Z1090 24),(R (R (R (R Z5026 u38 38) u76 76) u102 102) u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2037,(R Z5780 u120 120),Z2037,Z2037⟩,⟨Z2880,(R (R Z7027 u44 44) u108 108),Z2880,Z2880⟩⟩,⟨⟨Z471,Z3881,(R (R Z7823 u44 44) u108 108),Z471⟩,⟨Z1304,(R Z5187 u120 120),Z1304,Z1304⟩,⟨Z2172,(R (R Z6084 u44 44) u108 108),Z2172,Z2172⟩,⟨(R Z3097 u44 44),Z7156,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z706,(R Z4640 u120 120),Z706,Z706⟩,⟨Z1500,Z5345,Z1500,Z1500⟩,⟨(R Z2398 u102 102),Z6672,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3258 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z150,Z3551,(R (R Z7625 u44 44) u108 108),Z150⟩,⟨Z974,(R Z4898 u120 120),Z974,Z974⟩,⟨Z1831,(R (R Z5581 u90 90) u120 120),Z1831,Z1831⟩,⟨Z2668,(R (R Z6876 u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3737,(R Z7727 u116 116),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u87 Z1167 87),(R Z5070 u120 120),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R (R Z2079 u102 102) u120 120),(R (R Z5801 u38 38) u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u113 Z2956 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z4058 u76 76),(R (R (R Z7847 u44 44) u108 108) u116 116),Z512⟩,⟨Z1376,(R Z5225 u90 90),Z1376,Z1376⟩,⟨Z2230,(R Z6212 u82 82),Z2230,Z2230⟩,⟨(R u127 Z3154 127),(R Z7179 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z722,(R Z4754 u90 90),Z722,Z722⟩,⟨Z1534,(R Z5379 u120 120),Z1534,Z1534⟩,⟨Z2495,(R Z6731 u82 82),Z2495,Z2495⟩,⟨(R u127 Z3296 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3375,Z7421,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4789,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5406,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2531 113),(R Z6762 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z190,Z3616,Z7651,Z190⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z4943 u38 38) u76 76) u102 102),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R Z1896 u38 38),Z5668,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2753,(R Z6907 u82 82),Z2753,Z2753⟩⟩,⟨⟨Z390,Z3795,(R (R Z7762 u44 44) u108 108),Z390⟩,⟨Z1235,(R (R Z5112 u90 90) u120 120),Z1235,Z1235⟩,⟨Z2119,Z5833,Z2119,Z2119⟩,⟨(R Z3013 u90 90),Z7111,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z618,Z4292,Z618,Z618⟩,⟨(R u32 Z1412 32),Z5276,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2344,Z6451,Z2344,Z2344⟩,⟨Z3214,(R Z7220 u82 82),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3454,(R (R Z7481 u44 44) u108 108),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4835 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,(R (R Z5529 u90 90) u120 120),Z1765,Z1765⟩,⟨(R u49 Z2548 49),(R Z6826 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3660,(R (R (R Z7679 u44 44) u108 108) u116 116),(R u65 Z237 65)⟩,⟨Z1076,(R (R Z4988 u76 76) u120 120),Z1076,Z1076⟩,⟨Z2007,(R (R Z5754 u38 38) u102 102),Z2007,Z2007⟩,⟨Z2806,Z6982,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3858,(R (R Z7790 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1292,(R (R Z5159 u38 38) u102 102),Z1292,Z1292⟩,⟨Z2146,(R Z5863 u120 120),Z2146,Z2146⟩,⟨(R u127 Z3057 127),Z7135,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z688,(R (R Z4556 u38 38) u102 102),Z688,Z688⟩,⟨(R Z1471 u31 31),(R Z5328 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2377,(R (R Z6584 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u63 Z3237 63),(R Z7240 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3503,Z7590,(R u1 Z104 1)⟩,⟨(R u87 Z948 87),Z4876,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1813,(R Z5562 u90 90),Z1813,Z1813⟩,⟨(R u113 Z2636 113),Z6849,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z287,Z3701,(R (R Z7707 u44 44) u108 108),Z287⟩,⟨Z1094,(R (R Z5039 u76 76) u120 120),Z1094,Z1094⟩,⟨Z2047,(R Z5787 u120 120),Z2047,Z2047⟩,⟨(R u49 Z2921 49),(R Z7031 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z478,(R Z3976 u76 76),(R Z7830 u116 116),Z478⟩,⟨Z1308,Z5196,Z1308,Z1308⟩,⟨Z2182,Z6120,Z2182,Z2182⟩,⟨(R Z3119 u116 116),Z7162,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z710,(R Z4684 u120 120),Z710,Z710⟩,⟨(R u32 Z1504 32),Z5350,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6688 u44 44) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3265 63),(R Z7258 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z161,Z3560,Z7632,Z161⟩,⟨Z978,(R Z4902 u120 120),Z978,Z978⟩,⟨Z1845,(R Z5595 u120 120),Z1845,Z1845⟩,⟨Z2673,(R Z6884 u82 82),Z2673,Z2673⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3746,Z7734,(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5076,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2083,(R (R Z5805 u38 38) u102 102),Z2083,Z2083⟩,⟨Z2966,(R (R Z7063 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4112 u76 76) u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1390 u95 95),(R Z5231 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2237 u108 108),(R Z6232 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3165 127),(R Z7189 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4761,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5383 u38 38) u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2504,Z6736,Z2504,Z2504⟩,⟨Z3320,(R Z7289 u82 82),Z3320,Z3320⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37063 ok37063)
