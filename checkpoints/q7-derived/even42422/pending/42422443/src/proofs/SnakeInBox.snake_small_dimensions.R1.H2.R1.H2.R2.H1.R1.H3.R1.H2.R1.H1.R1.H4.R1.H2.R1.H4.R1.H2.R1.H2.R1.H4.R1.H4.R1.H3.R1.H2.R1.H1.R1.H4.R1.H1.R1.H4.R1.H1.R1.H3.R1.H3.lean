import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s38113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 8707908119275567382548) (lf 57349)) (node (lf 221199) (lf 774698305040252944) (lf 221199) (lf 221199)) (node (lf 1630403) (lf 8855419039062914973748) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 122608834625596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731907719) (lf 3490133) (lf 882798990016872490) (lf 9731907719)) (node (lf 15570616456) (lf 9298275985030361579536) (lf 15570616456) (lf 15570616456)) (node (lf 1695823) (lf 1080987063388209216) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 1099005860212703327) (lf 1958119) (lf 1958119))) (node (node (lf 88520417976457) (lf 981891930814890000) (lf 1098999263142838332) (lf 88520417976457)) (node (lf 102816485367955) (lf 8043555121041219354652) (lf 102816485367955) (lf 102816485367955)) (node (lf 1843415) (lf 882780300131205128) (lf 1843415) (lf 1843415)) (node (lf 16712130775) (lf 7748299120674179547148) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330428900450345598996) (lf 117660831105088) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 9297978762848117375020) (lf 31339772813337) (lf 31339772813337)) (node (lf 778327) (lf 1062972117538930708) (lf 778327) (lf 778327)) (node (lf 1153060609606975724) (lf 8560280119092047478796) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1335431) (lf 3244337) (lf 1098976173398310948) (lf 1335431)) (node (lf 1318945) (lf 8264952072126085890064) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 8855364996966898057270) (lf 127008023109831) (lf 127008023109831)) (node (lf 1908965) (lf 1004413780731969604) (lf 1908965) (lf 1908965))) (node (node (lf 5033517067) (lf 3514795) (lf 9002902918560800620594) (lf 5033517067)) (node (lf 4094009387) (lf 9150359763266782461976) (lf 4094009387) (lf 4094009387)) (node (lf 925793) (lf 8855446074954330406990) (lf 925793) (lf 925793)) (node (lf 140753663541480) (lf 666607515668217864) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 12013756563) (lf 1080971123154092056) (lf 8707854102468317904964) (lf 12013756563)) (node (lf 33538661834789) (lf 8264979100320919928860) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357895706) (lf 1004384090159480844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710125199416) (lf 1098955282677268492) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 101715631349897) (lf 117658683621460) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622745) (lf 8265069181109560524844) (lf 12416622745) (lf 12416622745)) (node (lf 106994141370981130044981282) (lf 122610311200804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 1098959680723779604) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 909834881834975268) (lf 4630814725)) (node (lf 15100813457) (lf 927820693310537744) (lf 15100813457) (lf 15100813457)) (node (lf 6107521035) (lf 1116994970222854202) (lf 6107521035) (lf 6107521035)) (node (lf 16846250187) (lf 1004423676470984774) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720907) (lf 3277173) (lf 7453367412465659838520) (lf 86321394720907)) (node (lf 59926403915789) (lf 927825091357048856) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953375891) (lf 1117024657037197396) (lf 120410953375891) (lf 120410953375891)) (node (lf 9224480056519836713138) (lf 828737102253850632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 86321931657363) (lf 927836092177694764) (lf 9002956974950468698186) (lf 86321931657363)) (node (lf 101716973740181) (lf 1116978477548601372) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321755) (lf 945832893937762316) (lf 6510321755) (lf 6510321755)) (node (lf 9445854497302812360888) (lf 7453313345080875483148) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111115) (lf 1135026965952036954) (lf 14698111115) (lf 14698111115)) (node (lf 35738222026805) (lf 9150666019036560490540) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 1062972118746890278) (lf 1876069) (lf 1876069)) (node (lf 8657838145) (lf 7748461254658811691028) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 1098999263142838308) (lf 11208302727)) (node (lf 1324114369164140578) (lf 1008885487811330064) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 6241738821) (lf 963883575726948416) (lf 6241738821) (lf 6241738821)) (node (lf 1135039063399416036) (lf 990907373118521426) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723143) (lf 3539325) (lf 990899676335603772) (lf 5301723143)) (node (lf 15973269646) (lf 8265105198911463276568) (lf 15973269646) (lf 15973269646)) (node (lf 64327672045589) (lf 9298240000213807661152) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028069) (lf 8707745983091911983112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730988573316399126) (lf 810742495222071340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 68725718556701) (lf 1004403881905946644) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366077) (lf 8117450174931155845132) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506572230797) (lf 8855121781696298680336) (lf 121506572230797) (lf 121506572230797)) (node (lf 33538661785629) (lf 1080962874132135988) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443547845) (lf 1004423675128807474) (lf 16443547845) (lf 16443547845)) (node (lf 3326217) (lf 8560172037099036901396) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548869) (lf 3195173) (lf 93462515236900) (lf 548869)) (node (lf 86441664369572614215221262) (lf 8043555114444149587984) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 9150666023434607001652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311524) (lf 122609640030268) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 1122439) (lf 3490135) (lf 8707908131370195288106) (lf 1122439)) (node (lf 1400875) (lf 8264843990133075312664) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1135039055815114816) (lf 113813078204559) (lf 113813078204559)) (node (lf 925807) (lf 630578717038575624) (lf 925807) (lf 925807))) (node (node (lf 87970662170764) (lf 1080971122617221136) (lf 8117459212916736180292) (lf 87970662170764)) (node (lf 133603213631667) (lf 9297933718055750565916) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761433) (lf 909801897895477256) (lf 1761433) (lf 1761433)) (node (lf 16577781975) (lf 9002677717688710758412) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 136352529055808) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524279136281) (lf 8855274919476792344620) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827031) (lf 122607492284452) (lf 1827031) (lf 1827031)) (node (lf 1153060609204256988) (lf 9003056020057410568204) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1335443) (lf 3227955) (lf 945857082320945188) (lf 1335443)) (node (lf 6509830173) (lf 819734301314039824) (lf 6509830173) (lf 6509830173)) (node (lf 1908935) (lf 8043744286519220420662) (lf 1908935) (lf 1908935)) (node (lf 2040041) (lf 1004423676336767044) (lf 2040041) (lf 2040041))) (node (node (lf 13624254603) (lf 3309923) (lf 9003001997752602951730) (lf 13624254603)) (node (lf 24741897609229) (lf 7600869289869380583448) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271053890732048) (lf 9298239990318203011150) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 7852679219) (lf 9002677715489687502856) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 878300893853155356) (lf 9003074065242245660740) (lf 1220629)) (node (lf 64324987412517) (lf 927827290380304412) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733373595) (lf 765688908842614796) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130793) (lf 7231889365801174908940) (lf 16712130793) (lf 16712130793))) (node (node (lf 6789122479188201341064) (lf 123158389325908) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1531963) (lf 1080958476085788716) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 129757338239012) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 8707628896098669903892) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 1062957271447273508) (lf 10000375941)) (node (lf 352291) (lf 1008885487811166224) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 1008908577555513402) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1941613) (lf 1098987168514957382) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743109) (lf 3375481) (lf 8707746009480191049784) (lf 95117487743109)) (node (lf 15839109290) (lf 1080947480969347096) (lf 15839109290) (lf 15839109290)) (node (lf 981902380672499858) (lf 9150566962934502342742) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 68727597867061) (lf 9002839845076273135624) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339658901) (lf 1008900885470511148) (lf 8707908148962381332554) (lf 99516339658901)) (node (lf 101167217918100) (lf 8855401011470265925660) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725718605909) (lf 1044912086343999500) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 8707691942095406694412) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 1135030264486920288) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 819754093865517108) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258149) (lf 1004411579963850794) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 9002839851673342902292) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11208417415) (lf 3178833) (lf 9002812839971183280166) (lf 11208417415)) (node (lf 1368199) (lf 8043744265628499492880) (lf 1368199) (lf 1368199)) (node (lf 6241738765) (lf 117653516222528) (lf 6241738765) (lf 6241738765)) (node (lf 1135037413930598572) (lf 1062964968028889170) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13892722831) (lf 3441023) (lf 990900775847247932) (lf 13892722831)) (node (lf 7583670289) (lf 8265123213309972791320) (lf 7583670289) (lf 7583670289)) (node (lf 65426781003847) (lf 122608834625599) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135043461982863588) (lf 8117513223126915891208) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429659287) (lf 1116999922186387510) (lf 14429659287) (lf 14429659287)) (node (lf 101717107859607) (lf 8264952087519248678956) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709890977949) (lf 1004410478975811604) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672658419772) (lf 8117459182130410602508) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572181645) (lf 6641530507245635469328) (lf 121506572181645) (lf 121506572181645)) (node (lf 95509714816837451367415836) (lf 8265069185507607035956) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986815079) (lf 1099000916571226162) (lf 7986815079) (lf 7986815079)) (node (lf 3293461) (lf 9002902902068126203924) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326245) (lf 1044928579017981988) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 9297933711458680799248) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 927841584031465526) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175145191) (lf 127558314950716) (lf 16175145191) (lf 16175145191))) (node (node (lf 10268778629) (lf 3490139) (lf 882803388063383602) (lf 10268778629)) (node (lf 15772000427) (lf 6862963498122637312024) (lf 15772000427) (lf 15772000427)) (node (lf 1071978770998018190) (lf 1008919572671791182) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 925801) (lf 7231754255613330292744) (lf 925801) (lf 925801))) (node (node (lf 5570207763) (lf 878300893584719896) (lf 8117477227315245695044) (lf 5570207763)) (node (lf 8929043885775664726162) (lf 8264952078723155656732) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711950489) (lf 1004423672310235144) (lf 16711950489) (lf 16711950489)) (node (lf 2039929) (lf 76969840771084) (lf 2039929) (lf 2039929))) (node (node (lf 10268893321) (lf 963883583041880142) (lf 10268893321) (lf 10268893321)) (node (lf 66524816023577) (lf 963864884029161516) (lf 66524816023577) (lf 66524816023577)) (node (lf 17248821469) (lf 122608700391460) (lf 17248821469) (lf 17248821469)) (node (lf 1007711) (lf 828743699055018004) (lf 1007711) (lf 1007711)))) (node (node (node (lf 872488965) (lf 3424567) (lf 1098979471933243428) (lf 872488965)) (node (lf 4362346513) (lf 9150404794865009737744) (lf 4362346513) (lf 4362346513)) (node (lf 1613961) (lf 8855446061760190873654) (lf 1613961) (lf 1613961)) (node (lf 7181262891) (lf 1062972120760156228) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3228009) (lf 891813885987225656) (lf 13624369291)) (node (lf 4094009381) (lf 9150395792063801491480) (lf 4094009381) (lf 4094009381)) (node (lf 63228026200147) (lf 1117010363385823316) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 882780298319003656) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 107212853379100) (lf 8560280150977884684358) (lf 46731190542357)) (node (lf 64325524332597) (lf 1116978477548437532) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407790235) (lf 76972189777932) (lf 138003407790235) (lf 138003407790235)) (node (lf 17249018101) (lf 9002776796880513089548) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107389979) (lf 981902377450422358) (lf 6107389979) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 8855401020266358947884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 8658067569) (lf 7748434233061047418900) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1044946171204288548) (lf 1105927)) (node (lf 1466531) (lf 927820693713305616) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 8043744288718243676218) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623630630956) (lf 990902975072010314) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 702640716170477700) (lf 3539321) (lf 8560235107285029503032) (lf 702640716170477700)) (node (lf 15839109260) (lf 8265069170114444247064) (lf 15839109260) (lf 15839109260)) (node (lf 51132995625029) (lf 9298167937122211463254) (lf 51132995625029) (lf 51132995625029)) (node (lf 112434676557187077582389332) (lf 945830694041911304) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 702645114753925252) (lf 981883680853491747) (lf 9003002015344788996178) (lf 702645114753925252)) (node (lf 134152566751380) (lf 9298140883638609985564) (lf 134152566751380) (lf 134152566751380)) (node (lf 6510321749) (lf 1098955282677751820) (lf 6510321749) (lf 6510321749)) (node (lf 16980598971) (lf 945832893065166860) (lf 16980598971) (lf 16980598971))) (node (node (lf 85835946946058649289785356) (lf 5756068777307456864272) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 68723570860077) (lf 837768492375031860) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564549) (lf 1004403883919212594) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 945837291111677972) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122313) (lf 3293521) (lf 7305793449980110340134) (lf 1122313)) (node (lf 12282290311) (lf 8265123208911926280208) (lf 12282290311) (lf 12282290311)) (node (lf 565261) (lf 136347495596096) (lf 565261) (lf 565261)) (node (lf 7449960527) (lf 1044956066809110620) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706439) (lf 878300893047848976) (lf 1044946171204288572) (lf 13892706439)) (node (lf 167133284139024) (lf 9298275989428408090648) (lf 167133284139024) (lf 167133284139024)) (node (lf 14430134471) (lf 1004384089891045384) (lf 14430134471) (lf 14430134471)) (node (lf 1135041812513980596) (lf 9003001974662858768392) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 14429642887) (lf 14429642887)) (node (lf 135801968320663) (lf 819749694476828716) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160135155868) (lf 1004413777510744084) (lf 123160135155868) (lf 123160135155868)) (node (lf 139105067245805) (lf 7748542315054057996300) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990879889489084556) (lf 7895909104260166680592) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362575929) (lf 1008905279020630068) (lf 4362575929) (lf 4362575929)) (node (lf 16040927463) (lf 1004418177973239864) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 8707773011286746021908) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 97860561813540) (lf 1335429)) (node (lf 1237135) (lf 7600869285471334072336) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 1080963973643763766) (lf 15503843527) (lf 15503843527)) (node (lf 1908967) (lf 134155384815676) (lf 1908967) (lf 1908967))) (node (node (lf 10268844169) (lf 3375457) (lf 1062947375842558002) (lf 10268844169)) (node (lf 15772115115) (lf 7895981166252251250712) (lf 15772115115) (lf 15772115115)) (node (lf 647185) (lf 8855401038958056620110) (lf 647185) (lf 647185)) (node (lf 1153054011731837160) (lf 8707493781512778776584) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12013707411) (lf 107212584943640) (lf 8117513256112264724548) (lf 12013707411)) (node (lf 33538930286643) (lf 819740899725983772) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 1062972116733624328) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 945832893064970252) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805780629) (lf 1080977171206242382) (lf 10805780629) (lf 10805780629)) (node (lf 136901614297269) (lf 1116987273641459756) (lf 136901614297269) (lf 136901614297269)) (node (lf 876647) (lf 122609103093796) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 945837291111481364) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 120952453562404) (lf 1409392645)) (node (lf 10805813393) (lf 8043618164838932889616) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 102260219052090) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1004413780866187334) (lf 15906726091) (lf 15906726091))) (node (node (lf 1946296333) (lf 3244397) (lf 1044936275599523896) (lf 1946296333)) (node (lf 7315365933) (lf 8264961083723387158552) (lf 7315365933) (lf 7315365933)) (node (lf 102158438002440724053245970) (lf 1135026961187029076) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 1098953083654012936) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980732527781374738436) (lf 1080971123422527516) (lf 9003074066341757288518) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 8855364982673246896156) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029609626) (lf 891789698409218060) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16712114361) (lf 9002812825677532119052) (lf 16712114361) (lf 16712114361))) (node (node (lf 14698127515) (lf 1080981571400237142) (lf 14698127515) (lf 14698127515)) (node (lf 102816283967642) (lf 9298140892434703007788) (lf 102816283967642) (lf 102816283967642)) (node (lf 1925283) (lf 1004411579695415334) (lf 1925283) (lf 1925283)) (node (lf 8658034785) (lf 828743699323617300) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 1062964968028782628) (lf 4764803079)) (node (lf 10773348927598900822020) (lf 8855364976076177129488) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614469) (lf 9298167921729048674362) (lf 614469) (lf 614469)) (node (lf 139104396091621) (lf 1062960569982378058) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 774704907479523460) (lf 3391869) (lf 9003002001051137835064) (lf 774704907479523460)) (node (lf 16040386703) (lf 1008889885857841176) (lf 16040386703) (lf 16040386703)) (node (lf 46734814781461) (lf 8855446081551400173658) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187076642734132) (lf 1098953083654209544) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 810733705035423876) (lf 1135014320561684532) (lf 9003074078436385194076) (lf 810733705035423876)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321693) (lf 1004393986301149204) (lf 6510321693) (lf 6510321693)) (node (lf 16846250171) (lf 1098955282677465100) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663780156267462668) (lf 684626312492679184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 927840484519837748) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443580645) (lf 1004411580500721714) (lf 16443580645) (lf 16443580645)) (node (lf 3326211) (lf 1098959680723976212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188963496369373188) (lf 3277139) (lf 9002893904764476096550) (lf 1188963496369373188)) (node (lf 15637733513) (lf 9150593946049359642640) (lf 15637733513) (lf 15637733513)) (node (lf 7315628101) (lf 1080981565829988416) (lf 7315628101) (lf 7315628101)) (node (lf 1974511) (lf 1098999263142862940) (lf 1974511) (lf 1974511))) (node (node (lf 1140957193) (lf 107212047908880) (lf 1062964968028782652) (lf 1140957193)) (node (lf 92487031319405306755432466) (lf 774704902110019612) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14430036119) (lf 1004400582565707784) (lf 14430036119) (lf 14430036119)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 13745439023113) (lf 1135014320964337722) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986675685179542) (lf 8043600165833586163756) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138553499295900) (lf 1004423673115541524) (lf 138553499295900) (lf 138553499295900)) (node (lf 141304224719069) (lf 9002920912068589207564) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 270359) (lf 9297861653864642740240) (lf 270359) (lf 270359)) (node (lf 581699) (lf 8265105214304626065460) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 1062972119954849848) (lf 16040911015) (lf 16040911015)) (node (lf 3440925) (lf 9002956945263654748180) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90117) (lf 3490079) (lf 9003056024455457079316) (lf 90117)) (node (lf 516123) (lf 7600833256674315042832) (lf 516123) (lf 516123)) (node (lf 1663171) (lf 8855446060660679245876) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 111057050353724) (lf 1908841) (lf 1908841))) (node (node (lf 9731907719) (lf 3359063) (lf 909820588183748650) (lf 9731907719)) (node (lf 127555698213000) (lf 6346382606463792283672) (lf 127555698213000) (lf 127555698213000)) (node (lf 5302214727) (lf 1117015860944044096) (lf 5302214727) (lf 5302214727)) (node (lf 1958095) (lf 1099005867393450088) (lf 1958095) (lf 1958095))) (node (node (lf 720655664502898824) (lf 1008895936393117712) (lf 1062977062656868412) (lf 720655664502898824)) (node (lf 133603213615283) (lf 8264916049926136627228) (lf 133603213615283) (lf 133603213615283)) (node (lf 16711950551) (lf 1004410478170505224) (lf 16711950551) (lf 16711950551)) (node (lf 16712130743) (lf 8117234002149041668108) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428896601853558792) (lf 123158389325888) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136309) (lf 837764092986343468) (lf 66524279136309) (lf 66524279136309)) (node (lf 778319) (lf 1098959680724262932) (lf 778319) (lf 778319)) (node (lf 1153060609606975708) (lf 8707854071681992327180) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1204363) (lf 3326257) (lf 101159096746020) (lf 1204363)) (node (lf 2214830105) (lf 8855247882485865283600) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 1008906378532257846) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081641) (lf 945863680263340100) (lf 16712081641) (lf 16712081641))) (node (node (lf 9597722763) (lf 3539297) (lf 9002920932959310135346) (lf 9597722763)) (node (lf 3020251149) (lf 9297933715856727310360) (lf 3020251149) (lf 3020251149)) (node (lf 794641) (lf 9150593980134220103758) (lf 794641) (lf 794641)) (node (lf 140753663525096) (lf 7231790284410349322248) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 14161240211) (lf 1116999920173121560) (lf 9003002007648207601732) (lf 14161240211)) (node (lf 33538661834773) (lf 8855274910680699322396) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510733439179) (lf 76972189581324) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 7231871351402665394188) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10805780617) (lf 117660831105108) (lf 10805780617) (lf 10805780617)) (node (lf 16711622837) (lf 8855364991469339918380) (lf 16711622837) (lf 16711622837)) (node (lf 1892581) (lf 127550328922148) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 7231871355800711905300) (lf 2056415) (lf 2056415)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 945863679390810148) (lf 9463472261)) (node (lf 1008894837687255184) (lf 79170474868752) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 58829979639883) (lf 1135009369000771642) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 1044957722384859206) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743115) (lf 3309941) (lf 7748515317645549535288) (lf 95117487743115)) (node (lf 90673421238057828838834188) (lf 83568521379864) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 133605092909203) (lf 1135039055815114836) (lf 133605092909203) (lf 133605092909203)) (node (lf 2007157) (lf 7231952413996934955016) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 927848737165393964) (lf 8560280153176907939914) (lf 99516071190675)) (node (lf 134702591025331) (lf 1134992876326518812) (lf 134702591025331) (lf 134702591025331)) (node (lf 68725987057755) (lf 1004418175020449804) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 7748461250260765179916) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 1080987066810892384) (lf 14698373275) (lf 14698373275)) (node (lf 35738222026797) (lf 9298239971626505338924) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315726437) (lf 1098969576328912934) (lf 7315726437) (lf 7315726437)) (node (lf 17249050873) (lf 8117396136133673811988) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 1062977062656868388) (lf 13355786375)) (node (lf 1324114368157466630) (lf 1080943082922999824) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 7315480645) (lf 1008919572671742016) (lf 7315480645) (lf 7315480645)) (node (lf 9298240007368016167084) (lf 1004423677276291154) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956875) (lf 3359103) (lf 1044942872669356092) (lf 9731956875)) (node (lf 130853293572238) (lf 8855401009271242670104) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327135043605) (lf 9298276037806919712880) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104933028021) (lf 9002893888271801679880) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10268893331) (lf 981891933365026870) (lf 10268893331) (lf 10268893331)) (node (lf 101717107957927) (lf 810742496564248620) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389369885) (lf 81370236289044) (lf 8389369885) (lf 8389369885)) (node (lf 68727329235005) (lf 8560172032700990390284) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 88521223348365) (lf 9150269686876188377104) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 1116991671687970868) (lf 68723570810925) (lf 68723570810925)) (node (lf 1099008067021611204) (lf 1044957721042681906) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244301) (lf 8707745989688981749780) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 90119) (lf 3227941) (lf 882798990016725028) (lf 90119)) (node (lf 1319067) (lf 8264916043329066860560) (lf 1319067) (lf 1319067)) (node (lf 125357547602052) (lf 9298239976024551850036) (lf 125357547602052) (lf 125357547602052)) (node (lf 1621361844068098150) (lf 120952655151164) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 84122371432581) (lf 3359067) (lf 828760191998033970) (lf 84122371432581)) (node (lf 90068884532266470469812234) (lf 8855139800492854706200) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717199) (lf 1135043453861691456) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584194665) (lf 6272523563778688778248) (lf 7584194665) (lf 7584194665))) (node (node (lf 87970662170760) (lf 1116999919636250640) (lf 8707755023276515573828) (lf 87970662170760)) (node (lf 133602945163411) (lf 6862999529118679597084) (lf 133602945163411) (lf 133602945163411)) (node (lf 16711868569) (lf 1004413776705437704) (lf 16711868569) (lf 16711868569)) (node (lf 16577781943) (lf 747674506507878412) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 138551552344128) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953542169) (lf 9297996777246626889772) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827023) (lf 122607894986788) (lf 1827023) (lf 1827023)) (node (lf 1056887) (lf 9003074034455920082956) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1597587) (lf 3277107) (lf 990893079265738788) (lf 1597587)) (node (lf 2214797329) (lf 819734302656217104) (lf 2214797329) (lf 2214797329)) (node (lf 1630345) (lf 8265105215404137693238) (lf 1630345) (lf 1630345)) (node (lf 1925227) (lf 1044942872669577284) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3342691) (lf 9003056040948131495986) (lf 11476787339)) (node (lf 59926403964965) (lf 810731501447970840) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728595) (lf 981902372551442516) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 765686706262540296) (lf 8255332435) (lf 8255332435))) (node (node (lf 46730922074131) (lf 878301993364799516) (lf 7748542346939895201862) (lf 46730922074131)) (node (lf 64324987412501) (lf 85767544635420) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139035) (lf 801717705861644300) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905775456441) (lf 7748398199865981878284) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1269787) (lf 131954482479188) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 1116987273641623596) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 134148203995172) (lf 1876131) (lf 1876131)) (node (lf 1153058960071049438) (lf 6789203541226405904404) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 1098986069003108388) (lf 13221601413)) (node (lf 417827) (lf 1080943082922835984) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 1080966172667183162) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533805) (lf 1099000917913403462) (lf 8389533805) (lf 8389533805))) (node (node (lf 95118293082253) (lf 3424633) (lf 9002893914660080746552) (lf 95118293082253)) (node (lf 129753983303820) (lf 1116976278525181976) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089988771729391762) (lf 9298140915524447191126) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528306045013) (lf 882780298319200264) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 99516071190661) (lf 1008913530458210348) (lf 9003056054142271029322) (lf 99516071190661)) (node (lf 134152768102578) (lf 9150548916650155622428) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133398294557) (lf 1044957718492545036) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599027) (lf 9002839847275296391180) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 1117024662070427760) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064504349) (lf 8855256909476329340980) (lf 33539064504349) (lf 33539064504349)) (node (lf 7852630117) (lf 909820589593149482) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 882786895388966932) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3211601) (lf 882796790993616934) (lf 13355901063)) (node (lf 1892519) (lf 8265105194513416765456) (lf 1892519) (lf 1892519)) (node (lf 7315480589) (lf 119852807913536) (lf 7315480589) (lf 7315480589)) (node (lf 1135039063399366828) (lf 1062972121699680338) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1171595) (lf 3506559) (lf 1044943972181000252) (lf 1171595)) (node (lf 7583834129) (lf 8855446045267516456984) (lf 7583834129) (lf 7583834129)) (node (lf 12617996332616565440534) (lf 630578720997998600) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513076) (lf 9002956938666584981512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12282159251) (lf 1135014320695902262) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669479) (lf 8855247897879028072492) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 891794096455729172) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 8560181039900245147660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720662262378037388) (lf 6862891436130552741904) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532543) (lf 8855364995867386429492) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 122607895019576) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 7748542319452104507412) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1106053) (lf 3162407) (lf 1062942977795899428) (lf 1106053)) (node (lf 1269911) (lf 6715425569931664982032) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 100061195796534) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145191) (lf 129749620613180) (lf 16175145191) (lf 16175145191))) (node (node (lf 10268778629) (lf 3539291) (lf 909824986230259762) (lf 10268778629)) (node (lf 102815948431499) (lf 774702703086764056) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 1080977167783460942) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1056881) (lf 7305541231908302716936) (lf 1056881) (lf 1056881))) (node (node (lf 5570453523) (lf 878301993096364056) (lf 8560199085085080240196) (lf 5570453523)) (node (lf 8929061900174174208146) (lf 8855247889082935050268) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2039961) (lf 1044909887320743944) (lf 2039961) (lf 2039961)) (node (lf 70926621122665) (lf 882782497342259212) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416393367) (lf 981897981551394894) (lf 12416393367) (lf 12416393367)) (node (lf 11511308769138242387992) (lf 981879282807078956) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 15101304993) (lf 108858027065380) (lf 15101304993) (lf 15101304993)) (node (lf 974943) (lf 81367887282196) (lf 974943) (lf 974943)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 107756703416356) (lf 1409359877)) (node (lf 6509830161) (lf 9297978747454954586128) (lf 6509830161) (lf 6509830161)) (node (lf 15637979273) (lf 9150593966940080570422) (lf 15637979273) (lf 15637979273)) (node (lf 109412288176133265261412394) (lf 1098986069003329604) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624500363) (lf 3309929) (lf 909828284765143096) (lf 13624500363)) (node (lf 3020201997) (lf 9297969744653746339864) (lf 3020201997) (lf 3020201997)) (node (lf 63228026216531) (lf 1135024762163740756) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 990866690986508296) (lf 16443662547) (lf 16443662547))) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 8707854103567829532742) (lf 46732801155093)) (node (lf 31339638464533) (lf 1134992876326354972) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675210) (lf 122604942229516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956283577) (lf 6789203536828359393292) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537361555) (lf 981902379597906006) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 9298122878036193493036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 1004403883113906214) (lf 1892515) (lf 1892515)) (node (lf 8658067553) (lf 8560090972305744085012) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1062960569982205988) (lf 1006706695)) (node (lf 10773132750418740527108) (lf 7896134284241535614992) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1053955576127045770) (lf 8265105217603160948794) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091627) (lf 1004423676739420234) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774698310208405636) (lf 3187075) (lf 8707809059874974351416) (lf 774698310208405636)) (node (lf 11476983951) (lf 8855364980474223640600) (lf 11476983951) (lf 11476983951)) (node (lf 64327672045651) (lf 9150666042126304673878) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389300) (lf 990866690986704904) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 810733705035423890) (lf 981891933230809140) (lf 9003056058540317540434) (lf 810733705035423890)) (node (lf 134152768102548) (lf 8855446047466539712540) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725987057749) (lf 1099000914021089292) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 990868890009960460) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127537679366701088780) (lf 6346364587667236257808) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 8264979113515059462196) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 122607492366386) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 990873288056471572) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3342673) (lf 7453367402570055188518) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 8855419019271705673744) (lf 15503646887) (lf 15503646887)) (node (lf 893021) (lf 138546787287104) (lf 893021) (lf 893021)) (node (lf 16175194347) (lf 1044957723861254236) (lf 16175194347) (lf 16175194347))) (node (node (lf 1695887) (lf 878301992559493136) (lf 1062960569982206012) (lf 1695887)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 16577650899) (lf 74773166325768) (lf 16577650899) (lf 16577650899)) (node (lf 1135043461982748852) (lf 8707908112678497615880) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 14429905047) (lf 981891933633462330) (lf 14429905047) (lf 14429905047)) (node (lf 828762948696850582) (lf 7600878308063751618604) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1135030266232520860) (lf 945837291984273428) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067245789) (lf 8117477196528920117260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990878240020267148) (lf 8264843985735028801552) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8657575997) (lf 1080962874132299828) (lf 8657575997) (lf 8657575997)) (node (lf 16577798375) (lf 1004423675531460664) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 9002920916466635718676) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 990889780730806308) (lf 1597573)) (node (lf 1826967) (lf 810727103401459728) (lf 1826967) (lf 1826967)) (node (lf 13893165191) (lf 1116992771199598646) (lf 13893165191) (lf 13893165191)) (node (lf 16175145189) (lf 891820484734795844) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187977) (lf 3408225) (lf 1098976173398392882) (lf 1187977)) (node (lf 8633913990596238000266) (lf 8043555118842196099096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7584096335) (lf 9150548944137946316878) (lf 7584096335) (lf 7584096335)) (node (lf 1153054011731837160) (lf 666607514057605128) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161191059) (lf 963859940656201752) (lf 8560235113882099269700) (lf 14161191059)) (node (lf 31339638579237) (lf 8855256896282189807644) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626072694811) (lf 1098953083654496264) (lf 67626072694811) (lf 67626072694811)) (node (lf 13872528070710259515448) (lf 990868890009763852) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715094446217) (lf 1080977173353726030) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 1135001672419377196) (lf 12416639129) (lf 12416639129)) (node (lf 942183) (lf 115455096930340) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 990873288056274964) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2483134469) (lf 3440955) (lf 127550328635428) (lf 2483134469)) (node (lf 15100813469) (lf 8855274904083629555728) (lf 15100813469) (lf 15100813469)) (node (lf 6107553867) (lf 963872580610555962) (lf 6107553867) (lf 6107553867)) (node (lf 15906726059) (lf 945864779774967878) (lf 15906726059) (lf 15906726059))) (node (node (lf 3020038157) (lf 3285391) (lf 1062950674377441336) (lf 3020038157)) (node (lf 7315234829) (lf 8855256894083166552088) (lf 7315234829) (lf 7315234829)) (node (lf 102158438020455122562727954) (lf 1080987063388209236) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 8707628889501600137224) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840614172431630340) (lf 1116999920441557020) (lf 8117513259410799607882) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 981870486714220572) (lf 64325524299813) (lf 64325524299813)) (node (lf 9224371956382669815962) (lf 1004411577950584844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249018089) (lf 828739301277106188) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550627475) (lf 1135024766928781398) (lf 12550627475) (lf 12550627475)) (node (lf 137451504287914) (lf 8855446056262632734764) (lf 137451504287914) (lf 137451504287914)) (node (lf 1990851) (lf 1004413778718703654) (lf 1990851) (lf 1990851)) (node (lf 8658034753) (lf 7231952420594004721684) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 1098993765584617508) (lf 4765048839)) (node (lf 88255274414894044026257412) (lf 9150512881256066826256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 761931) (lf 9298239979323086733370) (lf 761931) (lf 761931)) (node (lf 132507057823917) (lf 1062972121162809418) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1171471) (lf 3416479) (lf 8707908139066776682552) (lf 1171471)) (node (lf 11409866894) (lf 1080947480969510936) (lf 11409866894) (lf 11409866894)) (node (lf 64327135158293) (lf 9150593986731289870426) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 7453367386077380771848) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237015) (lf 107214598045750) (lf 9003074085033454960744) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 9298275991627431346204) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057693) (lf 1004396185324437524) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846119099) (lf 7305793435686459179020) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736230924) (lf 7600743184681767469072) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 98961684168756) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638241477) (lf 909824987639660594) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 7453367392674450538516) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188963496839159814) (lf 3293523) (lf 8707773021182350671910) (lf 1188963496839159814)) (node (lf 15637880969) (lf 9298167898639304491024) (lf 15637880969) (lf 15637880969)) (node (lf 6241689613) (lf 1117010363385823296) (lf 6241689613) (lf 6241689613)) (node (lf 16040943823) (lf 1099000919389798492) (lf 16040943823) (lf 16040943823))) (node (node (lf 139277) (lf 927831143100301328) (lf 1098993765584617532) (lf 139277)) (node (lf 102816619602099) (lf 7600833263271384809500) (lf 102816619602099) (lf 102816619602099)) (node (lf 16577650839) (lf 1004403881100640264) (lf 16577650839) (lf 16577650839)) (node (lf 7986667575) (lf 6789068428839538032652) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 113262784528448) (lf 18143619751945) (lf 18143619751945)) (node (lf 1107986125593821334) (lf 8264961094718503436332) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 1044916484390510612) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 8117513225325939146764) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 270351) (lf 6641602564839673528336) (lf 270351) (lf 270351)) (node (lf 614467) (lf 8855401024664405458996) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1099000916973879352) (lf 16577781959) (lf 16577781959)) (node (lf 3490077) (lf 8560280123490093989908) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3522847) (lf 9003074038853966594068) (lf 155653)) (node (lf 778267) (lf 774698306382430224) (lf 778267) (lf 778267)) (node (lf 1728707) (lf 9150593965840568942644) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 122609103093820) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10268778631) (lf 3408215) (lf 1062942977796046890) (lf 10268778631)) (node (lf 127555698213000) (lf 702645109048705048) (lf 127555698213000) (lf 127555698213000)) (node (lf 7449731143) (lf 1135030259721961536) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 1099008059235991647) (lf 1974385) (lf 1974385))) (node (node (lf 720655664502898824) (lf 1008913528579162128) (lf 1099005860212703292) (lf 720655664502898824)) (node (lf 133602810945683) (lf 8855211860285916020764) (lf 133602810945683) (lf 133602810945683)) (node (lf 15101255833) (lf 891787499385962504) (lf 15101255833) (lf 15101255833)) (node (lf 16577880279) (lf 8559955859918876213260) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428900450345598984) (lf 131952334995520) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 7600896322462261133356) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843423) (lf 1099000914557960212) (lf 1843423) (lf 1843423)) (node (lf 1153060609606910172) (lf 9003001976861882023948) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1335435) (lf 3162419) (lf 882806686598234148) (lf 1335435)) (node (lf 2214830097) (lf 9150395787665754980368) (lf 2214830097) (lf 2214830097)) (node (lf 1630405) (lf 1080963973643927606) (lf 1630405) (lf 1630405)) (node (lf 16712081641) (lf 1004418178778546244) (lf 16712081641) (lf 16712081641))) (node (node (lf 10403029131) (lf 3162467) (lf 9002956961756329164850) (lf 10403029131)) (node (lf 7315234859) (lf 6715425574329711493144) (lf 7315234859) (lf 7315234859)) (node (lf 925713) (lf 9298167932724164952142) (lf 925713) (lf 925713)) (node (lf 1990771) (lf 7748299118475156291592) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 1135014318682636312) (lf 8707908145663846449220) (lf 14161436819)) (node (lf 64325524299827) (lf 9150422815860589019164) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003542139091) (lf 122604942032908) (lf 138003542139091) (lf 138003542139091)) (node (lf 16712130805) (lf 6789167508031340363788) (lf 16712130805) (lf 16712130805))) (node (node (lf 12416458905) (lf 119859854393428) (lf 12416458905) (lf 12416458905)) (node (lf 16711622809) (lf 9298086849239174463532) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 127558314950692) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 7748380189865518874644) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10000343173) (lf 3408193) (lf 990899676335603748) (lf 10000343173)) (node (lf 303139) (lf 963849490866372624) (lf 303139) (lf 303139)) (node (lf 58829174300683) (lf 8265069188806141919290) (lf 58829174300683) (lf 58829174300683)) (node (lf 15772246187) (lf 1062958370959122502) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 3342709) (lf 8117450199120411656248) (lf 95118293049483)) (node (lf 130303739125901) (lf 963853888912883736) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361344659) (lf 8265123247394833252438) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306159701) (lf 8117396129536604045320) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 99516339626131) (lf 107213927120940) (lf 8707854105766852788298) (lf 99516339626131)) (node (lf 134702322573461) (lf 8043744272225569259548) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555816989) (lf 990868890211549196) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 8117396131735627300876) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 1080987068958376032) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738222026781) (lf 9298276000423524368428) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 8560117993903508357140) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 1099005860212703268) (lf 11208351879)) (node (lf 10847144912192639614982) (lf 1116971880478834704) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033730061) (lf 1080977167783411776) (lf 5033730061) (lf 5033730061)) (node (lf 1080994218402152620) (lf 1044950569250971730) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956871) (lf 3383707) (lf 1062957271447273532) (lf 9731956871)) (node (lf 4362444817) (lf 9150548914451132366872) (lf 4362444817) (lf 4362444817)) (node (lf 12544308438262509879364) (lf 14965792804) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905641205941) (lf 8560199052099731406856) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268893319) (lf 1008913531129298998) (lf 10268893319) (lf 10268893319)) (node (lf 101717107957911) (lf 7896017206044386557996) (lf 101717107957911) (lf 101717107957911)) (node (lf 105181121531399715726983196) (lf 122605479100436) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68726792364093) (lf 8707745985290935238668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 121506840682645) (lf 9297843639466133225488) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570810909) (lf 1135006070465888308) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 1062947375842844722) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 9002893894868871446548) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 909820588183601188) (lf 155655)) (node (lf 1319063) (lf 8855211853688846254096) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 9298276004821570879540) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098148) (lf 122610311200828) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 9731907717) (lf 3391835) (lf 8707691962986127622194) (lf 9731907717)) (node (lf 12550774955) (lf 6641602569237720039448) (lf 12550774955) (lf 12550774955)) (node (lf 1071978770998051014) (lf 963883575726997582) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7584194665) (lf 6789032397843495747592) (lf 7584194665) (lf 7584194665))) (node (node (lf 1204243) (lf 1135014318145765392) (lf 9002902928456405270596) (lf 1204243)) (node (lf 6863008549520194945170) (lf 810733699129049116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 2040033) (lf 1004418174752014344) (lf 2040033) (lf 2040033)) (node (lf 16577650871) (lf 765688905285795852) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893333) (lf 113255335444515) (lf 10268893333) (lf 10268893333)) (node (lf 66524816023605) (lf 927836086473326636) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 14965768228) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 765693303332306964) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 1044936275599491108) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 7896026197850478526480) (lf 4362346521) (lf 4362346521)) (node (lf 15637995657) (lf 8855401025763917086774) (lf 15637995657) (lf 15637995657)) (node (lf 7315742795) (lf 1044957722250641476) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3178857) (lf 9003074055346641010738) (lf 13624270987)) (node (lf 33538124898317) (lf 8264952076524132401176) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618231379) (lf 1008923970718318676) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 801715503818375176) (lf 7718199347) (lf 7718199347))) (node (node (lf 46732801122323) (lf 107212853215260) (lf 8560199086184591867974) (lf 46732801122323)) (node (lf 33538930286629) (lf 1008892084880932892) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855819) (lf 1004400582834143244) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712130745) (lf 8560054939110678544396) (lf 16712130745) (lf 16712130745))) (node (node (lf 3959660571) (lf 136352529055828) (lf 3959660571) (lf 3959660571)) (node (lf 67624059232283) (lf 1135001672419541036) (lf 67624059232283) (lf 67624059232283)) (node (lf 1925351) (lf 134155384815652) (lf 1925351) (lf 1925351)) (node (lf 2105473) (lf 801722101559345172) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 990900775847247908) (lf 13221666949)) (node (lf 1368227) (lf 1116971880478670864) (lf 1368227) (lf 1368227)) (node (lf 120410416439435) (lf 1116994970223018042) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584194605) (lf 945866978798223434) (lf 7584194605) (lf 7584194605))) (node (node (lf 95118293049477) (lf 3449251) (lf 8117477220718175928376) (lf 95118293049477)) (node (lf 129753983303820) (lf 927825091759816728) (lf 129753983303820) (lf 129753983303820)) (node (lf 1089990970752647314) (lf 8855446079352376918102) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528305913909) (lf 891787497708158984) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99516339626117) (lf 107214463991860) (lf 9003074068540780544074) (lf 99516339626117)) (node (lf 1098979476296319124) (lf 9298122869240100470812) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369947) (lf 1062926485121916940) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 882782497342455820) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 1135039060579942512) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860085) (lf 9150404814656219037748) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315693637) (lf 990885382885965866) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 891794094777925652) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3244369) (lf 1062940778772791334) (lf 13356032135)) (node (lf 12282290311) (lf 8855401004873196158992) (lf 12282290311) (lf 12282290311)) (node (lf 761925) (lf 123151745450048) (lf 761925) (lf 761925)) (node (lf 1957999) (lf 1098993765584724050) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 878285499884830736) (lf 1062958370958917692) (lf 13892706443)) (node (lf 167130062749712) (lf 9150593950447406153752) (lf 167130062749712) (lf 167130062749712)) (node (lf 12618104422856248672278) (lf 1004379691844468744) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1135043461982863540) (lf 8560280116893024223240) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14429642899) (lf 927848738104918074) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 9150395803058917769260) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218653) (lf 1004411578487455764) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 8707754992490189996044) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117288054694580748428) (lf 702640711002193936) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 516155) (lf 9150512901047276126260) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 1004410481391730744) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 8117477200926966628372) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138821) (lf 3211559) (lf 1098971775351734308) (lf 1138821)) (node (lf 1269903) (lf 6862999522521609830416) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 963870381587300406) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016103) (lf 129757338239036) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122437) (lf 3277149) (lf 990889780730888242) (lf 1122437)) (node (lf 129205167038635) (lf 7600833261072361553944) (lf 129205167038635) (lf 129205167038635)) (node (lf 794703) (lf 8043744299713359953998) (lf 794703) (lf 794703)) (node (lf 132507192107241) (lf 8117197971152999383048) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 107212584779800) (lf 8707773037675025088580) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 9150395794262824747036) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354475983000) (lf 1044957718224109576) (lf 136354475983000) (lf 136354475983000)) (node (lf 66528306077753) (lf 891789696731217932) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954912905) (lf 1008919577168183374) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 1008900880973955116) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564941984) (lf 122608834625572) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 882786895388770324) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 108856349261860) (lf 2483101701)) (node (lf 6510092321) (lf 837748699823554576) (lf 6510092321) (lf 6510092321)) (node (lf 1908873) (lf 9150666024534118629430) (lf 1908873) (lf 1908873)) (node (lf 16040960235) (lf 1099000917779185732) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 945857082320977976) (lf 7453250302387237781643)) (node (lf 7315234853) (lf 819738699360550936) (lf 7315234853) (lf 7315234853)) (node (lf 102158438020456222141603906) (lf 1008926169741606996) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 1044909887320260616) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 981891931620196380) (lf 9003002008747719229510) (lf 46732801187861)) (node (lf 64325255864357) (lf 7896134290838605381660) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191345281055680184474) (lf 882782499154460684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16712114409) (lf 801717703512834060) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361547) (lf 1008923975214694486) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 8265123224305089069100) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 122606687060006) (lf 1990891) (lf 1990891)) (node (lf 8658067521) (lf 8707664924895688933396) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 1098989367538040868) (lf 1543577607)) (node (lf 10773348927599370608674) (lf 8043708236831480463376) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1053962173196812426) (lf 8855446063959214129210) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057873069) (lf 1044946171204460618) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 774704907479523466) (lf 3219847) (lf 9002956965054864048184) (lf 774704907479523466)) (node (lf 16040419495) (lf 963853888913047576) (lf 16040419495) (lf 16040419495)) (node (lf 51132995624981) (lf 9298239994716249522262) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434528969722038816768052) (lf 1044909887320457224) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 810731505810817156) (lf 1008913530995081268) (lf 9003074072938827055186) (lf 810731505810817156)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 53332555767837) (lf 81370236092436) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 1044912086343712780) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280084) (lf 6641512492847125954576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221977645) (lf 8855274923874838855732) (lf 35738221977645) (lf 35738221977645)) (node (lf 6778560549) (lf 882803389875388466) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 1044916484390223892) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 3162451) (lf 7748515307749944885286) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 9298140877041540218896) (lf 12416508041) (lf 12416508041)) (node (lf 761869) (lf 981902372551442496) (lf 761869) (lf 761869)) (node (lf 16175194343) (lf 1062970465587028060) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 878304191582781456) (lf 1098989367538040892) (lf 1187857)) (node (lf 32439284441139) (lf 6715389547731715719196) (lf 32439284441139) (lf 32439284441139)) (node (lf 14430134423) (lf 122604673597448) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 9003074032256896827400) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 1008913531397734458) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1107986675685277862) (lf 819749695819005996) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1135030266232520860) (lf 1004418175557320724) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 139105067180253) (lf 8560199054298754662412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 990879889489035404) (lf 8855139796094808195088) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96718788228421268288241696) (lf 1135006070466052148) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 1044957721445335096) (lf 15638257831) (lf 15638257831)) (node (lf 3375389) (lf 8117513229723985657876) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3457325) (lf 1044932977064558628) (lf 1138823)) (node (lf 1826959) (lf 7896017190651223769104) (lf 1826959) (lf 1826959)) (node (lf 15503909063) (lf 927841584434233398) (lf 15503909063) (lf 15503909063)) (node (lf 16712016101) (lf 1004411581708681284) (lf 16712016101) (lf 16712016101))) (node (node (lf 1253513) (lf 3440993) (lf 8707746006181656166450) (lf 1253513)) (node (lf 1417261) (lf 8264916047727113371672) (lf 1417261) (lf 1417261)) (node (lf 6510206993) (lf 9298122896727891165262) (lf 6510206993) (lf 6510206993)) (node (lf 132507124990184) (lf 6567707497755597504520) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12013723795) (lf 963877532842246168) (lf 8707809066472044118084) (lf 12013723795)) (node (lf 31339638579221) (lf 837755296893321244) (lf 31339638579221) (lf 31339638579221)) (node (lf 104575551798932480008470554) (lf 1099000913752653832) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872496543863466164280) (lf 1044912086343516172) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268876937) (lf 1117005970372755534) (lf 10268876937) (lf 10268876937)) (node (lf 16711622839) (lf 927836086876094508) (lf 16711622839) (lf 16711622839)) (node (lf 843843) (lf 122609640030244) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 1044916484390027284) (lf 2105567) (lf 2105567)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 129749620326436) (lf 2483200005)) (node (lf 10805780625) (lf 9150422809263519252496) (lf 10805780625) (lf 10805780625)) (node (lf 7181295691) (lf 1008908577555349562) (lf 7181295691) (lf 7181295691)) (node (lf 16040943819) (lf 1004418178912763974) (lf 16040943819) (lf 16040943819))) (node (node (lf 3020136461) (lf 3482023) (lf 1098979471933276216) (lf 3020136461)) (node (lf 33538124849165) (lf 9150404799263056248856) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222074355730) (lf 1117015860944044116) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 801715504489578504) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 1135014318951071772) (lf 8560235117180634153034) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 1008892084881096732) (lf 64325524299797) (lf 64325524299797)) (node (lf 1810525) (lf 909804096918732812) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 7231952416195958210572) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698111123) (lf 1008926176385433690) (lf 14698111123) (lf 14698111123)) (node (lf 137451504287898) (lf 9150593961442522431532) (lf 137451504287898) (lf 137451504287898)) (node (lf 1990819) (lf 1004418176765280294) (lf 1990819) (lf 1990819)) (node (lf 8657969249) (lf 7305739396888977145876) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 1044956066809085988) (lf 9597689991)) (node (lf 1368103) (lf 963849490866536464) (lf 1368103) (lf 1368103)) (node (lf 893003) (lf 9298276008120105762874) (lf 893003) (lf 893003)) (node (lf 139104396091565) (lf 1098989367538212938) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301739535) (lf 3441021) (lf 909834881834975292) (lf 5301739535)) (node (lf 15973302438) (lf 1116976278525345816) (lf 15973302438) (lf 15973302438)) (node (lf 64327672045637) (lf 9298167939321234718810) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320629) (lf 7748515291257270468616) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 6715425585324827770924) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369941) (lf 1004400583371014164) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 7453367388276404027404) (lf 2072701) (lf 2072701))) (node (node (lf 86322065875085) (lf 684626313834856464) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311917) (lf 963869282075672628) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 1004413779524010034) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 7748515297854340235284) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496839159812) (lf 3342675) (lf 9002956955159259398182) (lf 1188963496839159812)) (node (lf 12349390984) (lf 9150666003643397701648) (lf 12349390984) (lf 12349390984)) (node (lf 7315431437) (lf 1135024762163740736) (lf 7315431437) (lf 7315431437)) (node (lf 1958123) (lf 1062977062656868447) (lf 1958123) (lf 1958123))) (node (node (lf 139273) (lf 927848735286345744) (lf 1044956066809086012) (lf 139273)) (node (lf 100617462112403) (lf 774704903452196892) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116066455) (lf 74773166522376) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130803) (lf 666609714691473420) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 13086916672) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 8855256905078282829868) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1044957719029415956) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 8560235083095773691916) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 778273) (lf 6715389541134645952528) (lf 778273) (lf 778273)) (node (lf 680003) (lf 9150548929844295155764) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 107758515421244) (lf 16577781927) (lf 16577781927)) (node (lf 3522845) (lf 8707854076080038838292) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 828755793682972708) (lf 286725)) (node (lf 778263) (lf 7895981161854204739600) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 9298167918430513791028) (lf 1613893) (lf 1613893)) (node (lf 1621357445551800420) (lf 115455096930364) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10268778631) (lf 3424599) (lf 9002893906963499352106) (lf 10268778631)) (node (lf 15570763912) (lf 7895909108658213191704) (lf 15570763912) (lf 15570763912)) (node (lf 131405532717255) (lf 1117024657037197376) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129856946281) (lf 5460866824533992112136) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79724123619464) (lf 1080953530431176720) (lf 1099008059235991612) (lf 79724123619464)) (node (lf 102816619585683) (lf 9150359765465805717532) (lf 102816619585683) (lf 102816619585683)) (node (lf 2040023) (lf 1004411577682149384) (lf 2040023) (lf 2040023)) (node (lf 16577880247) (lf 8707529812508821061644) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345582600) (lf 131954482479168) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023607) (lf 837764094328520748) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827035) (lf 122606686879780) (lf 1827035) (lf 1827035)) (node (lf 1139548161054703836) (lf 8707908114877520871436) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1597579) (lf 3195187) (lf 909828284765110308) (lf 1597579)) (node (lf 4362346525) (lf 9297969740255699828752) (lf 4362346525) (lf 4362346525)) (node (lf 13356277897) (lf 1116992771199762486) (lf 13356277897) (lf 13356277897)) (node (lf 1974505) (lf 990899676537126980) (lf 1974505) (lf 1974505))) (node (node (lf 11476770955) (lf 3195235) (lf 8707854092572713254962) (lf 11476770955)) (node (lf 33538124898341) (lf 810731500105793560) (lf 33538124898341) (lf 33538124898341)) (node (lf 7584096273) (lf 9150666037728258162766) (lf 7584096273) (lf 7584096273)) (node (lf 7852679251) (lf 8707529810309797806088) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 878296495806578716) (lf 9003056050843736145988) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 9297996768450533867548) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139083) (lf 1004393985764278284) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775554745) (lf 765688906493804556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416393353) (lf 123156241842260) (lf 12416393353) (lf 12416393353)) (node (lf 1116994424628740248) (lf 1008900880974118956) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1990885) (lf 129749620613156) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 9002758786880050085908) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 1044942872669356068) (lf 13221568645)) (node (lf 319523) (lf 981863889644290064) (lf 319523) (lf 319523)) (node (lf 58829979607051) (lf 963872580610719802) (lf 58829979607051) (lf 58829979607051)) (node (lf 9224444023324234301610) (lf 1062972120894373958) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 86321394720901) (lf 3252619) (lf 8560172056890246201400) (lf 86321394720901)) (node (lf 11611226252) (lf 1008889885857677336) (lf 11611226252) (lf 11611226252)) (node (lf 1089990970954113218) (lf 8855419057754612645974) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727597867093) (lf 8707691939896383438856) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321931657349) (lf 981891932693938220) (lf 9003002010946742485066) (lf 86321931657349)) (node (lf 134702591025301) (lf 8265105201110486532124) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241869909) (lf 1004423672578670604) (lf 6241869909) (lf 6241869909)) (node (lf 8389615675) (lf 8560117989505461846028) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1117015865977405536) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 819754092523339828) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 882798991828877354) (lf 7047258181) (lf 7047258181)) (node (lf 17249050849) (lf 8707691946493453205524) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 1099008059235991588) (lf 13355835527)) (node (lf 1499303) (lf 1134986279256752144) (lf 1499303) (lf 1499303)) (node (lf 7315628107) (lf 1117005965339246656) (lf 7315628107) (lf 7315628107)) (node (lf 1135039063399415980) (lf 1044957723190165586) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1187983) (lf 3408255) (lf 1098986069003108412) (lf 1187983)) (node (lf 7583834157) (lf 9298122867041077215256) (lf 7583834157) (lf 7583834157)) (node (lf 1761367) (lf 122606687084582) (lf 1761367) (lf 1761367)) (node (lf 139104664461493) (lf 8707773004689676255240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12282175639) (lf 1080971125167358006) (lf 12282175639) (lf 12282175639)) (node (lf 135802102669491) (lf 8043591158634331406380) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103322218715) (lf 882786897200971796) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 9002893890470824935436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 121506840682637) (lf 6346382602065745772560) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570745373) (lf 927840484922605620) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449944167) (lf 1098976173398679602) (lf 7449944167) (lf 7449944167)) (node (lf 3277077) (lf 8707754996888236507156) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286727) (lf 3309861) (lf 945849385739436068) (lf 286727)) (node (lf 1319055) (lf 9150359758868735950864) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 837769590544482358) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803303) (lf 127550328922172) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731907717) (lf 3440987) (lf 9002839868166017318962) (lf 9731907717)) (node (lf 11611234443) (lf 6715389545532692463640) (lf 11611234443) (lf 11611234443)) (node (lf 1071978770998050958) (lf 981897974504915022) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 925805) (lf 630578718649188360) (lf 925805) (lf 925805))) (node (node (lf 3422724115) (lf 878287699444989976) (lf 7748542345840383574084) (lf 3422724115)) (node (lf 8929061901273753084066) (lf 810733700471226396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843353) (lf 990866691188293640) (lf 1843353) (lf 1843353)) (node (lf 9150697582724241866934) (lf 828739301008506892) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 101715094462601) (lf 113262784577614) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279119897) (lf 94563637657644) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 107758515421220) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1007735) (lf 801722100888141844) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1062950674377408548) (lf 1089541)) (node (lf 6509830169) (lf 8855256889685120040976) (lf 6509830169) (lf 6509830169)) (node (lf 1908933) (lf 8265123229802647207990) (lf 1908933) (lf 1908933)) (node (lf 7315742763) (lf 1062957271447494724) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3211625) (lf 882806686598266936) (lf 11476885643)) (node (lf 59926403964941) (lf 8855247886883911794712) (lf 59926403964941) (lf 59926403964941)) (node (lf 63227757764691) (lf 1080981565829988436) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577896691) (lf 74770817515528) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 927848736091652124) (lf 8707773038774536716358) (lf 29139004497941)) (node (lf 33538930286613) (lf 1080949679992602652) (lf 33538930286613) (lf 33538930286613)) (node (lf 120410684874907) (lf 1004403881369075724) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 8707628891700623392780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6107144219) (lf 138551552344148) (lf 6107144219) (lf 6107144219)) (node (lf 94902964506261946789871642) (lf 8265105209906579554348) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990887) (lf 1004396186532397094) (lf 1990887) (lf 1990887)) (node (lf 8658067577) (lf 7231925398996240449556) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 882786900221427845) (lf 3547567) (lf 990902974870536228) (lf 882786900221427845)) (node (lf 1400995) (lf 1134986279256588304) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 1135009369000935482) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8389500973) (lf 1004418179181199434) (lf 8389500973) (lf 8389500973))) (node (node (lf 6346382602072256233604) (lf 3506553) (lf 8707773031077955321912) (lf 6346382602072256233604)) (node (lf 129753983303820) (lf 7896134288639582126104) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056095482002) (lf 9150593984532266614870) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329169461) (lf 909801896486076424) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6641530511650192507012) (lf 963877534721294388) (lf 8707854110164899299410) (lf 6641530511650192507012)) (node (lf 1098979476296319124) (lf 8265123215508996046876) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869853) (lf 1062972117002059788) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 909804095509331980) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 1135043458626453624) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 837768491032854580) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693605) (lf 1098971775352168490) (lf 7315693605) (lf 7315693605)) (node (lf 1157563659344281824) (lf 909808493555843092) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 7305658333200028598407) (lf 3260753) (lf 1098969576328626214) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 9298122862643030704144) (lf 15503646887) (lf 15503646887)) (node (lf 892997) (lf 131948912214080) (lf 892997) (lf 892997)) (node (lf 7584211023) (lf 1099000918718709842) (lf 7584211023) (lf 7584211023))) (node (node (lf 1171591) (lf 878287698908119056) (lf 990902974870536252) (lf 1171591)) (node (lf 167133283975184) (lf 9150666008041444212760) (lf 167133283975184) (lf 167133283975184)) (node (lf 12618104422856248573974) (lf 666607518017028104) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1117027414004498612) (lf 8707854069482969071624) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12282159239) (lf 107214866645050) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 9297969755648862617644) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499295962) (lf 909808494965243924) (lf 138553499295962) (lf 138553499295962)) (node (lf 114852675792886373586534460) (lf 9002902897670079692812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084564) (lf 702640712344371216) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 516151) (lf 981883680853753908) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 1004411580903374904) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 8560199058696801173524) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 828760191729549348) (lf 1204357)) (node (lf 1826971) (lf 810727102059282448) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 1008906378532094006) (lf 14430101703) (lf 14430101703)) (node (lf 16712016103) (lf 134148203995196) (lf 16712016103) (lf 16712016103))) (node (node (lf 10268844169) (lf 3318163) (lf 1044932977064640562) (lf 10268844169)) (node (lf 12550758539) (lf 774702704428941336) (lf 12550758539) (lf 12550758539)) (node (lf 925775) (lf 8265105228598277226574) (lf 925775) (lf 925775)) (node (lf 141303419347177) (lf 8559919828922833928200) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403094675) (lf 927848735823216664) (lf 9002920942854914785348) (lf 10403094675)) (node (lf 1482805) (lf 9297969746852769595420) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1062924286098661384) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 909804095509135372) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 101715631349909) (lf 1008919579315667022) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 1080958476085624876) (lf 101717107974297) (lf 101717107974297)) (node (lf 843877) (lf 111057050353700) (lf 843877) (lf 843877)) (node (lf 2105595) (lf 909808493555646484) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 111055640952868) (lf 4630585349)) (node (lf 10805813401) (lf 837748701165731856) (lf 10805813401) (lf 10805813401)) (node (lf 127556637982856) (lf 9298239977124063477814) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846266603) (lf 909835982755938374) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3441003) (lf 990893079265771576) (lf 1155085)) (node (lf 4094009357) (lf 819738700702728216) (lf 4094009357) (lf 4094009357)) (node (lf 102157552558725185994768402) (lf 1080983764853276756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 1062924286098178056) (lf 16577880275) (lf 16577880275))) (node (node (lf 83417800140907063963435012) (lf 1008913529384468508) (lf 8707908146763358076998) (lf 83417800140907063963435012)) (node (lf 64325255864341) (lf 8265069172313467502620) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029675162) (lf 1004410478438940684) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905641238713) (lf 8560090967907697573900) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12550643867) (lf 1008923977362178134) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 8855419034664868462636) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 1004410480183771174) (lf 1925315) (lf 1925315)) (node (lf 8658034801) (lf 9002812830075578630164) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 990907372917112868) (lf 2617319431)) (node (lf 10773348923200854310916) (lf 8265069165716397735952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 9150593969139103825978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104127639725) (lf 1044957722653294666) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 774704907278172292) (lf 3375485) (lf 8707854095871248138296) (lf 774704907278172292)) (node (lf 16040419471) (lf 981868287690965016) (lf 16040419471) (lf 16040419471)) (node (lf 64327135158341) (lf 9298276023513268551766) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434676543674628493180980) (lf 1062924286098374664) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 810733704834072708) (lf 1080971125033140276) (lf 8707908158857985982556) (lf 810733704834072708)) (node (lf 31339772796967) (lf 9150666010240467468316) (lf 31339772796967) (lf 31339772796967)) (node (lf 8389402717) (lf 122605478903828) (lf 8389402717) (lf 8389402717)) (node (lf 16846250203) (lf 1062926485121630220) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280076) (lf 6715299469142098378768) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 9297996781644673400884) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906709733) (lf 1004410480989077554) (lf 15906709733) (lf 15906709733)) (node (lf 3285391) (lf 1062930883168141332) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188959098322862084) (lf 3195219) (lf 8707745999584586399782) (lf 1188959098322862084)) (node (lf 15637880999) (lf 8855446040869469945872) (lf 15637880999) (lf 15637880999)) (node (lf 892941) (lf 1008923970718318656) (lf 892941) (lf 892941)) (node (lf 16175194319) (lf 1062972122370768988) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957193) (lf 89619861864464) (lf 990907372917112892) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 6862963500321660567580) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650887) (lf 1004393985495842824) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 666609713080860684) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 1080971125435793466) (lf 1253401) (lf 1253401)) (node (lf 1107986675685277846) (lf 7896026213243641315372) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138553297944732) (lf 990873288258060308) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224719085) (lf 8707773006888699510796) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270363) (lf 9150287701274697891856) (lf 270363) (lf 270363)) (node (lf 565315) (lf 8043744285419708792884) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 1062950674377728056) (lf 16040911047) (lf 16040911047)) (node (lf 3391773) (lf 8560235087493820203028) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3211569) (lf 1062947375842476068) (lf 1204359)) (node (lf 999887088542466190) (lf 8043591143241168617488) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14430036103) (lf 8265069186607118663734) (lf 14430036103) (lf 14430036103)) (node (lf 16712016101) (lf 909834883244310596) (lf 16712016101) (lf 16712016101))) (node (node (lf 1138699) (lf 3490145) (lf 9002893911361545863218) (lf 1138699)) (node (lf 3020251173) (lf 8855211858086892765208) (lf 3020251173) (lf 3020251173)) (node (lf 7583948817) (lf 8265123242996786741326) (lf 7583948817) (lf 7583948817)) (node (lf 140753663541484) (lf 6789068426640514777096) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161207443) (lf 981891931351760920) (lf 9002956971651933814852) (lf 14161207443)) (node (lf 64325255864371) (lf 837755298235498524) (lf 64325255864371) (lf 64325255864371)) (node (lf 104576584825608357357961242) (lf 666609717040283660) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259417144) (lf 1062926485121433612) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12416393365) (lf 1135020368882270286) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297241) (lf 8043708252224643252268) (lf 136901614297241) (lf 136901614297241)) (node (lf 843811) (lf 120952655151140) (lf 843811) (lf 843811)) (node (lf 2056439) (lf 1062930883167944724) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 134148203708452) (lf 4630683653)) (node (lf 15100813465) (lf 9297996761853464100880) (lf 15100813465) (lf 15100813465)) (node (lf 7181393995) (lf 1080966172667019322) (lf 7181393995) (lf 7181393995)) (node (lf 16040943787) (lf 990900776048754758) (lf 16040943787) (lf 16040943787))) (node (node (lf 80999653353768227677749252) (lf 3178869) (lf 7305793459875714990136) (lf 80999653353768227677749252)) (node (lf 59927477723173) (lf 837753099212242968) (lf 59927477723173) (lf 59927477723173)) (node (lf 133605361377491) (lf 1135030259721961556) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 9002812823478508863496) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237060) (lf 878300894926897196) (lf 8707809069770579001418) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 1080949679992766492) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332555817045) (lf 1004413776973873164) (lf 53332555817045) (lf 53332555817045)) (node (lf 16712016057) (lf 7305739392490930634764) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627467) (lf 1080983770423492698) (lf 12550627467) (lf 12550627467)) (node (lf 137451504222362) (lf 9298167914032467279916) (lf 137451504222362) (lf 137451504222362)) (node (lf 8929278100447367282850) (lf 1004423674323501094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969217) (lf 7453313349478921994260) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 1062970465587003428) (lf 10134560903)) (node (lf 1324087979878400006) (lf 981863889644453904) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 614413) (lf 113255335444544) (lf 614413) (lf 614413)) (node (lf 139104127590573) (lf 1099000918181838922) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301723147) (lf 3506557) (lf 945863679390810172) (lf 5301723147)) (node (lf 15973302414) (lf 8043744270026546003992) (lf 15973302414) (lf 15973302414)) (node (lf 51132995510293) (lf 9150666047623862812768) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664576181) (lf 8117450172732132589576) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5838675991) (lf 107214598209590) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 6862999537914772619308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241820701) (lf 828743701672427540) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366109) (lf 7748515293456293724172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121506572230805) (lf 8264825971336519286800) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311901) (lf 1008905279020466228) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 1004418177570586674) (lf 15906676933) (lf 15906676933)) (node (lf 3293449) (lf 8117450179329202356244) (lf 3293449) (lf 3293449)))) (node (node (node (lf 84122371432583) (lf 3375445) (lf 8707691958588081111082) (lf 84122371432583)) (node (lf 15570763942) (lf 9298239956233342550032) (lf 15570763942) (lf 15570763942)) (node (lf 7315628045) (lf 1008926169741606976) (lf 7315628045) (lf 7315628045)) (node (lf 16040911055) (lf 1062977070374420584) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724190736521) (lf 107212048072720) (lf 1062970465587003452) (lf 79724190736521)) (node (lf 133602945179827) (lf 7895981168451274506268) (lf 133602945179827) (lf 133602945179827)) (node (lf 9076798001593970114710) (lf 122604673794056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 7231790286609372577804) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 117658683621440) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953558581) (lf 9150404810258172526636) (lf 35737953558581) (lf 35737953558581)) (node (lf 778331) (lf 1062930883168428052) (lf 778331) (lf 778331)) (node (lf 9445872513900345131228) (lf 9002956940865608237068) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 221207) (lf 6862963493724590800912) (lf 221207) (lf 221207)) (node (lf 1614019) (lf 8265123228703135580212) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 122608700391484) (lf 15503777959) (lf 15503777959)) (node (lf 3359007) (lf 9003001981259928535060) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p38113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48b6202922ca42b093c90a51cb84a2472a944c04d230d4a1e33c86a0a50b0604941c89d0fe323343f85281a04a40a401f811124ff04f4778cef1081149f6419888991422222418c8cd106149ee33c869aa4f30a341dc527781ce49d611e810aa4e706dc0f552718daa49be204926d90ae230a7d3c10f247d3e8e7d18fa6a4d71fa446152698bbe102a933c6530cb216fa932c1c102b1498e3d582d9043d498603685ff0845497e12887510e960c5292ec0ef01d600b2204c3f70811496e381907582ce0dda7d2c57d0f82163a265c40509953e8e7d18fa509c641d27d1c4db09ae3e8a92cc0e72331495e11383c5035a075292ac4db2231446e27184db2235494e3dc8581249e12b4445888d11ca236c44c88850b1e07e427652518f7215549228229114607543fec84f0ff9493e0d88749095a147a926c7510775488691090431f2a1354822524b8cea19cc2df52498afa1ee42c78717248f2274465c8cd119549162be82290aaa163a921c0cb03e549067ff912309b2454291fc3f7007e04ec778840889971afc265507d836a03140f550798f8a19743c04fa79f4e41f426c9078a47b361473784d91c6943ee7ec90fb09b2439a265c125099548ee20186450b7d48e61058213035148de108821b035148d69148237042607ba919c11b099948c62c485850a2948be18a802d052e06fc1df522d8b0e162426345fd8bfa17e43d5522b851a0eea17bc24b05ed48a611b81a8a44f2d0462683c518e14896202811b0995488e3a883bca44348847cc84d11f35488626f84d920ad473e3e291cea43f1014265521d8bd601643048079243722cc3efc8970fbd3dbe7b784831ef144368868483222d48663a883bea42f06dc0f852158c8a02cc14d52138f5e1b243b552118472032c084520f8b8e1822906c2dd179b1a0433e85be978f2f1c5e68f6108c63e0a5e6cbc7179a11847b2520b8b8e10225e6c467178f3ddc7b984791eb92ad623a847108be4442553c0fb01fa3a32552cab5154a2a9c5e3839117992a9e1c2838917c52a9655a8ab1154a0e1c553520988d211948904857912e215a3f4c8970fd13bc642c87eb90821faa774cee91de2135c76f448f8b0a03a4247520781ce0422902c7b507e91e2606580c50f12019401652039032201a900d1e30f861eaa8ffc4010b16162421151fd84820362412c8d3104947ee326864b177d47e611e91f781d204128fad1f50ba6173c89451f5a092172c82551f38b7e1b6c33051f1824a133a1aec3ef06b947be3ee8852a3db100403380f3084547ae016918306160dda8f4c0a908a1479e2c4866b005a06cc10f51e591361fde46d87f6a3c71d343a585be81b3039c08540d581aa005406c51e18152114a8efc74f0ad61e128eec1af0a4146462c580f32321476e0548454a3b315ac3c351d78bae18e4332410781ce041a8eac84b113f228444f51d38092462c01651d18e9206c41d851cf8ce61eaa8e6c5870eb61eaa8e5c6bf024a0c420fac6af0b7e1bfc37741f383e6082c0fa51c98656138c087813ca38f172412c51c584ae470e03b91c190121f7646a87dca37f19e434f51bd80b205dc03c51bb838e15da8dcc7510f5546de3e2877ea36b220c47287eca367091419d82a704b546c606781dd03c6087a45cc8c7117146be3b086d68faf1f5c46086d6832b1c340b98376831306540c4821ea35b16ec2d3840aa3571a5c34a87aaa3531af43ad8312a34f136c088813ca34b174c19f825aa34708a4104858f0ffe239444c51a1827a1f9e40688bb0fcd467e391872f0f5546763f988a1119d466e33b869ea33319e4170519787de057437c835f0e3e20bc47288c882b31d3c29b415382b2005c0a951958e521cec3d546a38806465234ec69d0f361a8a8cac6450166114a8c9c7590775462e08b8115043d204e8c58812a3231a0c24751638b161a0c249478983ba078c062821f022a458a3c3c7870f2e1e228b1c24d01a200b40ee81e322c545f6128834522f9463e2c5848e90c7058c10f485b912e218a3e9c7d310b5001e00380010bda098a8c6c85b2317234c456518787fe461a40cc8d3103121e63eb88788013002400088af8bd6104a3eac7d5115d20ae3eb882a90bb1f5442e4815902a2354413518991aa20528c3c5e1081520a64698812903720a4463881aa30b17b4304466b82da05c401646678cd61694333518382de05ac016416382ca058c01651818e9e06e429b4c1b8d3e175c3504acb868204641884abd8102023401646f3851e0b7a376c6f30b4e1bb255acabd15960e3c1c18ab495972af460d838115952af61c6837f07162af2797c2b505660a7c797517f879230e286dc6910d1e436a8bec1190d6a0c428bdc20d042607c28bcd179218a1194866517988d211ec8605177836a06e422a5175a2ea433c23e90c0a2eb11ac23290c8a2df083c10a81f0a2d70d8c1d34257848a095a8b4d16b22de45a279acf351e220ca47ac516fa2de40fc18d909aa2d745ac1988319065a40828b9c79722e306dc1de516f863e0cd480c516d88060ffc87390f508c244028b4d16922d745ac192833b202d45ae8188321211d45a6811908b065242f28b3c68f0d22440a8b2c79d00ca458e034821ea2c3012c205515f8092055a743d15f1d0e00c401a8ef69d0f457c74d803b1d0d457e0198039007a3a228aec23507e9) (ReplayFast.packedGroup 6 0x4afe3cc879b17f94ade95e81d6a40b06b43a392bf03ad30360cf815298134af43b5451f835e147a602c2150a712fb613382dd05b61e945f64bfd84ce0b845f6c21906f12f8e1468b6d81e6481258ac6090faa214a11ecc05181208f49a74a25858a46fa11ed2fd144a2f8c11e92b704722c541ef8c0d180a302411e8be307b64cbc5b6423da5fa289411e8b1504724ada11ecc05181208f460687c5092a2fb4558c67725b108f697e8a25180a30245f187c10ab64adc107823d156212545f68fa50cee124444e889b081a105c44388bb17fa057c27786270f1e4b0434e52b7a5fa289424a8bed01d2026c0854c0589424adc60252fda5fa3024251934f980a19e499852f784764bda9a6c4350d414d2e0259268a693011402e802ca68f067c28a5345a3924a329a1c21502154d060dc856903e14cfe0e183bca67b16942da86eea64f0a4c993533b8836124299cc501098d4cde09881d2a66b075c999c7fb10954b9e9738408a6631f3496c532f8f8a19748df532d881a180c0388436a6571e84963532984e24c9e183802ca64b06cc0da8abca6470a3490c5321818e479a98fc1b3036a00b298ec1bb043d4c6e0ae8184a63306dc90c53178f321e7c3c253158c4e1a6a989c7510f094c4614682c6a61f1c143d5530d8eaa0ef4985c6b90f554c2630493078faa202297dc1b725f54c163a785670f094c0e13382dca6030a34963821524314bfe0d683c503ad4bf61758be2a5f70a3496392f98f420efa97bc7cd0b294bc633c80e70d424bc408552f591762112979c147028200b2978c27923314bbe133837904324662976c09d050d4bae454888709dd4a9e3e392a6a5d30b6c170867d05354b9e4088858a5cb08640d445218e9210ec29052e38522191a046c08d0192041a970c3f5245e061296fd18306f14b763ad853aa5b719e496cc6270d414b5e0988180a5ab196c2df52d38192030c01652d18af214e2967c6fb02c213ba966c04901a14b2e072810aa593039c963c28d05bd4b1604d91fca5871fe43f88180a58319243b652bf8eda4af63fe88e0a577026c08352b98c4e1a7295bc4a5092e28945f692b581364ace12080e902154ac60d8874907654abe0d88520a55b039c90852ab813249d2954c4190b7d10b607484910d4210b408552a7847615b42ca52a5837214e2951c21502094a863a28520a53f10ac085529d9082237a8fcc09923f14a6e0e1875b0a714a6609881d4a52f0ecc14482dea52b039c16f5293a3ca075a948c0e72411494e05480d6a49f09042ca47ef8fee1fba917c7f31095482e0c6821ea41319e416f52058d060b7a8f9c87910a947763a2851ea39f227444384eca39322ec44d51c782be06028d9c8a71131017602e805f043d46c633b8490a34b174493851a38cee1a62457c745115d465e07582daa2bb19e416e48eb824a1afc18948e984a248ba3c4c0490f11239e02491b091cb17748f948e38afa468a46dc6f724a5236601a91c48b1f1ee42c748d58712465a469c57f249d23362359208918f00dc90548c18e9a473a205c403081522f61f59204915f15fc8ee48a187f222ba44bc03d234922462e991b2889309148e3428b807e4722129c24504a50926124828a882b0fec224440f87f2103a1afc3f9082909961f7835e848f091c1324261848e0982131c24704c5097e123825e86c30fbc1b0435b87de0d6a1acc3ef06b10966122825884ab091412a425b848a096a17cc24b05f1213e1f5915c87eb0fac1fa44b987fa12e2208c3f90821104e1fc8412896b0ff425a44bd87fa12f225bc3fd096d14762bf851c8a4315fc2904801909e2002426c84f1099082645082089103228444047fb91421fea420c8a111211fce45087f28023210400848239082208a408c84110211f8642087e0905b21044164871912e21c23f2c8970fc921ee44b887a903b22f440e4887919a221a45dc8db11b1223646d888c9073236c41c48a791ca229a3ecc8e50fb1222e472888a91072394441483791ca20da417c8e5105d22de45d88c0912b22ec44a483f917620fa41ac8bb106921b6463886c9043231c41047e3918e1f8a435c8d510d5207e46a881e914b234c45247d191a61f4243ac8d310e91e564738794915723ac3ca48a991d21e52453c8e30f2918ce45b86328b43229c2d048a5914a1682402c8ab0b41200e45485a08413200c1044801900a08223ffc80104111f663ff820880231f6400847d18fa20042947c04d24c10ebe1f683ae87630fb41d843b387da0eca28fc57f0a3d13b62c084ec89d7160427544ef8b0213ba25dc3fd09754a362be858ea4d30ffc93452658b0e49927d2c2351f4905662c38158a2c30ffc8b0523b849e48ea919c405246547a620191e8a3e31afc8f851db8806476a8d4c251235147461f691d0a3c3100c8f051ad809646b28c0c56b2301124e2c58492a517100c8b045338b0e14ca930c3ff0815115e201845688a3100c228444f8806113a565c251159512362c5848c8923162c24844c7880a131a14dc24f05350c36128830c8623094418844cf880a133a264c405099113fe2c484fe862b094418a430f84a20c3a189c2510625108e200842288a7100c229445588061152266c405099914ee2c3853a8a6f161c29b45358b0e14d229cc5870a7145de20191768b2b16142ca525b880249821cfc39f24b5)) (q (ReplayFast.packedGroup 6 0x53346a185c729a252f43f08859116a10248c284d10e224f846a354d18b0a084410b858702a607c43be856ea99f53346a18d4b0b8e16142c48d53298e135c204885910a61f843ea94bd230a1c4428a54cd8b12161ca6154b5a96a531e0208d24a96b0c5c6a585c7296a531c20494cd10b1531e18b8d4b0b8e531c9188711230a22d4a66cd2510220962a63d4c71a49532e27184d91aa6350ca64c6b32459531e18b858904b2203c3ef94bd1a420d2426c84cb1a8552d618b85c70b0a162410882170b0e349412c88090faa461438894b90a2a52d40cf8d47298b07ac2b854c382361322a39c6a9021e1024428885910aa20943f59472a98310148f854bf90a61f5442c87e10bd6016430382e900ed52eea5d8d3aa97b16242c58177033a33b4a1080791a76015ca5dd25b1a4d52e62c3858b296f18e422751858b8e16242c593d31a76496c8c28d26a96b118423d8d3ea9672d0c2a18b3aa9631d6c0e183bea95f15f42a986c70b1e52b6923871aa3731f148dc54ab87360de2951c20b2545098e02d82629d770aa475d4ead9d5a0ca41958e9a9d5b3a7419f8eaca9430af4a5054a98e9e14caa53c63b0cc9529638485bea947172412b54a1867207248d0825aa93f18e4229549d8c8a1152a4dc5c328964c1c12b549982ee1452a4bc74f0f5506960d28193043d52562b781b90af1524e2b78579292306e429d548f8bda015c131548d86761b5a8ddc75d2375522e2f58059082552263a88780a90f17ac3045203a4060922a42c3630621520e3cf879929031b9c3c0538d8e1a4e32a3fc04104b551f601d80351d2151ee14981bf0771519e089832105f2519c12d536f868a4dbaa3cc04902ae51de01180d6a8eb148c9195473916e0be414583d30dad51c63dd946f87ea51b6a2e871aa8d7229c464871ea8d3008c0695467904a201aa32c5dd0de1518e31c8668a8c30f1c5b0545f8e721bb2a2ec84d11a1516e1ef8b8aa8b349bc36b54578b4a51562da86e8a8a700740695451802e008c06853ab80ae4eaaa27c4d7081146be26d86a7235d5136403880f10121f4c3ef87d50bd601643038077093e104aa25c5eb281551262f59444a88f01dc90d8606a88b1a4430354438756000aa20c5eb0c0d50fe359921ea87b01049738256a87700dc20491ef00ed50e602094149007216c401543787120e445b854358b5a19a2a19c7df284150c62d68660a85f177437485b50cc150b608c8314a857057c9c49429a33a0602a13c63923c150962ee877d0dd1508e29184c69f4f138c7d354178082505c12c542180b201e2a0fc7150479507601e817d2755506e2da86eaa8331acc912541790121f549e95415a5ce0962a09c05902fa01e2a06c03f08125034429540fa81e1122a08c7d50c0d503e2f58809281b1f54a05c68d0c0d502601a83290891501e9838606a80b005c93053098b924c242245403a382095a4ebc9d7070e27629ecc03d066605f49ec54018c72476a9ffc01d01a14ff62ed928ea7f74b9c12d53f98bd6103a9fbc52323b54fd62718408a7e717848b053f190661fcc0c053ef8d661ba245cc1250d7e0c5240dc6390cc1194645c86508007000c002824910360be29f6cc87071230629f5cb99070a2dfa9f4c097155d4f9e35a830e97af0f145eb47e38fc6202a9f2c739074d4f8e2ec86eea2bf07a48af53e18efa1bb29efd27d27494f762ef93c8a7b72c3458583c7162d4f6609d87e708914f5e2f5805906bd4f5609d87e704b14f4e2f5920ea7a313c491253cf823605529e6c5e127914f2e45b880ca793011c93053c78d521b529e2c6fb02c24e9493e84eea39f137c26c91cf1f494f0e1ec88bca7830fb43a388a6a77f20bc42153bd849e093416e44c3898613fa9ddc4ad0876151c89d530b8f92189434d46bd8d7a4c2a9dcc7470ed91bce016925d0de54ede01e825283af02e411281d6a76b1f3492753b385be0b84148826b0b7d4ec631d8660a553112c95453af8f321e9434d53ad8dee057c27753ab80f2470412c535983861d6c29b40e38f664d62045c0e301ca00b203fc08b00fe00b29d4c74707614e9e3cd916505c14e9637d816104c94e8e2ad81d6a743057c37b84eca73f2044402539d85e61b0c1a8539b8baa1022902c3d324094e3e8c1802d05fa0dda8e9c0a7049e474a8fdd38f23f62eea949d29325194e665be9397871205749cac6f904c94e4e15d82b51e394e4683182b31f0d4e3e8fd864f19c12c062a1855b16014e360b984fea71708bc0c253898dee1c6a5bbc15d02be2dda9c3c1b303d5048e5e388cd222211f48a2411f8246047c10f538583e2485c0da829aa707155c2ac855116854e06009801d01ad4dfe11683d90f6a0e2c1fa4a79a6fe29e424a8a5aa6ff128c24c8ca2a6fb06dc10f537b8ad2165299dc0f10cee4cea9bcc1b7077d4dce9b98cdea6ef1a0c0798490a6eb49b4368534f82c24d3a41cc83910894dce24a8ca6a6e306dc911536f8d6a1bba9b6c56d0476485a9b5c1b726454da602180cea6cf177437553538d064d4a9b2c21906f54d8e3a2876ca6c306149afc7f310654b0e96181daa3531e7c8d48376a6bb154c1179358a6b704641865359a51a47243b55357a4ba0b829aac405080614d29a9c0f305c14d460db81eea69f1bec1ae47efa32248545b641d18fde074297ec7970f3614e4960c215231d) (q (ReplayFast.packedGroup 6 0x496c6ad92892462067421b55139cc61184727550d9a5a34da6bcd2891ab710f4690950d1b0235e46ad54ff86c60c3a6bcd34b1ad2161ca008d7108c2540c6bc4d5b9b0a53fc2c3843d1a4254346c094011ae20fec09f8d570b9209146ac95131ad2177c6ad95198b42545e3ea95158b9251126adc587087a3484a868d81280235c43d4879d0c5618c46ad82c50d421992a89c5872802544622c8d70aa1b10f469085870b161174a86550f8b0e162c0548456aa1b47a46b854ff8b12161c35386a91aea53046ae54f383d216142c38570a9cb0674918548d9a5a540469b544f871648be0c08de3a45e0fd221ec43d29e21ea410e82de8ebf1d7c7064b9f8d9a330a3afc75f09a61a2c6614a738b12162c2f685eb29bd1f9602b88d888d310f4a5c843d08d253843f28e7708f638c23f2c47d08fe38a2234c13f1cce203c3f282b3007616142c3858b08a215c404f81c701f602fa21ec4691bc653fc21e8a731cb61e8c3ce94f30f020a2ca724a73827e172473388090faa1a3423594350c0d10f6a80803b027e1724a668e67101e215c21e8b9f14e638925cfd4cd2a061194727944f1cbd10f609f8e67101a22dca8085c9299a16142c395030ade1d7432e843d08ca393c72f8e050d4e135ca46443d9cce201c15985c9048a161c2c58e211c4a39fc71a83fb0d4e229421f843d173d542608c814e9ccf00ec2e48e6694e702dc10e821102121a4407d85890b0e29caa7fd4ff2a12117c72d55099bc654042388d9080b7120c02d54ff88d63662a7bc4ad176d53ae05b821d0b1208442c3810901f629ce5318a73095a29b2a72c4651c61537e723925b1b81534e31d829aa98b17b42f594bd9b0e496c6ca4de3a9fe11a66f184689ab316242c585ed0bd6356492d8d6c94ab120c07c8a549bc711d46f1547f833e48c2a1ac5890b1617b42f58dbb24b638e28c2d25b086d3a0e0cf8d8a9cff16242c585ed0bd639ce6db925b1c39399e15982569c9716242c58dc524b6392a72bc5890b0e4612716c1190625378e7298e2d2a02378a716c46b1ced37d62c4858b0bda17ac6df925b1c81378e2328e2888d335c42348d789b4b0d8c8be4d7d8baa51fa6a5c5870b1647a268ac8cb1151104e2c285870efa15d2145d3f30b0a084410b85872512531209fc4131c5a0a2c09f92891af904fe2098e2d051604fc0bb85850b124f3428a8d150e7205f46fa441385165324733841309a239cca72828b2992399c20984d12a0639ca209cd4b2a12104a6a5c5d51b49104e145813f02ee16142c4840910b2204428a87391bea3694a69825880b7016c2f78412851716142c485871d0653ac71694bd0ba2537c72b8e7f08c211947398d4b286a15c42b781c703d21d746be803f29ee5354733840523e248b46f186a50515535635394d5234d53aea868d4b08be11dca75550d8b0e162c8f48e5708b639cc934c04b24d253eaa85c4c9245a007c2d791fe94ab16242c3858b14a612b452a550980823692a83c17729f153aea758e568fff221c3ff54f98e2248c2721c15f045e1ecc3b2d285251904fe3b28e57027e390c2318e2ca9cf018c8ff543589c6135ca738d7c9c8704fc32487a30f3a16142c38e4329f250d2a7dc7a30f3a16142c394f98f0215baa1ad4351cce390c741813f0c921d9472b87a30f3a161c739877f09a6531e28c875f197150d62c38589099248b4935c5a72809390e3b28e57027e11ac9f98d4a8faf1f5c42a4e118b4650d209fd4f91a9639fc2c48587027e399c20291f1299a132491694c91bc635f400b810d0d4a169c741832b051639cc27092611c5a174491f428b865616142c3934b29f615bc2b88e2d0eba071c2e886d724d60a2a09fd4f91a9639fc2c28587298e3a0c3538e431ce64d2c2b785711c5a1d740e381e91c22174426b8d7d067a00fca6a813e9c87531c74187651cae14642698e42a98f39fca818e730eca395c28c8e4309aa1344a638d7c9c871d9472b821d0b0a08442c3858b196a323c241849d1c864a7c52f5505816e084410b85870252072c0f6851909aa2ceaa81c77d29e553e673f94f91ce653fca808e2d0eca119472b55018bbe4a3aa7fc0b729fb161410882170b0e5312a7dc5890b0e138c26d8e2d1cce49a400b84c8a9f31d942348e56a9ef0cf470854f58b12161c2c58451089e008c2da84ce8ecb161c2c5876523d2352a3b2d4f1297239fc05b8da505820b3ca728764a9e716142c3856e8ecb384473f80b70f461e7410882171ce61e140f88765039e2c22a78c5870b1653be059864508ad53b635a8312a9d752e473f54e981f2120c4ed54e7a99a399a778cef1027153962c285870ade39fc3d1879d29be38b4a708e5708d6352ca71d3f30f0153862c3858b08a2113c00a85a524c1537ea5e84631cad03862508ad281bf037c07087d0a9bb232c38f4769a5ea1da2a6dc5890b0e5302a6cc04d02a9535e08c8154a9ab49ac36b54d3865a3842a68c6b50de1533e3d1879d251e4a242ef8780a98f4a2471654bd8b0e162c8f494b91a9611f473f54b5a5ea1daa9f0d40300f9461608d84ce9a5b352c2e38d33296a4f84690803f2996102442987d5230a1c4401f94cb081221643f087eb246205dc6968d53067a48fc04e800d00f233b2696c5dd0dda1bbc3be86b30d6a351c6a18d2d039a0444191813ca7c352d46a594cf298e) (ReplayFast.packedGroup 6 0x167e2c4858b1ce513ae08c8156899f38741458e4088d34f7c27543fd8222043c1fe88350d7e014a1fdc1770bcd04ee2e4833327b20034a0e41398856365409c83170856380434880030b920ac4a038254827310ac70086910f3a180c3d486a11b7204ec2cf85ad000636542e48469056252eca878e3907f6356c01e833902710fee1fd82450b12161c2c594cd106a133c5f58bfb1802095422184b3273d133e190832d00a636941244469885604ec2cf85af0c06172423483fd007a5284a64883509b217a21fec5890b0e043408884cf106904ee2cf85b11c960ff4215813a87fb16242c386a70d5220d48f88052827736541228db900c2392c2e2859f0b6616c42d785ad0006180c3af87ff087a356ca5d80451cae1c4ca8788351c720ff445286311b92029c01681190276014a3ffcd951c960cfc01e81388ebf1714428875f007a10c49fa8e1c8ebf201c6dc85c50b3e16bc3018d5b0e26096402085e88e270ca419a805304920d8c565459fa9ce167c2f4c4311c39167ea73859f2976119423e8e392972391a2cfd4e70b0e162c8f484591c7112e626d86d482770bcc12580a729e238e41fd87a3042e38041de82b104aa201c452862b0c5a0a6c1628e468273000c06fc5c92a2a4c1c12c40038bca17b42f580031a0e539c41294e72869000e09d85eb0bda000c72594c5067601564028e0080a716242c58dae800717ac2f680df1bea356439c80031cfe00dc67385e90b2e166c2c285890af6532428a883502ee1364088840910a2216443a87eb0fc212e425d8139035e01f403c822500aa014c3ff84ee81bf17ac2f6813b043616243d3858b0c0609243898e4b01be356ca62831b0ebe496c1bc859da2fa36c206fc5eb0bda09240388129246e05f42f585ed0e26392c0018e7f006e339c2cb859d0b3e16142c3858b299248c441a871109b204442048ad9159a2b5c428885910a6037c3f587e10faa04e403c860d035e151402a87bd11c5000e2f585ed084a000c412c2490ebf04ec2f594c5065a3802389c13b066a5312001c003084a04ec18b85eb0bda1c4c72587390bc21bbc35a8dd906463802389c13b0bd60cf470045e78b0a1624123c7390a29000e09d85eb0bda1ea43d1879d0c06356c00194c5299a37d453994fb0d3220d4725877f06761d7a09dc5eb0bda16142c48603048e33a473f84311a0e04ec21e8d5b297653140cf934b006a1454539871123fd04ee2f585ed1a76392c6748e7f084a0ffc67385e90bce165c2cd87a9043a16242bd85870066531412c8807101e2034405882510ea1fa445b8821027620d48f884c9245a376408680230b6a0be41d482df0d2203f414d829d05dd04ee08884db097204ec25d86d50dae057c389874525d552360e6876329a934ee6748e7f048e1ce49188177279a34ea674c5eb0bda523467484e309b2392ca64883499d3523401f95132989339e2c4858b19d2496c67355138b2e5052a46c5eb0bda091c2cb86031ab65314a668df5008220d472584d728294f2e9e58258a86b09d46dc4e3d83d215c26d7cdd924b636c269dc4250bda17ac68380330b2e53149f982591a76203c07c87df00f920d62c4858b1b7a496c71e43938b0a162409492370a29091e1238d59072600f4a624393a98a17b42f582490b2e096440487d5101a20d440787df048e36bc6ac94351a0e05f491887110c1a0e4c175807ca86b1ea410e82df29e250d421884591cfd36be04e9236848f180c123819d050d341e2c4858b1a0e496c67b42478bd6180c09494c51b5e48c4388824714e647fc02080351cfe10942188d06a3ff165c12c88090faa1a2c3064daf8c061e742c285890f4e20663a08514900b16242c5925b1b6909262c4858b1bde496c6d940518b0e5004001948d1a5a1e8c10b8819027e392c2e285890b16014492d8d951c7237646e4824507f61aa4318951880a304fc72585c51b0e36ec6dc8db11b5e09141fd86a90c6220144089409085633da001d48d1a5a356c21e813f0b0e17942cf859d0bda17aca628e4b29765004a1a80031b7236c48ff8051003a018c67b80352812201c1248daf01421f4408994cd1b7909263d182170c760b141244003827e1e8c2c482170b16496c00188198c760b140538249877a0a6a001c5eb1bb20ca42c39401286a166c2cc8dc9014238041d582a70492000c40c8807112152ee2c4858b29755236a898d5b06820d8c9ad843d0f46085c1df951d2919548619d8db4aa3f16d42d38668aa3b029c024811904a20d8c56585bb04d200b2a62c5890b165312696cd5b087a161c6968d2528024a24a818d991b22546e2308da0aa271ea410e82e0aa1b37cc1968e0ca31353346fa8df1065a38226fac73928fd34b66bc82471ab610f4a868049062e34b439c851302aa0464415c82b06360cb46e94d2d9ab616242c5923128fe067421b925b050520ae6f583211ba10d5e3f08864848f356c09f824706ae1c442e492891cfe182445a881104aa209e1588dfe86af091c388843d027e161c69694010082172412c88090faa1824a1a950308c237d2123c13f0b92356ca66843d0b0e091c0208d2d04b2500440788570812540ca8984d108b2394a123d51b1ab604fc94485c9299a086c3d38e7f1c4a36dca3f83791bda45f46eb86ad02260d5c17b882710564624406824700020962a8dc58b0b12)))) (q (q (ReplayFast.packedGroup 6 0x180c6ad8d2d1b52010412c9417101e1c443ef851502ee0674a108d18801f003c3018df51ab600fc2e3812d0812214c3ea85c70006502a221cda1039a363204fc09f1b120ce46e9409f864e0c8c6c6400f80a2171c0018603001e027ca068d5a813f110c23c809e8887171c20488530faa512a007c0510c0604b42688d5b013e003c221950d062e01240f484eb1055110e18b80491b1636840f48d8d02ae0c6408c8d88813f16142c38037008233d46d0819d29ca07a42b986e302a5003e26885c707f2000c2c3809f08861f4c22288a5001e0914125835f1b1212b41a28950888b171c00185890b0e12bc25886ad06be2fdc02c834519f23624a728711282d110e2c28587100e096471e8da0813f171c315862d2a1e503c6cc401180a20fe4001821b0f4e180c008843d1ab6349c6c394cd048a17246de809f0886111c6fa837922fa36c435684b31b6e111469682591b82201c2d988a48967180c0088d5b087a349ca668dbd08864fcc223cdc509ae134c6db92691b7d110e30180111ab610f46938d87013e53346de85c9088e371422186a702ee12cc6db844529f249c2259cdc5299a36f43d1879d0b0e352c934934b1b7636fc6e0877f298d111e30180111ab6361c04f85c9088e36dc2229414888f180c0088d5b1bea4f3414144438c0600446ad843d1a4e361c04f85c9048a01441fc80031b8a110c6d98715282e36dc2188282888753346de8dc50d4e1e8c2c482170b0e162c1be819f15aa48c456b8acd15561c441a083990daa36d46d883bd156e22fc55f93a5114a1d241d58831088616cc3388632813f027ca908dc4813f086c3d38df51b660de418d859c8023014409684cf002236dc2e38445081221643f0809f1b8a111c91f8d87066636cc318942119ed111e0968051002236dc22285c70812214c3ea817724621c449e9409f825a00446db84450b8e102442a88b70bce36f426786a7013e48fca8386d4813f0cf46da40118bce36f4267812d025201442c3858b013e4f3467b803329c236ec2418011191e170c28c8dc11b7e4d2ca7e401180b20fe400185890b0e162c241898d191a323ca4584b310ca217400884470b41027e2f38dbd025a01441fc80030b1637142e286a729c236ec241898d086233dc04f948b0c56200a04fc03300a201642f38dbd0d4e1714267812d07f2000c2c3858b131a522c647886510ba00442d0809f088e115c6dd45e7825a04a4028821b0b121e9c2c3858b0c06101425591f106f6179c6db8431299248b426480530b6a008c1be84571b76120c6468c1d0df605849ef84ec8bcf16242c3840523e236c4267812d0b0a171c22294c9245a3714352832b24e248fc3889498899f16242c38111021e36f4a608db0888b01046c343fb867e0ce470c8333279a36dc13a8dec825b04b42f3844507f60ce46ff94c909b238221fdc4452992179c01e85c9025a01442c285890e260fec7128d0309aa0964714880f099e1f7c39c949928410feea64803d0b9216142c484d91a1a0fec12c8739101e14543ef91bc8e27179c01e85c904b21d7c38887128ebf20243ea85c900061822389c5850b12027428a46318b0a162439c81a70a2911162f3803d025a04a402880030b12161c2c586311b6e38d419f84db1c4a10148f884c9245a043401186a50b6a115c71084451a0609d471a879d0f4e180c1a78741283e37b2318c5e7007a1724096812900a2000c2c285890b0e162c271923d080a47c4264922d1bd2043401186a50b6a0c9c22b8e5f282e1c4428a8445013a3472222c5c9048a0fe402c8259100e1f4c3e888a5088a522a2f3c12d0bce36442718dac8bcf179ca648d9c87f737c40948d0d246e0fea2f3c12d09b23642267c4cf0b86540c71844cf9a0600cc09492371bda0fee918817d0e224872096c12d0b4e48b42f087130bbe53ea096d3c900a216242c383fb22c204b4a0284c8825b04b468684db05163472096c1291d0e5384203821d042204b46928d991b3a041452a412d80b214f41fc8003048a17242679421243a1f6c3f087dd0fa622d4404948b06be181c12c86f70f6e0cfc19c8333025a1c6c3e888cf1102139425788a5088a3812267c5c9000605dc099825910121f54a7c860887f718c438983fb09aa3674686803500b2133c03c817702fa179c6f844cf8fb61f4ca45848329c2393a1fdc7130006368468885c9006a0fec3ed87e10fa622d4a4584970c0d0fee6888059099e0fec03c47138e2639ec26d8e628e27138426a8e6e8c630ffc2c485870b1647c4a6484c9245a008c2da84570e2613846d68d1d1bd2397c2e48035064e120c31882588e27368473d8d111ca6378424194090c63522c2f4c85b101d133e6f98d110066504a029c79d0b0a16243d3923710310146028805287fb17049304139867a523202ac5890b0e542a029c5890b1652f2028c1391a0e000c30185c900a620d402a8e4b0bd2133c1fe843d2976014414343fd8d4e00d41fe833f09b609649ea880d02ee22dca7c86d48bd300d42e4940b056a167e45a88112945133e2c4858b29bd015609c860300aa356c6fa828680ab014c41a805509b213542cf8425099d015609c8d0707fa4f6412483fb0272341c1fe80350b924f5419c805480a7014ca648e4a80a716242c3840523e2014c09c8d07006a000c19480de8b6718ac316950f1b75) (q (ReplayFast.packedGroup 6 0x41928dec34103d546be310903aa30312745d1405f80861ea41a9834b02322af4016805f11cd39fe6d9862120c5380607382da9b6738046d99181054a0ae43018e7f2011025e8d7838d071629f404b8aeea35f08f4511839127d146266448c870d922f828c0c68d0c062e5c8c09189204609fc8d78dc916d60b546f051af8f421b9c5e18da507be0b549bc8b04a3430f645e151898c0609fc8d08b6b0dca2f041c39188a3430dfc8c4c26716f94606346879b172e180c3d087a50f021d045e18bc123020fc43b09030a30340fc38a90229c0338046d98603207a0a848098e7f85aa09fa700cdb3207a40bc1f88691172d37666ec8e0107b20f045c54e0197060f345cd4db39c0236cc15c82a520121a0c3518e5788ba40da6dec0d301ae36ee0738239021536ce34686031cae36ec2f08dc51b661b843738da9050236f4739c46f08ee3c4a6f0c7a126f22c141eb8b969b7b1e843d480431bc2029c06980d705ae025c08081b726fa0e9c1b283bc9b7716943d0879b0f022f0c6dd876108ba11dc82a8dbd1e41395e72b85e11b8a37243738da49caf1e843cd8781178636946ddcdbb207d38063018e01207a36dc1509013014e0b5414080430136034a700c6030f4238042f090491cae39cc6d4828108e2026c04a8f1f1bc239ee05380d29ce7395c81e86911b91398e0f494789b932dac6e48b889caf40f437386911b65391e9cb8e158df236c64178db09c031e843cd878120ce1a445e18dbb9b762ea26fcc6cf0d9a2f126f9c2eb16c137861df9379037e035a6eccb6f28c22d7a6d4c5a70f420b546d44dc987822e5a6e2c46f2065370602180d29b530efc6d481bb290936fe11c81ea9b7b1a0c8f04dbb8d9e1b1c5b583a3178136e637087809b671e846d28bc31b660d0c5cb83bd07be06dc5824db79b6e0ae415b8f1e9b6f3c4415d903c9b6b08e40814db396d60f645cb4db191921c6a6d7c761178536a63d082d5077536965e18b89078e2e5a6c3c1b3024d1e26126878880e700d40394d798d5a519a379d3bd0de535665e693b29a8709449944d3b8b7647aa234c16108d104e626a81389a4f0104a894d07867a46ba67bc7af295d33a62e1940a99cf0ccca0e4ce5a7264e42647c229274530763d9935c900b17c4402454584521512209c03d0825300607793a68a4306c4290458f8afa163a56bc7b911a920060b78800959b00d4a514abfa7e649a2555c167295529ce020947c89871c1426148c784764dea44bc23b26810fde1fb88c6848b091444b484f8f82213a52ac0e9236126362c3918092a3082c10a8108923b012c929444589b6111248dc52308a9238e8c5815691a3010412c48a58be217cc3d548818d6a0d0c377485b8df20d72412c0a701460b7a40cc1b90a6d201631a85d70b7d200e033821e900309b41bc4073a80601ca3ffc58b01d2087a3e8c22d03011e8e12684010bfe478a2a2c54525191d7e48d891d0b7d1c4e1138231045a2742375c6eb08f2118c87746eba1c2119c86e46d58afa160466746ab895a152c7fa467187820f1458846338c8a02cc2b584548c5b19ec2df45e78d6a1ba22d9c0b10a5211522cec0a70535146e3cd87a10efd13a60d58215252d133e11392fe89670b9c1758a0a89630e1c1c28aec895f1ee49c44445807a0cfca6a43fb867e0cac6c4412d858a034a007c603001e04b42228e3107f634b2223c03d234209621fdc00f025a364401e805100064cb468183fb01bd1116007812d0b0e162c3018445087a34dc22e91e91c411116007812d1b22014401e82b5293504b622384450bc24f34a64812d00a208741089161020a12bc24194e10f521e742c286031a7e393c07c8a6109361a84a7544af800616142c5948b192229443e980f9094e22b469285c90c0d111e3018d78888b180c6bc94c9279a34342f09261009633b414594e11a225414685417995860bac4ee4011a9662cf2007c011088a003c02885c70c0605e421e8d2d1a4a34cc6a78041065a503a0bcc5c7025a00fc088840910b21fac40884131b1a349419784468023003c2e3860302f201040088d2f087a04b420488591022399a008c1790082003c2e380110c0637d46ad812d0812216440884af1cce09d467644af82f201042e380510c0637d46ad812d08122164408800310a61f54303825700b20ba4a1d4179801e34940bc8d8a888f072409e417980a2000c2e38603087a00e4096840910a61f5430486070f6e21643f0885110ea1f4c22281110d8615ec672863119ea0164a45942106be50ec337817902f613a49c480dd1192234440088a70a361aac25d4445801e171ca6486031a8610f401c812d081221644088e671b39110e44188c888270ccc12c400f80a2003c209803f0b8e04b420488530faa532400195151b39104e2e386031ab634b4a668e6b1b3a01048c4940e801f0144301800f0826356c6968df51b5237e4222832d1c29104e221800f007e01442e3812d0812214c3ea885910221fac00880030b0e182438884af28021774209809f0d6a1bac3be844704ae0ccc19c94bf1bd609d467f44af80a2171c01f812d0812216440880111b52096412b8333297e37e413a8d18888f546c6cc4413822204f412c81c70825110e00780510b8e0c5c222812d007e044420488590fd6204409e8259038e36a4209c413088511162e385850b12) (ReplayFast.packedGroup 6 0x7e4173805f0bae0a0416c82670d0609748fe927506b20eb46418c678936319a1d6c3ad1582126c56343ad8f6e53e21accc110936305a0fcc05f0bae0a04133825d050e0df42f78359141a2e5c5be823103f20e941d18a9f1b92057407e92e1295606120fcca0d172e08c43418ba301ba175c140826716fa0974143837d17821eec1d683a11b920fd44238831274a07e21d6c26716fa2f0437c8b970f761a0c5d1858307d60b543d0866d153e0e9c961815d265220cc4188209115206ac1d6950a86b3017c2eb82810d06177c9d3805f0bae0a0413385ef295e177c2d1918906b20bac3db82d504ba1a0ca3394f913a50d6602f85d70502177c1ac550d8ace14e21acc683086e496c2808358aa170efc5c453a7886e141c92d45ef80be175c14082d9021608e410591fd020e1a0c2ef85dd0b4a10dc92d84f10f421e6c33391e10a7615c43c14359972a126c5c6405f8b56017c1ac829f056a0ac42f7809b274d541e2f59308aa0b0164a81d1af288153ee8c58174a4ef1ea43d2837b1bc70ed410f4db98df20e2438f43598b5617bc04d83591b7249dc54f4db98b5617bc04d91fd06b22eec310828706fa0a0412e822f1b720e8c1ce8b971b922df43e083f5108e20c46ecd3a50a0e2ec26dcc5ab0bde026c8fe8359177608bc0bb8621050209741438bc104ce2df41d3939710662ea444f94810b1e154c5e143598b5617bc04d86210b82017c07a835927c253aa6d4ca97280a2a8a1accde30b56017c2f7809b0c420a1c1be828104ba47f4a7d83a3073a36a41ac4b698aba1dba1acc22d0f7e0fd442388310fe212845b48b7b02ba0d6419387d09b531e843cd8da91b723762a7dc5ab0bde378c3df809b0c420a0412e91fd09422ef41338b7b29f31a4446a54f181d249d29f0c03527c1378e2d585ef013618846f194eb8d1e1a447794de38b56017c2f780f50b8200d412b880b10420bb20c1c22d025e0f5c6f18182a9cf048410f54dfa33a06128bad1751e923cf42318f40a9bb1f049704dc99b523722a5dc1c303761332a3cc035159a01648e145ef80be17bca3c94baa98f06148ce871aa9771a0c2f794c7297553560b98378a98f5314310869119c953163418497297b2e341758a028bdf017c2f782b1056a0a7ca5e804301a6029c84254bf8f421e6c3c254bd8bde017c14f82b505624e9e310828105aa42122f7c5ef274e4e8aa5dcba3093228329d3c09d0086188406992ff04ea436c9aec267295e4bac9d3838926ba46222f7c5ef27451946328880aa74728343418499174517be31086830d1e1a449d18ef284c717bc13154b385e60ef2a57cb7105d627f2a55c7ed0f1620bc13254a1844e0f7c45e53998e7e4e6295bc1af256e4d8a0bfc12f02fd3ab67568ea9064e3afa0fbc79b0b2907660ec81f703b5526601e825684e31ea48c1937d043e4ba40d98271005952063d0879b290107e62848bb0830f1c8446787f30307061c0fc8182a91b06b409a9250a8fb07fc0ea547985620ad41598f56a8cf10dc2849461a4b647b416d544b998231bc1c38c24a86b0b9c1748a42a83f0b9c1748a4ca83b1eec970540f95920e3c64342bb8576503a970c22d25c1505e05480d2a82b29f41728c869ce739cc82484711e3d504e640849518c947c68f890532092118482f540fa0260a8c78f52ff81d64bfa409c5ed291e204c30342bb85760a947864eb99d5a3ae29bdc7bb045a4deaa06d3f52817296424a8a76a81308b4996540782be05746164b9f8d922e7aa02c6f919ed4fd61728c8127d3127463253df97c20b9451153d98fe220c4465885b03020cac38d53d594921a0c9e9c49b14814efe348868f20014ece3d786c90e354ca61be83a3072a0e845e08b7d153e1eec37c822d07ea211c41888cb272e097414086030e3d2dfe9948b7f06fe2e629d3cdf325d6099c1c0838b16e14e8e07e849714054e7e9e088c8a7331ce42f153938d1e1a4483153918a1e14341d3537ba72e4efc1fa4a8f870e2a3a9aec79b0f4a1b9430f874086bf1f4c1af534180663ac2996c3f529ba211a994c383071a2dc297fc0a705b54bae54982eb13a54b0e12e826727314a5e2f68606a4e314345dd521d82320c4290dd18b029d37ce6f989faa3ab086408151b39f4a475442751afa43601da8c4cb99205b0bac50750278e9246ca73fcb63175a1b245d540cf8046033a6f0c223258536ce5cd8daf85d628426d2c43b2289017e2d487a10f3636cc73f8da51b5e0ae41528db72076408c80485d9014e1e0481f82d505ae1a3c6f082e50c3e09f402f80969bc317642d4861f04fa017c8c44daf8f3636cc73f8da50f4237845cb902707e240b42ec87811b5e40c2813c79b0f4240ec2ec8781207e2f0c30f8bc10d8e2ea26f0c79b1b4a16943d091af1bc217642ed87810c962e6c1f890250d0611f42318f0f23c2409a8f5c26706f137868d7879b1b4a1e8481683f10c962e6c3c086e10dce2e645b0838f25da2a4a555c267155536968f585d920760ae43478b970bb240ec2f090470f421e6c6d28bc30f0a1b9c5b58dc91bc20f5c5828633243936963d0875d07b20f7c6d28b6b160a06dc1a183bca4d304cc57e523d81ce040a90ec46320a147ae3d0879b0f0246bc15c868f17861d848f551ff8df21c7a8f8d1f1208a119c82051f188c611e48274b8b96120f145c551eb8c42))) (q (ReplayFast.packedGroup 6 0x262c91182f310b620cc417889f0fe623242c7818109c21c6a4c5c98b05ce2732acbc7a502e6565c9c68401179a0934128837aab2f19f434087a5080a252c5e6824d06f52dde2838b768ecb1ecc3b25595844e0f5c1fa55938efa19a2ac8c1430351563e126827caa970e5caa5558d897e1b02a36d4b10ae1484e11687bb278615741ec946d108a1e3c45d9212ab1704bc1eb947caadf160c29087492add51f6111947d07e9550eaa19586ab1304c411683df0ac222f4a3ec84710961fc43fd947cab0f057437c9512ab0b0e2c11e5583a6de0ddaac0c7a10f361e0a99fc303267d2bde57b8af3078a2d7a57bc3d707822bdaabfd32915e955f610c810aa73f4e7c9c4546d87224dfc364946caa631584a984765845e04cc2a98764aaf704c4a89414f8092053aabcc6350cc555de0db957585f60ef2ab9c24d04a20dd2923d2470e3955c6111928d113a226c3f887f728fb51f40c0556f911a1e52ab6c58d0a2955ae04d8286aad300d48e18acca74718d4332462d8cfe18b24a0c94127464b1433c868303054e8e33c89412745559e18183bcaacb2c141ef8bc2aac71ebc363871a9d733ae45dd555d82e655749c655618036009c06b5521a3160542390c7212a4153161f28af88fa346743e8494192824b14a62522f845a48ba57dc39515f5557e09986cd2a25557635f837aaab709a40374afb84ce2bea917c12f07ae48ba184c26706f63804184859caaa7099c140494192821a0c24b8ba0a9671be40ae839111aa53e412e88c925d220bca59835c902b01240a842f9902a0be254ac09b04ce05cc700837b0612167408349419282554c07386830936026c93a8a94aaaf1b7ca1bc7a10f361e0257dc2ff06e925064a094372aae2ddc3de86832aa6039c24d809b171a2dcc085838504722beaaacc79b0f4a0e8c36e8740aaaf141c4a0543784ce0e74756c62904fd250634189411d5a039c9f587bd0136126c0858b730472057457dcafb250a2e729f5d43727d5552604d827c9283099c33e86810d06017c3d0955301ce026c700849b0216041c4a0820b2a921672aaac09b1b75554e3418eacaaa310a4140494b84a2101435f85be928325044a185be929325244a585beaa9f0bfc1bb47218df605843d087a5110e20c4390554d81ce4aaaaa5c2ff20e94a161178131250a4912aa4c3090779551e127824d1c011e2e9348a8d152e04d4541472189da4d3c25582f30d811c76390878b0e39551637b871eaa871b0c3c055418cf254fe33e953d80be1992a9dc0bd099d54e61d08286aa6f0f1c3a386c70ed554d62ab8551175954ce29d821309fd54c63b592bda57a0752a97c6cf047954b611c80d6aa574614140552984ba09faa93c3dd072222f29a2d34527715496a928391071a2a32a92ca93071e2d82a91c111088d3cbe1ef8b0296d31ebc3638b688edf02f41f381310edd0aee79782baaa43211c1fa551d88560a1a60ec22f19ee1b1c3c78c1caa3704c40ec55198ad64a92a89d4290e351dbe327856303b24af43b7405f8cf2017aa87c2fb032953c60b9837a81330264a7854dd82c213b2a33d2ff25d14b0ea3392c31625519e097813117e54b0e0998b3ea4d34b0c9348af2a58704bc0988b62a3cb01c41404ead894e3ab28c0c26704fd3ae68c08a0c9d5b126c5014db3a3ca4a325d1c05927ae0d5e1ab807683f33ab475c4183974612545dd40978f66154c946405f9b6607e40c1809b013a017c4f082e51591017e0c181f901361a0c6d9807100be175c2ee879b0f4a025c3a083a3073a141c1be93df0a1a501c96182e507aa537453b4097830607e404d86831b6601c402f85d70bba5054a8782e5012e544ca338501283a057c536551381365032a87cdb303f2026ca85ca4b0d06126463254af895a13b2a33c3dd27ea29fa04bc09729564d761c883851869060e6d981f900be175c5cb809b141a1a0c5d180dd0b0608c404e8a9f00e24d745dd950b160a060c9d3c50d1781060e1f587bb0722060c5b594ab16fa0574a0e818507be0f143f68bc3171220bc3ec885b03560bcc911535d8d064602994c55b07be46ca8c4c39506a536ce9d3932928ce0b9c6d9850d231136cea3382eb05ce4ca49d381f900e2017c2ee8095013a4bac9ae950b13ce543ca5782e725d6057417589e7045a1efc0c1941d030a37cc1e283df0fda27fc6d9882f10b60bcc911835103760542a87c7bf05ce175ca5581831be5542e9538666a9f30e1c8ff5467a652519ca5ec2e90d06125c52054ab84ce0e5413f5467a6521a0ca5e849f14014f562808b90a6bb175c1be935d04fd4e9e9d382e705d24ca49ea53a7a6521a0c259d4bd274e126c25953a7972a129c5005329813607e2970c2fb244517be0ae885a86b314e429981bd243d07e6341805f0bbe175c14093a700be175c140826703f20d642f78dc904ba0a1c1be85dd282a4b8417293290cce4fd49bd850f13c14fd63d0879b07b61e0c2b689f4a6531a0c1ac85ef281a07e2970c35903f217bc02f85d705021a0c2ef92c3086e140492d52c3a7ea292a6e4ca2f05ca3062610cc21092a30c20e8c12f03a10d660fc82e705d20d646e4850d27a9372602f86830bae0a040fc835905ce0ba41338a2905aa177c2d1941f0f6e0974a3394f913b10d6602f85d705021a0c2ef93a706b10eb60ae818083a3088c0e8818086b3) (q (ReplayFast.packedGroup 6 0x542e3dd83f4a97b2cb461e83d3190952ce08d8150a853177c21b54158c964562a09c4f1086d503e2fb8422a80f1ad41884b5781d2458a589cb1317c230fc1e58b2e81cb2bbc0728b56a65b125c59b49858f764cb2072ccc1280e2612037c0e500dd503602c88d8a7db2aec1c38ac8a6bb4d749f654098f7650229fac0352386094a616c6f70df230b29c7c235045208bc542480190024e3a9f4d16b05014f7e11c80cb02054f66a078be0a3ab08348ea53d380420074009826d230601ba847c323211d4f066448b2f07a630fa9cfd0bd1f720cac8454d3b900234ea9a1c3c107ae0f6459352d7841a55f2917cac704462cb28b8c15f245d409e2e793e083b70f5caca933303b53786a0984a1092e318a589cde116260f145ea4de187ae0f045914dc98c7a114a6d9c0a50146087a647c4370a12108a174c0c70a1e0ba2640c09d2a710ba64a08679191e1a0c17482e728190ba64a08c8f0d0632041748a4109362922640c679191e3204525868327d136960b195910059323eaa680c698ff08dc0a483a1246a07bc0488085036606d40168251069131e654481351559319e1059342986319cc3344c21892a25ea608c04901ae2a560118150948f1ebc2ab928c948b0e442ac91b284e31eec1c8827092b704c42b087b32ae123de2b693b48edf0e44ac447218afa409c2a243098ab636cc64740c7928219e44ad80c706122b2457582e5258a2782184c0c712b6250417382e9158e4b144ec427187b604c42af947c818f0c24962830904e2031c4ad867900be337c64087bb045a551c33c89c5179a19f43d28cbb27461c846188a9515f6333428d8c028e430e443dd822d0df20574aaf955718050c2613880c712b619e44a0941506121e944a0867900be23dcacc8bcd0ede2914172822d0f76298c2808a6d0a364f7c57d86df1b924fd43904a458cf2542a4c2c1310abe3782184cc8105ca29da138c271258a09c402f8679018e25043d294152b3223dc5e6876f06120b9453f822d2a4e211c4658a630f761b1c9c4850114d91dbe1c7898515f64f7a184c6830cf2031c63285831912017c4a088f72b322f34a0a82710f4219b43d28c6f06121dbc2808c788edf1b1c525822b0f5e1bdc28d93df15f655b44c2939f187d146e0af86f7071e557a184c679018e31bc644805f128223dcacc8bcd282a1e945978c2127be2bec4c28c11183109c6063895b0cf219f44a0805f0f4a337c4e289c319c232043d78bcd07ba0b941c8822d14ee0fd442388cb0f5e32ec363956327121be46668a951861031e28d92c52a82017c28d954712820b9c4ad8983179a320c3db868318c6039c3b7867d0f4219b4636864d01360c2411c810301824784063951904e231fc60b854708760fbc37c8389219e55bc1d3956d18790c2604d8c6d2a8e260c5e6867d0f4a2cb40988a450612305a522c2230f421e6c1c495428a37250417382e9283e19e402f88f72b322f344ad8a490d0629043b7867d148629144f6856d2a82146c359898d148e113c32685471b4929164a082e705d2290c02f867911ee56645e687b70f421e6c3d28223026255043c08c670d861ad4ac3942b1452291413394f08e3f50a438f4c67871e0e2450b8afb14511dbe3b78c671282256c17392c5190a1a0c631858319061edc4c182392a8e039c3d0866d18da026c08180c7018209c460b86f907120574ab188c9105e4f0442d8c3d05e645c2633c94105ce52f23b7c94112b60b9c63392c519062cb4642876f18d9319e4a082e905ce507c52789ed286a1dbe3db86c70edd30463d78c109843017cabc831712824b0c5cf81530dda3e8415a90049823088c0988b298d8e561a560c22325ad26161c483911831256e33c867d12821e944ad898501ce2b045948aef1592026c184810b157608e41c38a8b07b646cc2aa8ada96532b044c280e712b619e433e87a51652321c3e0809b27a630d49ae815d021608e45ab928519812ca64c2809b16522b044ad86790f4a2bec608838926ba3062608c7a51652256c57d87b915822614073858d0cf21a0c4a0805f0f42042c083820b28264e8c6108c1125fe5684a594c1184ba0b549bd82b905620a848094b29930a026c560898512b6163433c867d0d061e9418483a7050e09f4301825d15ae3082560c94105ce2b043418c669583250417386831652126c5604b29a7b21ef44a082e7130a039c34186910936304404d838923fe042c4678239113e2ca49228c5eaadb0c0c8b853d9930a256c33e87a527a7026c184c0e70216041c10683089317057437c93d8930b1a0c4a089850cf225042c686832819261617382e927a5256e33c894100be2614aa3809b179a565cab6898b122a0b9c1c38966922b24541c4895a931726144c5956d80be2614aa38bcd0cf2567c4a0498b8136565c02f9547179a19e434189410f4219b43d2959b1242266cab6896702ba1be44c383eb0f721004201840509fe084c4d5853b131626fc4bb853f2add565e02f89852a8e2f3433c894104ce565cacf827d04ce19e4341894106fa0e54ace95a18c060a02acfc98905ce272aacec7b92b36261c4ab89b907aa1bdc38f945d109d566e173849b12f5261633c894100be23dc5e689410cf2566247bc8f7120e0b944c248f785ce0ba447b5599ab32261c1728908ab330b9c17488f893171be43dc822f280a) (ReplayFast.packedGroup 6 0x58dc5b183c1170d58de1ea83c317a145fe5c7917f17b558d653182e7140950d65c7943518dd454e8a99126990f2e64a0f8c86ac67083c10a80cb1b7e54cc0a6808aac630f643da94b526fd2336320844e86bb211c4218831106e23341ae562f8852124230dc7a10f2e186c34d562da54e1284538562b8f421e5c34f461b8c26186c8f1400f801e04fab14c6252c4f1f24350562597e62f6c1758a1aaa07016434685c32a0552f6a4a8dbf0af12d661e38b5898b33164a5e56238f7a1ecc644562189c64b9a222c5d30889341e2e58d0691b714fc46d55f78baa57daaf5c1e92bd524563248914ab6308acad8550d8e9e5432aa7c7072a9d2bee3838afa8bdf0e242f7555d8e1a557299fc75b267d55b601a8448aa971c1caa555198eaa55b2a6ac74f2a31130e38694d482db05b4261561d80865872b0fc77d06a5587695380d69eef3ddc237847708ba3d72b0cd6192c3711bc23b8f3cac3343242388f48a00f0b048034f318d06100c7988dc8ac17117486055d3886a1a7288ac9b9137e12b44d550898c7a113a807d06321123e1a7bbcf7708be11c488a4f779eca11647bb4f31804a2f32795d5d317993ca62eb86649e43153c2ac8cb49e3311c478842ad9e523cac80782ad1e32135c7904f2b857a0a9c79584d71e61582626d8f5ea40f090490355ef88b23c5a794cf292c15454e8a984d920053ca615382bd1e514feeb048f10a4df01049fd4f999f3257bc7d04f9989ae138c7cc46d98ba200fc271926f0db149961ac949f0046487c9325617848247daa3ec7bf28f958562e48059238541fe098947c9d5740bc7a482a920fd3a2e74582af05823aaab09c4971945584602b93f4ac1f174caf1560d95722e5ab05d00b055a3c4a80ac3ab1af1403e80a900b09ae403ab04d03308ca40da775c4dd09a23baab03c5df27454b9e6be85d500824b9ab02c5d120c9580e7dd8fc909ae3f0291fc11109b248fab00c3532bbe0d2aaffc2c51c0157f61a9836306a157ee26b91a4abf311642378ee6abef17342e39062abeb11642379052abe717242e785d5224941ee22c907aabe301049845481806e469286ac65f29013a9675284e309b24352752d0cb09b6430a751d5f11d463a9426b8ea8abe357c427184d91dd557c677184db1db957be26c905aabdb13fc28a55eb809252caa3bc01728ed57a635386d69f2f3e5c82ad0431f2a136c8254f9788b23e5c2719054abcf1e843cd878129021b7c9254e8b9d160aac74450898552422275dce991d763adaaf1c057238700d48e18258ab470944ad155dd807e138c8d24a4d8d7e2932ae4c03d1d45568601a807c922b17348fa40c7aa9a1e6c48a87a10cfa1a0caa380c705a257243c280cb23c2101404d95a0818f577406355a1a3fa319cad055d58dce178a917d5d5245d57363d0879b0f025204ae655d9a7d62a4aae6c6df0c592a3e9f58a8f15414e3e09882230712561a917d38f245d55063d48c33823e132255cd5d9160a0f0c59144b1896230cc1c88ab89247244c4914ff59fea135c7ef491581ce4aac95d95470d021e9496295410192030c1628e0104d2578cae6491392260e4448a55e58df20d6aaf1c3ff0802101404d92d7086e13fcaf0c6290a2930569cb8c1486c31bec4188360abbb18a4aee55df82320542aeec79b0f4a0e8caedc6e30e8157661ed83c517111e3e3c783b2abaf575c236845b21b9575e877845921c157569c7822d044e2a2262ccc59078e0f7c5904c5998b20f145aa52bd8e8e06b495e55d3851a0c0c92652bda57a1db2ae8c31506a1573e14682c8ab4f1a04ae486df2b4d57363d087a5005a569c36f830506a2572e08d86c0ab931e843cd878129021b7c5e64c5d851a4de2619c4b1186525a62509372924725a44914b2598ba0f1c1ef8b2498bb2d6c1e28c5ca787024414353b3a7664f0aa2ed4910add2f1e4f58a4e816b084c10c80b502c5216e42d88cd83fe0ec2071c6c70aa6038a091cbc70246233423f847b22294a763da83c70a424a749dc471d8d924dfca2e871ca76751749d9520581724812ae3ca4f07ca285aad4c8eb2719537e0af94df27114d861ec95a8a53303f49b04a358ac24a624f5c9eb13da0f4c51a55c58c964ee2ae1c41709fd57061e583cd16654a962b492a4ab7f42bc85d8463216556f602180d0ab77029c16441db825e076a65cc5630a9e157c65c55b98a8e55baadbc28706d20a024f5c3c707be27aaadac499194156ce36487af04620e349e1945d271156c6116822313d956be46493b2ab5b18d4330508b9f72422c1939022ab5705441a455a9879a30faad3c6352b4b197c2df55a3a9ce00b2ad0c53b0ae1567ea28814eab3b10d413e4a4d824a13323bfc5670efd278eace89e3149a0e3c4ec49e387160e344f1559d847a285c1c889d4ab3705249144a3182920d4a514c6f9070e26124ebca3113ae0e441c48a28946329344f1838514615666acc83d907be27a2accc9f907ae289aacbc20b0b2956463dd87b7149507663fd81d8a807500c03c4a2d8dee28b2abec019004a034217fc2ff0d812b5e3488ad6a7ff004c9ff5533828a07aa9a2c7a10f4a54ca95bc3df256d26269838254922724541c3891292d326241c289688ab7156c9a251bd836e46f41de55718bba1982aabc6df05fe0d2aa73c7a9023a539aaa1c7bf07e9549e1bb827506f5))))) (q (q (q (ReplayFast.packedGroup 6 0x4fdc8f091db1c4614a468d887d10ee21d4408886b117e363c44a868f09513a062c1857d0d22399c07d967290e321c46fe4d278b0615f434882b11a4e12a2438cd8f067621c468085d71c56170415882551b07201c3e98dc30856386a438c0fd0bae38ac6c7956d101e21c42c1857d23e5349eb3882548acb341c25a80d109b6159244ac0f50b4a170405493f71c46341c06880d5005e0a7412b486f8b221a620e8c06303a238ac2eb8e2f0d9311cc71345658092359a0e8c0631c4e0ff423a8d8f0b82160c2bf8205040e15f43488d270c1a512438a8e1b0856340407e84a910e621bc3f08811112a5684ab6833b0d9a1b240e885649a4f1a442c1857d115a22cc3e988711b8612a470d80fd085634022f4c5e91b85018e1fe8d8300c6349a73cc8750969349e2d385a50b8211c423684591b3e39446a2804123c23924730937727a235dc271833f1a4d358e19f956c80c711c46b18d8307fa17046918e7909ae392425a802f006e00fc43b885d1b8611642d585a90b4a15ec6798d551b26365c03181e90152478401681151aa139e66b18d230b4a366c9fb84591b2d358e6c1860307fa169c2d285c10082178c724847108b2358c19d833f1d02381e70193f71c0d358e6b1865f053a11642e080411c92169c2d285830afa35f49378807101e138c3e988711b8639e474281e90af2164c731920b81ea47ce34884a89cc701242bd80d128a2028c052920b02a1358e22c85c1008239242d291f30cce358c73180d503d23a1419f804109c6349e69380de9cc717040208e490b4e16946a08d3d1236148c01184cc9ac71a142e080411c92169c2c1857d01ea12a4434887310d61f4c40888531b8610242718e790b82010412c83170676398c6b151f388b201042e085830afa47cc07a8691095221cc43588711022214c459844908121b3430651f38b82010472485a723e634f472680d528d215ac26651f38b82010472485a70b4a47cc6a08d310a460cec919949d1a3e34a415384e324dd47ce9fb91db131a0352740cd411d02347a742cd6f27ee35ca740d4751a7939e66a08d1f27a234e2736c4e31c65397629184591ca9360e1fe8d830c9218842f14e338afe16042be8cab0a0232d26c1c5c11b060104724846d1c65392626b8e489b07360c6d14e3388e211647194e49881247cc25a4e338b4a36ac2eb8d491ce239549fb8e649b5739d46a68e5927ee39a225ac57f0b021a9c25a4d838bae369a6a8c04323b612240548529043e04040684d0783d2359c6838dfc9a371a9c2d585a90afe160425e810d0222359c02481e9005a03440a8816503321ffa458c0a9005921560f294b2896f0674af543fd87fa360c2bf8581116238cc01f847108da11bc22c8d511cf23a1472e863927ee39b408884d9096e21e442a84090baa36aa458c42f0862346c74084251162392443293d700b21f84930804b1aa24fe607c966ca7af17042ef8dab2cd63a126f3c6391235373e05180a9231d370e2c1858127f122c62c08431084a346c9eb8e4887fb22c472e83fd1b5522c66e18e3308ba373a1fecdc31c66379c4588d5107fa02a46e18e33009a160c2be81e92a024ff492980d11d0a3a0414e80f50d16109c2548d1b10e6385e4088acc9163370c71984771b9d0ff67248dc31c6602a41fe88b103d2379e73c84731b9f540474243fd809a0ff2458cdc31c66013406880f50b0615f46e78d1b08663a0434884a9288221b44584dcf9b8638cc02680592389370e6d585d52cea346c6e18e4900b211c423684591aa239e472e804903d202a48e24dc39b5659d468d95e31b8601b4200824d00821754238846d08de11646a88e791d0a397402481e901525004929802d0a460a7416281191cda385c6e790151bcd59d6b3a84711aa159d6022857b08da11bc22c8e791d0a39740f494010c7202a48f0852901a203a408081892a4159ce254967190da202aaf1c5d501fa578c3f28317053a0acc2368d511cc639e217bc6ad05ed59be2ea8256acdb00c403b51c5806a035c068829d01ea4712b35c8650fa620444568acd0c9a5102b34c6db0dc218b2b0ec7030f554b5632a92d4983719e4b144a258f9a4a449038a25237e306c8fe88252c3a18ec334549d81665272380c7010e81599e3cd8490accb1f3433b8595041e1242b31c05f183551a600b9468acc3006401280d2acbf19e48cc9651aca20b724e7c6bd061d2566b2f89af139e1b344ac565faa5e26b4364894cacbb3ff47f184611fe154be363952eacb71a8cb298452acb31aec35b87aaacaf134c821505789ae415ab2ad49f0d46594e07582deaca303ac14d564f8d621abc3d5564d8e8a15243b3564b828a053492e56498f9246fab23ccd1078e314a512d2910f9a2894903518d908e221c9d6849d2882463445051b5826206048da84ec8dfb1bfc37e85beab4b195cad256458c520e8c143461d8f92499c37e86db0e81185630a861d23c5590e20b9376ac83009422a442d8f8a23043d5874f23b501f633b87c5047210b203dc07d000201eab1fc5fb0f5558f60a3814124ba087c0da92f2ac774ef4016925d00c20b82b1cc24d05c5556e042955aac6f0f341ec8c388fcf059c0d44137807a09643f381369be737cc5b554558bba515433156358d66131aa1ad635286a0bac1728ba8ac6b58d4521517f94fa0b945e04b87a2fe) (ReplayFast.packedGroup 6 0x32c5da424b8c7219042bf857d0a0233642b780a18f8a1e02039c3fd0af6180c050868b08de092c25b856508ba11dc70f8d35015201fc71180730b4213dc2f486410c7a1eac2c884170b0615ec2be8ca10a0e23046488a790d8e32922f4c4f90af647848ed84890a52087c0f380d51aa20a7468091f31b1d168670f80a900fe388c32485a123c2476c24385810afa17a46568ccd19e61a6436387c519a117a62c085930b2215a473186991ace136c65745a18b0616042be85ad0c7a12a42258423192e15a49ff44a98afe16042be8cc510de331a03fc4f10a46246c2da84c680e711bc345807303d2341c6b388bf09b639e2039c0f50b8a160c2be807310ee21ac25440738d4e03d405484010afe160425a84bd09b6003408681131ace3754024825124a6054403f8d8f053a05dc0398d008acb109412544b784961094050846f1c4e11cc050424b814211bc12586c90142092c03183f988e611dc930804b1a89092e1fe80a108de018c1258e1b08ee12da125c0a10d1611741fe846f0b8a018c2c1857d07f217ac6e1886110be1f4c42e88b710f221b445684a90c0a11dc07a824b096e388c70f8d3501521592125c5c5096e387c69a852327ee2934719862b1baa1b1412585a0896f4a3c9e491610bd110b62bf85811955028605084b70859219e31c85be896f018c1fe84b724c24d2ca8093c9005e10942f4886909b6138443345e99a3e33ac69c8d230bd2358a433c06324c200549a5886690d316046778d6b01f22e8a433ce8110e112de03183fd096e498400a804b009a011c2128867096a21a42f58dc30fa622b4a8a88719a46366c6cf845f1bce365a434ce3f1a7238ec22f8de71c6d219e43e8877102221746e18d051ad6358c6c944b780c649841fe804b009a011c25b84751a4633ac4388d62896f11d468f448f88ea3532216c0a100c610568b093c91b4e21cc6a680f91a2d02860508471014210541fe85c5085a135c72484b5006e21dc68b885d1b8610ac722442d885a116472c442d88da10e47348e751b56148c2da92331cda35fa20ac3fd0b8a105422c842d08e211b424780a9096e215427185c508b210b405484b70c72478414e886727ee381c7428d9b009207a419d80d101ea349a433cd9f0d2247cc9bb842b1a1d215614e88671b3e215470548678c720a749fb8e071b36215619d926e896f17142c1857d09ae392425a802f008200fc43b8d9f1aaa21ac0f4869110d20342247c459085a18e42e28d45096e350426b8e49096a00dc2478876896f148c48d8015004602b4058857b1c66132427184f51a3e087c0cc8854891f12dc42e8dc2885b10b42388d3c885b11b414e85c5016e365c701804106761a448f98e4925ce138c247441587fa1714031857b08e211b422c86b7085a394420a85b50c6e18d431d8e0310f6219c4618e4d09c61dec6b787ab09e64892461c5b50b8a21ec726886709c635bc0f495eb244a14142bc48678b8a21ec72688c310ce102442887d30996370c2788e369187372c6ed9193075616042be8c490a02311a43dce4910cf01046cb442d8b8a15ec20186392802478433286690cee1f144338019005e0124724842d19fa21ecb2c85bf0bf64dda43dc5810afa39846b9856709c632b235bc57b1a7a351431c86650cd21f143ae87751a62342462286b70d7319e43d546b78d4a1adc35c8d411a56135c19284b50dae21ec4614d098f8a15ec2c0857d0cea1eac2fd87091a12124405684551236159c6a084d7195934262c185810afa113c2b38c96988b100c91d85bf1a520094128891b1a4634ac6a08041054e4052433d2530152478403e80d2896f34e42158cea891f34f47288e4d1a1212dc6b740a19c5e028469a8e811b1d02861fe85c501420a746c78dfd06761a448f982551b063402050c063091e028420ac6650cd21f1430192868143160c2bf857d0c5618dc31c863b1c3e371c050841510ce21744358dc31c36311490580d4988b346ca6a8c449a37160c2bf85810afa331420b8c9e988b160c2be8dfd26f2346c20b8ba1194a0f446224d1b8b0215f46298baf07a23342247c06307fa160c2bf85811a3618ac2d686370c6a18e431d8e1f1b8e028420a886710ba370c70d848f254e4a9471985010a1a332c3638cc8891f03549c0848f27a314042114d1b8b0615fc2c086650cd24a9c06a93b50a02159c64a94010cee123a67ec6650cd219dc3e2874f0f561c14a52486981ea12a20e8c5ad0cc9018e03185c107fa07444348d1a99e7160c2c0857d192e1b5433b87c90d3121a634585830afa10c467e8cf301fa21a42544cfd8d160ad48f993d104aa0cec67e53d1900e1f4c6e18d05884a34128f9c5830afa03f4b398acc9a37177c2c1857d1b4e1a442188d1701fa59ccab6833b1c25225600f815090e7160421884251a2e391401a8ba290d321a43e98dc3084a364a438c8070fa6370c2128d3883a3018c2ed81d11a92176c2ef84771cf9074603185db1b46177c73e85a507fa07440e3847308ba39c472a93f703d239946bd8e0f0ec211120e8c0630096176c6d185df1cfa16941fe85830afe16042be868f056a074406880f5095221a44398875102209146bd847308ba39c472a93f723c2399404c86a7097a04340a841d18152117472a40638b4a0ff42c1857d00c607444388e2f08ee117469a8e1f0152)) (q (ReplayFast.packedGroup 6 0x176434c4a95918238bc0688a7988e2353251ac2190af61eac20b84ff0a5a123220ac0250bc2105473e487b841a07aa439c87b10e5230e22684030cd600b426084b690ef15ec43d8876918339a471784d908e235fc0248d4c912315846048a3490f711b42398e2e90f315ec43bc7ab0a4e21ce713846f1ce919fe2ec86e8884319fc210849090cf100c2ee886690e311bc3458e2a90df00942ee85e110de396422c8e2e90df11742378e1e90d706f40164855842a122429d45e9847247da254d33307e910e6b2085be80c7106433f8490804b160c2bf857d004a17a40319191193d0ff624691630f4a01ce10c84fe80c7009403983fd0952018c21c848d22c61e8410a853a80c712a40128855091a0094254885516ae10142f480630afa19dc43584bf0c5a270c436c4a5120521ae2c0857d10d6333242ac85500e60ff421484251c56137472e8e7090d716042be8b5710d3129453548658e9e14ea430c48d22c61e84602485f8a6614d43d092c0895321542f483fd0b0616042be8c97095232943638507194521760e192dc895317a4039802510aa15f42c194d5166e160464b85090b0215f42c18c9715a204c42838ca30aca12a242ac5e9004a018c42a85830afe15f464889a7196a26a420b86cb268a12fc31648558bd21d4e2c0857d195917a6286850100e60ff42bf85810a1e17a4664842d15be1b1c66592a7168a04c4254839118e91c163e387528bd300942f487050eae1d8e70f846d1ca11d5e22c845b1c4d1c16012807300c621522f4c50f0a020094039806307fa17a42b387570e0a1d8c42ad161085e352422f8e548ec7009403980631c56387c214845d091a38bc33b95ac8eaf0ff42f480250b021d8c21287568ec712345ab867714ba1294657475780e60ff421484391cba38aa3a9c5672b2e5432382c46d09ae11c422c84e31ca234f46b795eb1c991b2e246918f09e2108410a86c50a751b269a2848c8d8b1d4c3ab85be8d6f19dc8c740258d6e140401244b58c9639d2012c02500e612d473886c5096a01cc03186c925163522364c02500e612d423a8e70896b1adc1fe86cb08da11cc23a8705015210bc717949f0d92388c26984b510ea22fc6c78dfd0e3f174c2698763067657a2382c42f1a691b2e21780250d6e100c03183fd1c4e11bc2388e751a8a18e4a0091e10e0a009435b86cb1cc11c162bd857d09ae12d44d3887d19fa20441628e0b1b3e373402088908d9718e48f086c989e24dda35bc02500e61adc9bb8429084a39c4362c46d1c551ade01283fd0b0615fc2c0857d192a325c3028c9b191a1b1c64e87c70c9b1d3c3c146058b0215f42c1850d192d12a63c981fd040e1e3438f424b81d21242012c02507fa092c25485e98b0616042be8c970a1a159c6468c9b0d8e3272254c3fd00e6092c29193770873109421584291a2638ac73280370ba23922125c02500e60ff42c1857f0af616042be8c95198a10b42c9850d0a1e332456f86c70d9a332c5fb92a7168a04c41258cc7094a29a407480c7092210ac21496171af6462c40a424b804a16042bf83fd085a15f4662850d19921b1c66586cb1362160c64a853d0872100c03980630d0a19dc1258425083210a48f184a91c5641e4a0084710d6d092e2c0857f0b06325433b857d198a16448d880ad08aa18e434f402587fa092c012844f08aa02b42bf857d0a02141c20b91b1196a15c42b78cdb0922336436684a52c5a031c5ff45a18162115225bc7a5090e13fa205c389032a30ba012c501004a11341fe840b0a4612dc27184d71ae616842388d408b4307a4024857901a203a4284841702a6031c24844b7804a0ff403180730496102c29184030af615f44d3846f096e399473e84b519fa21f414e88111b46383c19d8d7c896f018c201824b0afa269c20583fd08e211bc01285d10a4614f421c857b096e39a46a0885519f912de201824b08160ff4238846f004a149c25a887d0fd612dc6a685a10af2071c0f48e131afe00fc19e91a68b4312d443a88bf0ba2148c3ae898d2bd20c5c2e88e490a1210d401b803f02a633ba25bc0630afa269c2d0857b235619843bd86830f5500961fe806300e6092c20585270a46100c2c1857b0afa114c8f0802508de11c46a68d491a82168426b91ab0cc2159c648440b8a02102a208c0151529102e29185e908160ff403180730a4612dc302824b080611342084605a51e10bc73284db1af5104620b807300c60ff42c1857f0b0238ac7118e1b086a1a9c26d8d011ace0164208886510c21f8443c84bd0226375412885a109fe19ac02493f91a69102e125840300e6018c2c1857d08a647844ca8ca1002a12942058a571c5610d421485a123aa13fa2f4c5270496590c039806308a600542058e2b0806160c2bd857d23c2265469a85a10bd112de28084b68bd311dc8d58e2e8b4317cc38285be896f160c2be96431921092e31c824b0a46112c25b85010b0615f464844b7896e11dc29e85010a0e0ff42c1820503fa081c2be8ca30d8e32944c68b370a122b4409893370ff21fc40c085658722318a25bc07307fa39f4734842f1c5e17447248037086a345a125c639049601cc73e842f1c5e0ff4280857f0afa32d42b8847109c635340f48d7e849701cc031824b096e458421784771a9112de280857f0afa15bc2b8846f08ee1934252962d1a6a) (q (ReplayFast.packedGroup 6 0x4a9cb2180250afe16042b3877d136626c4ae68bf7026a143c0a98ae4897b0bdc04c83b12c8612f4416856710e3143c431482d897a590c1d8809905ee00942bd85950416083c11f918f0922593c2018419084a20b4431874f089614dc2df8029243d218e2bf858118ea0e4456f482d90ee009225ec2f70132009420a85dd260a0bdc01285d90bc21774aea80990762590c3c9857f03fa081c3c6858117ee143caaf8ade882b009404c857b082a1654107918f09221064b27923b16d9105617b80992c8600942bf85810ace1df48cd8cc7094a4ad453442f78b020bdcb2180990afe332c4638b4d07620094361879303fa081c3c6850f15ce04c4a89839118f90bde01283b10e22218c37486af0d661ac435285e70dda0c5c04c96430d861e4c3c8857f0f1a160443888c7082a15744c686772b5a2d2432587671cd2379446e81130a1e232c25e8a870e3621f41c4882d05ed26362bd87aa92ff54dc460c38711ba232cab14415804a0ec438888630dd21abc358857b082a1eaa448c47708e238ba20ac09910e219dc43195ad004a0ec438886e90d661bb4b2186c30f2208140fe878d0b02143c20a876f11220f4c99f8c3a882b0094361858115c625fc325842f082921c601283b10e22218c37485b50132590c2bf858110e2498400a804b008e109422a9617091a29a433b84a5198d21c6b21802507621c4443186e90d5e1ac42da857b10e219dc3d548718afe16040128cc7285e192c717847108b235348ed8e5890c70264b2180250afe16042d285e10bba17648d18863118e332c663864b10de38bc8ed8a7890c700942ee85d92346590c2c08863169a2d2432586911cf9218e04c850f0132263443180250bba17648d185e10762590c2bd8581136a3354573886f10e204c42268523152a2304572859301d254824dac0250bba178438886ed0d861e4410281fd0f1a160443785230a52149c4bf876f0262224457283d3068a0ef461d497f8f2208140fe878d0b022b1457183df0c9625fca98498d87620264b21857f0b02332c63a876f0a1e2b7a431c879004912d62f0887281330ec43889643004a15fc2c0857d198a026443184b5168e21a437488798bc221de2ee887290d31ac43598818896b16042be8cd10af6158425a86772c9e2ed437444b58b0215f46688ccd285e12d2431c09907621c440128863284a15ec43b942e90c7590c2c0857d013233444da89b70afe33141d88711004a15ec43485e10bb2468c6668579292a21bc252864b089a148c53588c101d2218a434c02501320ec438886e90d661ac429e857f0afa1604b218cc50af615e4a4a949110d24a2c93080470bd229ac2528ccd10ef19dcb2748698afe15f42c09643198a009435986b129221134357809919a226d44db83b10e2215ec43c867709163334252864b14d62304431c23910c6145204cc57f0afa1604b218cc5004a15ec3a7898d0ad61df404c886f10d2463c24680e910aa593c90f801728a249847bb48698b0215f42bf8cc510de15ac5a380250efa1d3c4da89b70c5a57343598bf90a7604d40de8ae522be4a247bb40998b0215f4b21857f198a00944c6856b168e1df443485e10bb257545fc813515ca054c8d18ccd094a026453548698afe15f42c09643198a00941d88711131a14a42b58b470efa1d3c43b8ae525124dbc1de8c5310d22fe41e58dfd08de384a434c57f0afa1604662844b0e9e26d44db80250dbe573443485be90ef15fc2be85812c8633142258025131a15ac5a3877d0e9e26d44db8131026a2b845fc86df2b9a16fc434928b17ba3334308869890d315fc2be8581198a15ec43b88a50bf61a642488ccd01d221a2572c0251afe11dc2378d1f27e6359a4c6c57f0afa1604662874f136a26dc2bd8ae5089626345a3855f1c1631149ac8c08988b382c2bf857d0b0233143a784cb0a5e0ef4604cc53078a31da4c6c74f0f0a17740dc898d0d6650642df862d03de083cb1f8490891f123c73a4ae586b21acc42f46d583861d6c1de43b195ca15f4b21858107622b8428986d497bb16042be84a523f229aa4bfce6909b238ba1d8d64315ca1b542bf857d0b023314012897f168e0ec45fc8133181233444c6941917b930262c08ae50afa590c01286d507622fe460483d918ed30263ae858115ca15f4b2180250daa0ec460486f1169619dcad68ccd0c96384a604c0250b0215f42ee85d919e633343478e12969715ecb2743b18b0215f44da89b70afe331436187910af608140fe878d0dca1b8c36e8cd10c5a31dc5a58c09239a314c61788d711c220dc42683b1117a0bcc1be8385185658741ba826f0d8930be2ae876a98131c0c61583850aba52d41fa4b4b8b0215f466889b5136e15fc662964707ba2ebc5a594b092ff16042be897f18ed2f762c0857d136a26dc2bf8cc50af61d3cb34961d0f5630ac39383811abd25fe09881c702ee16042be89b5136e15fc66287910af608140fe878d12fe33443a796690dc62fe40a9838b1abe1c9c3d54ae5ac862b9401241db8716076a4c0cc0903ad25fe361889107ca0f7c1e983e713022f744bf8c3b17221b9436e94b10c5a2d2e14a86fd23992b96287857f0b0214346648ae5118e2d2c2af8131185e159c2ca8d77041650640ac4c2f8b022d2c57286c30f2208140fe878d19ae22441ef8c7a980b0f7c4484bb58bba) (ReplayFast.packedGroup 6 0x1fc41c882eb0f724eb40af9545095e4e2c2e2805923191d4ead28780800300046d0460581ee540a000c605027e172434880008d9712845d046058ea610bc71440018d961d4c7148d4b1ca618140018607115a22d43e9881104ae2b340008d11084e390424188a08ea7162c365858708b247a472946cb9a8e1b2c22f8e528d9752e473b847d29c238a2364c5d3279657a2302c2b11c1915f63be8f528af7044426d86a7097515962b28fb709ae3ec22b2c4e309b2429228fc5df103512f60de8126896f17245669307290d12d61c182f50df21d1cad7882f106e216a247c1b9047615a40f744878a92234a210d371036e485c0f7804929ad10562a5851e8817222c43f43f9911a221217bc6810f55081611c80cb03e1023e92586a080e708a494940258b060094039857f011e16042808c9483fb58cc908402587f2102c0478073004a07f495388c7037221a43cb85390dd216948f0889683fb0fe40478073004a07f43e3874f0b2a082c29b86b3040a21cc2809264840b1acc2f09261002e140490f41fd811e01cc01286c30f22160c10281fd0f1a160417b440b811e01cc281860487f3023c03980250d861e442c1820503fa1e342c085690ace0bde280850f193a2cd46468acf180a31820b4c56702b1023e2be858300e6023c59b8169004907060e0886a840f010c45841698b0215f42c18c970d861e4c0fe82070f1a141c2848c9119462b4409885652a25023e1fc85830afa01cc2bf8c9f011e15ac652853d05ee160464b80250d861e4c3c8878d0a0e14243748ca30bce2b442da86b10d6652448f081690ece2374465871b06fa0e240ca8c1e82d311dc0b443f980e6160c2bf857d193e023c2b582f70b02325c0129261002a141c37485b50d621acc2299490811f023c17b9161004a023c94481f2811f009403985830afe15f464f886903720bdc4cb89950b02325c2bd840b10e60fe438481f10472295c2528ca10a0e492c04794970dd1102e01280730b0615fc2be8c9f10d206e417b85830afa01cc4cb89950afe327c01288730eae0fe42d691e10ec50fe636288670a710bde43780250bba17842d2807323c20bdc01285dd0bc2224217bcd4d02d311bc69a408f8f921f143744073804a023c398816900e61f1437485dd0bb21a72039c025011e1cc417b80730ef21f3a04cc0990a2901ce039808f004a4bf41fc88730bba1ddc40d43f9811e01cc97e8169004a178494583f90dd21ddc24742f780e605a404780250f961f343e3859125fa112cab888730bc21ba2039c073082a0bdc280887080e7023c17b84150afe15f42c08cc506fa1e6c3cc84170a1201cc5748a4d0815105617b808f0f36009436187930afe07f4103878d0b0215f420a8cc5082e14242488ae901d2531c07e8a70882b0bdc2c0808f0f9a15fc2808cc70d1e1f1c3888169004a1b0c20a86ed0dd20d0c2ee8df685ef023c17b857f0b0215f466287cb19910bde280808f004a15fc2be873119b505a6047879b0f32009436186b50d6605a417b87cb0f8e026420ac7990f2615fc0fe878d0b02332c63a8cc9082a51bc2c0857f18ea0df4431838720ea30a220ac57f0b020f7c1e38b4522e631421d8c76b25ea542a17bc57d02d215fc04787990f3600943598581013233120b4c2f7011e1e5c3cd80250d6605a49ac88190a6e082c10a849103fa1e342c0857d084a21cc3248777082e4a7c6568cd1168e314c535855f24090bde04787970f36009435982f702d214dc10a84910b4e1f343e3881b084a21ca0b4c08f004a1de43c881fd0f1a16042be8169076215e420a87310f9d10566688cad0d861f2466786ed18ee5464b238c2f11c22134a858391070e2b84aa58c2a8763164404742f7891a21548c74169811e0094359879b0f32026620b807380e61242047c02507621084359808f082e0ff2047c2f7013215fc2be8cb5089a009421086b30b7a16ec20a83b105ee026436181fd0f1a15f45a58677090e122c25b8cbb271a08340b881690cd612946118ad914c2141c0478cbd020a0e2499095870af22cf4063842d825e2fc2210c3b105ee02642be842d096a269c25e862d0d96112c2df8709146a108225ec57d05ee026401289a7085a0ec42f085dd0bb2468c65d886f094a29840748417086e1244041808f118512d6202840308021b22216c2f7013215fc2be8cb4882b15fc17b857d082a026465a44158762105442f84f110c110561d88415042a122c51a879f09e614da20ac3b1082a1e8420b8490882b15ec01283b1082a10842258403085a12f425a85be897b0bdc04c857d134d10b62bd80250762105421082f7013215f44d38866882b1acc29b8213096e593a1d8c2f701321d4a17bc50105ee14f404c80250d861e4c3c8857f0f1a1604655856719660ec4657864b0ece2374287850d11962b54658871b072231a21d8c0250cee160404c85010afe32ac17b85670af6593c33b8bb50a1a1ba217bc501013210b4927809905ee160452e42f78b2a082c9aa8099041e00942bd8581094a268465786772cca2ed4b2792a9231d0266012857f0b02590c04c82f7254e0ec45a28567249e27c42528b490cee2ed420a43b1ac860ec404c80250d8612f43d0882d0b2a082c11f887726aa14dc359921f005221e431648778f2615fc0fe82070f1a1604431957b15bd20b625e809905ee)))) (q (q (ReplayFast.packedGroup 6 0x263a2a1c35d129a344c48c9355134a26bc2a18d1112de228c4d6897d040a0f1c47f82eb135646cc1be838512be1c0c97748a39a2225bc9aa89a5135e150c1ae894d1a262464117858f114621344be83c70722213a691c0f322c53446688897c9a3f0bcc17d85ef12bd34469aa89a5135e150c1ae894d1a2624641028d109a2708dc0a481ee9a2323fc9aa89a50a2220b4688812903de083c97d80270036034a102c9af0b5216dc10289450cd20f7432790fe9a23150c72189a30802100c202849d1a2520b61ae894d06fa0e441c289ad12be1c0c17d826706e914461ae894d26aa26948bd81f303e204a40a48239047624644be88ff135214444b78d111a3e26bc2a183dd128a348c1be8391070a26b44af82fb1059348e20084051c86268c27f879f18b9347e9118751068a1e0c3e28d1b85d626aa688c94d26aa26942dd83ff080614644d792e12446257c5658385215e42cc2328f3a8a330ffc20185188a2307c411d89a926aa26941ff84031a2214444d785198a863d4c870846521dd144668881f1047626a44be823911fe0d744a681f3029224649aa89a50a32144468bc2e51289344e1fe898e8a33100c20286e3068e26b41c891b3216a14648594d1183e208ec4d4897d0f820d744a681f3029224641108129080210141e183c7128a26bc28889598d861b8c4d683912b0e50ac3b6c95f271a268a288c787095f197425089aa8703458c4c7435d86ba26bc1c083d912f90e062dd83170b520d74378802b00360e044d4823b03de0554288895922d90e062dd83170b520d7437889af26aa26941ff84030a8644041c086eb21fd0e063d985430e8a19243b6903911c20cd4426884f12f90d7618b85bb0b5216dc1ae86ef0f0e0e043a893791a260e7e3c182c50f8a19921c0c3170b5216ec1ae86ef00560c4c1c0823703de067c8b44381862e16a42dd835d0dde26b4015801b0802101448c8155071e07bc1108239047633f48b4897d11fe26a41d3950b271a12bc4d1435d862e4d544d285bb0056006c1cf895f06224dc44b7874905ea0d7448c8155070207bc11d897d13520f04427883923a10d7617a850b12fa14444d1837f078226a437d835d109d0e7e18b85bb00561c0c1cf83130ea22aac18b802b003605546884d138056006c90b81f3046e05521cfc02b00360e7c0aa81ef041a0e744164d118e061f0c18b802b0f060e7468881ef041a47aa688c213036e53b441647938b4616bc30787929a1f1bdc1c893a108861c6a684cbc526522c1a683c23726f934161ef8a6a97af29ac9a18bd681c70f1c0714d019fae40f419f910699fb33f419d8ac499fb33f47d083251f1d33f6191833d204133ce3bd87750f5533be2ee8cb299d74ca459f4cd99f8a431c26c90d099af59642664cd18cca048a667c3c7277133362a085590aa22cea665c6350c6e1eaa664c15d07124e2a663c5a3286133162ea943c985719e46154cb585a64c74a694cb3979a16fc31d82de99630db46f14cada5862a2c09a8aae99572cfc6378cbb2652330a084d31f0472087c08480c1230532969118666994718d431d929496b31b942f14b23a7822d6459183df18b52d661e28b58993b327464fd04908b2414a64ec46f08ba410264ad3531b92325264dc5a52835325e0a28350992b1a8c16e4ac985220b2255dcabb15920e141c08be0991b57ccafb90490b86411a643c6db0dc216fa63ecc030946288a63dc6910d1e4492564caaf06fe2b2263acc8722fe507c8164c19a6a61a8a5e5c3e518852aee5e58abb07163062634c7d5252d318e14e80d298c354549838e6690df21bc6308f8698a711bc6294c6190de11bc7b14c5388ba444a628c7c9011d311e7ce8323203918162da8604988b20940694c3b8bce0d22617c69d05d219a4615c7c50d4130a641280d6981305140684c05818a10425fcd5bb05a12fde3cc87a50d412f76a6980ab05c12ed62ea9438969b1df4ab84b4b8cee503a5a3c0e705c12d1631d82c50b392cde3e2927a966b1c34a784ae9882e092a302c291241900c6018860495cf1904293845495cb52745b6845095c7149c4664ae190ea12ea56fd433101d2b5629184cc95a30ca419d833f1f592b165628acf864e0ce484d4ac59fb20c847db4a9584ce0b821cbc39706911d6e3ad9574951f56a40ca4a878b4a16d43784a79870a4c6a538d3f303d529ae9ed93432b822c72534c589261d29763e292d8946b1af418a49f18b4e19824efd0d51e5526d62ee8664875f06b41d7417382e61c344d8c26706f5269e27e8422934308e40f7498da6ba2bba070c0e115d6125c56840e1892a0382461c213077922c63aa95668f631ec4ae244b58b4616bc37843cd879a12d2450cfc709b24322448cea52c0521c64388f8b08de3d9a43fca4d271921e61ff885b1eed21de23a84731ec921ce22f8471208121c62388477225121be2388477224921ae31c845490d3185c30f85be90c753ec10f486190c23cf422c8f4090c311c422f90c08f1b11bc3c647e3951e57622e6c5cd0b8e17448ad40bf8b8e581201dc03b04b61f8c05f485f8b7216ac330485b8b6e16a43304855849e58e235cc7cd0d7120b638183768fa30bf41b947cb8f76057c3e895448f27492c34d4791870a2a7a3c6c47108da3e0a3b1d18b008a238c0aa81df03111d5e116823113bd12be42388cb110e) (q (ReplayFast.packedGroup 6 0x3ddca128cf3082a23bc1728926882b0ea401385b70536242c47b85190b7616c411383c503aa1054387884b2a160df45f641d591ee0f14113890b0f7606c42008405271a141449183f510961fec42081d50a4204c448b47fd876614f43de92a7126a26ac498897b131e148444987fd11ee4cbca9d8944876714f449a890b0802100c3db83b30eda20f4336866f091a263a3b6c90b080210143b6483d87da55bc28c898e8767242c3db853d0f7a4a9c49a87490afe0fb42008403080a0ecc48c87f5115655bc420892f11a60ff449947f58802100c336866f091a24ba1d9c8f7121614f43de92a7126a06c43a485bb004e0ffc00d8403044e0f143fa80d11eee509420a883d10960ecca85828905d60df41c38bed11e510561e2874907fe101420a47f58802100c5ab83c5044e14f449a890b128e02dc26787f50fee222c422852111a6542c1c38d40928f481c3de44158ff6210492b84150252136c87d49438cde55ba49ac935137e1004201894316ae125c4c949439aee23da49ac9a50f7a4cbc4a3897b13260ffc2008403254e24d41e795610abe02f47bb857d1ede0ffc2028f4d09ae3d423dec7bd1286272c99789469397272c6b7890093970ea401385b7053a0a6c94849438f7a295447b85411f4a2264445852112f61d242bf87c507da242c4c788db1a821be44e583870cba46cc1e1894294ab1ef447b83a90b7616a401385b70b624cbc4a4829b05ca4a4448249cb8f723e9444e88991196229ca7c866d1a25271e25694dc8edb1bdc37c876c8f7b357c3de8519138d1ef647b87bd139629544df8d7785d624026afc7bd1306271c4e58a55092a26f269cc401080a1bdc37c8d3894ab12541f6890b127656e44d449cb8cde12544e249c7932e12844cd499d999e23da485c90b1abe271c20089cb14aa12544ce4d739ec23dec26b8f849adf0b9447b4d6b8806101429d94950a65359e2718f7103d23faa6afcd5f1215358e28281509abf34444e5490b939625ec4ce84991215272e4e584010806357c5ab84971339357e4e584a5121535562018405277535460638b469a9b0b9c47b4d298802100c69445458f7215126a4d2830b1d351e11c80cb2479261e20084050dee261a523c22f148d2a560738a9494630e845184d4592a236fa49dc401080a1bdc37c893a90f3100c43c4d41880210144ae938d1321261e37c89869233100420286f70df2246269ecfa511ed34ae1c8950b271234aa69cc9b3271a258a69ac3df11ed34c611387bf256d34ae1e389709a5303a42494d2788ca43d268fc3c711ed22be21d88ae91a317544684d0585d623da5ebcd0517ad33460738cd0935b031c4d648c3818e4a521bac2fb06ea0dcc3cf88c29a371d0468bc79f0f01344e301869a930f25ac9c689ba930710042018b5690cb100c202886492f7100420184e891ef14644bd88f7092e261a47bc8f71306344633c8a2499a34b24146922b018e26b416d4c21813610da568c567121d260e4c1851918412b1607385bb00564b2414680c705b649344d6c2670621268e33c8a9492fb2b4456249598f4a0b7249dc965271a26da3dec93b138e1ef44e5493b8f6e1ee44e2492d933e12544e4491992564e34499490f88061014a5448f9894612644cb48f78a3225ec24c88f8905b13648a747d98ad20e022a1c3d327711466341840108061232288c213041a07ba274c67709190fce0d592f7276a23bc3e6850f121e1654496820b0a1a14049aa893b126624d43dd84ad1a1e0b9436391bf124e197449e438183724d521aec55d0a8e27020d5c931035612bc1ae89a907024ed447f897d05ca144432e894487030d744d481ab254e216c257435d92fa056c1ae88ff035612bc0dc89a5036e25bc1c08d1707e626ba257c3ff0806048a1f9c65d1a350d760d5815b037226940db896f07fe100c1ae8945024625f41c084af135d0e061e3851886bb06ac0ad81b7004e16dc14e829b053a4a442d485b707fe100c66841ab82b606e44d281b712de08542d480270b6e0ffc20181ab135225f41ae88ff0196251414d854107861bac87f92090cc90d761ae849d131d0d76200840322c5081624a898e835706ac9da80cb13562514173897c8357056c47f897d0356268c2878918835706ac11881b712de0fb410a8205037226942bf8209119e20f43a482eb135648248cc86790f9a2d1413384e924f64c2c4af83f107e6180c8ff89ac840b100420180dd0701056e4be9355134a056c4d4835d135e153410288ff25ee346a288d2f710b50d761ae894d1a2624640ad89a9047607bc09485110a8620b43ec8786905b08b4200840512b11f662d485b70fb226ac33280cb05d623fa3ecc027003623dc32e80d28a87056c4d4851106ba2534013801b0f7e1eec4d589ad11ee1b8c069865d0f0d0e7e9118751068a1e0a0adc35d129a344c48c85110a86056c4b792e12446257c4be882d073e1f043ec439fa6321d442d485b7073e1e1a3ecc6c30dc626b470a8d1e82b725f49aa89a50a821f049aa89a50e9206c41d483ed06ba253468989190a8608bc4d185110afe056c946889911161f649578d110f36031c3c288ff168a03745b6898e93471004202815d02be1db20adc74903620fb4117857f080210143cf87a1251a226444592af1a221f640ad815f09fe268a688c4010806036c24988a38876) (ReplayFast.packedGroup 6 0x153c1ed80bd05ca01cc17488ff144a26a20adc94511ee06ac4d780e312de1db448581b726e2056c179853d0ada19e44d48fa5113a20c417288ff168e0974133895f070e0d6a0d5c0e312de06ac48587af03aa075c243897b131e34440d8448792621d741ff840310b621e44d588f705d623fc065894507ba0766872845921e5075e0d580e312de242c3d7875d03aa1014201885d134a1534013801b038e15dc257866f01a24ed44d58d3111ed06ae071896f12161ebc3ae81d5080a100c42e89a50a9a26a42b781ab0a8a226c45d8d3526c50756202840310ba26942a6875d07fe19240ea89a90ade048c0d580b7035e34d403941d58c9626ac324875d080a100c42e802707fe006c7bb81d5038e15dc9da80d083ab100c32589ab12f6263c32483ff0c9e3ddc4a28931019606c624c88fe81c7076407181b103aa192432589ab0f9a46fa0eac1d901c6075c0d8890b0f5e075449887d9134a15342d485b7090e133c330897b11ee4a744c744cf87fe347c872448792621f644d2854d0e8e1164957888b11ae26720d8c0e3121607643d789a90aae06c42378486836307542dd85a90dd2076448587af01c606c44d4855707fe100c26787610a0b117486e44cf9352121e47b8381999e47247d241b183620ffc68f90e68363100c22c8d1f21e9038e48581d90aba0e040d888f701c624ec3d780e32a6e23044b241b1921607540eb81d90702133c3ec85bb0b521ba40d8848711ed06c62ae86c70f5e1d1c1ff84010806101437b86f91a7225840d8875f221a0ff46a044878aba1b1c3d7953711ba232cab183871226258c282848712c1133e2ae87af123224ac4bf88f6870307642ae890b0d8e16ec2d481d50dd200ac1ff801b080a14842678381248205442878582899f133c2908401080a4e340ec855d12161ebc3a381d707da1d9c3ec89330b021aac453866d0b221fd496c89388ecf14842008405271a07642ae890b0d8e1ebc0ea802b0af235ac28a816711ee038ca9b89b711ba232c9c4837d23520274acd44cf8a42076448581d712321f64267893a8ebf1164950888b11ae11bc3b3452183b2157448586c70b7616a40ea86e907fe100c29091470e4311648914521880210149c681d912161b1c2dd85a903aa1ba41ff85770ade148443c81e91a3e43ea290c55d0d8e1ebc1d4897b0a4226cc47b8d112a6e240446e88e12b6608c4465884d12a634ac518891e8d571ebc35545218aba1b1c3d784871322148444586ab91ae1aaa243c55d0e8e0ffc2018405095a121c88f91411116118c46b87668d5754dc47b458383ae242c0ec89371262133e47b80e38e8e08d407141d983aa100420281d9271a26ec0eb893d121626bc18484cf1382236c46984ad1392223c44393a10b05133e0ea81d7127a1f6428c892c861314f41c0835c83b3075c0ea893d135e0c244e487d906ba07540eb893d061227243ec89c1121626bc4b58519133e261c290888f110e0762242c3ed0f6e250a184c1d50a3212544cf41d9938e10520ebc48507a61d1c0ea81c703ae15dc29585bb0b521ba44858027003607644d28309095e19bc06884cf276a1fec4d588df0f6119be20188791ee625ec45144af816e02e443c93b511fd0c2624283d312161ebc0d689a90452156c1848649016e12ba0ecc7af07fe100c20286c7228e4544891876b08ca13640ec88de890b07540e381d70aee14ac1f6890b130e27043a4848513921ee42a28721113219b44458521133e34a43af4485935e27040e3802b003610142878151124a04c435584158a0226ea0ebc1d70e8e23dc3de848503aa26bc295890b082a160e28789248a57158c2af89ae83af1ef4485840108061014337852b0f3e1e9429d8533042a14f40eb84850926160c4a8466f880610143cb85910a6514ae3de8403080a14ac9aa853b0f42075c29e84851a52075448587fd0b0702dc68885830f5e133c3fd88df0ed61ec436389aa8b0707541f6890b130e267c4e685830f6e19bc3ca87f7099f133c47b47fd90f24d3408341d7838e16ec2d481d50dd2242c01383ff0036100420180d110f225ec0eb88ff121a23f43638f6f08e244320ebc1d510f225ec29e81ad03aa242c1ff84031eee192424281d70ff6237c3fe89af0f5e150a3fec40307fe3ddc3248b690932267a295c7bd04161654013801b038e1ff406887bd0b0e075429586b910f11ff696287bd838e07542bc8d6b26aa1e7c3a187bd0ebd1bae37590f321ca118487f47bd8802084c20284ff0f7a14523afc485004e006c0e380d1095e19240d681d512161d7c4d489c9120a157c3d786c713011d7e3dc82290946156c48644af83aa071c2bc84ae83ab1d7c0ea88650136319a3dec21525551d7e0ea8865042a2b44200840322c615fe47c8905092a23f2242c3c511ed0ece1ff8403080a444488c843b095a264211fc3ff08061014888913b09b23fb20eac9350f7a1f1c2008403254e0ecc2ca924f041e08fc8b181d5125e126447741d583aa23fc24c898e83ab23dc1e2854f121616ec2d485b70b62075420a875f1aaa245a20ac7bb072241fa1d9c7fd076614f43de92a7126a1d242bf83ed1216100420184050a3223dc3dd84151272266c0ea843b0a4226e488a88410dee44ac24288aa882b23dc3fe853d0f7a4a9c49a85850b76009c1ff801b0806344433c932f01a2))) (q (ReplayFast.packedGroup 6 0x56c013839f0a2623dc3df8401080624444a7894d127e0ffc0af9285255a24a2201c40111ee0ff417584030a32126c47e4403847e009a200c0270a1a006c4aa8401047e2412200c8f705d60ff21ffc01b07fa0bac47842058ba21022015cd4d07f9006e013801b0a1a0ff425284a11209006e01385130802100c5ab831702b6009c01583ff003610140aa850d040a026c21b87350e7e2242102c20513510ff60138c1b07f91056963821524f10ff6013850d095e27121f9c6fb138d056e1be802702b60ece04d8629050d056e013851302b623b40138d05183624821cfc507004d0c263e195da83573a2c75d415b91ee0e140ad8027061223dc1c2815b0a3225740d5849b12cd0c262868964847f026cb2241ab9836009a0adc02706fa099c75640e38e060de2039c4ad09da07fc8ee402781c6242c2dd802b0b520ffc00d84010806101403981ab12f6056c374823f004e21743ec897912da1b1c88684590a42143c26c81511fe5009e03981ab0b7616a40ad86e9061208fc013890b080610142bb839f076611c41f991410a8a3de21f9c403080a135c6b343b387fe100c202910f222e1b1c4e084ad08290e7e0ad8073035616ec2d486e9061208fc013857712f6038c48585b707fe1004201840508b2117422f843b0d8e44a47b3910d0cd207a44c9829d058a3e5c87388f71fca110421f908707b2480c9db4027804e0ffc00d8403156a14749da92f708b203447b0423f80e6056c18485bb0b521ba40d5897b01c6242c1ff8403080a0e7c42e856f125a1474363872082b706ac4bd80e3080610143e2823f02b60e7c42e85710afe08e4978439f92ea12544b641b188e20eca0adc23f00e616ec1ff8403080a0e7c0d8847102b63ddc7b894250767135c7bc415b836211bc039839f254e2b4411f81ab01c6009c00d8403080a035c0ad865d12e644fc256850112e106c695381ab004e0ffc00d840303623ddc68880d08363100c1ff839f080a443c953823f00e616ec015801b284a445c26d81b11fb50e7e9538ad1047e06ac4bd807301c616ec01583ff00361004201840508b2117c295815b1eee3d6c7af942509063d9c4c984db095a3bfc6b18990847f0fcc0d5802707fe006c2018ab5047e4a9c9da80d11ee611647b0423f921e0ffc2018ab507e606ac3e2897b00e6038c47c83fd092a25b44c988fd047e116422e8f6107664484284865d2ac206dc11c8421073e268211fc90f035625ec1fe84951326038c4b683f300e600ac2d4801b0806101489d823f0a3a12b49b7858113210ff60d5897b121e0fcc03980e3005616a400d8975137a265c1fe8d55047e14744db936f0b0314249b8815087e701cc29e85510a8e0fcc48789bc8a8b13640f48ff28a3b0ffc2018405222244ec26b91468877270421d899e82b715b40d585bb0b52009c00d80d70cba14740ad86ee8a5725cc21d896c87e706ac039853d0abe0fca28ec75120f1133e37c83870e35121e313843687fb26f421d89968357038c2018405035625dc42e851d138a121c88a8401080610141fe4487835614744e284050806100426789b907fb0ff424344cf921601cc0d580e312ee1014201885d137e151c267851d138a14ac1ff85452232443c88f856f0efa117488e4545921601cc0d580e312ee1014201885d137e151c267851d138a14ac37b81b70b7616a429086ef0dd2488c970888126de259c0b088f7239e0e1c7e0452b8dee1014201885d137e1b1c36689cd12ae1d44abb8967138e220c44c8d3c8a43100c20284592281147626784050806038c0d5897710ba01cc48585bb0b520ffc28e9115254e1ba44e6885b0d8e4554237911e8a3b06ac28e852b133514760d584050806038c4bb885d137e10ec29084cf00e606ac202840301c625dc42e89bf0a8e242c2dd85a907fe44ec887856d0dd2273442d846f0d8e4532267c0730356101420180e312ee21744df8547121624e40d784cf138a15144cd843b0a0244544dc851d111e221c28793a1124115160d584050806038c4bb885d130624e401383ff0036100c20280d1121202e429591151ebe11647b8452b8802100c20283fc8a43140488a44cf835612be28c8487892a266a184c52b0aba0c2449e41d5a2f23d120d8c50f02a106ae07181ab036212840ea435da1c2135c87b41d78f3e1e0a0eac5bb0b5216dc2d8897503aa35344a441d591ee0bac5628904836306ac48580730b7616a420184050dd2216c0d8885d06ba15bc0ea84a1139107563639414836316ec2d486e9121601cc07183ff080607544bc41ab8356216c47b82eb0b7616a4374807312160ffc20181b103ab1b1c325914d08b244a20d8d2c5121906ae0d588f701c60bac96288f483571f1c3a881ab03624c642b6936d058a1e120d8c75103564c443a881ab03620b149268027003603442dd802b260226b470041b18ea206ac01383ff0036100c7bb8ac501a106ae3e385a9004e16dc1ff801b080619943c28f770ada035a039c0e312de06ac4d7807313561d442dd802b11ee0bac17388ff19a22512039c0e312de06ac4d787510b7616a43e288f700e6197483c87850d861bbc0ad853d12161eec071896f0ea21db42b695771352257c7d283872959056e3e2802707fe006c2018f7701a2031c34f4073921623dc3dd84050806038c4b7885d134a25140ad8931035e) (q (ReplayFast.packedGroup 6 0x145444081770bc201e46c889658fc2136442c83f6928f20ac49f809f0e6e17644a388811b11251e41585d9127e1cdc04f831712ba220419c8df51ab920ae4158dad1c320ce404f8de91b0a046449f831709de00040cf915f2462354c39f843c905724fc2c285891056363419f8d65128e1cfc9a34961806a015c03c49479b1a0cfc6b2893f062e13bc000843d1a6607a4606482b89de000419d833d1aae20ac21e8d2503d22582415c33b067a24fc41585850b12251c39f851487f712aca6494cd07f524fe415893f1bf637ac19d8d8a92ab008c14d493f9056027c6e8821b0f4e2554007825d06f245f449f4955929a1764415809f12aa374204fc09f06460c8441583251b5a362c6fa8d568ac313bc00085850b0e356c21e8e3d1a49027e179809f0ac1258e277828b00011586179856092c320ac18b894702a515864b085611b1925866b2882b1bea37aa4afc285085610124aec6ef0d6a374a4aac73526dd20ae415895492af011404e95089057255c1be821b0f4e003c2ec8735129a560c415495792ae0df449f495786fa1e9c10d825d06f220ac4aac9551b5a0cc46c64955866a0cb470c482b86fa45f44158d8906323632195c32b1f4d254607c8d2e927f24fc4a88d61065a35924a8c333067237aa49fcd8b1aae0cbc6c64561927e38641908de887570eac2b0493f86520cec6e943fb8b0e16241fd94c1127e35d2354c6a70d5225446ce49538b12161c6ee94c11c9d2546a6d8d88929f00f4984494d8436084439a9231086a06a2352c6a50d4e1aa49168dde9293154c29f8bb8928f3a0c6ab4945825210f249fce6f067e36721fdc3fb1b0a355c1948d5c87f70fec6f483271b591ab62da85a70cc913be277845b0d5913bea5c84ee8d5b24fc3568475269634fa4a1c5df0cc9014602b805900a124fe2368e2091bf004ca2948dd8d4e1aa471294db1bad1ab6239845b1cb513be2c3858b23d211cc23a8d4e85f31bec9a7893d09de1ab417c82628e3b0e3c38e4841845a16e4514815d04ba180c8f286aa80e7237c42088dd110e01ca49ec6fb29b924ee26c84db21ca4fcc88349398b1a25a249bc6e50dba16fa49ad6290c4a556444749338baa010426b945892632cd41d3492f8e6e4f8a496c5d90de1200e03588028eb7070c3ad492ba80211543208784925308dc91c81ea8a43148481f40f181e200b2493c0cd018a19aa096c0a70259249602c80fd235e512203ec0a90096034c48e85df0c7219a403e86648977044425d49238e9e1e02490c79d0f36087c4128162923f478442e49198f4a1e6c3a04917865a0952306c5f5049a1764397919f2c9e190c2df460b8c1a165c30545f78bee58fa1fcc4ad1a1d0fce1fc83f292270e349d94911813a591200dc01b18a1243e00d8cb28213006c084490d803633ba485c01b190d242600d95a48f27006c3c9490780364d5a482c01b2b4d181600d860490d3006c43442078036081a3a9c01b0ea510e600d84388d8b006c36241c180360702047c01b011d240e00d963a8c37006c30d490180364c8247fc01b263d185600d86148c3b006c30e46fd80361bf247ec01b2c9523ee00d963c91f3006c96f48f7803659a247ac01b25a923ce00d95a291e3006caf340b5803602d2477c01b264d23b600d932491d3006c9e9480180362002472c01b1b49238600d8c7e8c5b006c316480580362012379c01b0de5022e00d808a91b7006c6ac48d780364bca460c01b23a522be00d8bcc9157006c6a148a780364d22451c01b25a5224e00d9266911f006c9254879803623a2436c01b24191e2600d878890cb006c900485b8036239242ac01b23cd07d600d81f4909b006c8f1483d8036460a0b1c01b02c519ae00d866a8ffb006c55e402d803600b22dfc01b0b7d156e3518ae52112594a1c0c7a10d4108a63da8380810308a42ad40278102009a3fdc54d115d1dae077955a8ebf1eec3b545bd8b7a1d7a3fac0412cdd1f662fd89a6817f175405f47d18b92104a3abc2350ead1ae62c286b88f7b05ac3e847b38f82588a3d8c01b093e49723cac3d32579156e3d9855a8edb0e0c4c5476b872245c20edc22d03b51d9e1c894088ebf1c1c69d4721871e484a37fc38b2b151aae1c8941c8cdf157c7904609878257022ddc1b32a6516e61c2937a8b6f2db4a3045b181d2463a2d4c7c72609160e2ca820d06f516062338ede8ac31ab4a218d788a973e7c18e901e893f152caa3849f0ac212742bf89068ac31584126824f22ba26622a5c54b0afe270caa3886c8aff0934127915c893f152c2b0849f0afe240a24fc54b0ac2129c24f89948aff126c47d456181e61a0c42a43f987f2234a2a5c0190b564984aa3824d049e45749de85bd1e62152cabe8f770b5616e412782c70cc9152e2d5824f00324a9c42f92611eee0b24b3042a39e220a8c8044545853e0acc793452ba20240e419490948a430cac80c451d84a2093c92645198036277a0fec01b03f913b637c815d0fe220c446581810bde1c6c094939c895f1a0c6e44443aa8a110c9d644418e4a1cc43d5443f83d202a4966443b8bda17243044421807e3bc2202c6ff0c01100e107821503dd10062a585610aaa33721ffc3d317c90ff629d85350e9e15e21cfc39f07b20f5c5a1439f97ea0f7c587415b894a125c4ed402b8bae1982013c26900dd006e015801b07fa) (ReplayFast.packedGroup 6 0x332a2c5c00119ad16260008d068b0f00046794585800232c2084c001021115ce00088628ac300048ca41a580020692277c00114690bde00082f6895300043b1443d800230ca1fdc00111f50e4e0008db286570004b2c428b8002593a12cc00111c506260008188843f0004452421d800246e210dc0010d79085e000937c84230004460411f8002047a09fc001114d04de000930c80bb000402e41118002498a087c00111cd041600085fc813f00043c4407d8002219203cc001233d01d6000918a80a700043d540518002087a007c227078a12a492b4003815201f4a4f40018002000c028843c80070004029800f013e01d469094e500a21c4409f80032be2349203ac00100a6352c41395108003014c01f84ef000216142c3807508de014409f85c708e2102422c94cb09c615bc6a58e5b0efa397a03ac05110a61f54029813f0006171ca22405380a610c400740559272584a01dc1c9057a00ea029c055001e10ac70e80531c42120c2c2858b00f201d46504079801e10ac70e80531c42120c02a858b0946128404d8a5880eb1a4421a813e80ab003c3d4879d2699014ea5c8d4b1c6211dc69b4051886a003e029805500a6003c681807900ea027c5da846507f653d4685400f801e014c028837d09de000455f923119da10bc4a2923680f3014c087812900f2014c0878129026e3464217846f1a05003e029807500a21c44082810f0e6a04a409f800f1a5a33fc2e4843b1a3222d415f8811122d0416388805300a20df404f879d0f4e34743a0842f1a060414a6694db19e21a94aee410580a6347468683fb0d4e20aa03cc43d00ab215c6764053820a01441be84ef000216142c3856f00aa10bca67805280ab04140288075006a0df404f821711a2203c3ef8055022205dca10807882231e743d3811080ab027c0288075176a161c2c284ef000215bc3ae810506fa1e743d3821109c601540bb8111822248c202ac09f11a2203c3ef85d5006a18c4a108835299a01546b642178b0e161427780010ade1d74082805100ea00d404f85891c6a23742e98259101e20343ef88b70da61c4438a8515027e05dc21494211c3908463538932820b04144b18129026e209c108843d1a6e11bc6a742118b0e16142778001020a04a409b8571104e01444b1837d043616242c587350a2a566c9f185b5089e3dda09bc05106fa13bc000821b0b0a16242c38d2d0efa1cd42b986ed2b361452082c4ef00020a2c082410f8422086c028837d035201d404f894d246204fc6ad87110006253a082c4ef000253240288075013e161410882170b0e04142ea856f0ae21df40e381eb1a9624fc0be810f026d041603a805106fa35a44a6817d0ac101d667a805106fa13bc000821d043608442c58075072604a40be81a90656109455f94e11b2a349408294e91b310cae388809f1b220cac09f87351b5a1aa4aee439380ea1c4467a809f1aae1f744a3813f0e6a10bc6d68d910d52135ca404075916604fc1c98d57085e36442388074872701441be8392916701441be821b0b0a162410888b3128f180c094843d00eb209c692405180ea254c6c8842f00a234944a3843c92a7014403a84711a4901d6028807509de00044b0895328fe53f24a9c035013e1c4439f8952928f04a44a3496180a213bc0008961025253f24b0c05119da01d4678843d033e1cfc918485789de000455f8d03104e33c44b08cf5013e33fc42b880f056235f242bc04110ae4e6a4b0c4e309b23474a648d0c904f13bca7980008657027c6c885c7247e3674a6494db1b5a0cac6c440519a9613bc0008abf013e209c6858e211b3217544b0813f00060144ab691c310121294a084961904e352c6858d99013e10a471c805901fa4fd41588e04904f13bc0008abf0b12162ca9584ef00022afc21484591a06364470e8059013e03f441393f492a320243ea9440905733d4681804110551f766ce94cd1aad01e604f8e4b1c6a1754318407580ea33ec6c587dd1bda01e43ee8ded025225346fd84e3013e2ed203cc129027e01e402947dd813e13bc000842f084a2afc09f8def1a5e092607c961480eb362c67d80350b0a16246b089610a2a05dc1248ded00ea37ec2b084291bde508404f87dd10122342318c0352755158604f813f001e1584ab6424989de00042178abf087a34ba03ac4ef000253346f886a7006a027c2c2858709ae0814499863110b21d7412487e10ae601640f4895100e925866b094cd1be200d404f871112c21cd42178dfb1bda1a9cafd4961806a027c4a9c13f00064c22459c1a90a290fee68e8d0d09ae340a088c6290e8101e6108821b0352000ca6485850b1200fc2e380791a1a13641fd851480f300fc108821b0352000c2c2858900a21454388920f11661f7c42b807907ee05f426c8df0821f043c088895308c639aa4aec7d519d1251e27794fd000124fe6b48d7108c63602195c5d1065524be2d786ee9057027c68191a51a3918c601a939b23de25822b0d1c112c10fee3888b150811027e49f882b0c6220ac49f809f062e13bc00083fb19fe33d467c83390d6a33c408c915f19da24bc21e43fb928e20ac007813f127e15841fd8df51ab50fee41583fb127e027c18b85850b120ce470487390a2a25740bb85e112c225946ff4561827e20ac02883fb127e027c2c285891b1236742b080330e72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c31d829d03463c4c08482a302760adc215937704c711643518f16843b175c24f867923321a5cb2f8611042a23ea09dc13b02123c4415193770d46117c81b413b885204246db82a30c760a7409d90330347177c3328c2b0cd104ee78c8109893e0a74158829f056a0acc0848f57210a04ec0d180e7043a0b8402f8263115d10ee47983bc84c7039c17087a1014e4ba483680f504c64394025843318ce042c93a8ed7077a22c411c86b52a12441c680960e843b068c073813b056a0ac414f8109210a0acc7ab80a7053a0874872804b08661ea210ec2d501ce58bc22c86a321e5068e09d82b505620a7c084908505663d5c14e81a3043a098e0538459192a43ca0d1c2d305aa068c10ec96121c9068e053845908da035487990ff0a8a191490a917715ce18cc2be83bd0c1a17642f3413b856a0ac4084829d220604ec83681a301ce0b841748711043a20a4456843a843b523c1318ed7085643b20d1c2b50562042409d906d05620ad488185c9053e42141598f57053a1a4440981a31dad04ee10e82b505620a7c084908505a60acc7ab80a7053a111c09d90e500961ea6a96810a8277111c76b82d32206029c633810b0472116423680d728ee43cc87f80490c8a485457393f71fae15f41de90f90d6a13645da813b062e521485d461384ce0e9a223c2d505a6440c2e480a7093e010c030890302020434108811f1fae43e430990e501ae071c47f8a711a0224ec223461389b22ed413a8333217515f63d48fd68a8b029c08781e300d2084210ec2b102120ad414f908505a60acc7ab829d01aa39eca3480130096010c872845908da43cc87f8267050e1914351917703ce0694b21817500a1042624f829d0a8a18ec2be86790c262d1408485d70d2e24848cc82150439248634b85d7168a19e431d849f0bea09e42df813718ce06dc06a485d8bba564a364c4e312d904262a28613014e2d142be86790c760a7461586a10f9a042492c919926a6259410a820f284e19a406a8e7b0b4e01240f78e7b008651a42b7885d2826487a084c57d0a8a184c158829d185618ec33485df168a19e435082d3021210dc615863b0cd2177c5a286790d420b4c08487cd0f921b24a138921280125b619f8bb492430b4cb21892092cf42f419f8fb89243070c28a81a5050d1b268c8925b09e221742b795d68213029c24f804300c239ec01680d7020206ec480810922e6085c49088a68c2715f433c85450c760a74364965f2332085430982b105661b242be85450c760a74b2f8297185632543348f4f0bbe11647a646c98afa19e42a2863b05660ac424f829d12ce175c34b85f50b7e0a2c10d832b1eb23cd47a886690eba09e474780350d92135c26d8f4d27fa3bf24b3c57d18560ac4159854505a615f433c863b053a1a843cb87c9134625b414386690bba177c4b38f591e9a11645da8f4f08da135ca4e8f530a463d424b6c2690afa151416989a30c760acc158829d012a027413a8f3b154a19a42d385dd06a60d2c08c88788afb15f407385450c760a744b6953d05c125b62a2863b053a3ca42a2857d05620a744b6809b050e09ac962809b168a0b54073849f2556319c08582390cce488c35694770f56521421b83a30a2a2ba427b94270b0e575a4b6d2bb0af925ae37e807c92cf169c2ee8f5912ce3cd22bec5450c760a74794857c92d31ddc145457d853a15f42a280a712ca2d14158896b21c6172434889691d9603f4409906b050e099c1698a2f0cce1ab406a946926e206dca4281a507462784525884118e925ae4b48281053a15f42a280a712ca25a421b82b1050e17fc16a82d3014e25945a2849f0cce1ab406a94691cf64a9c9b8890d036e0124a4281a5062e0e8c5da851509e213dc87d858709c61e724b4c29d0afa068c2a2457d85620acc2a2863b053a15f44a18f4c92cf0cfc5658efc8afb18ec22c846d0cce3d3c7a9857d0166246c7ac8f5109ae50d24b2c04b01a51516158829f0a8a2db4a13908308b24d2c840421d826e16fc2f9821d0cd1258e2eb829d294e0a8a4b0c04b1cf5254e14585be929f10a4246494d853a40f415281a32011006e2d185ad0b5e006c61742a385460a8415b8f0c834306840c78050928f40cc150900a928b171c409493f80ae17b4a2349398eaa0ef20d1c0431cf506460c881a300a124ce19b903e922f0e4c0694613893e184c2eb869711f704dc2df48e791fe0142471c119005904be09788e313aa04d44e848e3826204cc4f4412f93ba286c09789ee91bb237478f85c31e3923762e485cf1f0d231610a8219024d23065bf8b5d16c20e1c11e48b38d8a14ca453c11d02e922969ae93ed1319219610d831090c70cec19090a48a731b1429c41bf837e06ec016481b8bae206a0b5c16b024d215e1ed8be4906b083c972482b82ce0142413d4b11499200e0a1814b0f61200607380508a4325f42908f928fbb0a5c0df92f905bd1eae2ef890e85c71ec417147a9a20e34042718bb48d97125c36547a78046055212cc25903ba01423cec79d0f4e3fe426e8fdc8f4f13442698fe48f3b3fd47ff47898ea21e0a3b1c0f3236105fe113838b02fd1b4e19f96208d7b0e5440044138ba60c9c9e388c51022104a352c05111fe1a92000c00110051836000860c8bef00042fb444180021102354c001139d1a96000921a8c63000465a45fd8002) (ReplayFast.packedGroup 6 0x98e2fe85be84430e446f0421d89e2070e1fe857082f71b8c09dc7c30f0104e600f8902821305741199299272d01863cf87970e81003609d829d027219e4412800d24b2259409d81390cf220940068061192a042464f82b9054101860068061053a04e48ae863b043a0a02006c13900c204ec14e800d027b012c33c88251b79006e0f381e100a1003609c800d0c4e1a7409c400d827604e40308109053a00342eb85f50d2e006c06a813d01e60b4ca138947021209e40e1413d8cf2127c904890f168a06dc09b401b893e039c131890e801b0a7409d822101aa071c09c8679104a034c024802f0c921a1403080b70212127c00d8c2b0d4210dc3d687970f921f341589209054a0a2431d8eaf206640ec1618f93185e03f42e3881d0bba212481f84e3040a50ec42c8853001a1fac41187d5027a1084178860b071e05ec1fa42b1842a083c07991ed03de509c278945c854b04e433c86a10f9a1f240308437053a04ec11080d5104a034c024801328d20424904863b168a30bc0db91730b4e0a9417282b103ce01442c284f9062254e40ba42b18a22162428a964309e24884636849518bd0a9633c86a10f9a1f2421b8c2b13460a1c0d282a503ce014427c88a6854b1454278922114860f7453342218c9204ec09c8679104a1a1403080b702120a7407a80e72522344460d8ca32556042c14486a1185e088411c87ad0bba035c0178049054a3abc81982c3207e3e4c40e84e3040a212442c87e1104601ec178817d07e90a9609c8c2b0af204ec14e81390cf2209406b804900c210dc09c8c2b02121454278922105470ac41ee83db1685098e33c929118ce04dc5a2413980c204ec14e813925fe098c0258dbc853f0a7c4b24263827604e497f8109192a098c150c1c32065098e09d813925fe098c64a81090572327a131c13900c2127c14e86ad0502175c332863b10d904e6030813b02120a7413180e70272012c14f82a1207a0a941519008854304ec02580e700c2042414e82a10572404c151c0a70f510a7e651894282730a8c0848139053d0a8e15b813b057204e408482a12026029c82480611d6e098c073829d021608e406b804908b211b4151905320be191435191db27ee4ddc28b90590852412426c8037191a418c204885110a621d43ea84bb0b36181a15bc2e7021204e4030826323fa4e4c6f082b588524dda09cc26301ce03d4030813b02120a74651953f0d5a199c332882505be168c2e085d70bba2d1409c8eaf206640ec01b86912a0a40d494f8c670472488c06b947700920adc2369038827304ec13180e7053a54fc16f8b45194619942ee85d70b46199c41286ad00c20424633810b086e488c11c80d728ee012415b81391d6611b47584139853a04eca9f86ad0cce098c65186650b4617742eb8061086e039c16f8b4518ce488c085823928ee209406b8049056e0ad4017840d2556170412e810905d241148258f95027207348218a8b09e205f41338b4908d22c6a174c29d04c6328c33285dd0276039ca9f8061021608e441280d7009200bc2eb85c101ea0424236905d20c23e6c271833d07ee50ec42c800d0fd6208c09e83db05e10ade2c3877b09ee0dbc432870f07460d4a15ac13b053a54fc412826300c2039c085823901ae012465186650bae10dc20692ab23fa1774333875d02120adc15a86911d690ade3489046856b0b9c6f084a10d261a445748b2d158e3e748328c7707c205f422186d8856331cc1f38b2a854704247cf82b91f25098e09d829d04c6017e02580d3104a017c9304263853a04ec06a826302120a8c15082b92026412405382d30a8a3e7c22c846d20a6417c322891b20b21364a1a42a384c6042414fcdc52079098e09d829d2a7e2094069813b04c618ec169829d2a7e20944b280610212004c00b804901aa1ab433386650bae10dc151829f09e2487a151cb450c66079c2c391910fb2085a14fd2212869098e14e813b2a7e2db4a138109104a25944a3826304f30a8422c900c84c7509c0e1c459206d068e278925a80c304ec14e804300c2068c8ae92591cf5068e0e192910202574c33c88250086240c5a286310376047413c83bd0f2e1a82030c13b0086127c14e806125fe0a8c09d806125fe098a030c09b0276010c14e8e7b00c20ae4150813b0086042424f829d202609e41358275188a1e943cd805f05d218d4abc890b0e8101860d195d3027604240d1903d054a40240538043093e0a74030829f0547039c080808328ce0b8401681bb0f4210ea14fc1090276068c4a642638086318a030c13b0086127c08481a3207a0a9480480a700c200b4169829d04c6040408f842b26ee395c0538645242a247c22b42638276127c08481a3207a0a9480480a705aa0b4c347829d26d2151404e826b04ce09d48118abb114a0d4c49b86430881068e084813b053a068a0e1c679104a37020d1c09b0086505c81b934b08b240ca09dd2bb0276189c0848db712c604ee084813b056e0a7c7448f1d0d2236dc151863b053a068c15881c31e26251478541a3834610da0e1c10905460b54169813b056e0a7c74480fd1e3a1a446db863b053a10341588f1304c61fbc8c796430fba0ad435087cd0f321f24143846d293a3c6c0e1891b034a026215ac25d14da0a1c133837d278a28ba159d27d259d0ac614e81a2853f042409d82b71b6e)) (q (ReplayFast.packedGroup 6 0x21b624f886c85db003417642ef801a0bba4e5c75513951f7607587dc8ed71ee4922416582ca1daa5bcc5230b4a115401185a709992dce04a80890f2506c622c81b096530e245944b69845a513a5a4c15f236923be12888ee91e3127c4784b33a0e6117c7914b2f8cb6127c47a888f0c012c9e1c08970964324ec2ae8b5496374e0c49d8b3c962f0ce419d8fc8961f29c45cc4a3588de116486749ab935628d214ac8b9052a252a584c6b516112c3619d832520352bd61bb957310792ad624f88d708111c6e23a846d1e99116e22d871a92db13544b6911e95430a5416449ab88da11cc86443e598e60f9459543b18f5e0ec24a4d2250a7523e6ab988f8896326ac4a484751e7910ee258843a94d3118c8664a47a17611bc8574a35a1ae11bc86249cb86060eea4c3c7c90e81259635182c6929326ac8624671929219c45ef83cb187919c633883d717a525265968671164124ee2af8563197d06ee0dd88a28ed31ed43b488bc92471e1c44cc9230ae104f695c813d25760b1494843ff87fe2f3a304c6091795224e2da86430be6014a445d38323651fee920896524aa1e723d6d4bd24851c6e4e58ab5130d1c26afc8ede827b189c09e4675aa4a2a84ac28b988c4b19643e28893109a29a209ec13d0c3b00343e2871a8b7318943e2869d0d4219d424f861c89db4e5c9af8cc8827b189c07395470d3a547c70887ab027a547461042b38e12014a09ed54d24b23444006813d0f8a09dc38d413da4b204f460d8612827b49641be800d183609d41ca82772572041c63383810cf236ec943813d245e1eb421b840d15062c3458b82b3284e496c278853b12924a3444e889909da222c5c08af516e61fec5bc42b3a4b209741be800d15d20acc5cd893b113a291a159cb0f0b724e5c1598a34962f34245cc4a5996de29645b04a8395062a724efc9df298a2e6a040c3d301012a0e5498aa326522a0a58ad4e706192c3eabf8b80961b2e545de8b7b14aa2102585c7c50f092c26359812694ab29545ca4b07893e2132058c0b108a12c06359835095ff2e2c5cd4af388ba3b6a4e6d535174d1dbe57989cd2a6a1dba579c9cd23661dba568c7c90d422506006894082e305c44804ac58f920034311871b92821a821adc6f91062232c1ad83250e352afe3dc86cd248e491255ec3d317052aee14593e294e32c1c1ef8bc494c30f14a2d4a5987be2bca52acf2f177d28d657f83df176528c60a28a29829a00b2512c7bb0f6a2f124efc3d907ae2c224edc4e309b6437a4e8c14b028600b24e7c46f08ee3d32293c5270add2526580894917591dbe5df8a9d177a2e9c3b78b02939b2e545cc8a93173630745c7493f8b8a24fa4e5cab51ec127261f18b0d07ba2c5a4e3c8ff0ae50f3e1e78b0c93731c9c4dc49c58bba1ba24e1d0b11d82408cb0a90b887870f0c1ed8b0a938320f4016805102420dea4dfc1c10b4126b6011949e90e721cc4d68f12937b117c87849bb86a249cc18a49b98bfa24da4bfd2a323ee25fa22dc47508b611b47ae49b780ea05424d9c4370bee323a4d7c28b0dd126b643995ee935711b42388f44935313140ac46ab82be1aaa4d3c7c50d321e84a71453f8a7e2d424d2c45d1ee9268e15582c11e5926762d185af0dd1115e05881c108ad266e83d90768a0b11bc28243d19336267458e83d116651e4e24f802c8d373c7c22f90528ce71f243c993af0d361d04339893693433c741579010933f3aac4cf82af200d267e78782ab1e4917ce2f9870e933b0f0c1ee8b2693370f6c1f383cf1885215e1f3885684370a2c10d835087c70f541f083e31665264e0808992933305749f89396932f208c1bd41f981fa07e24cac0af0535020e04192ca932703fc03a87fc922b17442ea891520cd26464288fc291cb052c472498f8bfa19924c6c2d504f9262e38686bc8eb31d543ac8868930f11647b946638bfa198a480c0c11201260e3e2869a9303177464d866281af0e4c06b457d803a15f24bfc001084525ee195921e87031e5c1c04979a58632b456d497785161bbc2d1870e92eb208c0294139803a04e23d4d02f0f523f1a4b9c70307320c220a7d477029d25c633c849f0f921bf4029496f903a10da4b6c4df0f3925963ce84e3248106a61d081a88273004c09c470994d21c242df49638b6a0a6a4b0c9ef148629849948a66929b290c5328387145510ee60b843b1905251e3f7925a928b08bc4ec493b910e20c49d68c1492431f34350491f8b6e10da481c6c52b1923ee26c84e31efd047e08f921e914f3bfc78484d71e012166195812690a731bc56d83851849214642884df09c2432a428d0c509c64362424c4dd1f85208e38587070b7d207627b925a8fc312843f048138f86127c39382f712151fae32080528fc3128ca0547d9853216fa3d4c32721191b663a884428c631c9c39980528beb008ca6945c78e1e014a2cdcbdd05b9161631d85be8afb008c0ba45458942288227dc4fb02e912ee07e812e85430a84223cc8f074d110e396873d00a510ee1c48ac68353083c10c88030351108659783cf187d102611b81ea877b19a43a585be86df1bf43a042f1831a066402842e9828a022a173d0af08b242ca172c60110990b0e2fe85870cd10ae627c8436856f10dc278851485631a8c7bb417b82f61e7c18442a58ea205ea150c4370a0e16da13cc21b06de) (q (ReplayFast.packedGroup 6 0x7940ef805090c70ce419d8fe483630c8443181b1213d1e9e00a87a6946f290c4f783c5146d363620b85149b1721cc6628d089b13444c22f8f629b0b06c47b84d8389ee13c420e86c11211360624f865f109a1e0a6bfd03321220ca487342e5893e197c1724c7198e233041758a6498e731cc2b18d7d967e2cac17589ee9af720f41bd4d7589e234da172c7830f420b9238fc7972b2d174e7a68f670e3e3d7a05fc0bf0ba617248934c7398e6330c1758a669ae321dc58d8d768a8f151c1f94d699ae235a46ba4d79865648926bbd039198a43826bad65720952d462ae855f0a8e2d426b8d06120ae41121aec35d2201134e7758edd09a63b8a5f7c54117dd313eb1b8c730782313a337cccd0cdd35ae11b8d6a9adf1e645c646bba96229341dd83b90d7652ea5a7c5470abe2d3a5aacb550a922d3a44ac013112935b63a886a897ff15442a38bfe961b2c345264d6b83e6485c7164b0da96223aa295cb0d0a55134619088630676134484f4d6989ba134482d4c7d9dfa11947e74ba58bee2422586cb0d20c20c848544b8d8f3e1e9415945a18c721682413c82711712c065268b01099928f6435857108b515162a28c7c93ef28f41e289f6970b2e945c683c71709190632091e097b3235c9144aa9847a2aa41c88bd89acf03540a68d6583c6245a4aad15322363fdc26b8fe08c87190c1db895509dd3576362853a97933574494437f9aca2f241c6837f184d23eea0b8a68914f23ec4534d659792304c1c18c7091f723ecb048f669ac705040a381df0f620bc2642c4f300a5295652a8d63190a0f9c5964d6387ba0f6c5aa4cbd98da308c1c38cbc979308f45ed8387179135866b08337063e3eb26b0cfd9063a426a327c64f0dad357e426878091e303ec07e8e8e8d3f1f14478869e9abb03340628d5b82c648a2067c017019d356600b897a9aaf13dc6904d55984e0e146384d5387120e446094d4fa43e22426a6c4c30a2934fe69f944097bf07a49664851ab32571c4f6484990a23eec4248fc895db02b422a447f9402283c1c889d288fb02b4028438f97be0e3c5768ac6871f0e3c1c58c8288f711fc6a6847b08fa435a6a6cf4908f23d126a1caf90172280269ed37929622332058d219296202c2192c325067a3eaa5efc23d17be0e445564aed871a2bb2534cd431a7a11e45344d4b8f3e18026a1d0c921ae11848674d4191921c5a69fce17116923e606680c511f134f68628467218134ee1218d398726034223fd0c9218a11fc79e4d378656131a69ac28b0cfd34ce1a5942d06a534c60a2809e9a5f19e44824d2d8ae225ec1fe46518ca2095a592ca352c1643221e9cb2507a504de91d81372429176e2ed92609a5707a406a4d29998a42ba087c24f0092029c0b1810e9a4b087c2df4d2180a617dc3874d1f823a0c5268ec0751029346631685b0925b1cbc391807d051624b24b3c9672045344608e83129a0f12348b187a526c915162528544988318b424645539e3e07247cf453f967a31b41e28c48880310042a9853e87cb11c487243d39a0e31041e98c8a873f0e7c1f28bda963f0c9c8484261915a20a413045438c96150a43bcd11163e31cc1e98c388f1b1e3443b4d13894a56d2688cb1f07be0f14627487790ee448423b8f608d331a648d18dc89a1f3e6482a4a51892e12945284d0d8522208a337c66f1679324624b8c9097d3128424b8be8937b26f47aa4cfd9dfa117c7e744398c7a10e420c8cb4907320e49584afd86760c8484f452199fa1482151c2a3175a2e3c1ef8afc9a172bdc81d4d09a1ba117c7a64d07964a2cc2682c7770ee225d2681c683281d3406a4e919090f7084c43d4cffa322496a67dc4a118b133e64a08b4699eb1b1429b4cf38f4a0b7a678c87f0a2933be4a082de99db00fc93f4ce9858a2dfa66bc11d00593346335842b09fd333e09e866688432ae4210960c92db2d2433347fb88564e323cec07502a91a9612683690d4913863fd879d09c225b2628c751043d07568bc81d518a211847a04ccb801a331265ac63d089d2b5648d85b515a90476090811d00a132ce31e8454913322642bc4cb18f861d023f5c42b26ed18f631e87ea86170c2c1bd4cad8a46132264dc73917d7326cab84a1997d6129424b8a1897d7288c24c8bea980725042c34be7980612545f5449b97ce2fc424d8bf299430e44ac24c9fa7620b1a647c49f00f9321e370807c98ff529c4364c778c8618fc3184c6388ee11747b94c51a2f23cf21b7c65f06dd31163e18782987f4ddc1584c3d8daa5272619c941252930be15985149857031c2c34c1d95ce014a60bc56b03e530565b692151a452f9605982cc97a74ddc3514bcd8e4a1cc42fe95709797031cad64bc5849e049445c829300592ef6163863b00552c7e58f8b43078e2caa4dcc73313712e763168490971722bc1704b7f99464a540638660969317743bb898e83a3168c0e849f18b6a27c2594c5ff0b6d2bde57b833906423eca57bd097064e3f5224ecba7140a12745ce47ab893e1eaa01dc33900750fe63dd83f880e7152403949df8f5e2ca2487c49f121d243624f890c87f708dc1fd493b84462d22483c00d27e914762ac893a87870f0c57b43e387c6277a1e1c3d50785133e3dd84ce8a33147428c4905a77a241a3e5c49f120918162d286048c370e443e5457f8afe186a46dc49f11b5) (ReplayFast.packedGroup 6 0x4e443f28ba50a0202fc10782e0817f0b1c35187050f8e34dc18b809b093e03c495385950a7a1df416386a30e0a0a749808873187202fc12a8c7d10122ccc6c487d50bda545240bc0e504ea2e9407281a70fca0b1c35186570cbe116c24f87750ef630ba3f2c27526a51f6e24f9451040d1afe22d949d058d186e21580e485cb1f1c92740f18cae197c4118d0505c9039607880e50056175cad6863b04ee0b722cbc0fd0fc90d7e02c88d92cda165c1af87da81cb2a0495380e48ba7083c2ca40e595024b1407886190ba6127c48482c50c5209dc54087c7053a039430d850f0efa1ad43578583074d186e540850f0ba603c42eb8619093e213454087c70f060a7432b82c512120394a28915f0ace18a413b83a706aa208c2808593099233ec1b2839301a200bc30d9353090b29442428a628c373e8c751805704be205c3ef80fd00ed0396a2885d70c32127c42680b70c5209dc3e3860306fa0e8436f839513961e0c29e8567102a2c04280861b26a60392242c499192503960bc8a2b090a56c452880e50df62614637461b862e343c7d18ea300ae03f49fa45d3820e2a0428780f10c32127c484862904ee2a043e386570bae174c1d388230c361df435a85828c37127c0a9804f0f8e195c2eb8619109a25d441182c70f0610a42c9828f05ae23a44e045d38a3203c42148619093e242436f85d7109a2a043e387830a020b1c2b3949d0a7a0e5431482770c064ddc18b829d10e630e430d83510d7e3e8c2e996111d45186e9bb829d0252530c4398a7304a6202c4108c7d13ee186c68449f781fa03ec748461b85de0bb44fb815b092e186c5294c399b1628ac242ca37244e1be466b8c3918de31ac2428c5e99af0bac59f8a21878a312a50ac54f19b902065108a2713d2020450a4c738a2a55741d3485f893e1864214885f1b012a060788277150257fc0838a80983b1b7c1828c96974b0b1416e4b15910224c2540c0f104ee28a69a987e08f2b289c50d855d13aa27a45138a15025e088c3d7879485b31aa416c8b1490db21b40b689c78f620b6a486c2690059217e48486b30d5e57b238dc14d138d0b962c382e48ba73a8c07b88a682f305e456d42a199c6322c1758a8081e30a04150826701e24e42298c2c505aa2e92269d47921d103c6298885f121a0a8428083a304d614c41be891f258a09ac1338269058a0a3414782d501e2140414e89f10e1e134c5d2887718e635da269c501145216ea078c2c50a024b14135826704d203c41a8804f09962dfc2c984e081e304a416a828f051a0b14280831710be0a744f8870f244a134c11d80f089a7174c5148d6914e63074129880d116e134c38d835c983b11b42388d729453164460e45d38a0216ea269c3d316461edc51484d30ba6073c07b89eb13f128a66098ba28b7733fc21b40f1858e03c42dd828f14512e8e5e389eb13f2003c51f4b4f8d46465a28cc51926012bf65b6949d1a4514c62988281058a0a842808b4e8c13140424f87c70cbe33ec6c085932a8114c6150849f0f8e197c14082c704ce09ac16a9391109a014c6bf8d810ace10dca4e9191103900de01b803f1d35111e127826b05aa25aa150c2a10a56111a296cc2b0ef62e32295c2c5020d13465d18eb2888f0a846c1844705420b1414e828d051e335c21b863b13e255c4a4e86a3082e03cc64a82670a620e8c22194ff15ce14b42a284d1189e2bf430444d18a5635a4268871a8a631f3c28a8d210a62069266bd1910fc1304e77480f71ae52e9666b81f29457304c51582eb184926fea4a8ab50af1111e1508d83086e0a8431d82c5049e111ca4e86a309121d3c20b841b088614540cf89bf0349111e5d284370cbe0a043d18443086e17fc036919104ce111a5d2c2a1174a360e16a8280974b0a8412782c5086e197c1d0828107462e9428a806d0f4617fc6c1890906820c1402786f2937f013c4df4d279b1e225266bc145029a1bca5bfc24f05a609a41478cd6921b331c4dc942e8543349c7008b7f058e349c4f88cc701960a741508c67086e2db494a80e7121a068c3d0857909c20efc6b842a196fe0b1c69380cb05420d042bc8c6707722db4a138a7b2bad33366988ccc96ff197c1508b7f1a4d35fe3b887770dbe3612666d451033e2052150c2a105012d3e5b691848cdf333433749ad935a35da337cb4f0cdd349e5b687e0974741345d1905c96572f6c61c83cb16550dae1b583a6854310dc03685ff16da099c1504b299652349a52bc19f29ad1f863f08a569a4f21b42d785b69a270e6c1ce893099f7242442686c0926324c428a4959842a083c0f5430b92b20c2a669ca5f18d60bac65b4c3585ba21b416d87a50f421ec408c95ca97af1ec416f4a6b815a527a1bdc7a702aa20f408c837a861721b416d821906161ec2304cf1920650ffe1ff8a6b17ae18221ffcbd707fe29aa232d3fb1e6a35fc2328d270652424a52bcd1314ae125ca054a7b99f62c8a4ddca7b094a3382078c5bb137503b607680f0985b12845894afd998a2bf46bf44ef823a13ba57eccc515f9075e3cc81d6974b1ddc3b886df174926b687b8fd309b2438237dcc2d186a1bec6694359898e487c4d683589b0b041448444098af2525420441b190e631f4684833b036131f623884591b0910260cf84088da7349c63e86d327f5349e6938f589b2308142e893749b1f)))) (q (q (ReplayFast.packedGroup 6 0x12c425d84cd12670b145b68a18899b123c11d833112b24e1c3d584cd1122589225dc3310a8912c624f8b2a866312c451b833112663e4a198c331065e3e82258c967162e40c419e8f9084c31d4c32f80bf04c2024c0a3814109620b1404f8c34896305040a387b1093e0b1c6b1958102f20b82049c49f013a2f22043c093010e00b2130cb29017e4dac32f849f09764d6c25882c503d2012461a809f04d6046c13044b1817e2ca424f8b2b058e5404258863310c12ca605f8b290ada56040f982c5171b033452b4b2996521512595c4bb15492ca605f849f22d21f845b682c50cbe195c0f98c1710f61dec28a8a4d171a570a553cb29086d25d641185bf0c5a186413784190c0124366949022897712ec5f69181257e1e7c3d2863b0c4225d205fc90d017e1454b2187e0946f0ccc19683351fb1243604e80bf0ea60a1c472c4290da74ddc3f0414b8296127c47281c108fa23ca0c2c2c702f30a3c48640bf8a1e28dc0a9875302f20614509843108560b1c14e9377017e1a8c36941858a1e28dc0a985010ea605e44f894512696061455283111a9e1484b124a378ea6143c0bc83532c0201240228a129457272c6c54a13977a0a1a4bdcd61273d1f763ee8314896f3da47c08f1b096e3a52419ca3719ae2caa25dcbed04ce0a3c13e8379012a20f20bcc1790ea606168c082672b3905e628781790ea61f1c1a9834b0232540440a925f058e1e0c2b3949d10c2275c25288a482f32e942878aa502a61d4c4bd852105e6472c448817918e228acad885ef02ba20cc3f98185097606024bdc50f02a62a9428087c7047a58944488a1328a213244bd85672b01284e509842b26ee2862509c27d050e2a9c12e86032b22275446a8a12974b1d4c50ac43113f310bc14349eb8ac628522e9cbc713d628fc1e289f8891b12348b1879b0ba52e8e2528499195128e63a38a38969f005c02695d096673f4c81c833f22012b2e1b385fc950315e42b78827292129ce9bc946c8ea700e42ef87530cc218ec536d34b058d295e41282df080603423a9c75300724d2c2868a5700721d4c3e187830e9e5604163949d14b710944dd4a5780724d2c01c85df193e00e49a580390bbe1d4c24f86570dfa18a421882c71b06161a3a9c039085e1d4a1cfc39f11e22582529cf5308be43ba51eca3d094a12646534a3d94fa125c52d49c19382129424c8c98938329b424b8a5290e710c41404753807203943a983a10736177c930801726960b1c146830d0a42143c2a247538072177c93080470502184c01c85df2696327c1ca80e506a21d4c28c88b88ea700e4072934b0bbe49840238395093e0a04163801706a2497c3a987990f8e1e6c04c87e08ea704143a982d5043521b61a08a568f9710bc01c4609947e29bc51983f314e90f4e13486f284c3075c67d40e5aa0200e6072827b007106c662087e0817f0a341ff403981ca069c0d8868301ca026c01c850d0fc100e607280bf013606c4130827510da1a0c3e586352ae227c43d0879b0f4a0a741be86090a0216541ac820f04760b6ca28828d10e6138401c831707a521ce1be812914e518260728023012a09d404d849f0a2a19ac6688125098224c464b8d3b147909860d880e504c21434304426181ca069c0d880e504ea098430dd3530f95098607280bf036256b42e086352ae227c430d887304ea026c14e935310da4bfca288bdf0f36270428088c7098e2a0418b83a706aa12146878fa312aa17b41309514950312146878fa312aa09542f69517101121ce0728095011209d405f81b10c6a55c424f861b10da27042c980230f4a21cc16349c18a2a15bc260934490e70b5ca7389c100ea21ca22bc2150922115a4e3c7cf0a2a2e3427f41b18362039413a850d0c362e9404d89c7137712343f04957937612842518a7e882b03b424842939f960cfc87341b181ca09d416e829301ca069c1d380bf13e206c420a9367012a022413a829d058a23bc60c8a8105c1105604a80891596255c08c8e2d16e623bc06282c6836302fc4f8829326ce03940d88275053a4d4c16e82e1082a1a8c1628a8192b20ffc369c6d31a1127de6688514836302fc4f8829326ce039413a82dd058a09d404a890502360b749a986a3082a026c14e81b107a758946278d8a836306c450c4293817e50bc072839504ea02fc1be8a8106a20c5c04a808901360a749a982dd05c21a8c1628293178a256401cc9f7114e343c7d1895507a600e42f680de9503039404a8275017e0df41a0809b0252127c14e935305ba0b8448288fd082a1a8c162811b14e70f4c4fbc8771b150f4e1e989cb98fa34221e9c3d316461edc22d853d094a2e8a4e3cc19058d261637c815d298d23ce0e08d5c90e70d441d3486d812a2dcc3f2c28f138d1f2e5a784ae861702546048b7285270a4c1808b72817f197c30d80bf01ca195c24f86fd0a1a09d41858609813612a634187e0880b12a40f5430b880a323a05fc0bf0cbe039404d87e5034e09d404a830b01ca1a0413a93530cbe127c4578089012a1e9416382d70d460a3c38286090f961ad49c8883d2a4d18263d286092b02164c47947e5817e186c3f2430b858a0c2a40bc0ed040e458a185c49f115e4bfc4e3830b01a230741d347e581ca069c13a849f0cbe22bc078c515012a21b40b6828f16e502fe40b80e5093e1f1c30d827501e2) (q (ReplayFast.packedGroup 6 0x127c25d834c845308a45f844bb8cb6195431186fd130d0d36286856f069a127c2eb8cc70d8a27c44028560869b24ac40d85790ade0184283949109960d3425d481b903624645af9654925715e4a4a856f198e27c424f8b67170e175c283892a970f0184283922529212d9e2bc81e9058e2d963518b5f8bea4dda5aecc3b06a525ae32b896a96ab316425185d2969f01841b78c44965b40e484a831b216d106620c8b9c965302b45ce45838b06344a58ecbcd285d2c5e026960086df195c3bd836e84532fd45e8822917b50eae15383aa8fb74ffc3ed49eb8ab227aa586c24d1afd26a63518d3c81631a8c0584977827a2f2a4a4c47318c5238e24f8b8a837b06f44d44605893e18122c2c25111c50be6127858482c3058417c47ad81961eb2495c6c51291224e3cc8976843b140410e43838c7e224a1adc38306b509e61288278880302a449543ab86420eaa008c01108022d52565c5d7146f18642df4a2b973636bc5e149cb866254248b445ff8c3210dc2ff82808837106c20a44b389663ae24c7cf031f0a136c7bd494b85c2166c10a92228c9b209c31d894a8beb10ac05543c991fe07c2161c3e107860f2458e42ad805a106c9bb414b82960f841eb8b9482972c0c1ea8b2c817f03f407d8e94815710a4143402b805602ac05f850f0a120274156814901aa1ab4a8083a1093e17d432685d7100a10a422d86ad244a06640c6814302920e840e886670ef615c41618d2d02961c3c10a88e88beb475c14342ad87420d4a05fc02b0cce17d40f280bf254e104443580d52a02116c01586670d5a17d428082ad03a21c3c60142ad8056199c2fa81e5017e4a9c208886b01aa1ab491995010156127c1ca834b2c020bec02294d3050e175c2148c41131e121415689ca931f0354515960d094a11fc430482b801a1f8a40ec27503451a9600685888beb00342fa464d8b760a0a2fac02b0b11151e4a0859a89fb2bf436a8c14891713f40284121a8d2035498c8314817f02fc055839500560744356866702421f1c280870f0916177c4c7448b80561ab405f80ab072a074409085010e1e199c0f287c706a2122c0448275012a068c2a387a12b020b5c43c85930239151e321805289170f3ca5b848b294e175ca95448b92820b7413b85ba879f34045b64121817e02ac015812104ea02541a881a312822f7418089048347250416e4121817e00ac3568121015602fc1ca802b03a2199c35681a30bbe529c3d5821524322d3c93041a3815602fc1ca802b0d5a199c1e78281086e0b5423e848b034628da245d6430a2911f63bd87751aae161a1e7c02b12820a043338b6d086e068c40e8587146d02fe1a980ab805602ac356849f017e0274287819f050e201421491d7137502fe05580bf02a504862eb827718fd02ae055802b12ce143c19886ad0a421f8458b8121062703cc0d241b184ce3532055c02b0156259c2ef9261002e00ac33286390d5a199c290833106222b2c3e3849f084a06c212cc3c3179e0f3c5b041e58f8e159c32640ab8056259c05f802b0cce1484198916b074e02ac3e381e50f061d3c3a88a4d09c22e1c5998cd30a9e35f20f2c02b0a420cc40f283a681570cc429083650d5a199c121825908fa529c2eb80ab0bea0c4a055c3b5060e01440558b73050111f62908b0d146d09661b383650ae21dec2c38acb04b22c34a5883131a22008c09083fd0916114a12cc2d724ee34420f2c3671806199a096c5a108fa21aa05fc02b0d5a199c05f85470092505c09694d526321a94287850903ba078c02480d3014620ac12c81e489632ffc5f78bf084b3012406980a303c612c40c582588d4b00ac4b380bf0a8e012401586ad0cce04b498c8e2d22d2078c024946901a6028c0f4958111be0e9c35282e2962f1484198839b062128de27094348a8f02fc0158547142714844b34547a8d21ab4333831106264c6409694a7012a151a2c4c30b0942128c506430b941606d62528bba817f00ac33386ad017e0c2c5099371046e16248b7958103e206d4a6982de942705040a387b10ad9162605f8d63061515b6716921d02ce1622185c02b017e256443d8589046e4e1c35683130cce305c04e89290a120e6c29081e5801a0c2a05fc02b017e07942b6896693630a1c455d553074d15b633381d722f645a44d883a6817f07948b7802b0cce02fc3568e2d26324db401594a70bae1ab490e8e2d0cce56042b680452aa515b6455856c92cf00346f948ab816622ac64a456da31e1f820f2c02b0cce02fc24f81df03ca15b43d38967001a37cc8b483a702e614524b3c6ad0cce38b408c921d263204fca5385478bae554a185cb5f16ca2d8c5b3854716b90a3e13384c2817f02fc1d3802b0cce07cc2b684ba817f00ac4ac809384ce2504170402b8ea600ac04980bf028a053424f830b058e0a3c0bc8b7304f90c2e69880c5061609f2499c61904d609fa130c43b0946275a049c35300571d4c05f802b04c2024c0a0809d04fa027c50944b1846e127c8b483311c5a046490e8147036e20ac07687e08057098405f84b112ce2c5c11d802b12660b1c8b78a13051e01d45b9402b847607a416387a70c7628dc015807505a609fa58bc54512cf12c413089f1017e45a47168119243a0a344b34a3796e6284a4b3c2c726f2027c3cf88f8899b567413f44b184c227c466380bf0662) (ReplayFast.packedGroup 6 0xe7c20483b5050201b4211831323221fbc2d0852f26b1102604087970f3610dc1cf8e11292a0c4c1dac50911550c4e140806d0a2a0c4c211439f886e0e8428a82b9082e13c4040951f001a59544e2949308b6359c270849c811f0204a8f8627093e598c047435faa6a15745df434d81aa01246b242f78a4a3212131c6ad0ddd061610d870f04c503c638582f6817f020433340a58e262a12040c49f01021774052865d0cae1dc43bb80f104de061437789690d060d3405f850f0fc10d36536926105aa011c13e40bf893e03c404085dd014a195c3b8877704de061437789690d06197405f815304874a9c3f040bf893e03c404085dd014a195c3b8877704de061459586ef12d21a0c35a922b0d6619743be829d069a025405f8242869b127c07880810bba029432b87710eee09bc0c28b2b0efa1bbc35989690d061ad4915865d053a0a1c12192a70a22217a121c34d24422864845833904850d36419890c84df242c37e82f684a701240aa4243a442422c1908faa81e3020405287710cae19742ee881301e2143c1d086ef095225a2078c0a50102197401c87710cae204c3bb877d0bba127c07883a71046099c4408582830b195c58686df159609fa078c6570bba2c3436f92611596025414040df8a261bb2052c0a5163a0202052c081014a188c34b86951a69029632a80810bba037c05280810bba0a1c04a809d0112127c2fa89350dd203c40b6c4bf0a2903c60b686790de5037e37694650d6225c205fc089017e07ca052c0810e72020405283470dd902960408739014902fe28888ff018a049c5b940a58c4e12fc06f849f01021bb41d085dd0dd21abc9f788810c4e195428a80bf05020254215843119a213fca3d82190a2246c40528b552bad02fe04086ed0742145427380df0bba1ba435793ef0c4e0a7413a80f1084a49849a584ff005e07cc109835d116202fc2e984d121fa134c76940f181021bb41d0851501be127c2ee86e90d624fbc4ce88810caa19e4134922b2c86029445980f103e614c45c640f1853a00445aa89ac81bf127c04085dd27de22043138655097e15e41c08bf70ade5254a4880a5267619dc2268099156a06940c980cd097a03b2008c9eb002102968f0896481030d34040865d005502060528753010210d425f4081814a10d4040849f01be022404a80f106960d4c13f8119030a30142c240f1814a020406f8753086a2fdc215865b069a09d40788b2e81bf06740d38352814b02040528753093e037c30886970d2a086c47a40df8ea612fc04080a506a21d4c342834d093e54e428a84e7048609bc18188f50bca10741ae80df269610da06fc57906a60df41a88317053a0b1c74383b5076e037c1298a4d09021a8c968435d96364e0c5904253817e1344129880710121f4c3ea840f226244d42e2860681bf3a1c2bc93590cde02fc4b084d1131e037c776835f226109be3a982430af2196c32a849f069a0204a9c85151ade02948c48351053a22e4137842509fe0e0410985370cde4d2c2bc82c72c861a8c05f85d314a509be2bc84e11ae1090e1a680812a721454052918906a21d4c12188b9051a209a121c65b0caa127c6b7826f10f6090c21284fe84df196c32a849f1ade0b1406689272b86509c1c086791502295a121c2c703e621ec027856f2b8613fc351841d083e23ca052c7530c4e1d4ca8080a50a1e1404490843716962254033806b1a4e4bda052c26f0486514496680a501460bc440a42438ea609bca8080810caa196c1a6849f050254e414385150822090c1a08d6f26220b1c2bc829d093e35c413582d311b601d4481866f038a014427a8c130ba60d72137c49f010205340a28281050e33340c2422980a61804362409f8282027a040c229013a1d4c313850f0cb619242848457269654049308425050e0a04163801707361d8c137837d073e102435182d3034a020429083b50619020625d84b109924a6c1ff88f1010112c64c78a5301f6214222bc2290a1202743a98627086e115c16285ff0b6d115e11487530a1e189c04e849f05ce0a1c1be840904de0e7c27086790c4e10dc14085ff009e01b447a86f3098a1afa173c09d0c4e067c143426f833e10240f942298ea6189c114834d17ee09bc13a842b165e12fc639426f8ea6189c114834d115508a63a98627069a19241438a15012a0e0413782c5045256f44e587db0146029411e86b7077e1e541ff82e709322aa2114c62707022fdc1438095142a17d424f80c526f22dcc35c851510323344547833109822a9411484b10ade2642137c7530c4e0d3424f826f08ae12fe33c892088af189c1438095142a0b1c1c080890bea195428a85790cf2116c35f8457016614dc2608b7284df1d4c313838117ee0a1c04a827f142a17d41a6849f0d72145440c81f310f615bc27f8523097e23d41378aa510c120663d393cf19a11d4e015834d869a195432d8623164d08a625d8228869b1d4c1a644bb89762fc42ae8c06897715442ab8bf4869b127c1a68629169d0d666028bde869b0d641a9834d06b2127c31489112c8a018448c850704fe17d450a834b012a046426595df013e105440c82c729de116a1acc81b069a127c25d862900c2141c4f883310bea2854b12937706b2138240dc5130a1a141c314891900c20d3424f84bb0f4e054c4f89225103221ac2fa89ba869b))) (q (ReplayFast.packedGroup 6 0x175c4bb8b4681af022c13b8cf901164b5c6338277002201241be954d01960b2460c91fd0c4252cc1fe85710f0e553491782c90512180c24f813d085214545ab89c709fe03846f08aa10dea29ec3b3888b0309022e008849f01160394085823901ad042e00880490116039409e8667018e30a2072c13d01c9022e008808b093e553406b82391821035e02492d702160ba406b408b80220d0418b849f0092553409e829d01960b2414091fd296609442d085e301ce573c14888db05aa14546b786c115d21d2c320808a84a3553463382c924c2573c16a82510f0e520c2b883fd01321a8a128d2610b821094164829d062e04f45e9808b94f61802008c08b0e7e041c045813d002209446518f2884a304f43e54011811609dc67c808b04ee188c149808b258a0b2413b8c192a9a0e9c30c862104ee4b5c63380c90196127c09e84290af201bc5ab853909a2094400883ff16650a4e04592c504ee0e5431182c90c3218841a88295062e032c07a842f0b42134c633829d2b9e2d1c30d87a10a7600442ba88771aed0946164849f154223bc49c85be830b320c66f8c5719b620e4aa141378a9a32e459d40b18f8650dc6b6813a811b199431c8d188117041c6dd808d016204dc0c294770502127c09e804b0116012c1358c29286e1ab43d540b181620f2a10ec293206504de140808d016204f41e587c30a1a04dc01c826b0bf504de49182c514d902360588137011a51dc10e839d0e7a0c4418688650eaa319c6c183be843b02c4046954d27d104deaa680b1050202348b5873d050204f4073826b026e0b2401c89f10f5504de14083631b060a34354408d827a0234333813d269600e2046d553011a148405883e3027a00348b38b6a811b02c406182c9026e178c10e873d25ae319c140808d086e160c07388db05aa216210ed54d074d04deaa683a70e7a04dc9c88898826f14849278137084a4dda09bc13d09a102c66dd810723fa0d4409b80b1018e0e8c1ca837d027a0a0412e865b28ee1ab43ee829f086e11f421b840d18ce04f400681832322590c5728159095608742508b7d08d22ec210ecb7b08d22eba058c0c707460e543c3862f04a251dc92f87810f32319caa68c29252a012c21b82b70a2a087404c80b124290946aa68787018e09441d1808d05020b2463385150ae22ba435185e502f1196e09e865f19d1134e7d18ea300ae134a317c2410c5e039c08e44d39a1e470c75143e789a6322c1f38b30826f0d441d1813d0502041c6338dbb23fa09ac3e7865b0cce19dc8c88b6d0d0624742f181368cef04f400681828cb7041c140826923fa36ec0738251027a228c180830511b6170432d85e314f60b2414e83170c0219a62128bd28c0303d48b382ef103e202412a86008cb7177c01c417580d605d232acc251982210456d462f8f8e497c3c044e9aaca2e5a1e5d54d11550f0e1e583d717050b0e1e182c309d20962312cabd1735188ea1b8b468c23161c2b884f307f9181664984951975180681b845d207917fe3e387808bf7127c2f18d5e80ab01549b9436f8efa0dba2f2c4c107f9173643f81948b87250441245b7aa5e37e45b745a1922a47d22c1c24d00da00b2114c53b0f4208a21afc35f139916062d1892e8a8f35bc27f4531a65a2d4a243c5cd090e449c2e59124890f170c2e29128870357e41c043e387c6121a297cb1f2065121e2438a588a4b2bdc6238d0a89d32e0c1e58af889cf17443eb42c385860962269ca7107ba0f6c5ad44d197d22f9a1d5c62f0755131680789a11346403a0c1c6cb030512ee82f8ffd064e429a119c757046508ae3ab84bb0456292225fc6f9145912f62fd842289771d5c1198ac687cb273c1f244b18f02352c6af448195e63b821f2c3e51ead11e614885be88c718142df43819dc2160476d416d88f2118c7f6408f82da023c13a809d0a0e14042408381025a05b4283802a8903023c0408941025a025413a854705c2241410a830119490e062ee8b14825b023c040894104ea05b4b148095013a04b41d387fb166a23ac1838d2e825b0204047809d128258a413d89210d421f145fb838102da025413a849f085604b48cc8d2f0b36595410a820f28d246f4968857708b504b627491b1013210541078219098204b20b6c48102da023c13a80810a1a003424ed353096512060b6808f04f60204568441d8efa00aa0b6c08f04ea0274040851502da10742ee94550eee1df444084810dde4e443578582890351541ca86df09011076015816d811e027413d816c881f03540f38916811f0204047840f030b18a42838437050212740368d030db1023e040808f083a0614131c5dd04c512a61339352893b09dc4a38436890f215c4e4448183a21c3c5a444579282110a20ec08f00550616207841d0dbe1dc43bb83470bba0e8c1ca849f0bfe115c31a8185093e10742ee840f0dbe17fc43383a30742145424084171881120624f841d0bba103c3bb87710dbe115c31a83430102252c029827712dd06162ee818488af2b2c2df8105050106162808184883b023c1d1802a881f023c05f440990822a7a1f9cb9116e22e4c1f98b82876b2dc45498b9913be2e6a119c2331289094ea348252811f023c28387c91562189c243925b05010e7e2fe8668811f19e452e808e862714541358624811f02047088627011e1e5c3cd87cd086e) (q (ReplayFast.packedGroup 6 0x3e8414386151fd210940964255886a04f430380098d8222b43e9843520061afc7f284271fd217ac04d8fa118c20954784800909061ae2360c43520061afc7f284271fd217aca8a8fa08d7f10d48018fa1008210ac7f485eb04a91ae67f986b78086505a261c5c9006a015cab494a31012129463443738636001a034c45923ae3fca032d3ff00ca01a400d427997be34ac02481e9033230120cac19504f2130a0b7c16f06e51a5e0f4878684c31e643cf87a504c119ee9a5808e8cef172400689892a29094609e82508cc316b42d18081027a198232dc59d132a07aa328c6511416125450146518932128c5d04641a23a44a426d8fe28917122c029436d80220a1a0dec11d1a3e06f41b6839283ab1f8c0ea463faa9a099c552408d827a023231bc09b002118d631c89428c5f53b41984623a65648aa303c0810d3912e635384b88b3f1b8c0bdc29502f5159637388da877b1df442e951f1c2218d4a1285dd05061102177cd5924c10a0e31b83bc833355340cc818d1a7103ee48c929480b71f440be805a80f7202c41082ee80b7470403d4007a04203ec8348283215617b40038ebf006a0952003c28301f6001c856805b04fd001e810856501f641a414190ab0bda17243458607115a20a4003456581f641a414190ab0bda408412ac00d0b3e54520d8c00d01fa236207dc28321561a440d880f5204209548568623213e03ec79c8ccb08da116485490a3087e18e49fb85648c4706c407e862284ab408414190ab0b92003431790a10c2a3afca2488b5102209d48b482548c5f18bc0d880fd084e3afa317c46f213d06c68108283215600340d8909f0fea202c410869105dd06c60d8862388623afa0d8d021050642ac006947903610a0e21a8ebf0506408400685d50852428407e940c8c2b172469f45cd8b922544a4c414f8b9201640a74283885e427a139c13d01010396072803883631094850405b8136020404780470866109c85590a10bd609d4834902118c2545479c88ad282e1f4c02d90a281c7170407182730362586a130c05308824cf40fa41b18362038c13085fb0b8226ac592856b0ee6476c8f4933d0cf61102139c0e30bf609cc2e0961884e703142e085fb01c6432451a89ab0ad62b920d8c1b1019635140d885fb254e05e43008cb10a2a098411c878703be200410c85cd27bd06c613992a70bf605e43008cb10a2a06c43e2878704c217041418614864b25ec192908f1f91185621b85cd09fe472c8b485448b9b127c109820d0432249c2024283882e1f82139d2a702f217ec3008cb10a2a06c43e291d90b9a105c2158d470fc106c62fd81790b8250dc24f85e31abe09ac142842b0961038e13085fb02f2038c55287c31a3609840718aa50bf61b6c37088db01d6127c45787c323be05e457281b10b7e09ac4af41b18e9a4b8a071d2a7036205e424f87c30e061d0437082830ee62134139870311f245ec071428382f21f0c38187410db61b8424f88af00a5098631186150ad60a0c1a48a4d02f217ec0bd8287254e145404d87fb04c1188e30a82830bf617043118fc708de3eea311c5c10ad60d245268623218611bc86946238b8215ac1a48a4d038e0a7418b8179191a188c317803d19b2136445082870856526c85f462f9f22409426c90288c47188c9408f908c4733147dd9523218518562fd828308061e1c2f2c6e70dbe236a141c179027f127c0a28615018a34c40f181dd027e0a0a2e0c5c12a02170404080cb12b24f749ef45c18bca0b442f085c08c3720f469945e585a24764a1b8179254e032c2e085a523b6269c52d4479a86e260a231c2d3059105e62fd81790f0e18540659437265e4a9c1648633129e1f820bcc61502f2188c24f85d90c3218a430d85fb0bca0334062931708f235ec1d386df08c5188e0bc84cc88f305e424f85d90c321ad423141798bb2127c30c85fb059205e435a8478837b00b4136831482f309dc06285fb0bca4c5c0668af50592186c2ec849f0c3218a414881790b7e06f460e85c1293a2a94534461b8bb2127c2fd85e5297e0314066862911c2058c37786b30d6a186c0168269018a127c0668163120a186e0a08d868bcb17ec16482910bf60b2406280cd0c52176424f92a70bca0b5c00d892702c6145230ac5fb05a118063cc8d16852b127c14a45fba55a02022f2c7790ee60a2c69245c1819a49822c1d62b014115368ed82cc843b218c10e44678b9e19420b6d65d02da3f7c2338fda8a7723a41d3453985a60a02269c29b0b5a18fc03e4171893e05c48bd44ab8f4a56045a494be88fb1ce444043b79a660d2c18083b710f10f561eb83d50795118685990b708c242ba234c08105a110360c5887a849b093464343e384ba4d4a1e5c3cb07c62c0a1ffc0910f610ff63818bfc87c725049988b0515f20bac96289e684071bdc3a284ad27422214443888d1152080c8ee43cb8942128c582813d13cd0d9e31c89b4862308bc6a4818085d300e433342ab80720b42014c0190052055214fc30d061e008c4b142958c2a04ea149cef91e0e0aac77b4251972e553409e879116f901e603c8aba830b014c1b386a8829f00d4a01410b8b7e31442ce40e5827a023a06bc65d0071022e0258c28802336ec04583a301ae0042045c10701160044aa680e51b76053a072c08b0022032c06bd54d02a5022e045827701ae) (ReplayFast.packedGroup 6 0x34c4ad58115022e2634169805300a24b3412087ce8db3167445895190416085468e8b5c8daf1b5c053954d259a144c36b954d014e1bb45ae85d92786034236bc6d70db2093c06680a7013a356a36cc14901bd1b5eaa680a701aa034c02182870e6a19fc37685b52a321672312d65111c50f461e886248cd3177c04782868cc708b453c4651a96216a444b86258796298431243ad84460eb2327c015004604721ffc01507fd190e2f7939d099d188e17985ee8c370e44a8545d3813626322e8c1db09a1172e0d68265908e210c41888370f1e099203bc6e10db601da2e3c6df0dce16fa0ddc0e7093e06ea2d5c0810591162e0a980028b0f08dc47343ff80461f921e9c6e306a504761e9890482032aac13387a504fa0b843de83fe81ff127c4c980ff02021ff408e83508af7189c64045778f8a4c52273c69d0fc111a659184a50ba50efe2eb872f0e46185c2fe890b0cc50bb62758d6b29ad000e0018fd5098a10bc7e5400380063f5c23484e700063f5c2bb8fcf1d423e4c01a84c51f960bb402580a901a60a74a4d83be8aef000c22e8fd689cf13142188fca898b000c26244db8c8a114a176c00305da3f2c262c46f1fad0bb6176842f1fa90bb60018fd705da11a623b8efc85db4fcc04d860306d9000e001808101360bb408343bf884a3f32176c003010203d404d8ea1098a3e4c00684070fea175401c880b27c23ee441083bf05d9000e23480031f9e1164262d34b1f95000e234863900063f2c01c846d1fa64fdc42e8fd10012135c1988bb51f2511a64a08efd19fa11c423a8fcb1fa618d4034842f089f2fdc2c34039811e04f401c43bf87160e441df842508523f2c7ea8459176a23447e7846d08de20247e98fd70faa01fc3058fd10d0a135c1a58008877f00d47e680592a0e3f542178fcb0baa03f48e14319865a0c641978f8e83770a3416f82db04d21e8498881bb077d0ee614683b9042a188a222cbf92b7a0b42213c4271aa62adc1c38ac2884f355456e441b823e44921a5c77d163902961a595b101490fde1638468839b07341e543ab8bba223c22041cf89e250fa0e6c1cd1fae3c1c0e78ffc8397072c777430989c61744a39407f89e201fa15fcc3d2429081601f84e3040901fe656802300fd073615f81cd03923e0a15fcf57039643fa156c9db21f508162738204807300e4122c2c51865055636b926d07ed011e78e811f08e63e040238f7d16f2498400a801715a9011e0aa8f05023e09147c49187008e3a5c2f085cf084a3dac02c8ce71e8e1ce47aa88811e6e0ab45e98f2c848b0554782803d08e63e042e7811f0c920cfc2bd84db0a2e52742628245101e20343f488b7234e46ecaf4415588e63e0408f804d25124a3c5bc8f7d02aa3cdc7aa82ad0cd23cb2156c5cf075505562d585a51f1211cc7c0811f0c9204647aa82bf0ec2109c0aa80b305590556324811f08e63e042d285a70b5605541a08f551f121d84213811908363df416784450612577c2bc88992a9a1f142c443098b56169c0a48d8f089e15bca1b948306120262227d4b1089a186a222c11f083611cc7c085b30a020bc40a88569254e2eb45dc84ad1765109e351844f15c60b3ca5881830bfe15a457f4183830604f4328441b815a03b42294155823213ac0aa8e2d135203b420d411f88ba047a1f4c1310795096e0688bf901a906662b58a4c823f314c32184732286109c9f9914b0b9606647f7811f038e43c419e87610c9246b4828803d057e111412d913d101a20fc1f483a9084a15dc2c5869d12ad162e24793388aef04f40658b57170a125c5e1419983d215e40f4804b0332164c0a889b701ce514208fcc530c8611cc8a193f32296172c213804b086210948d685790aee3b9489690510a02164c28b80590af644f408f80a3238915ee19f85cb0d4e136c2bd887d10ea204445f864f0489109e629842727e6171a213c45d18a64fcc32494370096260c2c585c1254e109a2c5d3f32296012ca2880d11b9e1f8438287c70b16121489e850f09b605447f7464388ee26922b6c7a5112505ee371817a85ff1c1c17f441b829215b2010c021083510163cb8642821f553408742338f8e1b62115c22b0b1a08ca162c13d058905860b093a483e310140f8471b82921c6a3a0c5d912590dee0218816805300a41bd47198472240220dc01308351c4e1c489988c871e8432146fd893e357a379c5dd1a091b663a7877e82f70e8c0bd46cb91da4a8a163c13d05a20b1416343c9893e08dc1e446c19a2a1c62302c4551652113a298c6050942324224ac5310942125459c46bf88de11b422c91448a57188451b434b8446089411389d8858b026c2958011058a026c31d86b8860b0c141a546b99e520a1a162c2c52575171e04d836c8a57026c2ee852b294d09563e385010b8d04b695d808080ef039c46d40698bbe518a004c009200a09542378fe4801301a4801812d04aa002401c8fe51f4201042ea800d04ae20243ea94490bea3fa2034c2551fca3e8402085d5001a095c40787df086a3aa407e807700b210a47f44009801209547f2812d00d1002600482870c6e0954047460792820a2416e4255885e09542188ea88907026c040442781a6373c3f0425581fa400c00684251fd251e47d0412d84aa3f94217812d0d390956096846f200904b63139003001a0954754813d0d0a))))) (q (q (q (ReplayFast.packedGroup 6 0x555424f82d1019a01740718bf902c605e4953856b003607a441a842b0d3a2bf43f0405d82f206e414081b30b82035c16881e9019a0b2402f87730ef215ac24f8291102601742d185af0d020acc4409635081d01760d985c101ae4a9c02f82c905221dcc409936b17f2127c16880cd03c2079c02e802d03d21de42b581a104320b5c58480530b7e1b9c0c2812709e634da0d0c49f00ba21540d08514837306cc2e080d705a2079c06682c917f2017c3b987792aaa127c032829105a60b54409885500a61794133856c8367170406b817903ae06cc04f81b90b82035c0d9805f05921b8463b8446837309d4455409f85a2033416481790b82090ca5f89832aaa127c9538237013e058c20181ef0b0e06e4036949d09261f820d9c5c101ae0c320cdc281031e066c20181b2861b05e4a5f89832aaa4a9c5144243818a2f9409141eda3e205b419c86ea83af017c1a384030bc906ce16d8280823b161457a405f83da075c11b824300be05e49e19581023a06cc0a081ee83db090c18681ed0f0d0c360eb82370486127c0db9319052e1e240f78c0111ad07b618681ed048656020c4c1890d7107b60eb82370486017caaa849f0b360b7c1348215043203ac1fd8bd903da024448b430d83ae08dc121863b168a4e120ebc2432b02090c0eb830d0afe46da186c24300be038c0eb87c50f1216e424f92a70626166a0ebc05f048655543c381d7005618a4658424384860a563e292da8487069c8c895550485069e2b5863303332db42ad4193841e08dc30982e080bf064c2c1955500be4a9c0c982d10d49064e18795550056189c32e861c80bf11e40c9830f2aaa017c0cc802b0f0d06661d0830f254e15ac28a841715f9017e14a819306a20e84187849f254e017c0d3817901ae1e1c06680c5059218040cc851519a2249c14082d30035069eaaa92a7001a12ca02fd5550b82017a0c9c4b1061e127c3c3830d014e069c00d8193074e0d9441e836926e2033497441a7801a150418684792aaa4a9c0d3858902f214e22a0c4b10f0e15ac3008479061e555495383a70d4a05e410c89b12a4e10ac678430d896250dc23c830f052a55541649319061a4c0c1d3430da8d20e6c1868a1289630c3caaa802b08f3160c1cfd5550cf50c3e9539555061e17ec1cf847887c70f8ca534479928200343e186a10b110f8e2ef808e873f0c3c2fd849f0c4e187c30b872b274601f2187c73f0f8652241ce83a3073e0c3c59b839f0b820e8c14a955514250e7e1ce83a30f860a541cf85e3027602c43a583e2881f236c462811c87c71bf4a1b878723b2127c16880cd03c2236c08e826b0432049c6ba84b0873f1cb43e19489093e4e644a0844300fa1d2c3a686d8852b0e7c34b82d1073e0a5413a8697086250dc2a04295873e5554953840f052a0f8a207c39f0d2e50dc207847904ee150616e9353056111e6207839f286e1e1c34b819f2aa60e9c0a2814d17ae18cc7bb440f873e4ff4aaa92a707c711e435243ab828e161a1cfd5550713540404741678fce059c021840e845f274c50083ab14220e24504874f045e14f41aa8711093e25041cf8b0b0f8a194c32c80530f061a8415986af0be50e265008541045f0e240ae87b9045e3e94188889d025220c4465876d0c8627ea1d5c6f9071208bc67b8a04873f163450684b307c62b5a141ca0b2a9a2a72139c49f050609cc36d8771075509ce13982830bba1f24392839e85074d2c141813d2c4e023c48c42838d2a158424f860f0bae09cc14145658bb2254a1dec13d05d10d9e24f808107790cae040836685db0d1435a82ec832f15a40dc823b03d9062e068818b032e0e4a17bc32b1af20bdc9194543801a095a263c4c7243e15a4a28453f885e5862216cec708ee3a320d8c05903610db60068182861f0c34935830e85b7127c04880850b0d06ee95386ec81ff2b642168b3c80ef1c1caa6813d00ee06ec0068cf912822ea454b825d04d6099c5ba80ff258a2e9c56b8bab0e4a093207fc00d12824a541628cf904ce2dd4aa680ff04ba2a5c09e8ba9258a2e9c56b8bab0c52436c5d6954d152e1b0c1d1863116c61d0c4e6963084371c646da41bb8e0e01dcaa692c5027a026c00881bb04ba099c006894117522a5c5d380ff16ea4a5456b82c5175618a486d41bb8022552207fcb75070a2a5a03bc49f00ee086c0dd80e72a9a4ab443b82c71aa2030c06485e52c0203fc13b836c8437026c0dd821b027a47f4616853e8437039c11c8d4701961b2c0f8407781360b6c31482db04360db403b945f050d0b6e962954d027a1454b2185308437039c383954d027a0b6c0dd92ad0a86230c6a880c705120b1412e82c702f603242e582410f8e34745bf821b0aca0d422e5d22f084e1954aa185cb09422b622e5c5cb184e2c645228c228b9705744208c4d0b962d022a1c707258a08fc956954d03760b6c09e84271956109c9178b1b0f7e550c42288bb09422cf465f854318911c8eaa6879d008a012408145d397e62e7c66042db81ce099c1ca8b470ba60b6a383c13d18de4b142508c6c86af522c02c8356858304142df88af0c8d0abe14982af05823e3236cc26b0c49072e75381cb1d311b5e1e58227044a28022f3d56d006a2b7a08ac115050d093e127826b126d045639a867f0d5e1ac437685d90bce515c36b80a70c4e1b6413e8b5d0092) (ReplayFast.packedGroup 6 0x164c03285010a1e131c0e681e903c207bc069802d059205ac1d38b7f06a105ae1b1816a83df0e4cadb857c837b0734287849f0096461c2178425047614042ca91612696169c14081bd03ba45940f782192b6e15ca0f7c91708c601420dec511080607bc10b88ff037a0d4429d411f823e455a104c33906760022101c33506e502fe01780be83e30f9c58741e7883a02fa0ebc5d7050d073602580d501a202045fc415b82b62b4c24c89e083731d642b041b387de0fac1f68c0e80f701ec7dd842f036504160828666836701ec0d98fba80f701ec2388efa80f701ec0e68fc7001a06e203dc29d039a3f1c03d8685080e3e44662847108b211b477d8fbf1f8618e49fb8b4d11210736347807a83733e44203845908da3efc7e1863927ee2174448833125cd01ee7c880410baa11bc7e381b91d3e03f403d8542837306e47dd8433036506e6241809b08e2116477d86b71f7d06de1ff8c94836706cc2188e9e836700347e28691084a3ef430a8f90834f054c00441a18d9e00220cdc317181a14820c9c501176106462868b94819b0b445fc80cd0d79063e69882d08317057ca57416f8ee61de402940a384da05ba027c04f0146054a0c2c2c52529056629b8159096a1b120bad54d02a608e439141678f361e942fe8f2882c708c4a38414984e65922090c0530d8a32ca088ca0f13fa08bc505410f801a0b440f981cc821701240c5959e820b00bc06a4035806a5722078c0a726d1035e1a1954d08fa1764370809b27d102d61eb800281470bc40c8804e813f2e5402fca01094e2e5a02ed187002e50fa017c0d700be00bc3be805d2aaa027c10c834d0805027e06b809f0146017c01785dd0efa017424f920905be02d445781e300921b7c3ce40d780be00bc3be916f01ae33cc02f802f0ee21ddc02e894100a5035e02f802f0efa45ec0f985dd00ba555424f863b270a08dc06b86b522fa0d1408c82f90de6208ca6c85f9011e0de206bc02f0c76017c2ee87710eee017424f93710536035c02988af0dbe1e9a06bc63b0bba1e9435786d905f102d62ee840327460b7a051c51300be00bc3be88e100ba028c05a82e704c502d691a851108060b6a051c39f005d027e02f802f0bba1dc43bb877d00ba127c5a2863b04de4dc435a82f9021609ac078827f0686066c1d34025804a51aa04ac0250d8102460128202810b0094104402f812215dc953808500ba028c017805f267a025404f8091093e4c5c0f98403012633bc412859d26e21ad4a0391cb27c6005c4fb89b08147027c048805d00be127c3e186e10db64c4c051874d0db22132051c05f0122110204ac0a300be00bc042809504ee09d439c89b0812b028c042802f0f4e017402f8091093e4a9c05a8281012a535c9b889310dc21c9c26982dc816b027c048808500be127c2ec86190e821bbc440933d074e1abc4cb8029009245ea051c4cd00ba017caaa8085012200bc00689330f4e127c953826722fa4dc405186e104c201f2051d33d05362db4259402f805e0e5404f931701222ff2017c05f00ba028c04f80d7020a0d1c2019467013e017c08283470806017406b802f19de485435f402f820a09dc04f805f068e100c006805d01ae02d4051849f0eba043c0888cef014e48542ce82690c5600b401791f1023e1a34233411188060174aaa91211fc650d467784d5242a4474a6a8b00821f0174aaa9468820b017c371800d00ba021406b80b50146027c36f95550fc604140a688fa820b0d24a34831481af028c02f86df093e4dc498c83010686029c5b98287053214aa05ac0a300be1b9c8b040a3813e4c5c02f86e70dc6021402e81f322f600341a38345029a0ddc3f1926108f5027e02e92a7001a55542c4869f0122017c3b9844100ba0214048805f0ee61de403c809f001a014c05a828b0dde19d42f080a3041e33bc319819322e9028e02f877905161bbc2f0933d0ad601740518215036e265467740a383e22bb47bb409f8122017c3bc877300a6021402e955528d2027c03c80b500862dcc73d80a319dd02d614382810c620daa04fd55500be01743b98085012215ac3bc9469013e07840f380f315fa12a400d848b02e9027e02f86e70dc6555402e93f301221de43b9828b0ad64a9c042822b093e47a404f80b52632191c1608624816b014c73d8043050e0a041ca810505a61c3c15c801a813f1b8c3bc877300a61bd429e86c30c4e180c0068c7524920c2a048c05d1281021602e8091010a52fc04f80b5021e0b7a05ac14702821ec204fc09111c252fc02f805d046e07bc2018511036e0b6c91a83a5267a196c16f4085812207cc0cf81470122017c176814900ba4c5c1e4800d20ea02141438735118214fa048c05f0ef21dcc048809f0292035c05a807925d902d60ef8147013a1e9402f87730ef208dc24f827d05aa069c05a811081af027c0ef81470282024411b840d0f62014204fc09100be017411b887b12b249cc16d89290e720e8499e865b19dd0246aaa805d1a5608dc04f816700be1de43b98091043e1764a34849f01ae1ad409087d90629035e02f87730ef201741a4894100f1027e048805d00be1de41d083a512822aea048c05f2aaa0174a3493f31a56237c3b98779046e4bb41d0839b074a4cf4a0393710cb6027c048818f122d027e5b689b280bb5554040805d01c6035c04f830c81af)) (q (ReplayFast.packedGroup 6 0x13404f837d07420e540458097045e0134006810904ba127204bc00d02aa27f202fc04d013e0df402f83d9109e08d4425889f012e50d202fc04d013e003402f408b801a4bac54f407586fa01344a0800d005e0f2c04582dd26a60a544b39435013e01d43018629157e31d203ac02f00ea0f8c43982b0813f0034185408b84d6127c026827504ee022c334884d04ce0a5412e800d005e1b5c1e58967286a115c63a809f02ce02c204fc967026a0df400683a718ea05dc073408b84ee099c12e800d009a00bc36b83cb06fa25044c18967011605dc1d28c7502ce027c09494350162039e07381b50505039e2aa858f24a246cc44e81ff16e220c49ca40b187960f5c0a58b710aaa163c1ad889c813f09dc4a08983009a259c006802f079650d409a800307ae027a045c04d04ee25044c1896704ce09ac01783a7011602c40cd408b8e4e093203ac0f1050101364a0954d152a01d404583a712822d1c962808b04ea0044006804d04d64a5437386df24760a4a045d54d00ea0034026802f0552250454a8b4700ea026c0c2929504d60134aa6800d0fc6039c04582870c421b7c91d8b248117250454a807501365534006804d0fc600bc0c28287011614fa073c0752a9a250454a800d009a1f8cab581850a7e00bc614804906a60aa203ac941252a2d1c135849f009a061404d80750c52039c030813a81cf1b8c3708261049901d60088c771215013603a804d032a25045a3826904ba2a540c2813d001a4fac04d810304ee004436192c501ce048437c939702ce36c2090c00d178207c48b340e781ce553424f821b0a29040e04d81071b76250454a804d001a01d49f59295030a022c5b28b24809b013403ad2c52a9a003454e813d09422a7a026c941168e09a40738a95093e07440ba804d04721c6c04d821a809b026c0e8954d1822250424f80e7252a2d1c13481d12a9a104403a824102ea0e8c1358185009a005c14383a30c1a5802026d54d08220e8c4a08151009a0a1c30f85790242048a03ac07504221ff408141d180ee06540ae8941152a061404d8dbb258a00341af83cb026204f42bc8ffd23f618a43d98ffb250a1a341284195a58a00344a08a9516f6250454a800d027a12845be41678f761edc5cb404b8df219e431386a10f8a1f3400683a106fa012c54e8bbf272e20bc4649563174d012e33c813d0c4e1a843e287cd001a0e841be822f00960424541404b874219e409e86270d421f1495c800d0f9a08ac1be804b00e213b46d4404b8cf204f431386a10f9a1f143cb8395011e19a402580692a02524c1b38e110c9a0d420aacb7105d62df207dca01094a2e5a07ac00d145503662db8e7e817b2f4c15d404ba696012c0f940bb8006422c199831d203102360cf834702a600bca2f40838efa0efca2a404b871204f404d92bb00960ba201fc0b901760f2a013d2c501365534002849f004e195c32f803f06de1454296863f050900fe96280272a9a10a4af082c50eea4b14539865f0cae5534002849f0a0e14b45478aa4804f4b14aa6813d000a1dec3ba80270bae087c0b385610a2a06544154027a58a026c09e802f093e1dec2b881d1004e4d2c2ef86352c0e4a8c6ae861105dd009e04d8107013610dc09e86ad258a5534017849f0efa3044198802709ee023461584d0804f553416292c50efa03ec28a40058ef61dd40138005017a0b1404d803f01b2090404d85f72566020c9e8403f804e001432b865f093e0dbc05e954d01c61df428a852d02a6026c162803f01b329b421b403faa9a026c212803e817b0204002403f84b201da002c02f017a081479d80271e8e03643be80050bbe54049ee8425294e01ec7468f0f0662587c79f8f25054e49a42f340058efa02f41028f4b004e3d1c2e280d90eba3cf401f8f4301ea1a9c26b807b02aa00ac388850d0da236442b888bf000a145c57041558b8a553404d81531d1a0c5c0aa403f840a02f479e80d9004e1dec3be803f048a00aa01fcf3b1e96246438082f7099601ec7998325007e0c22102c0d90d5a009c3bd877d01aa4d2ca3b954d0136081490f87010a020ada102c77d01aa5534a3b88152696224403b80d481eb3d2c79d8f3d1e860cf43538204817b1df406c877b004e02f4380802f00561ab403b80f501361404aa680b72546096431a96070c21096615b8890811b026c0468417285103d616287750a0229ccaa6877d02a630ac3868d32817b00bc07a80d9048a14342c480bd017627d425089f281eb02dc06c877d0056036401781d1004e1df407a954d058a145404d8593254625fc90c84372a020cc4b0f8259138503663be877520f2250422780278c4e1df4314802b030a10a421a8629093e1df4157802b2a9a031c0a9894125764b5c013807701b2228a157c5d702f24e8a154c1530f1619d403d42998dda54bc00442938b62060a06cd2ad0c4e01ec00b80d90482176c7528849024a15c41a483250a464644268427fa89631bc660837d07222b6c1c6810117e509ce2518cba806f010401b426f807e00f49a0426d954a0e9c03d4243a586162a090c73b0e52048210bc7bb0f6a338a0f7c2af05263e7c1548fa8808f11dc02341e180ca10c408341bd8a6a1c7c299416b8f2e1652032c43113f2012e025918700220194217842526964ddc2734065893e012c8c3842f050214340de934b235a) (q (ReplayFast.packedGroup 6 0x2f045d486cd28e1044e0958b7d07460e842048bc081ef00cc5dd8151047604ac0898b6b07422a7c1d18bc1172e03dc5be816502aa21020b2d21700524d420a8cb7d0256044c5b583a1153e0e8c5e08b9709d22102089c12b00662eec18b939081ef2e5c5e18033177603dc2b48bb70e8a2ea40a88a9f0a7a044c5b586cf2c61044e0958151153e08b45e187b501ee2ea41be8b7d12820e8c5e086f913be1b1cab1884102522614464815500e220bc9cb85ef04ba0bcc140835122e634d207bc11307962df40958151153e057429e8bc306fa2e5c27487b52942211c3f880f716d60e8c4208bc081ef076c07b817e825704ac54f81518066143c5dd412b80662eec5cb8b7d070a05dc09583cb175204c403d80452966054408b850d0a0256245d886fb1786058649d816929ed04ae0198bbb16fa04ac5b593a700662eec5cb802f1786143c54f937f108e08b43da876c82572df418b814b17822ea437c803317762e5c2878a9f070a08b40178bc313be1b1cab1812b28e2233c46483c7111220bc0b08192829700cc9384113809a2832019c14b0a262e5c0898ba90aa2052c0198941153e0e141fe8b7c80670df40198b9682972f045cb811307220e341c38a9f16d62df40a4c09d0352024a089c033022615641e54113805e155c5e140338b1a46cc0aa814b16d6017c0198b7d04ce0dd2019c58d23663e9444e88cb0296017c0aa83a91062221c11a8033153e144c5e084cf0d86044c5d88149175250145e18751028d044e9a7893d02260582019c58d23663e9444e87f100be20c40aa8941093e198c0198071178206e4142825d1bb1052e8d9814b234105562108b89005e0f1c5e140339f4a227446588310fe21f040ae8db919924e5c2678311006603f449f41498b1a1f3c0a48b6b029746cc01783d482932f042848a9f1f4a46cc44e802f0fe220c446583cb1572543c5be83ad0252190a0a3c781000a1e0a08dc11b0649050606a845a8237052c19a815481db14140ec40d380da2f22060c56329420f7c99a408f84ee18844cb4051a6c203b2014c1e900da014401492f702921452014c05103d2078c0368049011e1454060806d074e01b42ca879904ce00a2060c06d018230142e140c1811e0144036851503d2078c2ca8049093e05143cd8194811f127c39c808f0182264c008408f80da0e7c04780490746078c3ce850d08c628a2062c065086d023e03680510092094c069834d073215f2028c1e903ba078c028817110010146024886d011e127c0ee81e300da140428380c511fa014433584f9014e13f490487e0818b05cc1d3408f8196078c0ee849f124e0144032806d011e141c164811b018a1c3447e83a68237078c0ee849f124e0144024811b0f6103160f181dd093e249c02880c50092334427f82d32aa101b60cf806c81db2f841e38bd480db01b40c6816480db14240ce818d0282051c24f806d01da496a0cec19d034e0a12076c0ed075506ae2da85f30c79069e0c6842902cb127c0b283fa8337127c3394195805a09a4482419182a604bc001819107aa27ec1ed89e88323285c50083e113d9022e026808a83130e8c1e94171841a05c20bac5a302e9061e3df8216806b010401a4021845a186a00fc01f004106062868254812315240484171843205c20bac5af0831055e32f896a82ab0c7c19b8f8e82970024003831d0649050e44e889b0fe21fdc0c081ff03a504ee36e86e511b504e61a9804b2c0104de5a88137168504d60d5899f02fa07ba096c62d0495048e2d6863d1ab904866508af1071a2aca08cc09b0fb5042604d95bd014e16ac06a410386660cb426240cf8cce011401780cf02ae00bc078826701aa033c356921d12ce00341e58023022e488c1e194d319de2db45358153286a54042af84650efa098c1d28b2c81e3250402289050232252a067c02f008a25040818bd7019e068c1338b6d19de03c40068a6b2a02023cb0086e30efa0752081c941008a18ec33286ad1e52177c37394ab011e075c09c83b681e32504022849f02860e844018bd7120a18ec13489d1015e0622073d3d919422abc1c68aee8163555c4844045808a012e02482d1008a0124096404592820034022812901620df4026819f0096303401780e71156110c3a180f101162a4c4e98a8d152e2a8c98582310d9e0f64324876881e325041ce837d01e20424081962901e904264a0962912cd040e3da800d07b22ddc5b440f1801a2dc45b08b8f173605743b2819081cf0df400686030c4e1cfc63a808b12ce03d406c8167030e1c7407e8a00809702c40cf804d06fa003400c8015002604a41ca8a3107460f2c02586030c4e31d4045809702ce47fc8ce83ac809702c41d1801300320054518819f009a0df44a0800d008a04a4140825d01ce1a8402587c50f9a1dba073c0b107460e540268c7501ce025a025c00d0dae0f2c1d1839506fa250435087c50f9a07c41518a5500960ed49948b8081cf003400c8015002604a44e88a3101161b5c38940b1808a012408380b1008a0a1c13e825d0c4e099c04b86270c0600342878629011631d40b388d4816302c40228049020d02c602282870c4e003421493770965027e0178a8680eb1e2c0d3405f809a017c63a83a501160e7404b815d0746259c04f837d00ea03d43b2943480bf0134058896700be01d407a40b1801a) (ReplayFast.packedGroup 6 0x3846f0805507222c9400686a30592060a034c0332a9a04f421a8429085e1cd413b808d25764b5c6338137001a4ddc0378343093e03840c181fd11460b2424a81271832145429884c1026215c40b64061abf21202010c0e518de01840108adb10a60e2c0438bf280c30084289827e804303042878021198202d40108cc101b6127c05c80690f861b8c030814680d3008466080dd0145008656d8021195e0fac06d8b3f00ee1d7c3dd80b117e6211c4258831119601a4aa2860301a5008603b8a6301b62cfc112850915b6141c66080b1108e20c4010875d010a0334040408581b6174c376815312f20022010c507198202c442388311096142456d83eb01b62cfc661802100d205645f9406980ee298c06d8b3f044a03341ca806880432b6c03b8a6301b62cfc11280b9019a0084034cc2502ba01a404240b581b62cfc1d18bf302a625e405a40dd9986036c67540b18f7601dc53180db167e0894aca94a107ea2fcc0588cc281b701dc5318273005e330c63787b500ee298c118850f15b6143466083910a0232bc07e86ab29be0f1c1ee86c318962ea401595ce818332ec03b84a314c502e60a9897900f502c628c8a20810302e4060402198de02040178020810302046254021967e0e54010810115b500860068ba9072a0f140e38177004204e442186e3106e33040b282c905124ac45228cb70b5232ea010cadb093e00846608973073200340a5817b0c2e02c2051c50d1975020697082fb093e0e540518349008a06fa034cc6f03f6080453180dd19262f8c625935304ba2db41448081167e09a4341864f00d2036c1aa849f078a05541be827f10a604ec4e8834f03120bcc2858cc3275232bc1b0883a82ab127c13288bd2a16330c660815702f50206040802f198631bc3da83c704ca0fd2069c8471062212c531823107d603340698c2502aa02140af828f195d055606e84a91925034e42388312a524e5a066c1ad035e312c65b875b0daa188c6124087893e0df41c88cc129562fb457d829110d10206637849f0102021c56d839119821c0c0b280cc810f0df424f808101a608dc036907d072e0bf4043408182aa144c429403982ca00e2034c26b26a500e60c680390102064c998806923220db20c9c039031a02042ef8c30831b02040c2c7c512824b62040c1850066020402f4185830a177c01c41858066059433387c7294e05fc3be85950303083c677417f8a1a00aa0bcc75d053101863a6874b10d201820b8c417018901d606c80748107189c0198081020a189c0b886190066127c0408083085e00cc24f80810cce171c31c845a82e300cc04089410c4e18a4019808113021ddc55d4165806602020b0c2cb034505661eb8242828704c40a14155884e55344a6837f0af6512c0aa84a719790556287842682a30a342774149893e4cf423e8149042608544cb916327221f820a4c6ef0d6611f424f8d5d12721bb40178039001a0524498866f038605dc38491f10d7e03f48139120829300e428785012722029468380ed1626056c52889c1147a2864349851a826f4b14314827704f60044aa68621162904ae5fe8d0d17d904764c68bec822712944f140f78bb219fc426818081e31a34072c00d005901e6833800d0862168489487f510121f5421a915b0856512489c40338066026c03c8286818700341544079813601e4008408f997204da03cc2c500f2023c09e877d09560612047c13d0cce04f4a17808f093e19844dc408f827a326a019c42f00660ef4078849f027a00cc061873717d6035caa683a7058a49343be802f01364b5c04786570c720b0c0f095d6818718dc019407994da0392019c13d0066030c07b802705ca4aec8eb80792b0216c4089802f26960b14aa6813d02a60b0c19886bb09c2126a089c13d01864aec8eb80f7004e4d2caeb4079827a030c07b802700661ddc3b884ab00f103de66780c3830a030c2eb813d2b59030e0c2809b058a4aec63392190186032401382e50cae05e424f80330bae553409e879b2b0217c4402885b230e1acc2de815302b209b4552840108c225e42508670806700cc078c0c7030900ce09e86672a9a04f495d80c901962c74b00402d805a2dac0788033172e03dc1ea839b04862a7a07bc0f100662e5c1cd8a9f005a2dac0a58bc1005e2f0c3908ba8806703c44a0803317762e5c0268a0d04622ff43cf86f5257e00b45b5814b17820e344898bc3254e0f540b186c3028d00b60788149175200cc5dd80f1072a2e5c0a58bc1093e2a7c1c880f7079656240988bc300f6104444a804529660474016898b0dea045c0b08bb081ef052c5e080f1172e0e44116802f17861b1c07b9577171205543a3855d076103de0a58bc1005e2f0c36380f1072a2e5c1c8822d12821e7c3a187970aba0ec40aa950f239a2ec41fc8bb681e300cc5dd812b01ee4a9c5cb80f1074a0e8c54f8b6b07aa090a078c033177603dc95383cb172e089c3e3812b06fa2df45e087bb02261d440a883a1153e05745d4938f02622b0438986c30fda1fcc12e8781105e233c078864282a303dc089875100662eec5cb92a716d60f540a84113978200cc5dd80f7254e0f2c5cb822702560df45be84211712044ca858b6b108e210c17a8831106e57941d7825d0c0d05464a08033177603dc3e380530dea044c5b592a70796089c095837d08ae)))) (q (q (ReplayFast.packedGroup 6 0x23c25080830875023e96286210146553409e88a50107553c214812c80bb017401980770b3e4b1405180c70b62007c074849f02ea00ccab582c70592188445186452476171c1824077a58a553409e83b3071e1284073405d80ba00cc03b80612ad501deaa680e3031a553407196190192580202ed54d01c64b1409e8095094202e202dc3591a55005e03283f7002d00664f0813113e9005e2f08017003215e4286859100b50066032817d05a2005c00c85910bc2143402dc941135d006602d8017230e006400a817d00ca01842f093c9084a4a242b7949500ee1c9439885070e720174091808f0dba066c0418c4104521f8409d824f026a060a047c0770a0e01743988017292a15bc8c38019002a178437884b5051612bc6ae405b802e461c00c801502fa019403085e127924a2402d87310a0e1434289873900ba15bca4a808f0de2534425a828b1aba37240d185e9017e255c05887a901ba03da05fcaad09462752047c7250e621784283805d002e1434a4a9187003215bc09187390a2600540be8061084a1b740cd808318820382041c4530c5a02fa02dc0170a7a05f403285e12512101c36186ed28ae1ba4a8c80770a1e140411d819703d6016c168899480b70b3c15d8a9715222a6402d8a9a80ef005c8c38019002a004c0328425251226fc43d808280b712b4469840b09c9005e032928903e605f403280610bc24f2400b850d0a261ce403b805b0355005e00b86ed062e2674a2b85e127de461c00c801502fa019403093c9084a040405e8bd308aa114c1678cf5042a4a8c04791b10b110406080811f129244cc7c182491ddd023e2869457230e00540be8065084a4a2410582150b2a1e6c24884531292043a041c5e127de515c04140778bc24a2403293c902fa04540f98017a30e006400b8015084a17841ae808f0a1a05749f79457133a114c03b8cf50922082c0fb417d82be2c7208ac193022a11dc7fe817d1ddd06ae0b681aa80b7147400692890af2045402d8711084a11dc25b41ab95161284544405b83963ff482f8f8322ae03e402d41a38f921a620d0c4eb00da535a0cac00d0d220594016403d9d5e0654765803d08de3b5a01ec1951d9600f40af84591d9e05948eb4195834201940ca403d8346019401e41a3834600f40d3c0db05a1068e0bb8027007a036c0788ed6807b3b2c0d1803d1dad068e2378eca807b00e4760847108da11647478ed31d9e00f4019843e8343036c76b419f864e000a0cec47701b610c476b80f9001a51e421290ec807b000c01e8333004e112440487d5101a22dc2e4819d033e3b6438a84b91da213c42658ebd0826138c2128eca833f4fcc765846f1dae057c1a5419d804e1724a248ecc832b11dc74741398d8e04e20c9cf031e8a05f474a418d962e0d4a051d54d027a028c070418989ee12f205fc527088100c601880651e2100c6212842f0862036c7578027206a00c481e4027831a10c48718189031a10c4871802708de440c22c815f21e202fc3ed418da076009c0bb818d2206036c871819308da116487e90f1087e18e40018b4d0d9244120c9c18d2206036c0c490e2831b3b5481d85cf032606c40c6419388de438a0c6c42521d506262388f5482f7036c8818065008d009e0bd806502f604f47aa8047137a11d4881851f21fa00e4013417b8066438c2379102817718bc05d417782be1a720b6c15f257105ae333815f82ca25040b2815f02cf0034998818282c317ac2f6907082bf4ddc214842b01a505760de93ef0a0650fa05dc0bb063201ec19c8323202d056623795f508da39cc82f843f1f3d055e60d84370136143436941558e4e1ccc2f0816f05162a1c25a85be82970ab400140ff80c20a1a04ac15300f6025407f414980c200420a3c683259104eeaa680e30f5904e637b9470826f1efc0b38b98825758040a9412788ce20242cc895c809b01344b3411d852e274403083528227044c0734115822a11dc23a90d6822b3d242398f448203413c82f846b1e3503de2a5902e81bb0ccc18d8fb481b710bc21880d380720a1a066c4a513ad030609981a0816b073416840b18c962bac25189e08147088402a407d91ee01f204acc79026204cc588408780720b42041c5470a2901de10a820f02d614da037c26f1f2901a6017857080c30184034862711c90186214842f0e6a1764041806f0f1a018403b808727de1ba4a2b86b123b614dc10582152cce1652043c08300de186424f85d90f8e21343c24077810647a48f085a928ad0186313806900de10a42468735085e020c51e850113821bdc287815b0d7e10d403085d90d86180c8f880ed01fa564438b88cf11124eb402c81b1120e173c0f6832126de4272037c6190106189c287850100d2127c21a8429085e1cd42ec86c30c0614f42c8806f06fa09dc0438077059230640309377029203b41ca83830aca171c336828d036611a44638a3d02b6270424280fd097e56443048095012228e2043cf7717a60582042ca3d02b6125c2528391148101be2c8842926ee020c217800d00de3ddc15883e5059a19442ad406f88524ddc041850100d2127c217873500ee01bc59281b723c2020613381aa80ef03544a0802f1a6901be30c80830a1e10d439a85d900de0a2c09580f680df19f408e8aa50b8e04541644069a58a10a49bb80690066553409e842f0e6a) (q (ReplayFast.packedGroup 6 0xa408540eb82be07ca03cc0791de9001601c8004815f143402c40918f5e0242049c09300724ae4049805f07420e6c9c84093a5da189c4a080eb19de024c170826900c202bc07780f906a60a7a07cc34f02360132077c0eb0c4e33bc4a082e104d202bc030811d06620132057c04500da0bc40578117033606fc0e240eb8c4e03bc075809d106a06a403080450b0a45a402640cf82fe0162059c5dd02ca057c0f0896c80b305940af800d005a01641758b9502be0034253802c80b300340b280b3022a026402c83cb026200340af8039019e000c08383f100f502ce0b2809d007202cc30c826b050902ce0af86ad02be00e40eb890f019e20d2050c16502d502660b2815f02f900ae0af802a812b057c0f34059805e05aa029c153025e05e200ec2b502ed005e7bb94230f1900564cd846f08ba41ca000c0150f1a164402c809500a63ddc00b80010d4648549bb82bf05f60c0c6ab40018f1a164c04a83e51eee0004b0c82bb006100061a082bb077619441e8845103be05340a281eb0002073200bc78d0b2202540298017059e1e342c985911eee52743518529118e225461f848909ee15ca00bc0950f1a3ddc00b82ff0e160b34351923b056a178a00ac78d0b2202540298f77002a007401180ad016610446c784fb06e20b8a04ac78d1eee2b9c05680b3059e33ba02cc78d1eee005c02c879f0f421d3c57388cd08224a9c04c40598f1a3ddc00b85ff01421804a1b8099036500c601684a5036d005e2919475298616d427a85b312362bb46c782f10821002e06d85e100ca10bc21293c90016237400b8f1d1ed606c474b4017a512036c032842f084a17849e4800b00623a1c00b8059001a3a4ca4d8e8880b3237402c89251e290166345875d001a00ee0938acc806323747438f1f1e0e3db47c38e991eae0ce4a26956c8017461c00a85e12792109403280db251211dc005800d007a3a9c0fe81c90796117c167937709b63b9a005c05908ee109406d928901f200c40ce85c9057a2364a3c800b00763f9a02cc4770bc24f24212842f00ca036c944817b1de640046729063226e03e419c805927e900c606d80f9230e00549f981f1002e10bc21280db251200c405e855303fa0f2c1678475293a417c2b38779012a1a64250809a83fb005c2129289254e17044ac81d52362060a0f8cc9d27e61a6c23b845d1e2d01f68ed91e90b5a169499e8a8703c201f2081c10303e240ac197903883e30ce419990b682073f7c7cd810300f501be16988da806f035401c81f0806b00dc01a806e82e305c40d94019803200e401795cf01a90066284801927c907ee1908fae803300bc0ae94ed02e5003e00780188223003c0884159801e05620aac49f02a9044e007811280b7003c02d40b5801e02d20fbc00f04b501f624f807c823b127c08e40cd801e0332042c00f010905fe007817e820b003c0824191801e06420fac49f0b8d05060078140819f003c0674097801e025a07dc00f01f503d600780f483cf003c0f3410b801e042a0adc00f02b507ce007832a83e3003c22241ef801e11a2052c00f014907ae24f8a3083d3127c29541e3893e18120dfc49f037d078624f826083bb003c13c41db801e1ada0ecc49f12e9075600785888057003c01541d3801e28f20e8c00f0909073624f84148397127c1bd41c3801e15120e0c00f2c4906f600782a08373003c6a141b7801e11fa0dac00f14a106ce00787e0835f003c50c412f801e04ba0d6c00f1cf506ae007843e8347127c103419b893e07020cbc00f28d1064e0078c7482fb003ca1a4175801e4ffa0aec00f28a1052624f81f481a3003c06840d5801e03520a3c00f13b9050e0078a1a827b003c513413b801e285a09ac00f143904b600789d48247003c502411f801e284208ac00f13a5041e0078a008203003c50740f7801e27f2074c00f1475039e00789fe81c7003c51f40e1801e279206ec00f13dd035e0078a668197003c53240c9801e297a063c00f148502fe0078a768173003c52540b7801e288a058c00f141102ae0078a068147003c519409b801e27d204ac00f13e5023e0078a7c8107003c5174077801e29fa02ec00f14dd01560078a4e8067003c53a4011943e003e962809b020e003c11c80cb00b9003e019809b0292004495d92c52a9a04f49f98c210e72145420b8de1258a01dc047849f027a5534019809b0022052495d93f318421ce428a8417092a14c42af80830262015420f837d2b121eec138800f19c2060c62a80d7019206fc911408fa58a04f4aa68033013600440a492bb27e6308439c8515082e1254298855f00aa020c03b86c3016e125c3db938f183e0e542e88de0810700cc04d814900224aec962954d027a03840628417048d01de019809b0292004495d80b7258a0df4aa6813d27e6308439c8515082e125407080550a62088c3b585550285017604d805c808f1a2c023403380ee4ddc0194077813602aa019c033258a0db202ed2d718ce00343ff81828067020c03b92bb0196017401992c5027a078459282c9148e1a8c0a38a7a8107026c083808f012a1a8c041803300ca2c9204ac08300ba4aec0658033258a04f403289ab0aea52c4051408f8136041c03292c500ba020c04780330129028e53d8a46812b15e44d5408f8136032c2f44083847e55ac04d92d7258a1884ac780a32a9a) (ReplayFast.packedGroup 6 0x184583802300c632d400a916107ed005635f829d086e0e0420d87a3193a130c00a40418f8e16541078cef254e00dca4e878701aa002c22d40378b521c1407581e480671bb4a97915880634e4c6628c7a80530034348802c804701040118431086a00a4437869105a20392014c42b0862028404a8165005e1f1c0a0859517a60602011c089013a00a4215843500e200c404880410a1a008c0e5815b02fe0e440428127093202e2011c02302ba044c0f5834905fa03340a64031806200a4027803700920b2401980418fd6059a019c431086a10ac13a809d091e001ca4e841b193a058463d93770cee00840ad831700660302018c029008601c40d68031103a0262018c089013a10ac0cb81cb02ce14340068030805311bc027842b086210d4038809d0112012c14e8029062e010402a805d193a40f419e832f00f240bc00f945e80bb0c5c03886c9198a0ce403c84d90212027c07693f721f10156094846d08de1afc25d905f03463314092882c80830c5c646829d08da1164237804302b20174020825710121f5403581dd180a16140778107135500a60278431086a3234236845908de10ac02a815911a220243ea805d00d600a40ee86be8053022404e804f086202a408c81ab005207ac4d581790a1a044a035d4491fcd017680091570356452202ac04f086210d40448c8d08de10ac03880550232068c0e3810d19da138c03c842b023210c421a802f02ae515c3f591e080ab11642379149225e32742f5867680971164237804f085603540cb81db03961afc0b381dd0ad214040bd8ff10992136489f40338a1a06ea007d167007a000c01080fd001d009621a8000800f1434017805500d603d4287816b004a012c01980ad00ce04840d086cd0772001c06b82f5078202ec37b805d05d603ec0b9811080bb028c0b9805c8177058ca38822d01c102b60568029010d02b60b2818f099900ce017808d00c204fc3764025805e01540128077005e123c079919102f900960c3816b07d603d428782eb01c20e443448691004a1d0c62e80d7091e1d240194025804a1bdc280805c814b01940d3406b819e0082033c0d9022d01560178115094a0152027c16501f1006e00f87730ef21df42fb8423084a019c0358f77003605d200fc02f00c2007c9f98119086e01a400f810b01c64cf48f080a9035614a405684af091205bc017815d01aa13dc28a81a502f24c8c05d401f80d2042c071933d0ef200bc29480ad0ee61df40b88453032225040b7828b0292178405e8489014a007c20b82bb1a42485415f83070f261fac02740bd817a02920b8c44d02cd038e3bc802f0ee61df437386df01c603540b8821f24760b220b8c77900d200bc071811902ea02a49f98773086e17dc25781f502de112c0c440e38efa1de43b980ad0dce1b7c0c8817101c506463be82d082e31a8c9bb85f72475038e15d80a480d301a4056c56701c602b2079d49d0331038e0718567293a1df416640e38ace5274953877d05920352056c0ad08a203cc071416d82da05c2018c16d0061003e0b6800e822705b4089408582da0212010c16d004103c60b680f081cb05b4072405182da0142016c16d0059022e0b6808a812f05b404b40f582da03d20c5c16d0555061e0b68186830b05b44bc415b82da056a0c1c16d03dd01360b6804c82ff05b40e9417d82da2e8a0bdc16d03a105e60b681c282ef05b40e0416b82da06f20b3c16d0365057e0b681ae829b05b4452414582da064a09dc16d02f904de0b68b22826305b4589412b82da1f3a074c16d01d1049e0b68c64817f05b405f40b982da02e205bc16d016d026e0b6809a823f05b4557411d82da2fea047c16d011d020e0b6808280ef05b403b411782da302a08ac16d191104460b68cd481f705b461b40ad815a038ea4e8cee80bf05b402f40d985d604f206bc16d1886038c1758c5a819f0bac06b404581fa00f2000c0cf01f605b4214842f1eee018443880d9008a0b4404989410c52054c095800100bd0366022800d005e0b444a08bd30c5203640a28bd681f7077421780cf00c2168421480fb0222045408b846d1ddd045e0d8846d2265045677081b12215044621780cf0252056482440fb819e10bc07d842f00c216842378429085e11cc76f81b1221103ee23784732089033e0b68061019d02be0b6825d0c06003404580e50326041413388d5012d0256057809481ef0c840034049805201240fb40df8742037a04cc091086a0012048c091000a026459290c70132432481284771e7a1a3400689ab035601ec2e6842b217d02660af8195218d02462188005800a3b0c06d8065085900162378ec7000a03fc7648ec509ba11bc04c8ec6800b001405040738f5e1bdc0c5809100e6593444186871a81039e0b68be1094a04ea01fc0a915c90076049801d0072071c08a803f07be0f140c8811f01ce0a943a881010f760e54080811501ee04449c786c30bfd00764a082eb005a00740b340a583aa00740c1403f81f600b40c283cb0262157c052837d007e06e45cd951b12b61fe45ca87f1238e4f5201fc0fb005a0f2c2af80a506fa00fca8d87f7108a0fd45628a24807f0f2c1be803f2b12047a07dc68501f60f2c098855f06fa51f2085c06102161ce4143410ba79a01842158156820f0c6c85341058d0a04da07cc15f0209022e049808a81df))) (q (ReplayFast.packedGroup 6 0x540b282c9014a000400c801f000a01ba005c0170003011c0058023000214540b6808680170594023800d0a1e08dc036802f0256010404e82810736037c0058021002249cc032800e802300940fc801c801b00440b2809d05021424287800b004200a421b925b17c6003402280268053019404340278136010c05f400f862e003a001c003193900466408010804b0c5c16c401f96b2004200dc3170d51003618b81308017000c9c940058dba0042001c007000a008c00180ff00650016003800d00c20014011800b07420e8c000801b02cd0036002800306a1002e0038065085e008c140825d001a00141ca83a306fa000c1a880870d8600b4082808b028a391c04b40058046001414380610022000c101802b001500160088003003e001403080070a4100160018525004e0234002401f80720044014803d01de00340088003004625f4012801f006a00dc3fa803110121a343ea803b0c161d7438886ec807b00e40c58007006e03c4018402980ca00a201bc321033d00c6001909906723ed2014c0390022000c0438029011a001407890990652441a014c0230c06021c01c8011000625f407889410126043c0aa89b0803f000c011803d06720c8474e400580060cec07b400380060194001842f00460a1c01c82d10011000e0028039003e000c03080232aa64f9cae7873901264fa2001c029000a00e400f8277000e1684008800d004600d41048257007a000c403833f105241bc02b825f06aa003c0184029803e00340119553000e00a2002c013003e00340038004803f007c01b827726a600040b3401f803e00de011828700120004011828707460e840c5816d0a2900a6008800f005100c600680610053331410e401380c2004a00fc061003d001601180110052001403d8339215e009c00c890d0266136426f80b3029e42d408195bf00fe42c2015c33f159d00a61968036804b009419c852e804b07ec001401f800e0d4a00ec08f010601dc1e680e8802f0e8c0084013800e0062007c0110a42472c00f400b80f6001e0038023004a000402f82868013000402f4007800e008c0128286800f000402c804905a10006003816500020b42003c009001a00b4000850d0a02143c01180a101162504007800b29d6001c07e81230156040402688970161003e00480a100021434280842f08521e347bb9377187e1644b2d808105b9002e01680090796005ca558105028a03d409d804f0115000600080650a1a1404287802300120034069801d0dda01440148013001e00c49df800b051a00aa018c02d051a04da015c18322cd004e0118065000210dc2868009003a2674280802b0026108c8c886ed0052123c01f402b80120004280801d0a1a1bb40328051004600a405380d1091e00fc2dd82808053008c0328437068e17d200ec001003a008c032843701a601242fa401d80ca000401180d3090e00c428685010a1e0034029801911560d44265895509c2015401485910b2657f416982d502a1000601880650a1a1404011800d00c2000401585a1003209dc02a84cb06a2007202acd0f1d46165c7d14031804200c42149377036900c6010806500460034069803080a7178c5534051804601844ce891e809f025c363938e809b1b1c039404b8046011c13e8629015d011e01182868087023ca4680e880830e8400840378666000a019c34f0236004200fcd0f0412052a00ec5210021006e6c6843680330cc41a98010802f1bb403a401181ce00440bc850f002e0bac08f4017802e05e40af850d047a14040088231194201341758177023a2f8c0288138802f05e400480668023004405b401580460a12008c011047a14340bc4011802a005c09a817900120284004813d0c961c442878143025a1574a97803300e6164400888c700a5005e2808178802b0bac073400b801a04ec1f4808a8013008c00d8015254e143400e850f002e01940058425085e00240a98e87092e1294023812f1d4e3f9c1ab90008013054c0c2800926ee057c366817e802f0054953850f02a6007400d80190466005c0ae8037254e005400d850d003a143c0a980190466005c3e3801f23b632743e3811311220e9c0a5878104121d2c0af81e90bc6076200fc5ad0b4a1bf200bc501002d006600d80410086005400f801b254e3ddc0ba80230a1a1604030850f02262c941d38019086e12a42114043802a4a9c287815300361f1c2ca878d0416083c0b4807d297e07b48c7815e808301047bb801f0f1901060308023254e05740e780c4806f1404264401d8042143400d8015254e16a425281430192032c06e850f0a9e1edc0a386ff018d005e3c68f770b26007400b843d0b6a2bb200ec8a708e211dc320401b802a00e428792a702ca14340614015802a05949538015006e0f3c06d94b7012a050200ac015006e007403492a7003603540058f76803b17fc00a874b0ea21d343cf850f254e006c06a853d006e1f1c020818d072a010c15d802d0796140400e8b8f05d6048a00ec01d07e5010e14d840508220d42020c1e92baa3ddc21c81e280374a9c00d8043016a0102021c7c70f021d3401b949d0a9901063e3801b0f0200549538f7702ba0104287805a80830d441a9839524bd006e00a803700d201040308023086e14048c8801a80834a9c05a4015806e1f1c2ca820f00821e1c3c293170dce) (q (ReplayFast.packedGroup 1 0x4009800104ee0fdc000842f02ca2b249a991e100050006003804700021ce4000839d000a0594011873d05020b2429095cf05aa006a002c0070016) (ReplayFast.packedGroup 0 0x4004804b0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38113 : (runProg 6 (evenMask 217) (s38113,get4 s38113 0) p38113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h82 h84 h87 h88 h94 h96 h100 h102 h104 h106 h108
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s38113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z7170,(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z4788 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5578,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R Z6500 u94 94),Z2645,Z2645⟩⟩,⟨⟨(R u84 Z173 84),Z3713,(R Z7434 u94 94),(R u84 Z173 84)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z4903,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z1977,(R Z5747 u96 96),Z1977,Z1977⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6707,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z390,Z4032,(R Z7729 u94 94),Z390⟩,⟨Z1267,Z5083,Z1267,Z1267⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5991,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3050 127),Z6895,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4532 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1397,Z5351,Z1397,Z1397⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6164,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3225 u94 94),Z7031,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3547,(R Z7226 u82 82),(R u65 Z26 65)⟩,⟨Z758,Z4822,Z758,Z758⟩,⟨Z1808,Z5629,Z1808,Z1808⟩,⟨(R u100 (R u84 Z2689 84) 100),Z6540,(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3763,Z7604,(R u1 Z213 1)⟩,⟨(R u24 Z1078 24),Z4950,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5832,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6737 u94 94),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z449 65),Z4112,Z7764,(R u65 Z449 65)⟩,⟨Z1293,Z5134,Z1293,Z1293⟩,⟨Z2319,Z6032,Z2319,Z2319⟩,⟨(R Z3097 u44 44),(R Z6916 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z608,(R Z4650 u106 106),Z608,Z608⟩,⟨(R u84 Z1434 84),Z5393,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u49 Z2524 49),(R Z6220 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z7052 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R Z7249 u82 82),(R u1 Z45 1)⟩,⟨(R u79 Z793 79),(R Z4851 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1880 38),(R Z5661 u96 96),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2743 113),Z6588,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z275,Z3847,Z7644,Z275⟩,⟨Z1095,(R Z5004 u96 96),Z1095,Z1095⟩,⟨Z2122,(R Z5850 u106 106),Z2122,Z2122⟩,⟨Z2961,(R Z6818 u94 94),Z2961,Z2961⟩⟩,⟨⟨Z486,Z4282,Z7807,Z486⟩,⟨Z1317,(R Z5176 u106 106),Z1317,Z1317⟩,⟨(R u38 Z2350 38),Z6079,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3119,Z6974,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z659 79),Z4708,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1501,Z5415,Z1501,Z1501⟩,⟨Z2541,Z6288,Z2541,Z2541⟩,⟨(R u63 Z3274 63),Z7112,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R Z7289 u82 82),(R u65 Z117 65)⟩,⟨(R (R Z939 u20 20) u23 23),(R Z4885 u106 106),(R (R Z939 u20 20) u23 23),(R (R Z939 u20 20) u23 23)⟩,⟨(R u38 Z1929 38),(R Z5726 u96 96),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2800 u102 102),Z6659,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3879,(R Z7693 u94 94),(R u15 Z318 15)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5043,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2155,Z5870,Z2155,Z2155⟩,⟨Z3002,Z6846,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z531 15),Z4448,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1367,(R Z5329 u96 96),Z1367,Z1367⟩,⟨Z2367,Z6124,Z2367,Z2367⟩,⟨Z3195,Z6997,Z3195,Z3195⟩⟩,⟨⟨Z706,Z4748,Z706,Z706⟩,⟨Z1517,(R Z5539 u96 96),Z1517,Z1517⟩,⟨(R u113 Z2575 113),Z6436,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3359,Z7134,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z7191 u82 82) u94 94),(R u1 Z7 1)⟩,⟨(R u15 Z741 15),Z4794,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1736 u36 36),Z5584,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6512 u94 94),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3722,Z7486,(R u100 (R u84 Z177 84) 100)⟩,⟨Z1023,Z4917,Z1023,Z1023⟩,⟨Z2016,(R Z5751 u96 96),Z2016,Z2016⟩,⟨(R u40 (R u24 Z2869 24) 40),(R Z6714 u82 82),(R u40 (R u24 Z2869 24) 40),(R u40 (R u24 Z2869 24) 40)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4040,Z7737,(R (R Z403 u88 88) u104 104)⟩,⟨Z1274,Z5087,Z1274,Z1274⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5999,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3061 127),Z6900,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z593,(R Z4548 u96 96),Z593,Z593⟩,⟨Z1404,Z5360,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3229 u94 94),Z7035,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,(R Z7232 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z762 15),(R Z4827 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5638,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u100 (R u84 Z2693 84) 100),Z6556,(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,Z7629,(R u65 Z227 65)⟩,⟨Z1082,Z4971,Z1082,Z1082⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5836,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u49 Z2921 49),Z6747,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,Z4136,Z7768,Z459⟩,⟨Z1297,(R Z5140 u96 96),Z1297,Z1297⟩,⟨Z2330,Z6043,Z2330,Z2330⟩,⟨(R u108 Z3105 108),Z6936,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z612,(R Z4660 u106 106),Z612,Z612⟩,⟨Z1447,(R Z5400 u106 106),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6228 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),Z7080,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R Z7255 u82 82),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4855 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R Z5689 u106 106),Z1897,Z1897⟩,⟨Z2753,Z6599,Z2753,Z2753⟩⟩,⟨⟨Z285,Z3858,Z7650,Z285⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5009 u96 96),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R Z2131 u106 106),Z5855,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2978,Z6828,Z2978,Z2978⟩⟩,⟨⟨Z497,Z4298,Z7815,Z497⟩,⟨(R (R Z1335 u82 82) u94 94),Z5180,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2354,Z6091,Z2354,Z2354⟩,⟨(R u63 Z3140 63),Z6980,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z4720,Z688,Z688⟩,⟨Z1505,(R Z5514 u106 106),Z1505,Z1505⟩,⟨(R u49 Z2545 49),Z6316,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),Z7117,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3689,Z7331,(R u65 Z128 65)⟩,⟨(R u87 (R u84 Z949 84) 87),Z4889,(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨(R u38 Z1933 38),(R (R Z5732 u96 96) u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2804 u102 102),Z6667,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u79 Z335 79),Z3883,(R Z7701 u94 94),(R u79 Z335 79)⟩,⟨(R u24 Z1198 24),Z5047,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2203,Z5918,Z2203,Z2203⟩,⟨(R Z3012 u106 106),Z6870,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z545 79),Z4464,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1375,Z5336,Z1375,Z1375⟩,⟨Z2378,Z6132,Z2378,Z2378⟩,⟨Z3199,Z7005,Z3199,Z3199⟩⟩,⟨⟨Z715,Z4754,Z715,Z715⟩,⟨Z1525,Z5562,Z1525,Z1525⟩,⟨(R u49 Z2596 49),Z6448,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3418,Z7144,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3496,(R Z7199 u82 82),(R u1 Z18 1)⟩,⟨(R u79 Z746 79),Z4798,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R Z5600 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2679 100),(R Z6524 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u84 Z181 84),Z3739,(R Z7578 u94 94),(R u84 Z181 84)⟩,⟨(R u87 Z1053 87),Z4940,(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R Z2028 u104 104),(R Z5819 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u40 (R u24 Z2878 24) 40),Z6721,(R u40 (R u24 Z2878 24) 40),(R u40 (R u24 Z2878 24) 40)⟩⟩,⟨⟨(R u1 Z415 1),Z4068,Z7744,(R u1 Z415 1)⟩,⟨Z1285,Z5111,Z1285,Z1285⟩,⟨(R u108 Z2287 108),Z6016,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3071,(R (R Z6906 u82 82) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z600 108),Z4628,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1413,(R Z5367 u96 96),Z1413,Z1413⟩,⟨(R u108 Z2492 108),(R Z6196 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3239 63),(R Z7041 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R Z7237 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z766 15),Z4836,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5647,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2719 49),Z6564,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3795,(R Z7634 u94 94),(R u65 Z238 65)⟩,⟨(R u24 Z1087 24),Z4977,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2089,(R Z5841 u106 106),Z2089,Z2089⟩,⟨(R u113 Z2943 113),(R Z6754 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z472,(R Z4164 u106 106),Z7791,Z472⟩,⟨Z1301,(R Z5146 u96 96),Z1301,Z1301⟩,⟨Z2341,(R Z6059 u94 94),Z2341,Z2341⟩,⟨(R u108 Z3109 108),Z6945,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4674,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1470,Z5405,Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3266 63),Z7101,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R Z7269 u82 82),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4876 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),Z5693,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2775,Z6615,Z2775,Z2775⟩⟩,⟨⟨(R Z295 u102 102),Z3864,Z7675,(R Z295 u102 102)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5032,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2141,Z5859,Z2141,Z2141⟩,⟨Z2986,(R Z6833 u94 94),Z2986,Z2986⟩⟩,⟨⟨(R Z507 u106 106),Z4401,Z7839,(R Z507 u106 106)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5186,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u38 Z2359 38),Z6099,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3154 127),(R Z6986 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z692,Z4733,Z692,Z692⟩,⟨Z1509,(R Z5525 u106 106),Z1509,Z1509⟩,⟨(R u49 Z2549 49),Z6404,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R Z7122 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z141,Z3694,Z7353,Z141⟩,⟨(R u87 Z960 87),Z4894,(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z5736 u96 96) u106 106),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u63 Z2820 63),Z6691,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3996,(R Z7709 u94 94),(R u79 Z344 79)⟩,⟨(R u24 (R (R Z1207 u20 20) u23 23) 24),Z5056,(R u24 (R (R Z1207 u20 20) u23 23) 24),(R u24 (R (R Z1207 u20 20) u23 23) 24)⟩,⟨(R u108 Z2217 108),Z5960,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3016 u106 106),Z6880,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z556 79),Z4492,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1387,(R Z5341 u96 96),Z1387,Z1387⟩,⟨(R (R Z2396 u102 102) u106 106),Z6140,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3208,Z7010,Z3208,Z3208⟩⟩,⟨⟨(R Z721 u94 94),Z4762,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u24 Z1617 24),(R Z5568 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2621 113),Z6472,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,Z7150,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R (R Z7216 u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u79 Z751 79),Z4818,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),(R Z5605 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6532 u94 94),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3758,(R Z7586 u94 94),(R u100 Z185 100)⟩,⟨(R u87 Z1064 87),Z4946,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5825,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z2906 u104 104),Z6729,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4096 u106 106),Z7755,(R u65 Z440 65)⟩,⟨Z1289,(R Z5120 u106 106),Z1289,Z1289⟩,⟨Z2300,Z6024,Z2300,Z2300⟩,⟨Z3093,(R Z6911 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u108 Z604 108),Z4638,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1424,(R Z5371 u96 96),Z1424,Z1424⟩,⟨(R u49 Z2514 49),(R Z6204 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),(R Z7047 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R (R Z7244 u82 82) u94 94),(R u1 Z40 1)⟩,⟨(R u79 Z786 79),Z4844,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R (R Z5656 u96 96) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6572,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3813,(R Z7640 u94 94),(R u38 Z262 38)⟩,⟨(R u24 Z1091 24),Z4987,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2107,(R Z5846 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R Z6763 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z481,Z4180,Z7796,Z481⟩,⟨Z1305,Z5169,Z1305,Z1305⟩,⟨Z2345,Z6067,Z2345,Z2345⟩,⟨(R u108 Z3113 108),Z6970,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z648 79),Z4684,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1494 u94 94) u95 95),Z5411,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u113 Z2536 113),Z6260,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3270 63),(R Z7107 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,(R Z7281 u82 82),(R u1 Z92 1)⟩,⟨(R Z888 u20 20),Z4880,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5704,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨Z2790,Z6623,Z2790,Z2790⟩⟩,⟨⟨(R Z299 u102 102),Z3874,Z7684,(R Z299 u102 102)⟩,⟨(R u87 Z1174 87),(R Z5038 u106 106),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2145,Z5863,Z2145,Z2145⟩,⟨Z2991,(R Z6838 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R Z511 u106 106),Z4420,Z7851,(R Z511 u106 106)⟩,⟨Z1362,Z5191,Z1362,Z1362⟩,⟨(R u38 Z2363 38),Z6108,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3165 127),(R Z6991 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z696,(R Z4740 u96 96),Z696,Z696⟩,⟨Z1513,(R Z5534 u96 96),Z1513,Z1513⟩,⟨(R u113 Z2569 113),Z6416,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3327,(R Z7127 u94 94),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3703,Z7361,(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1006 84),Z4899,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u38 Z1941 38),(R Z5740 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 (R u87 Z2841 87) 127),Z6699,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4008 u96 96),(R Z7721 u94 94),(R u40 Z366 40)⟩,⟨Z1260,(R Z5077 u96 96),Z1260,Z1260⟩,⟨(R u108 Z2224 108),Z5980,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3025 63),Z6886,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z567,Z4512,Z567,Z567⟩,⟨(R Z1392 u95 95),Z5347,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R Z2400 u102 102) u106 106),Z6156,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3215,Z7015,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z727 15),Z4767,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5573,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6488,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3454,Z7162,Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3465,Z7171,(R u1 Z4 1)⟩,⟨(R u15 Z733 15),Z4791,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5581,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R Z6503 u94 94),Z2647,Z2647⟩⟩,⟨⟨(R u100 Z174 100),Z3716,(R Z7436 u94 94),(R u100 Z174 100)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4905,(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u40 Z1978 40),(R Z5748 u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6708,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨(R Z400 u88 88),Z4034,(R Z7730 u94 94),(R Z400 u88 88)⟩,⟨Z1268,Z5084,Z1268,Z1268⟩,⟨(R u108 Z2274 108),Z5992,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3051 127),Z6897,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4540 u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1398,(R Z5352 u96 96),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6167,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3226 u94 94),Z7032,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3551,(R (R Z7227 u82 82) u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z759 15),Z4823,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R Z5634 u106 106),Z1817,Z1817⟩,⟨(R u100 Z2690 100),Z6547,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,Z7611,(R u65 Z221 65)⟩,⟨(R u24 Z1079 24),Z4951,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5833,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6738,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4116,Z7765,(R u65 Z450 65)⟩,⟨Z1294,Z5135,Z1294,Z1294⟩,⟨Z2326,(R Z6035 u82 82),Z2326,Z2326⟩,⟨Z3099,Z6922,Z3099,Z3099⟩⟩,⟨⟨(R u108 Z609 108),(R Z4652 u106 106),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u84 Z1435 84),Z5394,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u113 Z2525 113),(R Z6223 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z7058,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R Z7251 u82 82),(R u65 Z62 65)⟩,⟨(R Z810 u96 96),(R (R Z4852 u96 96) u106 106),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1885,(R Z5662 u96 96),Z1885,Z1885⟩,⟨(R u113 Z2744 113),Z6592,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z276,Z3848,Z7646,Z276⟩,⟨Z1101,(R (R Z5005 u96 96) u106 106),Z1101,Z1101⟩,⟨Z2125,(R Z5851 u106 106),Z2125,Z2125⟩,⟨Z2965,Z6819,Z2965,Z2965⟩⟩,⟨⟨Z488,Z4284,Z7812,Z488⟩,⟨Z1318,(R Z5177 u106 106),Z1318,Z1318⟩,⟨Z2351,Z6080,Z2351,Z2351⟩,⟨Z3124,Z6976,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4710,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1502,Z5416,Z1502,Z1502⟩,⟨(R u49 Z2542 49),Z6291,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3291 127),Z7114,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z7290 u82 82),(R u65 Z118 65)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4886 u106 106),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u38 Z1930 38),(R Z5728 u96 96),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2801,Z6660,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R Z7694 u94 94),(R u79 Z328 79)⟩,⟨(R (R u87 Z1181 87) u95 95),Z5044,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2156,Z5872,Z2156,Z2156⟩,⟨Z3004,Z6847,Z3004,Z3004⟩⟩,⟨⟨(R u79 Z539 79),Z4452,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1369,(R Z5333 u106 106),Z1369,Z1369⟩,⟨(R u38 Z2368 38),(R Z6127 u94 94),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3196,Z6998,Z3196,Z3196⟩⟩,⟨⟨Z708,Z4749,Z708,Z708⟩,⟨Z1518,(R Z5540 u96 96),Z1518,Z1518⟩,⟨(R Z2593 u82 82),Z6440,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3375,Z7135,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R Z7192 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z742 79),Z4795,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5585,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6519 u94 94),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩⟩,⟨⟨Z178,Z3733,(R Z7567 u94 94),Z178⟩,⟨Z1048,Z4918,Z1048,Z1048⟩,⟨Z2019,(R Z5752 u96 96),Z2019,Z2019⟩,⟨(R u40 Z2871 40),Z6716,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4044,Z7739,(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,Z5103,Z1277,Z1277⟩,⟨(R u108 Z2278 108),Z6000,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3062 127),(R Z6901 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z594,(R Z4552 u96 96),Z594,Z594⟩,⟨Z1406,Z5362,Z1406,Z1406⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6188 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3233 63),Z7036,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3559,(R Z7234 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z763 15),(R Z4831 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5639,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2700,Z6559,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z232 65),Z3774,Z7631,(R u65 Z232 65)⟩,⟨Z1083,(R Z4972 u106 106),Z1083,Z1083⟩,⟨Z2083,(R Z5838 u106 106),Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R Z6749 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z463,Z4140,Z7770,Z463⟩,⟨Z1298,(R (R Z5141 u96 96) u106 106),Z1298,Z1298⟩,⟨Z2331,Z6051,Z2331,Z2331⟩,⟨Z3106,Z6940,Z3106,Z3106⟩⟩,⟨⟨Z618,(R Z4664 u106 106),Z618,Z618⟩,⟨Z1452,(R Z5401 u106 106),Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R Z6231 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7095,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R Z7256 u82 82),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4856 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R Z5690 u106 106),Z1911,Z1911⟩,⟨(R u38 Z2767 38),Z6600,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨Z287,Z3860,Z7651,Z287⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5010 u96 96),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2133 u106 106),Z5856,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2979,(R Z6829 u94 94),Z2979,Z2979⟩⟩,⟨⟨Z499,Z4300,Z7816,Z499⟩,⟨(R (R Z1336 u82 82) u94 94),Z5181,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2355,Z6092,Z2355,Z2355⟩,⟨(R u127 Z3151 127),Z6981,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z4724,Z689,Z689⟩,⟨Z1506,Z5518,Z1506,Z1506⟩,⟨(R u49 Z2546 49),Z6319,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),(R Z7118 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R Z7343 u94 94),(R u65 Z129 65)⟩,⟨(R u87 (R u84 Z950 84) 87),Z4890,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨(R u38 Z1934 38),(R (R Z5733 u96 96) u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2805 u102 102),Z6668,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3885,(R Z7702 u94 94),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 Z1202 24),Z5051,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2211 u44 44),Z5955,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3013,Z6873,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z550 79),Z4468,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1376,Z5337,Z1376,Z1376⟩,⟨Z2384,Z6135,Z2384,Z2384⟩,⟨Z3200,Z7006,Z3200,Z3200⟩⟩,⟨⟨(R Z718 u94 94),Z4756,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5563,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z6452 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,Z7146,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3498,(R Z7200 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4813,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R (R Z5601 u96 96) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2680 84),(R Z6527 u94 94),(R u84 Z2680 84),(R u84 Z2680 84)⟩⟩,⟨⟨(R u100 Z182 100),Z3741,(R Z7580 u94 94),(R u100 Z182 100)⟩,⟨Z1057,(R Z4941 u96 96),Z1057,Z1057⟩,⟨Z2029,(R Z5820 u106 106),Z2029,Z2029⟩,⟨(R u40 (R u24 Z2879 24) 40),Z6722,(R u40 (R u24 Z2879 24) 40),(R u40 (R u24 Z2879 24) 40)⟩⟩,⟨⟨(R u1 Z426 1),Z4072,Z7745,(R u1 Z426 1)⟩,⟨Z1286,Z5112,Z1286,Z1286⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6019,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3082,(R Z6907 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u108 Z601 108),Z4632,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1420 u20 20),(R Z5368 u96 96),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u108 Z2493 108),(R Z6199 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R u63 Z3242 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R (R Z7238 u82 82) u94 94),(R u1 Z37 1)⟩,⟨(R u15 Z767 15),Z4837,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1860 100),Z5648,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2724,Z6567,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R Z7635 u94 94),(R u65 Z239 65)⟩,⟨(R u24 Z1088 24),Z4978,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2095,(R Z5842 u106 106),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z6760 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z475,Z4168,Z7792,Z475⟩,⟨Z1302,(R Z5147 u96 96),Z1302,Z1302⟩,⟨Z2342,(R Z6060 u94 94),Z2342,Z2342⟩,⟨Z3110,Z6959,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z645 79),Z4676,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1471,Z5407,Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6248,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3267 63),Z7104,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R Z7270 u82 82),(R u1 Z89 1)⟩,⟨(R Z885 u20 20),Z4877,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1920 u102 102),Z5694,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2781,Z6616,Z2781,Z2781⟩⟩,⟨⟨(R Z296 u102 102),Z3866,Z7676,(R Z296 u102 102)⟩,⟨(R u87 Z1167 87),Z5033,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2142,Z5860,Z2142,Z2142⟩,⟨Z2987,(R Z6835 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R Z508 u106 106),Z4404,Z7841,(R Z508 u106 106)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5187,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2360,Z6100,Z2360,Z2360⟩,⟨(R u127 Z3162 127),(R Z6988 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z693,Z4735,Z693,Z693⟩,⟨Z1510,Z5528,Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6408 u94 94),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z7124 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3696,Z7354,(R Z162 u20 20)⟩,⟨(R u87 Z961 87),Z4895,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R Z5737 u96 96) u106 106),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u127 Z2834 127),Z6692,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4000,(R Z7710 u94 94),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1235,Z5074,Z1235,Z1235⟩,⟨(R u108 Z2218 108),(R Z5963 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3017 u106 106),Z6881,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4496,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1388 u95 95),Z5344,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2397 u106 106),Z6147,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3209,Z7012,Z3209,Z3209⟩⟩,⟨⟨(R Z722 u94 94),Z4764,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u24 Z1621 24),(R Z5569 u106 106),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 Z2622 113),Z6480,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,Z7151,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7223 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R Z4819 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1798 100),(R Z5606 u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u84 Z2686 84),Z6535,(R u84 Z2686 84),(R u84 Z2686 84)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3759,(R Z7587 u94 94),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1074,Z4947,Z1074,Z1074⟩,⟨(R u40 Z2038 40),Z5826,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2907 u88 88),(R Z6731 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z441 65),Z4098,Z7756,(R u65 Z441 65)⟩,⟨Z1290,Z5124,Z1290,Z1290⟩,⟨Z2314,Z6027,Z2314,Z2314⟩,⟨(R Z3094 u44 44),(R Z6913 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z605,Z4640,Z605,Z605⟩,⟨(R u84 Z1428 84),(R Z5372 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2515 49),(R Z6211 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),(R Z7049 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3593,(R (R Z7245 u82 82) u94 94),(R u1 Z41 1)⟩,⟨(R u79 Z788 79),Z4846,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z1873 38),(R Z5657 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2733 113),Z6579,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u38 Z263 38),Z3823,(R Z7641 u94 94),(R u38 Z263 38)⟩,⟨(R u24 Z1092 24),Z4988,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2108,(R Z5847 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z6791,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z483,Z4184,Z7804,Z483⟩,⟨Z1306,(R Z5173 u106 106),Z1306,Z1306⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨(R u108 Z3114 108),(R Z6971 u94 94),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4692,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5412,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u113 Z2537 113),Z6264,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3271 63),Z7108,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z7282 u82 82),(R u1 Z104 1)⟩,⟨Z889,Z4881,Z889,Z889⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5706,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨Z2792,Z6624,Z2792,Z2792⟩⟩,⟨⟨Z300,Z3875,Z7685,Z300⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5039 u106 106),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2146,Z5864,Z2146,Z2146⟩,⟨Z2992,Z6840,Z2992,Z2992⟩⟩,⟨⟨Z512,(R Z4428 u96 96),Z7852,Z512⟩,⟨Z1363,Z5192,Z1363,Z1363⟩,⟨Z2364,Z6112,Z2364,Z2364⟩,⟨(R u127 Z3166 127),Z6992,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z697,Z4743,Z697,Z697⟩,⟨Z1514,(R (R Z5535 u96 96) u106 106),Z1514,Z1514⟩,⟨(R u113 Z2570 113),Z6419,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3351,Z7129,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3704,Z7375,(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1016 84),Z4900,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u38 Z1942 38),(R Z5741 u96 96),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u127 Z2846 127),Z6700,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u40 (R u24 Z369 24) 40),Z4018,(R Z7722 u94 94),(R u40 (R u24 Z369 24) 40)⟩,⟨Z1262,Z5080,Z1262,Z1262⟩,⟨(R u108 Z2225 108),Z5984,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3037 63),Z6889,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z576,(R Z4524 u96 96),Z576,Z576⟩,⟨(R Z1393 u95 95),Z5348,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2401,Z6159,Z2401,Z2401⟩,⟨Z3217,Z7023,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z728 15),Z4785,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5574,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),Z6492,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3456,Z7167,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3467,Z7172,(R u1 Z5 1)⟩,⟨(R u15 Z734 15),(R Z4792 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5582,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6504 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u84 Z175 84),Z3718,(R Z7442 u94 94),(R u84 Z175 84)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4910 u96 96),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨(R u40 Z1983 40),(R Z5749 u96 96),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2859,Z6711,Z2859,Z2859⟩⟩,⟨⟨(R Z401 u104 104),Z4036,(R Z7731 u94 94),(R Z401 u104 104)⟩,⟨Z1271,Z5085,Z1271,Z1271⟩,⟨(R u108 Z2275 108),Z5995,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3056 127),Z6898,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4542 u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,Z5355,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6168,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3227 u94 94),Z7033,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3553,(R Z7228 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z760 15),Z4824,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5635 u106 106),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u84 Z2691 84),Z6548,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u65 Z225 65),Z3765,Z7622,(R u65 Z225 65)⟩,⟨(R u24 Z1080 24),Z4966,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5834,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2912,Z6742,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z4120,Z7766,(R u65 Z452 65)⟩,⟨Z1295,Z5136,Z1295,Z1295⟩,⟨Z2327,(R Z6036 u82 82),Z2327,Z2327⟩,⟨(R u108 Z3100 108),Z6934,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4656 u106 106),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u84 Z1440 84),Z5396,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),(R Z6224 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z7062,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3615,(R Z7253 u82 82),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4853 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1887,Z5683,Z1887,Z1887⟩,⟨(R u113 Z2745 113),Z6595,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z281,Z3849,Z7648,Z281⟩,⟨Z1112,(R Z5006 u96 96),Z1112,Z1112⟩,⟨Z2128,Z5853,Z2128,Z2128⟩,⟨Z2968,Z6825,Z2968,Z2968⟩⟩,⟨⟨Z491,(R Z4288 u106 106),Z7813,Z491⟩,⟨Z1324,Z5178,Z1324,Z1324⟩,⟨Z2352,Z6087,Z2352,Z2352⟩,⟨(R u63 Z3127 63),Z6978,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4712,Z669,Z669⟩,⟨Z1503,Z5417,Z1503,Z1503⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3292 127),Z7115,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R Z7291 u82 82),(R u65 Z126 65)⟩,⟨(R Z941 u20 20),(R Z4887 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u38 Z1931 38),(R Z5729 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2802 u102 102),Z6663,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R Z7695 u94 94),(R u79 Z331 79)⟩,⟨(R u24 Z1196 24),Z5045,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R Z2157 u44 44),(R Z5886 u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3006,Z6860,Z3006,Z3006⟩⟩,⟨⟨(R u79 Z543 79),Z4456,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1370,Z5334,Z1370,Z1370⟩,⟨Z2371,(R Z6128 u94 94),Z2371,Z2371⟩,⟨Z3197,Z6999,Z3197,Z3197⟩⟩,⟨⟨Z710,Z4750,Z710,Z710⟩,⟨Z1519,(R Z5541 u96 96),Z1519,Z1519⟩,⟨Z2594,Z6443,Z2594,Z2594⟩,⟨Z3378,Z7136,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R Z7194 u82 82),(R u1 Z9 1)⟩,⟨(R u79 Z743 79),Z4796,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6520 u94 94),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z179 84),Z3735,Z7576,(R u84 Z179 84)⟩,⟨(R u87 Z1051 87),Z4938,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R Z2024 u104 104),(R Z5817 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u24 Z2872 24),Z6719,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z406,Z4048,Z7740,Z406⟩,⟨Z1282,(R Z5104 u96 96),Z1282,Z1282⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6008,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u127 Z3063 127),(R Z6902 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4621 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1407,(R Z5365 u96 96),Z1407,Z1407⟩,⟨Z2454,(R (R Z6192 u82 82) u94 94),Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R Z7038 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R Z7235 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z764 15),Z4832,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1854 100),Z5640,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2706 49),Z6560,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3793,Z7632,(R u65 Z233 65)⟩,⟨Z1084,Z4975,Z1084,Z1084⟩,⟨Z2084,(R Z5839 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R Z6751 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z469,(R Z4148 u96 96),Z7773,Z469⟩,⟨Z1299,(R Z5144 u96 96),Z1299,Z1299⟩,⟨Z2338,Z6052,Z2338,Z2338⟩,⟨(R u108 Z3107 108),Z6943,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4668 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1457,(R Z5402 u106 106),Z1457,Z1457⟩,⟨(R u113 Z2530 113),(R Z6232 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3264,(R Z7096 u94 94),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R Z7261 u82 82),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4857 u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,(R Z5691 u106 106),Z1912,Z1912⟩,⟨(R u38 Z2769 38),Z6607,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z290,Z3861,Z7663,Z290⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5029 u106 106),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R Z2134 u106 106),Z5857,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2981,(R Z6830 u94 94),Z2981,Z2981⟩⟩,⟨⟨Z502,(R Z4396 u106 106),Z7817,Z502⟩,⟨(R Z1337 u94 94),Z5182,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2356 38),Z6095,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3152 127),(R Z6982 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z4728,Z690,Z690⟩,⟨Z1507,Z5519,Z1507,Z1507⟩,⟨(R u49 Z2547 49),Z6335,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),(R Z7119 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R Z7351 u94 94),(R u65 Z130 65)⟩,⟨(R u84 Z951 84),Z4891,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z5734 u96 96) u106 106),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨Z2806,Z6671,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3976,(R Z7703 u94 94),(R u79 Z341 79)⟩,⟨(R u24 (R (R Z1203 u20 20) u23 23) 24),Z5052,(R u24 (R (R Z1203 u20 20) u23 23) 24),(R u24 (R (R Z1203 u20 20) u23 23) 24)⟩,⟨(R Z2212 u44 44),Z5956,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3014 u106 106),Z6878,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 Z551 79),Z4484,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,Z5338,Z1381,Z1381⟩,⟨Z2390,Z6136,Z2390,Z2390⟩,⟨Z3201,Z7007,Z3201,Z3201⟩⟩,⟨⟨Z719,(R Z4757 u96 96),Z719,Z719⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5564,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z6456,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,Z7148,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3500,(R Z7201 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z4814,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5602 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u100 Z2681 100),(R Z6528 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3746,(R Z7584 u94 94),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1058,Z4944,Z1058,Z1058⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5823,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z2886,Z6727,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z434 65),(R Z4080 u96 96),Z7746,(R u65 Z434 65)⟩,⟨Z1287,Z5113,Z1287,Z1287⟩,⟨(R u108 (R Z2291 u106 106) 108),Z6020,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3086,(R Z6908 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z602,Z4634,Z602,Z602⟩,⟨(R u84 Z1422 84),(R Z5369 u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2504 u104 104),(R Z6200 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3247 63),(R Z7043 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R (R Z7239 u82 82) u94 94),(R u1 Z38 1)⟩,⟨(R u15 Z768 15),(R Z4838 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5650,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2727 113),Z6568,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3800,(R Z7637 u94 94),Z244⟩,⟨(R u24 Z1089 24),(R Z4980 u96 96),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2104,(R Z5843 u106 106),Z2104,Z2104⟩,⟨(R u113 Z2947 113),(R Z6761 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z478,Z4172,Z7793,Z478⟩,⟨Z1303,Z5166,Z1303,Z1303⟩,⟨Z2343,Z6063,Z2343,Z2343⟩,⟨(R u108 Z3111 108),(R Z6960 u94 94),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4678,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,Z5408,Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R Z6252 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3268 63),Z7105,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,(R Z7271 u82 82),(R u1 Z90 1)⟩,⟨(R Z886 u20 20),Z4878,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1922 u102 102),Z5702,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2783,Z6619,Z2783,Z2783⟩⟩,⟨⟨(R Z297 u102 102),Z3868,Z7677,(R Z297 u102 102)⟩,⟨(R u87 Z1168 87),(R Z5036 u106 106),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2143,Z5861,Z2143,Z2143⟩,⟨Z2989,(R Z6836 u94 94),Z2989,Z2989⟩⟩,⟨⟨(R Z509 u106 106),Z4408,Z7842,(R Z509 u106 106)⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨Z2361,(R Z6103 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3163 127),(R Z6989 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z694,Z4737,Z694,Z694⟩,⟨Z1511,Z5529,Z1511,Z1511⟩,⟨(R u49 Z2551 49),Z6411,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R Z7125 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3697,Z7356,(R Z163 u36 36)⟩,⟨(R u84 Z1004 84),Z4897,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5738 u96 96),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u127 Z2837 127),Z6695,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z4004,(R Z7711 u94 94),Z353⟩,⟨Z1236,Z5075,Z1236,Z1236⟩,⟨(R u108 Z2219 108),(R Z5964 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,Z6883,Z3018,Z3018⟩⟩,⟨⟨Z562,Z4500,Z562,Z562⟩,⟨(R Z1389 u95 95),(R Z5345 u106 106),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2398 u102 102),Z6148,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3211,Z7013,Z3211,Z3211⟩⟩,⟨⟨(R Z723 u94 94),Z4765,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1629,(R Z5571 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2624 113),Z6484,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3451,Z7159,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3531,(R Z7224 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4820,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1799 100),(R Z5625 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 Z2687 100),Z6536,(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3760,Z7595,(R u100 (R u84 Z187 84) 100)⟩,⟨Z1076,Z4948,Z1076,Z1076⟩,⟨(R u40 Z2039 40),Z5827,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6735,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z446 65),Z4100,Z7757,(R u65 Z446 65)⟩,⟨Z1291,(R Z5127 u96 96),Z1291,Z1291⟩,⟨Z2317,Z6028,Z2317,Z2317⟩,⟨(R Z3095 u44 44),(R Z6914 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4644,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u84 Z1429 84),(R Z5390 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2516 49),(R Z6212 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),(R Z7050 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R (R Z7246 u82 82) u94 94),(R u1 Z43 1)⟩,⟨(R u79 Z789 79),Z4847,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u38 Z1874 38),(R Z5659 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2738 113),Z6580,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3830,(R Z7642 u94 94),(R u38 Z267 38)⟩,⟨Z1093,Z4989,Z1093,Z1093⟩,⟨Z2109,(R Z5848 u106 106),Z2109,Z2109⟩,⟨(R u113 Z2956 113),(R Z6807 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,Z4188,Z7805,Z484⟩,⟨Z1307,(R Z5174 u106 106),Z1307,Z1307⟩,⟨Z2348,Z6071,Z2348,Z2348⟩,⟨(R u108 Z3116 108),Z6972,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4696,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5413,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u113 Z2538 113),Z6272,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3272 63),Z7109,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R Z7287 u82 82),(R u65 Z115 65)⟩,⟨Z917,(R Z4883 u106 106),Z917,Z917⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5707,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2794,Z6627,Z2794,Z2794⟩⟩,⟨⟨(R u15 Z309 15),Z3876,(R Z7689 u94 94),(R u15 Z309 15)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5040 u106 106),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2153,Z5865,Z2153,Z2153⟩,⟨Z2995,Z6842,Z2995,Z2995⟩⟩,⟨⟨(R u15 Z518 15),Z4440,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,Z5327,Z1364,Z1364⟩,⟨(R u38 Z2365 38),Z6120,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3177,Z6993,Z3177,Z3177⟩⟩,⟨⟨Z702,(R Z4744 u106 106),Z702,Z702⟩,⟨Z1515,(R Z5536 u96 96),Z1515,Z1515⟩,⟨(R u113 Z2572 113),Z6420,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,Z7131,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3706,Z7387,(R (R Z167 u20 20) u36 36)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),Z4901,(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨(R u38 Z1943 38),(R Z5742 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6703,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R u40 (R u24 Z372 24) 40),Z4020,(R Z7727 u94 94),(R u40 (R u24 Z372 24) 40)⟩,⟨Z1264,(R Z5081 u106 106),Z1264,Z1264⟩,⟨Z2235,(R Z5987 u94 94),Z2235,Z2235⟩,⟨(R u127 Z3045 127),(R Z6890 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,(R (R Z4528 u96 96) u106 106),Z579,Z579⟩,⟨Z1394,Z5349,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6160,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,Z7024,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z730 15),Z4786,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5575,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6495 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3458,Z7168,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R Z7190 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z737 15),Z4793,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,Z5583,Z1712,Z1712⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6511 u94 94),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z176 100),Z3719,Z7452,(R u100 Z176 100)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),Z4915,(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2015,(R Z5750 u96 96),Z2015,Z2015⟩,⟨Z2860,Z6713,Z2860,Z2860⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4038,(R Z7732 u94 94),(R (R Z402 u88 88) u104 104)⟩,⟨Z1273,Z5086,Z1273,Z1273⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5996,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3057 127),Z6899,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4544 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1401,(R Z5356 u106 106),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6172 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3228 u94 94),Z7034,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3555,(R Z7230 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z761 15),Z4825,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1848 100),(R Z5636 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 (R u84 Z2692 84) 100),Z6555,(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3767,Z7628,(R u65 Z226 65)⟩,⟨Z1081,(R Z4968 u96 96),Z1081,Z1081⟩,⟨(R u40 Z2050 40),Z5835,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u49 Z2920 49),Z6746,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z4128,Z7767,Z455⟩,⟨Z1296,Z5137,Z1296,Z1296⟩,⟨Z2329,Z6040,Z2329,Z2329⟩,⟨Z3101,(R Z6935 u94 94),Z3101,Z3101⟩⟩,⟨⟨(R u108 Z611 108),(R Z4658 u106 106),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1443 u96 96),(R Z5399 u106 106),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u113 Z2527 113),(R Z6227 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z7067,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,(R Z7254 u82 82),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4854 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1891,(R Z5687 u106 106),Z1891,Z1891⟩,⟨Z2750,Z6596,Z2750,Z2750⟩⟩,⟨⟨Z284,Z3854,Z7649,Z284⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z5008 u96 96),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R Z2130 u106 106),Z5854,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2977,Z6827,Z2977,Z2977⟩⟩,⟨⟨Z496,Z4296,Z7814,Z496⟩,⟨Z1330,Z5179,Z1330,Z1330⟩,⟨(R u38 Z2353 38),Z6088,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3128 63),Z6979,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4716,Z671,Z671⟩,⟨Z1504,(R Z5510 u96 96),Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z6311,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3293 127),Z7116,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R Z7292 u82 82),(R u65 Z127 65)⟩,⟨(R u87 (R u84 Z948 84) 87),(R Z4888 u106 106),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨(R u38 Z1932 38),(R Z5730 u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2803 u102 102),Z6664,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3882,(R Z7696 u94 94),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u24 Z1197 24),Z5046,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2189,Z5890,Z2189,Z2189⟩,⟨Z3009,Z6861,Z3009,Z3009⟩⟩,⟨⟨(R u79 Z544 79),Z4460,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1371,Z5335,Z1371,Z1371⟩,⟨Z2377,Z6131,Z2377,Z2377⟩,⟨Z3198,Z7000,Z3198,Z3198⟩⟩,⟨⟨Z712,Z4752,Z712,Z712⟩,⟨Z1520,(R Z5559 u106 106),Z1520,Z1520⟩,⟨(R u49 Z2595 49),Z6447,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3417,Z7143,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3495,(R Z7196 u82 82),(R u1 Z10 1)⟩,⟨(R u79 Z744 79),Z4797,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),(R Z5587 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2678,(R Z6523 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u100 Z180 100),Z3737,Z7577,(R u100 Z180 100)⟩,⟨(R u87 Z1052 87),Z4939,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R Z2027 u104 104),(R Z5818 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u40 (R u24 Z2875 24) 40),(R Z6720 u94 94),(R u40 (R u24 Z2875 24) 40),(R u40 (R u24 Z2875 24) 40)⟩⟩,⟨⟨(R u1 Z414 1),Z4052,Z7742,(R u1 Z414 1)⟩,⟨Z1283,(R Z5108 u106 106),Z1283,Z1283⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6015,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3068,(R Z6905 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z599,(R Z4624 u106 106),Z599,Z599⟩,⟨Z1410,(R (R Z5366 u96 96) u106 106),Z1410,Z1410⟩,⟨(R Z2477 u44 44),(R Z6195 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3237 63),(R Z7040 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7236 u82 82),Z35⟩,⟨(R u15 Z765 15),Z4835,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5643,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2707 49),Z6563,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3794,(R Z7633 u94 94),(R u65 Z237 65)⟩,⟨Z1086,Z4976,Z1086,Z1086⟩,⟨Z2086,(R Z5840 u106 106),Z2086,Z2086⟩,⟨(R u113 Z2940 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z471,Z4160,Z7774,Z471⟩,⟨Z1300,(R Z5145 u96 96),Z1300,Z1300⟩,⟨Z2339,Z6056,Z2339,Z2339⟩,⟨Z3108,Z6944,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1468,Z5404,Z1468,Z1468⟩,⟨(R u113 Z2531 113),Z6236,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3265 63),Z7097,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3620,(R Z7268 u82 82),(R Z87 u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4858 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5692 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 Z2773 38),Z6608,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z294,Z3863,Z7665,Z294⟩,⟨(R (R Z1127 u82 82) u94 94),Z5030,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2135,Z5858,Z2135,Z2135⟩,⟨Z2984,(R Z6831 u94 94),Z2984,Z2984⟩⟩,⟨⟨Z506,Z4400,Z7838,Z506⟩,⟨(R Z1338 u82 82),Z5183,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u38 Z2357 38),Z6096,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3153 127),(R Z6984 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,Z4732,Z691,Z691⟩,⟨Z1508,(R Z5521 u96 96),Z1508,Z1508⟩,⟨(R u49 Z2548 49),Z6347,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3316 u96 96),(R Z7120 u94 94),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨Z139,Z3692,(R Z7352 u94 94),Z139⟩,⟨(R u84 Z952 84),Z4893,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z5735 u96 96) u106 106),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u63 Z2814 63),Z6672,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3980,(R Z7708 u94 94),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),Z5054,(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨(R Z2214 u44 44),Z5959,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3015 u106 106),Z6879,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4488 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,Z5339,Z1382,Z1382⟩,⟨(R (R Z2395 u102 102) u106 106),Z6139,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3203,Z7008,Z3203,Z3203⟩⟩,⟨⟨(R Z720 u94 94),(R Z4761 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5567 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),Z6460,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,Z7149,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R Z7215 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z750 79),(R Z4815 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),(R Z5604 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u84 Z2682 84),(R Z6531 u94 94),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u84 Z184 84),Z3756,(R Z7585 u94 94),(R u84 Z184 84)⟩,⟨(R u87 Z1063 87),(R Z4945 u106 106),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5824,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2896,Z6728,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z437 65),Z4092,Z7747,(R u65 Z437 65)⟩,⟨Z1288,Z5114,Z1288,Z1288⟩,⟨Z2295,Z6023,Z2295,Z2295⟩,⟨(R Z3092 u44 44),(R Z6909 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z603,Z4636,Z603,Z603⟩,⟨Z1423,(R Z5370 u96 96),Z1423,Z1423⟩,⟨(R u49 Z2509 49),(R Z6203 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3248 127),(R Z7045 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R (R Z7240 u82 82) u94 94),(R u1 Z39 1)⟩,⟨(R u79 Z785 79),(R Z4842 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5651,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2731 113),Z6571,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3805,(R Z7639 u94 94),Z247⟩,⟨(R u24 Z1090 24),(R Z4984 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2105,(R Z5844 u106 106),Z2105,Z2105⟩,⟨(R u113 Z2952 113),(R Z6762 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z480,Z4176,Z7794,Z480⟩,⟨Z1304,Z5168,Z1304,Z1304⟩,⟨Z2344,Z6064,Z2344,Z2344⟩,⟨Z3112,Z6968,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z647 79),Z4680,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z5409,Z1491,Z1491⟩,⟨(R u113 Z2535 113),Z6256,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3269 63),Z7106,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R Z7279 u82 82),(R u1 Z91 1)⟩,⟨(R Z887 u20 20),Z4879,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨Z2788,Z6620,Z2788,Z2788⟩⟩,⟨⟨(R Z298 u102 102),Z3873,Z7683,(R Z298 u102 102)⟩,⟨(R u87 Z1171 87),(R Z5037 u106 106),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2144,Z5862,Z2144,Z2144⟩,⟨Z2990,(R Z6837 u94 94),Z2990,Z2990⟩⟩,⟨⟨(R Z510 u106 106),Z4412,Z7849,(R Z510 u106 106)⟩,⟨Z1343,Z5190,Z1343,Z1343⟩,⟨(R u38 Z2362 38),(R Z6104 u82 82),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3164 127),(R Z6990 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z695,Z4738,Z695,Z695⟩,⟨Z1512,Z5531,Z1512,Z1512⟩,⟨(R u113 Z2568 113),Z6412,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3324,(R Z7126 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3699,Z7360,(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1005 84),Z4898,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5739 u96 96),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u127 Z2840 127),Z6696,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4006 u96 96),(R Z7719 u94 94),(R u24 Z365 24)⟩,⟨Z1259,Z5076,Z1259,Z1259⟩,⟨(R u108 Z2223 108),Z5968,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),(R Z6884 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z565,Z4504,Z565,Z565⟩,⟨(R Z1390 u95 95),Z5346,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6155,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3214,Z7014,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z726 15),Z4766,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5572,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),Z6487,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3452,Z7160,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3546,(R Z7225 u82 82),(R u65 Z25 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4821,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u100 Z1800 100),Z5628,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u84 Z2688 84),Z6539,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z194,Z3762,Z7596,Z194⟩,⟨(R u24 Z1077 24),Z4949,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u40 Z2040 40),Z5828,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6736,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4104,Z7758,(R u65 Z447 65)⟩,⟨Z1292,(R Z5131 u106 106),Z1292,Z1292⟩,⟨Z2318,Z6031,Z2318,Z2318⟩,⟨(R Z3096 u44 44),(R Z6915 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 Z607 108),Z4648,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1430,Z5392,Z1430,Z1430⟩,⟨(R u49 Z2517 49),(R Z6219 u82 82),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3253 127),(R Z7051 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R (R Z7247 u82 82) u94 94),(R u1 Z44 1)⟩,⟨(R u79 Z791 79),Z4848,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z1879 38),(R Z5660 u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2739 113),Z6587,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z268,Z3842,Z7643,Z268⟩,⟨Z1094,(R Z4995 u106 106),Z1094,Z1094⟩,⟨Z2121,(R Z5849 u106 106),Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6817,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z485,Z4260,Z7806,Z485⟩,⟨Z1308,(R Z5175 u106 106),Z1308,Z1308⟩,⟨Z2349,Z6072,Z2349,Z2349⟩,⟨(R u108 Z3117 108),Z6973,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4700,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5414,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u113 Z2540 113),Z6280,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3273 63),Z7110,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R Z7288 u82 82),(R u65 Z116 65)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4884 u106 106),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u40 (R u38 Z1928 38) 40),(R (R Z5725 u96 96) u106 106),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2797,Z6628,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z315 15),Z3878,(R Z7691 u94 94),(R u15 Z315 15)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5042,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2154,Z5869,Z2154,Z2154⟩,⟨Z2998,Z6844,Z2998,Z2998⟩⟩,⟨⟨(R u15 Z519 15),(R Z4444 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,Z5328,Z1366,Z1366⟩,⟨(R u38 Z2366 38),Z6123,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3194,Z6995,Z3194,Z3194⟩⟩,⟨⟨Z704,Z4747,Z704,Z704⟩,⟨Z1516,(R Z5538 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2573 113),Z6428,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z172,Z3707,Z7432,Z172⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),Z4902,(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨(R u38 Z1944 38),(R Z5743 u96 96),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2849 127),Z6704,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z380,(R Z4024 u106 106),(R Z7728 u94 94),Z380⟩,⟨Z1265,Z5082,Z1265,Z1265⟩,⟨Z2241,(R Z5988 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3049 127),Z6891,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,(R Z4530 u96 96),Z586,Z586⟩,⟨Z1395,Z5350,Z1395,Z1395⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6163,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3224,Z7026,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z731 15),Z4787,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5577,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6496 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3460,Z7169,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38113 ok38113)
