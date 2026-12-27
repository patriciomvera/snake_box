import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s28259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 990899682778251324) (lf 57349)) (node (lf 31338833174565) (lf 1080966172666970128) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929432590) (lf 8855446056262632734764) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807751456828358694338600) (lf 107764958674982) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 7822194192156302082076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8929188018558074372242) (lf 16107044928) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8657969257) (lf 122609505861712) (lf 8657969257) (lf 8657969257))) (node (node (lf 5838921751) (lf 1597516) (lf 5838921751) (lf 5838921751)) (node (lf 16711622825) (lf 783718699239850024) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439179) (lf 1135017065582231616) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 936825694213242892) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319067) (lf 85766202163216) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 8265105207707556298792) (lf 47834058006599) (lf 47834058006599)) (node (lf 106390194929471084095537184) (lf 1135043453861691468) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 1044925280483475492) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3539287) (lf 936859786321461322) (lf 1335443)) (node (lf 1044936279962468516) (lf 1008916274136809488) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535523155985) (lf 136351119769646) (lf 44535523155985) (lf 44535523155985)) (node (lf 9150666052579048063144) (lf 1004423675128807474) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 774704907278172292) (lf 119859854393360) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583834157) (lf 138548935098396) (lf 7583834157) (lf 7583834157)) (node (lf 12544308438262711230484) (lf 15033172044) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16577880275) (lf 122610311397468) (lf 16577880275) (lf 16577880275))) (node (node (lf 1515681) (lf 123156241842240) (lf 1515681) (lf 1515681)) (node (lf 7010609527555859234970) (lf 131952670539816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 1080981565829988416) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598973) (lf 107762072354836) (lf 16980598973) (lf 16980598973))) (node (node (lf 4362346525) (lf 1008898681950502928) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489772093634) (lf 8855220876281263800364) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 9150593984532266614870) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 1044926379995103270) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 127556503011416) (lf 13221798021)) (node (lf 8633913991695816810658) (lf 963886874261880848) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62128917192721) (lf 927837185985052718) (lf 62128917192721) (lf 62128917192721)) (node (lf 15772246187) (lf 111063829307466) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973581) (lf 1008913529384468508) (lf 1140973581) (lf 1140973581)) (node (lf 837769598262853778) (lf 9298059818845317169180) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 138553095848026) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 6936741460621285212172) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 123158389325900) (lf 1286173) (lf 1286173)) (node (lf 11658900734477227884572) (lf 963862685005905960) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 68725718556701) (lf 7896161336625625464904) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 8560036937906308562980) (lf 2056439) (lf 2056439))) (node (node (lf 10773096719422698307588) (lf 1116987273641295888) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027399367) (lf 8855256905078282829868) (lf 14027399367) (lf 14027399367)) (node (lf 7852597349) (lf 1044957718492545036) (lf 7852597349) (lf 7852597349)) (node (lf 3309867) (lf 891820490304831538) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1646727) (lf 3277173) (lf 990907374527807570) (lf 1646727)) (node (lf 103915460059277) (lf 6420223628153316507676) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033483997203) (lf 138550679928886) (lf 50033483997203) (lf 50033483997203)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 1134999476013858856) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 94569274638376) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348809) (lf 9150566945342316298294) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955257345633878072) (lf 8560136003903971360780) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 121506840682637) (lf 1080981569252753494) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564847) (lf 981877083783921704) (lf 1564847) (lf 1564847)) (node (lf 1135028616763703452) (lf 1008919572671742028) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658034785) (lf 846766895805202468) (lf 8658034785) (lf 8658034785))) (node (node (lf 88859811084653856798556166) (lf 13422362640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173398212802) (lf 8855337969871575646252) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15638257831) (lf 1044957719029415956) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 990899682509815864) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 936852082492309564) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 116553870213136) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967751) (lf 9298276000423524368428) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789404873) (lf 1004423674323501094) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 107212852920336) (lf 1155085) (lf 1155085)) (node (lf 3154485265) (lf 6862972507520915324956) (lf 3154485265) (lf 3154485265)) (node (lf 51133264076883) (lf 113263120072776) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194321) (lf 115461539430482) (lf 16175194321) (lf 16175194321))) (node (node (lf 1761431) (lf 14631329882) (lf 1761431) (lf 1761431)) (node (lf 33539064487963) (lf 9150368779262130241576) (lf 33539064487963) (lf 33539064487963)) (node (lf 121510733373595) (lf 136347495530560) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250203) (lf 76973599293452) (lf 16846250203) (lf 16846250203))) (node (node (lf 1826977) (lf 1134992876326060048) (lf 1826977) (lf 1826977)) (node (lf 47833655336967) (lf 9298140890235679752232) (lf 47833655336967) (lf 47833655336967)) (node (lf 123709890896033) (lf 8265123242996786741326) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375377) (lf 1044925281288912932) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1044946177378549834) (lf 1409392645)) (node (lf 90068884532267570048622626) (lf 113254932774928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 62128917192783) (lf 9150404811357684154414) (lf 62128917192783) (lf 62128917192783)) (node (lf 9150666052578913616040) (lf 1004417078461595704) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 774704907278172292) (lf 131954482479120) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583637521) (lf 7822257242551085383708) (lf 7583637521) (lf 7583637521)) (node (lf 121510330671253) (lf 116562057658446) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 882786900220477452) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107144219) (lf 927851487487967304) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 819747496258879528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398294557) (lf 1135030259721961536) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153060609606779068) (lf 936830092259754004) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6510092321) (lf 783720896249823248) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 11543248940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876131) (lf 1004384090159480844) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 828755795830571050) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 127556503109736) (lf 4764917767)) (node (lf 1417261) (lf 981902372551442448) (lf 1417261) (lf 1417261)) (node (lf 132506252353737) (lf 8855401021365870575662) (lf 132506252353737) (lf 132506252353737)) (node (lf 16980517093) (lf 122609506746448) (lf 16980517093) (lf 16980517093))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1116978477548535836) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 136355548954736) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781975) (lf 7674647252368028483596) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 138551552344140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100905906333) (lf 1116985074618204200) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709890977949) (lf 8265105225299742343240) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023663) (lf 882798996459175972) (lf 2023663) (lf 2023663))) (node (node (lf 10773348923200854310916) (lf 95661806960656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012101) (lf 900814488306450476) (lf 15638012101) (lf 15638012101)) (node (lf 15638241477) (lf 1004393986301149204) (lf 15638241477) (lf 15638241477)) (node (lf 3162419) (lf 1044942877635706930) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13490266245) (lf 3375481) (lf 13490266245) (lf 13490266245)) (node (lf 11611185293) (lf 7379454319987958022172) (lf 11611185293) (lf 11611185293)) (node (lf 102158438020455122562727954) (lf 116560715481146) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449731119) (lf 1004423676470984774) (lf 7449731119) (lf 7449731119))) (node (node (lf 1220629) (lf 1116987276527599660) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 7379472340983537303592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 1008908577555349562) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186360) (lf 936856484028481548) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121508719730837) (lf 1080983768276009050) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 1134999473396219944) (lf 581699) (lf 581699)) (node (lf 778331) (lf 981901273039798348) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 909834887874822180) (lf 8657838145) (lf 8657838145))) (node (node (lf 100616656707719) (lf 14362001424) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140427) (lf 954857684640301100) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781927) (lf 860288694903832612) (lf 16577781927) (lf 16577781927)) (node (lf 3506497) (lf 8117504242315940200504) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 103361878360124) (lf 1335429)) (node (lf 7046897705) (lf 131948912050192) (lf 7046897705) (lf 7046897705)) (node (lf 8191291231262545068174) (lf 109962840309806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136905372803301) (lf 107764958707754) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 42333143965709) (lf 1597456) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583686697) (lf 102265050841116) (lf 7583686697) (lf 7583686697)) (node (lf 51132995624981) (lf 123158724870216) (lf 51132995624981) (lf 51132995624981)) (node (lf 17248952529) (lf 122609640308818) (lf 17248952529) (lf 17248952529))) (node (node (lf 14429642887) (lf 16913031292) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 11274813480) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 1008919572671742016) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 738671708655091732) (lf 2072701) (lf 2072701))) (node (node (lf 1826971) (lf 819747494782369808) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 9150666016837537234984) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445746397716005126304) (lf 9150666037728258162766) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3227925) (lf 846767995316830246) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3375457) (lf 990906280384888912) (lf 1220741)) (node (lf 96218878664843) (lf 131948912148496) (lf 96218878664843) (lf 96218878664843)) (node (lf 62127843418185) (lf 963865983540789294) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958123) (lf 105015709433912) (lf 1958123) (lf 1958123))) (node (node (lf 5301739535) (lf 13087506460) (lf 5301739535) (lf 5301739535)) (node (lf 11216124825265393434640) (lf 85767007764508) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 117112082825364) (lf 117661971955796) (lf 117112082825364) (lf 117112082825364)) (node (lf 68727329300565) (lf 6789140486433576091660) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12550643867) (lf 1008916280780783688) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 837761894768394280) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555767885) (lf 954873077803089992) (lf 53332555767885) (lf 53332555767885)) (node (lf 1007735) (lf 6567788577942053109796) (lf 1007735) (lf 1007735))) (node (node (lf 303139) (lf 94562295316496) (lf 303139) (lf 303139)) (node (lf 57730333745223) (lf 117659287601196) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892515) (lf 860290892316508172) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 936856486041747498) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3342697) (lf 8117504252211544850506) (lf 1368199)) (node (lf 33538124898341) (lf 1008926169741606928) (lf 33538124898341) (lf 33538124898341)) (node (lf 131956429430990) (lf 12214337590) (lf 131956429430990) (lf 131956429430990)) (node (lf 138554573144292) (lf 13154902104) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 3422773267) (lf 11274838056) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 8265096193911231774748) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553951430) (lf 100060658925622) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 8117396131735627300876) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230805) (lf 1117005970372755534) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135011022429847708) (lf 7896107275837910876200) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 139103322218709) (lf 9150566955237920948296) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958079) (lf 6936777502612443775012) (lf 1958079) (lf 1958079))) (node (node (lf 1026915284316102818) (lf 954858784151683088) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 50033081294923) (lf 981879282807078956) (lf 50033081294923) (lf 50033081294923)) (node (lf 15369543845) (lf 122608701046804) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 882808893406150712) (lf 3424567) (lf 3424567)))) (node (node (node (lf 5033271307) (lf 3187075) (lf 5033271307) (lf 5033271307)) (node (lf 3154468903) (lf 8043537106642709839900) (lf 3154468903) (lf 3154468903)) (node (lf 118211795902611) (lf 138550948364346) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194287) (lf 1004418179181199434) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981046450943836164) (lf 107214061174830) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 66524816023607) (lf 8855211866882985787432) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900407449987481672) (lf 109956263641152) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 140754200363192) (lf 1044942875085570060) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 8117414157133615939732) (lf 1135030264486920288) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 8855364989270316662824) (lf 1630403) (lf 1630403)) (node (lf 1827035) (lf 1008923970718318668) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 107763146326052) (lf 17249018097) (lf 17249018097))) (node (node (lf 127005338427527) (lf 16912449552) (lf 127005338427527) (lf 127005338427527)) (node (lf 1495245659191222346) (lf 1080958476085723180) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 66527500738633) (lf 122608701177892) (lf 66527500738633) (lf 66527500738633)) (node (lf 3211591) (lf 1044936275599753272) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 945864786552963142) (lf 1335431)) (node (lf 15637749927) (lf 927851479636181008) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 117659421818926) (lf 1712209) (lf 1712209)) (node (lf 136905372803241) (lf 107764958773298) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 13086851088) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362444841) (lf 116558702215196) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610133) (lf 13825065036) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 127558314950744) (lf 7852679219) (lf 7852679219))) (node (node (lf 1515671) (lf 954870335869190202) (lf 1515671) (lf 1515671)) (node (lf 138001394393243) (lf 116559507521576) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 1008922871206674496) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227422780) (lf 882808890990231572) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1564815) (lf 927833887449874448) (lf 1564815) (lf 1564815)) (node (lf 118210990497927) (lf 6715398563727063498796) (lf 118210990497927) (lf 118210990497927)) (node (lf 942181) (lf 9150566961834990714964) (lf 942181) (lf 942181)) (node (lf 3391773) (lf 8560181054193896308774) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 990907379896516690) (lf 11074117765)) (node (lf 102816082649227) (lf 1008919572671741968) (lf 102816082649227) (lf 102816082649227)) (node (lf 62127843418129) (lf 900815588086579246) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040943819) (lf 105015977639996) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 927848736091652124) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 1134992876326354972) (lf 102816619585683) (lf 102816619585683)) (node (lf 48934106587207) (lf 138552693194836) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147447) (lf 738667310608580620) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 113262784528460) (lf 12550627467) (lf 12550627467)) (node (lf 35738221912093) (lf 900812289283194920) (lf 35738221912093) (lf 35738221912093)) (node (lf 53332555702301) (lf 1117002666804346952) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105591) (lf 7674593222366639472676) (lf 2105591) (lf 2105591))) (node (node (lf 1351843) (lf 963864884028997648) (lf 1351843) (lf 1351843)) (node (lf 12101532535098593321030) (lf 136350985551916) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1990851) (lf 1004417075508805644) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 8117477213021594533930) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 114356994637904) (lf 11208417415)) (node (lf 4094009357) (lf 1135030259721961488) (lf 4094009357) (lf 4094009357)) (node (lf 50033618231379) (lf 117659958689846) (lf 50033618231379) (lf 50033618231379)) (node (lf 138554170441900) (lf 127556503724136) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 12013707411) (lf 927833893154439208) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 9298167905236374257692) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 9150485880549023481910) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 7305757406889440149516) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88521223348365) (lf 1117009268907638868) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 9298059825442386935848) (lf 516155) (lf 516155)) (node (lf 1135030266232520916) (lf 9150666034429723279432) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658067569) (lf 8117396144929766834212) (lf 8658067569) (lf 8658067569))) (node (node (lf 1368103) (lf 1116988373152940048) (lf 1368103) (lf 1368103)) (node (lf 58829979607051) (lf 900814488574951468) (lf 58829979607051) (lf 58829979607051)) (node (lf 6912794663) (lf 1004418175557320724) (lf 6912794663) (lf 6912794663)) (node (lf 3359035) (lf 891820490707484728) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11476770955) (lf 3416479) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 131403384938639) (lf 131403384938639)) (node (lf 120410953375891) (lf 14227767360) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 1044957722653294666) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 1335360) (lf 10537312389) (lf 10537312389)) (node (lf 1405189058732695592) (lf 6715398561528040243240) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 50033349713947) (lf 981894675969933376) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615675) (lf 7748524300655548481548) (lf 8389615675) (lf 8389615675))) (node (node (lf 270351) (lf 756690501989793808) (lf 270351) (lf 270351)) (node (lf 954873085387358340) (lf 8855392010868080934952) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 53332555800657) (lf 1135026961187029068) (lf 53332555800657) (lf 53332555800657)) (node (lf 3162371) (lf 8560226089090658467876) (lf 3162371) (lf 3162371))) (node (node (lf 8486322021408760414342) (lf 1116992771199516688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197556295) (lf 8855364991469339918380) (lf 61028197556295) (lf 61028197556295)) (node (lf 66527500509225) (lf 1044940127917113380) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162443) (lf 909834889485434940) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 1044942878306795580) (lf 155653)) (node (lf 57727112241189) (lf 109955995140112) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300615) (lf 9150593961442522431532) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807751488355205487591464) (lf 122608701194278) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624369291) (lf 3383707) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 8264916049926136627228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206032956583854226) (lf 16643981376) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7584161873) (lf 1004423677142073424) (lf 7584161873) (lf 7584161873))) (node (node (lf 1237139) (lf 13826023502) (lf 1237139) (lf 1237139)) (node (lf 136351858475176) (lf 7822203205952626606120) (lf 136351858475176) (lf 136351858475176)) (node (lf 138003542139091) (lf 113254932774976) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 8560226075896518934540) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319063) (lf 900805692213133328) (lf 1319063) (lf 1319063)) (node (lf 56630151028807) (lf 9150548923247225389096) (lf 56630151028807) (lf 56630151028807)) (node (lf 106390194929471084095471648) (lf 8265096221399022469198) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3244301) (lf 90167738826788) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3211609) (lf 945866985576218698) (lf 1597587)) (node (lf 1400875) (lf 1080973869248479248) (lf 1400875) (lf 1400875)) (node (lf 53331750412361) (lf 138550143057966) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855486620552901755048) (lf 860290895269298232) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 85771370446980) (lf 123156241842192) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583670289) (lf 819740898383806492) (lf 7583670289) (lf 7583670289)) (node (lf 121510330785989) (lf 16107044940) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880243) (lf 127556167565416) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165808402580) (lf 131952334995520) (lf 101165808402580) (lf 101165808402580)) (node (lf 9224227824150620029098) (lf 136350717116456) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 1117010363385823296) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050845) (lf 990899680093896724) (lf 17249050845) (lf 17249050845))) (node (node (lf 6509830173) (lf 1080956277062172688) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 9150368781461153497132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925349) (lf 9298167939321234718810) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 8560280133385698639910) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617368583) (lf 3228003) (lf 13154287704) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 1008922871206674448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573321) (lf 1008901980485681198) (lf 123709085573321) (lf 123709085573321)) (node (lf 16980517099) (lf 122609104093258) (lf 16980517099) (lf 16980517099))) (node (node (lf 2214731789) (lf 1080953531236483100) (lf 2214731789) (lf 2214731789)) (node (lf 1089973376620322978) (lf 954848888547278876) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 65426781003847) (lf 131956428636256) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 882798994848563212) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 131952334995532) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399599773) (lf 981877083783823400) (lf 103916399599773) (lf 103916399599773)) (node (lf 68725718491165) (lf 8265096218100487585864) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056431) (lf 747687705881919524) (lf 2056431) (lf 2056431))) (node (node (lf 10773348923201055662114) (lf 1135001672419213328) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 15638012103) (lf 837764092986343468) (lf 15638012103) (lf 15638012103)) (node (lf 7047258149) (lf 122604942688268) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 936856486578618418) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13490266247) (lf 3309941) (lf 120954064437336) (lf 13490266247)) (node (lf 12684992683) (lf 92369446043676) (lf 12684992683) (lf 12684992683)) (node (lf 63227623530515) (lf 12482773050) (lf 63227623530515) (lf 63227623530515)) (node (lf 7584210991) (lf 1004417079401119814) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 11543273516) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 6715389554328785485864) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769431) (lf 900822184887844922) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456441) (lf 846753703544717324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121508719763613) (lf 1117010368419266646) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362575929) (lf 1008898681950797864) (lf 4362575929) (lf 4362575929)) (node (lf 1135030266232471708) (lf 1080977167783411788) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034753) (lf 8560136017098110894116) (lf 8658034753) (lf 8658034753))) (node (node (lf 100617059377319) (lf 622608) (lf 100617059377319) (lf 100617059377319)) (node (lf 981897982089117834) (lf 9150485875051465343020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911047) (lf 122605479559188) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 1044942878038360120) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 8117504244514963456060) (lf 1106053)) (node (lf 3825541157) (lf 117653516058640) (lf 3825541157) (lf 3825541157)) (node (lf 114912858267791) (lf 100067235512366) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789404841) (lf 105014501474342) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42332338626571) (lf 92369915805712) (lf 42332338626571) (lf 42332338626571)) (node (lf 7583686701) (lf 783712101364776988) (lf 7583686701) (lf 7583686701)) (node (lf 64327403610195) (lf 116561655005256) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074449) (lf 122609640079442) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12282159251) (lf 15033983072) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 9297942731852075089960) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139035) (lf 138546787221568) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846250171) (lf 6125057704176870785044) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269911) (lf 774711497837576208) (lf 1269911) (lf 1269911)) (node (lf 56629748359175) (lf 8855446054063609479208) (lf 56629748359175) (lf 56629748359175)) (node (lf 1153045214564942032) (lf 9150566958536455831630) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457297) (lf 8560090982201348735014) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 111063828693066) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 116553870311440) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412305) (lf 900815587818078254) (lf 53331750412305) (lf 53331750412305)) (node (lf 1925227) (lf 105015709204536) (lf 1925227) (lf 1925227))) (node (node (lf 94568470126724) (lf 136352529055760) (lf 94568470126724) (lf 94568470126724)) (node (lf 7583834129) (lf 8264979100320919928860) (lf 7583834129) (lf 7583834129)) (node (lf 120960574963908) (lf 123159127523406) (lf 120960574963908) (lf 120960574963908)) (node (lf 1126035163082014898) (lf 7674512144379207122956) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 6107389979) (lf 954873085252239432) (lf 6107389979) (lf 6107389979)) (node (lf 1548349) (lf 8855256902879259574312) (lf 1548349) (lf 1548349)) (node (lf 68725718605901) (lf 1117024657037197376) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056891) (lf 990873288056700948) (lf 1056891) (lf 1056891))) (node (node (lf 1319069) (lf 11543085072) (lf 1319069) (lf 1319069)) (node (lf 1646665) (lf 109962706092076) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 860277698176778252) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 882808892466626602) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 936857580050448454) (lf 4765048839)) (node (lf 3020251173) (lf 1008923970718318608) (lf 3020251173) (lf 3020251173)) (node (lf 1080987069898670280) (lf 8855446057362144362542) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175112365) (lf 115461875818578) (lf 16175112365) (lf 16175112365))) (node (node (lf 1812111379) (lf 783718705078321192) (lf 1812111379) (lf 1812111379)) (node (lf 1499191) (lf 1134992876326453276) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 138555109113976) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 6936804511016068513804) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 954876383787122766) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916332482716) (lf 1134999473396121640) (lf 103916332482716) (lf 103916332482716)) (node (lf 139103053766869) (lf 9150548940839411433544) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 7674611236765148987428) (lf 2023647) (lf 2023647))) (node (node (lf 95119098552453) (lf 900815587817930768) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638077641) (lf 94563100786732) (lf 15638077641) (lf 15638077641)) (node (lf 15638241445) (lf 1004396185324437524) (lf 15638241445) (lf 15638241445)) (node (lf 3227955) (lf 107764085850162) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1646761) (lf 3424633) (lf 1646761) (lf 1646761)) (node (lf 12684992653) (lf 756690504405811228) (lf 12684992653) (lf 12684992653)) (node (lf 102158438020456222074355730) (lf 123157785346106) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194347) (lf 1044957722384859206) (lf 16175194347) (lf 16175194347))) (node (node (lf 1243008891726479364) (lf 1116999921515298860) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653868811560468630) (lf 774711499985092648) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1116994970222854202) (lf 66526426865737) (lf 66526426865737)) (node (lf 140754200477880) (lf 945863683283238924) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 121508719730829) (lf 1117012567442522202) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 7822347321140702724136) (lf 614467) (lf 614467)) (node (lf 778327) (lf 1008922871206674508) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 936856485639094308) (lf 17249050873) (lf 17249050873))) (node (node (lf 127005875314855) (lf 15033171984) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535388921869) (lf 963864884029259820) (lf 44535388921869) (lf 44535388921869)) (node (lf 15503777959) (lf 860290893927120932) (lf 15503777959) (lf 15503777959)) (node (lf 3522881) (lf 8560226100085774745656) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3277139) (lf 1044938475428446268) (lf 1597573)) (node (lf 11342766245) (lf 136347495432208) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297806) (lf 11677564974) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 136904835899593) (lf 122608701227050) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42334217707533) (lf 10939269136) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362461201) (lf 10469507100) (lf 4362461201) (lf 4362461201)) (node (lf 64327135158293) (lf 131954818023496) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153054011731804368) (lf 120959097602136) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429905047) (lf 107214598144054) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 109962437656616) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 1080977167783411776) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 8560027921910960783380) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1237135) (lf 92363272028176) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 9298239969427482083368) (lf 127007486189767) (lf 127007486189767)) (node (lf 1153045214564843680) (lf 8265105231896812109908) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3277077) (lf 936856485773312038) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3408225) (lf 1044949475913433168) (lf 1351813)) (node (lf 129204361732267) (lf 136347495530512) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388905489) (lf 1008901980485582894) (lf 44535388905489) (lf 44535388905489)) (node (lf 2056427) (lf 122607895478328) (lf 2056427) (lf 2056427))) (node (node (lf 5301985295) (lf 878304192388087836) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 954848888547180572) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 123159530176596) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724918087124272316500) (lf 6936714439023520940044) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14698127515) (lf 1080973872671359048) (lf 14698127515) (lf 14698127515)) (node (lf 33539064438813) (lf 7896044225443127574568) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057749) (lf 963880277192048712) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007679) (lf 6789149506826970382372) (lf 1007679) (lf 1007679))) (node (node (lf 319523) (lf 900814488306286608) (lf 319523) (lf 319523)) (node (lf 57730333810761) (lf 119858310889516) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990891) (lf 107764958461964) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 107763548749866) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1630343) (lf 3285391) (lf 945870276863344720) (lf 1630343)) (node (lf 24741897609229) (lf 1080983764853276688) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898670280) (lf 109963377180726) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1135039063198040236) (lf 13154115672) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 5570453523) (lf 92369916002344) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407757334) (lf 9298113862040845713436) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 999917328870719638) (lf 1080963973643763766) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077785) (lf 8560117989505461846028) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 103914386186381) (lf 963886881576763476) (lf 103914386186381) (lf 103914386186381)) (node (lf 138551150084252) (lf 8265042157312772997160) (lf 138551150084252) (lf 138551150084252)) (node (lf 123709890928797) (lf 8855446071655795523656) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445859000902036996286) (lf 6936804524210208047140) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8412490009117514285188) (lf 963865983540641808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 58829174317131) (lf 1008900880973955116) (lf 58829174317131) (lf 58829174317131)) (node (lf 1892455) (lf 1004411578487455764) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 846777890921480248) (lf 3522871) (lf 3522871)))) (node (node (node (lf 5033517067) (lf 3219847) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 8264898035527627112476) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605361361107) (lf 13422362688) (lf 133605361361107) (lf 133605361361107)) (node (lf 16040943823) (lf 111063492919370) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243039678521843716) (lf 107214061273134) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 66524279136297) (lf 9150359772062875484200) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 927851479636181056) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 107761535713292) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 1117024659922944112) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 7896161319033439420456) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 1117010363385823308) (lf 1827031) (lf 1827031)) (node (lf 17249018081) (lf 891802892078989348) (lf 17249018081) (lf 17249018081))) (node (node (lf 6715398561535624495238) (lf 100059853537296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1495245659191222284) (lf 1116987273641558060) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 66528037642313) (lf 105014367027236) (lf 66528037642313) (lf 66528037642313)) (node (lf 3424585) (lf 8560280143281303289912) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1204363) (lf 3359063) (lf 108864805208134) (lf 1204363)) (node (lf 12416524453) (lf 954873077803057168) (lf 12416524453) (lf 12416524453)) (node (lf 44535523156041) (lf 119858445107246) (lf 44535523156041) (lf 44535523156041)) (node (lf 132506789159081) (lf 122608701292594) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81000834017453136196747268) (lf 113260637044752) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3020234769) (lf 123155772080156) (lf 3020234769) (lf 3020234769)) (node (lf 64327672045589) (lf 14227767372) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986896979) (lf 12818743384) (lf 7986896979) (lf 7986896979))) (node (node (lf 1319061) (lf 1008913531397734458) (lf 1319061) (lf 1319061)) (node (lf 102816351084699) (lf 117659019165736) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 1080980466318344256) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675216444) (lf 846758099712180244) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1826959) (lf 954855485616750608) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 783720897457799212) (lf 127008023109831) (lf 127008023109831)) (node (lf 876647) (lf 9150593983432754987092) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 936839987864404006) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 1044950575425060946) (lf 13221601413)) (node (lf 129205167055019) (lf 1080977167783411728) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192777) (lf 7822320302841473335342) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943787) (lf 1004423675799896124) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 954870333855924252) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 900805692481929244) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426915254355) (lf 123159664394326) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986667575) (lf 8560027917512914272268) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111115) (lf 116561319460940) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311917) (lf 92364077531176) (lf 68723839311917) (lf 68723839311917)) (node (lf 68725987057693) (lf 8043708267617806041160) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 7748380198661611896868) (lf 2105583) (lf 2105583))) (node (node (lf 1368227) (lf 981879282806915088) (lf 1368227) (lf 1368227)) (node (lf 1477237858288402505) (lf 138550008840236) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 1990819) (lf 105012756414476) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 936842186887659562) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 8560280156475442823248) (lf 13355901063)) (node (lf 103915460059301) (lf 1117024657037197328) (lf 103915460059301) (lf 103915460059301)) (node (lf 63227757764691) (lf 123157516910646) (lf 63227757764691) (lf 63227757764691)) (node (lf 138554573095084) (lf 127558315704424) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 14161191059) (lf 954870334661230632) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 9150666010240467468316) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348821) (lf 1008906378532192310) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 7453331359479384997900) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 103914654638229) (lf 1135023667417153620) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 927833887450169384) (lf 516151) (lf 516151)) (node (lf 1008927827197329564) (lf 9298276015816687157320) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067553) (lf 8560118002699601379364) (lf 8658067553) (lf 8658067553))) (node (node (lf 30239724216359) (lf 12214255632) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 7600959372857044434988) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040927463) (lf 105013293285396) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 936856486981271608) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13624254603) (lf 3441021) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 94568469331996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 133605092909203) (lf 14362001472) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 122609103437898) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295474325) (lf 1597504) (lf 14295474325) (lf 14295474325)) (node (lf 12416639145) (lf 6862972514117985091624) (lf 12416639145) (lf 12416639145)) (node (lf 104576584825608357357961242) (lf 1008916274136809536) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 891789697939456012) (lf 8255135803) (lf 8255135803))) (node (node (lf 221207) (lf 774704900767711248) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 9150539916047970631720) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 70925010313305) (lf 1080987063388209228) (lf 70925010313305) (lf 70925010313305)) (node (lf 3187075) (lf 936838890231824420) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 102258876825616) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 8265105209906579554348) (lf 43435743043599) (lf 43435743043599)) (node (lf 108807751488355205487820872) (lf 1044957720103157796) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260747) (lf 936856487249707068) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3408207) (lf 107764756938812) (lf 286725)) (node (lf 3825541159) (lf 5100797968) (lf 3825541159) (lf 3825541159)) (node (lf 131405666967755) (lf 9298167914032467279916) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807751488355205353373736) (lf 105014501244966) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 3154485289) (lf 9150359765465805717532) (lf 3154485289) (lf 3154485289)) (node (lf 8929206034056095482002) (lf 16912449600) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323209296) (lf 1044957723055947856) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1237127) (lf 14228676692) (lf 1237127) (lf 1237127)) (node (lf 1531963) (lf 8264925063722461151272) (lf 1531963) (lf 1531963)) (node (lf 121510733439131) (lf 117653516156992) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315739) (lf 936825696092291084) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319055) (lf 1080949679992307728) (lf 1319055) (lf 1319055)) (node (lf 43435608825863) (lf 9298122875837170237480) (lf 43435608825863) (lf 43435608825863)) (node (lf 106390194929471083827036192) (lf 8265105228598277226574) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3260685) (lf 8560280132286187012132) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 111063828463690) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 1117002666804314128) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843434569) (lf 6863008546213539004462) (lf 62127843434569) (lf 62127843434569)) (node (lf 9150634525732254580904) (lf 107764958822456) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 94567463469188) (lf 123158389325840) (lf 94567463469188) (lf 94567463469188)) (node (lf 4362412049) (lf 819740899189112860) (lf 4362412049) (lf 4362412049)) (node (lf 121510330785941) (lf 16643981388) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315731) (lf 127558315049064) (lf 16846315731) (lf 16846315731))) (node (node (lf 1269787) (lf 131954482479168) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029082) (lf 138549740404776) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398294605) (lf 1080987063388209216) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249050813) (lf 1044942875622440980) (lf 17249050813) (lf 17249050813))) (node (node (lf 4362346513) (lf 1116985074618007568) (lf 4362346513) (lf 4362346513)) (node (lf 8486430125394151096454) (lf 100067101294636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 14966882367) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 1044926380800540710) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 1044956072983199836) (lf 4764852231)) (node (lf 8633913990596238000266) (lf 1080980466318344208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595529) (lf 8265069182209072152622) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175161517) (lf 114362363281471) (lf 16175161517) (lf 16175161517))) (node (node (lf 5435957261) (lf 1080971123422527516) (lf 5435957261) (lf 5435957261)) (node (lf 1089971177395601554) (lf 981870486714155036) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 47834326425623) (lf 136354475212896) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 7674611223571009454092) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 131954482479180) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 1008898681950699560) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890978005) (lf 9150539933640156676168) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056415) (lf 6789167521225479897124) (lf 2056415) (lf 2056415))) (node (node (lf 88255274378863047984037892) (lf 11677319184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035269) (lf 7822257251347178405932) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1004392886789505044) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 945863685833375794) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1384581) (lf 3342709) (lf 1384581) (lf 1384581)) (node (lf 11611234445) (lf 6715371533333206204444) (lf 11611234445) (lf 11611234445)) (node (lf 63228026216531) (lf 109963645616186) (lf 63228026216531) (lf 63228026216531)) (node (lf 7449960527) (lf 108864469663814) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161436819) (lf 13087637548) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 6862963506918730334248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 102259682181178) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 891820487754694668) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914386137229) (lf 1135024766928781398) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 1080956277062467624) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1826911) (lf 1117005965339246668) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 846766897684250660) (lf 8657969249) (lf 8657969249))) (node (node (lf 96218610196615) (lf 13825064976) (lf 96218610196615) (lf 96218610196615)) (node (lf 1053955576127045770) (lf 9298059827641410191404) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911015) (lf 860278799299035172) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 107764488503352) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 990895278289256508) (lf 1138821)) (node (lf 7046766629) (lf 119852807749648) (lf 7046766629) (lf 7046766629)) (node (lf 113813078204559) (lf 102266258800686) (lf 113813078204559) (lf 113813078204559)) (node (lf 136904835915977) (lf 122606687518758) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42332338626565) (lf 107214061027344) (lf 42332338626565) (lf 42332338626565)) (node (lf 4362461225) (lf 8855220867485170778140) (lf 4362461225) (lf 4362461225)) (node (lf 48933972369429) (lf 117661166649416) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248952553) (lf 1004423677276291154) (lf 17248952553) (lf 17248952553))) (node (node (lf 14429642899) (lf 16644333688) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 100066832859176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 120410684874907) (lf 954876376337989696) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846119099) (lf 6936714443421567451156) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269903) (lf 783718697226534928) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 9150593959243499175976) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714698912) (lf 8855446074954330406990) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490065) (lf 8560118003799113007142) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 945870284111102032) (lf 2483200005)) (node (lf 90068884532266470469812234) (lf 117653516156944) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62127843434513) (lf 95662612414510) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449960491) (lf 122607895248952) (lf 7449960491) (lf 7449960491))) (node (node (lf 1171471) (lf 756694358065217564) (lf 1171471) (lf 1171471)) (node (lf 11215908652483279650832) (lf 9150422815860589019164) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 990909030104334484) (lf 131955220676686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727597867109) (lf 6272631652368769122316) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537361555) (lf 963880284506996808) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 837761893963087912) (lf 35738222026797) (lf 35738222026797)) (node (lf 51133398229021) (lf 1135043453861691456) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056887) (lf 1044916484390453268) (lf 1056887) (lf 1056887))) (node (node (lf 15100813469) (lf 819749693805658128) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852103) (lf 11543347244) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 860280996711710732) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 846770194340085802) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3260777) (lf 8117504250012521594950) (lf 1171591)) (node (lf 4094009387) (lf 1080981565829988368) (lf 4094009387) (lf 4094009387)) (node (lf 123159329751240) (lf 9150593962542034059310) (lf 123159329751240) (lf 123159329751240)) (node (lf 16980517037) (lf 122609640964178) (lf 16980517037) (lf 16980517037))) (node (node (lf 3422724115) (lf 11274616867) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 9150512887853136592924) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 837769591349788726) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 7674674273965792755724) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 1008919577168183374) (lf 86322065875085) (lf 86322065875085)) (node (lf 138551150198956) (lf 900812289551695912) (lf 138551150198956) (lf 138551150198956)) (node (lf 121510733455517) (lf 9298122893429356281928) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 765702102512386084) (lf 2023615) (lf 2023615))) (node (node (lf 125905692598437) (lf 95662612267024) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747652) (lf 927836086473326636) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1876165) (lf 1004400583371014164) (lf 1876165) (lf 1876165)) (node (lf 3277107) (lf 8117477217419641045042) (lf 3277107) (lf 3277107)))) (node (node (node (lf 109962438164612) (lf 3449251) (lf 109962438164612) (lf 109962438164612)) (node (lf 846771849111306380) (lf 7822176177757792567324) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120410953392339) (lf 131953878499386) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194343) (lf 122608835002438) (lf 16175194343) (lf 16175194343))) (node (node (lf 1243039678521843730) (lf 11678277678) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 1515577) (lf 7600833269868454576168) (lf 1515577) (lf 1515577)) (node (lf 66526963769417) (lf 1116994970222952506) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905708339384) (lf 107761535483916) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 6936696433977169445004) (lf 1080987066810892384) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 7896134297435675148328) (lf 680003) (lf 680003)) (node (lf 778319) (lf 1117009263874179148) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 107763146096676) (lf 17249050865) (lf 17249050865))) (node (node (lf 100617059360903) (lf 16107044880) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 981879282807177260) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870068535266164902) (lf 1004406082002976804) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3547567) (lf 936849885348102200) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3293523) (lf 909835989533933638) (lf 1138823)) (node (lf 12416524455) (lf 138546787123216) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092566125265038) (lf 113261375242286) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 136904835899561) (lf 105014769680426) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 42334217805837) (lf 13086752784) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583834159) (lf 109961632350236) (lf 7583834159) (lf 7583834159)) (node (lf 64327672078421) (lf 136352864600136) (lf 64327672078421) (lf 64327672078421)) (node (lf 1990771) (lf 122610311200856) (lf 1990771) (lf 1990771))) (node (node (lf 1237141) (lf 1080963977066709046) (lf 1237141) (lf 1237141)) (node (lf 103916399583387) (lf 11274911784) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 963886874261880896) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 8560036929110215540756) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1564823) (lf 900812289282998288) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 9298275998224501112872) (lf 113812943986823) (lf 113812943986823)) (node (lf 843877) (lf 9150548947436481200212) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 107763280314406) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3440993) (lf 114362363576400) (lf 1613957)) (node (lf 102815948431499) (lf 963883575726948368) (lf 102815948431499) (lf 102815948431499)) (node (lf 62128917192781) (lf 1080959575597252654) (lf 62128917192781) (lf 62128917192781)) (node (lf 1925323) (lf 107764958855228) (lf 1925323) (lf 1925323))) (node (node (lf 11745222795) (lf 900827138327379996) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 1008892084880932892) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 120960574849172) (lf 131955623329876) (lf 120960574849172) (lf 120960574849172)) (node (lf 13724936101522781798484) (lf 882795696313630732) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12550627475) (lf 1117002671837872200) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860077) (lf 8264979106917989695528) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555767837) (lf 1008916274136842312) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138689183988937637950) (lf 882796797435887652) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 352291) (lf 94563100622864) (lf 352291) (lf 352291)) (node (lf 1477229061658452038) (lf 123156845821996) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1925315) (lf 891789696731439116) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1044942877098836010) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 990906273405534288) (lf 11208351879)) (node (lf 4094009381) (lf 1080987063388209168) (lf 4094009381) (lf 4094009381)) (node (lf 131956429430984) (lf 12214435894) (lf 131956429430984) (lf 131956429430984)) (node (lf 131957100675244) (lf 14966882392) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 10134659219) (lf 92369916100648) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 8265123215508996046876) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951382) (lf 900819986133090358) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 828739305035202572) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230797) (lf 981901280086278228) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 8855337967672552390696) (lf 1564735) (lf 1564735)) (node (lf 139103322218653) (lf 9150593976835685220424) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105473) (lf 7674674287159932289060) (lf 2105473) (lf 2105473))) (node (node (lf 1026913085091496068) (lf 1008901980485435408) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 58829979623499) (lf 1080958476085624876) (lf 58829979623499) (lf 58829979623499)) (node (lf 7047274567) (lf 1004413777510744084) (lf 7047274567) (lf 7047274567)) (node (lf 3211577) (lf 8560136028093227171896) (lf 3211577) (lf 3211577)))) (node (node (node (lf 9597722763) (lf 3375485) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 8855193845887406506012) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410819158163) (lf 622656) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943791) (lf 122609103208522) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537312403) (lf 1080971124630487086) (lf 10537312403) (lf 10537312403)) (node (lf 66524816023593) (lf 9297933724652820332584) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626206978123) (lf 954873077803057216) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615723) (lf 7453376395475658784780) (lf 8389615723) (lf 8389615723))) (node (node (lf 8117414155484147122316) (lf 1135039058432458864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 8043735271623384268840) (lf 1728707) (lf 1728707)) (node (lf 1827023) (lf 1008926169741606988) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 8560181053094384680996) (lf 17248952545) (lf 17248952545))) (node (node (lf 8486322024707362447522) (lf 900819985864507408) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535523139655) (lf 1135001672419475500) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528037642281) (lf 122606553071652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457353) (lf 990893080876646456) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 1044943978355294278) (lf 1335435)) (node (lf 15637749925) (lf 963880277192015888) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412365) (lf 123156980039726) (lf 53331750412365) (lf 53331750412365)) (node (lf 136904835670185) (lf 1004417078058942514) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95118293049483) (lf 113262784528400) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583670313) (lf 131951865233436) (lf 7583670313) (lf 7583670313)) (node (lf 12544200349672429731860) (lf 14362001484) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 8255332435) (lf 14966227032) (lf 8255332435) (lf 8255332435))) (node (node (lf 12416458901) (lf 1080966176089964602) (lf 12416458901) (lf 12416458901)) (node (lf 138001260109995) (lf 119858042454056) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 1117009263874179136) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020102025498824769596) (lf 936856484565352468) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8191210140627507527822) (lf 963862685005709328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 7379481350381815316524) (lf 127007486173319) (lf 127007486173319)) (node (lf 942187) (lf 9298167936022699835476) (lf 942187) (lf 942187)) (node (lf 3522845) (lf 8560226090190170095654) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 115461875204178) (lf 11074183301)) (node (lf 129205167022219) (lf 1117005965339246608) (lf 129205167022219) (lf 129205167022219)) (node (lf 53331750363153) (lf 7896107279136445759534) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846250187) (lf 108864806051910) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 963877533110681628) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 8265042150715703230492) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106587159) (lf 123159932829786) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130803) (lf 738667312487628812) (lf 16712130803) (lf 16712130803))) (node (node (lf 14698373275) (lf 117660831105100) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 927833887450071080) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725718556749) (lf 8265069196502723313736) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105567) (lf 747687704002871332) (lf 2105567) (lf 2105567))) (node (node (lf 1400995) (lf 1008900880973791248) (lf 1400995) (lf 1400995)) (node (lf 114912455614661) (lf 819749694476828716) (lf 114912455614661) (lf 114912455614661)) (node (lf 8929278100447367282850) (lf 122604942458892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 1044928579018358826) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 1044949470544724048) (lf 13356032135)) (node (lf 95119232770189) (lf 1135039055815114768) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834460741651) (lf 131953610063926) (lf 47834460741651) (lf 47834460741651)) (node (lf 1957999) (lf 13154902132) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1008913530189774888) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 9298275991627431346204) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 1116992771199696950) (lf 48934106603593) (lf 48934106603593)) (node (lf 113643491687329514818043960) (lf 7674692288364302270476) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506840682645) (lf 981902379597906006) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564859) (lf 954855485617045544) (lf 1564859) (lf 1564859)) (node (lf 9298167940976811344028) (lf 954876376337989708) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067521) (lf 882808892063973412) (lf 8658067521) (lf 8658067521))) (node (node (lf 30239724199943) (lf 12482723856) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 7896107278036934131756) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577798375) (lf 122605479329812) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 945863686236028984) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11476787339) (lf 3506557) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 774704902110019612) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056162730178) (lf 14630469696) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8855513644349823500462) (lf 1004418179583852624) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14295408773) (lf 13423370312) (lf 14295408773) (lf 14295408773)) (node (lf 136901614297257) (lf 783718698434543656) (lf 136901614297257) (lf 136901614297257)) (node (lf 104576584825608357357895706) (lf 1080973869248479296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599027) (lf 7748542315054057996300) (lf 16980599027) (lf 16980599027))) (node (node (lf 221199) (lf 10469212176) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 9298113868637915480104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 53332555800609) (lf 1117015860944044108) (lf 53332555800609) (lf 53332555800609)) (node (lf 3219847) (lf 8560235096289913225252) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 963872580610506768) (lf 1384489) (lf 1384489)) (node (lf 100948774286038799349235726) (lf 8855401020266358947884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 108807751488355205487820840) (lf 860285396503117862) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342667) (lf 945863686504464444) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 155655) (lf 3440975) (lf 909830484728037436) (lf 155655)) (node (lf 7046766631) (lf 113254932676624) (lf 7046766631) (lf 7046766631)) (node (lf 114912858300559) (lf 9150666019036560490540) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803303) (lf 122606687289382) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362461229) (lf 95667980976156) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 13422395464) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 122609506091088) (lf 16175194345) (lf 16175194345))) (node (node (lf 1499287) (lf 14362894422) (lf 1499287) (lf 1499287)) (node (lf 33539064487979) (lf 8855220874082240544808) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139083) (lf 123151745384512) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315707) (lf 1044912086343942156) (lf 16846315707) (lf 16846315707))) (node (node (lf 1564833) (lf 1116978477548142608) (lf 1564833) (lf 1564833)) (node (lf 56630687899719) (lf 8265123222106065813544) (lf 56630687899719) (lf 56630687899719)) (node (lf 141302345474257) (lf 9150548944137946316878) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293453) (lf 990882085760368676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3359067) (lf 990902981850005578) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 1135017065582231568) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535523123217) (lf 819750793988456494) (lf 44535523123217) (lf 44535523123217)) (node (lf 9150666052579047833768) (lf 122608701341752) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 94568470126730) (lf 131952334995472) (lf 94568470126730) (lf 94568470126730)) (node (lf 7583834153) (lf 9150404801462079504412) (lf 7583834153) (lf 7583834153)) (node (lf 117112149942421) (lf 16912449612) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315699) (lf 6051198665889813790732) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959660571) (lf 109964249628744) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 7379517376979811090472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605909) (lf 1117015860944044096) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980353213) (lf 107762072584212) (lf 16980353213) (lf 16980353213))) (node (node (lf 6509830161) (lf 1134999473395925008) (lf 6509830161) (lf 6509830161)) (node (lf 8486466154191170060422) (lf 102266124582956) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 13154902111) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 6936804527508742930474) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617434119) (lf 3342691) (lf 120959433343068) (lf 2617434119)) (node (lf 8633913991695749628042) (lf 1117009263874179088) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132506252353743) (lf 8855392014166615818286) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980467885) (lf 114362364190800) (lf 16980467885) (lf 16980467885))) (node (node (lf 10035389081661512728588) (lf 1116999920441557020) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1089973376418857106) (lf 1008892084881031196) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215151126) (lf 138553498501216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 765688908372852748) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 136352529055820) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 1080956277062369320) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103322218715) (lf 9298113886230101524552) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056383) (lf 6936741473815424745508) (lf 2056383) (lf 2056383))) (node (node (lf 10773348921001831055364) (lf 819750793317302288) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399365) (lf 8264979109117012951084) (lf 14027399365) (lf 14027399365)) (node (lf 1908965) (lf 860278798225293332) (lf 1908965) (lf 1908965)) (node (lf 3244337) (lf 107764085620786) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 12684992677) (lf 756690503600504860) (lf 12684992677) (lf 12684992677)) (node (lf 102158438002440724053245970) (lf 12482871354) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7449927759) (lf 122608834773062) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 1080958479508570156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 774711499179786280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287332425) (lf 954865381221597242) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754200477928) (lf 909834886264209420) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 121506572181645) (lf 1008926176385433690) (lf 121506572181645) (lf 121506572181645)) (node (lf 1597507) (lf 1116985074618302504) (lf 1597507) (lf 1597507)) (node (lf 794719) (lf 963886874261880908) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 891820489365307428) (lf 8657969217) (lf 8657969217))) (node (node (lf 127005338443943) (lf 14227767312) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053962173196812426) (lf 927836086473424940) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781959) (lf 860280998322323492) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 936849883469054008) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1044938474623008828) (lf 1204357)) (node (lf 57728185999397) (lf 123151745286160) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297862) (lf 11677466670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136904835915945) (lf 860290894329774122) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 24740957921293) (lf 1335312) (lf 24740957921293) (lf 24740957921293)) (node (lf 3154452497) (lf 9297942725255005323292) (lf 3154452497) (lf 3154452497)) (node (lf 64327672045651) (lf 119860189937736) (lf 64327672045651) (lf 64327672045651)) (node (lf 16175145169) (lf 1044957723190165586) (lf 16175145169) (lf 16175145169))) (node (node (lf 12282159239) (lf 16644595832) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 102265856147496) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407790235) (lf 963883575726948416) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 7674584206371291693076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564827) (lf 11274616848) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 9298167911833444024360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153045214564941984) (lf 9150593980134220103758) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178773) (lf 7674692302657953431590) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1155205) (lf 3318163) (lf 114362363347024) (lf 1155205)) (node (lf 102816082665643) (lf 123151745384464) (lf 102816082665643) (lf 102816082665643)) (node (lf 53331750395977) (lf 954858784151830574) (lf 53331750395977) (lf 53331750395977)) (node (lf 7181262891) (lf 1044940129259290680) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 878294296783290396) (lf 3154255887) (lf 3154255887)) (node (lf 11216124835161132335144) (lf 900805692213428252) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 120960574963860) (lf 136353267253326) (lf 120960574963860) (lf 120960574963860)) (node (lf 68727597867093) (lf 6567779557548658819084) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537361547) (lf 981894683016511560) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 7379535391378320605224) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605853) (lf 927851479636213832) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056879) (lf 81371645804564) (lf 1056879) (lf 1056879))) (node (node (lf 1843361) (lf 837764092583575568) (lf 1843361) (lf 1843361)) (node (lf 57729796874311) (lf 116559775957036) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 860288693293219852) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 8560136020396645777450) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3309929) (lf 936859779073704010) (lf 1237127)) (node (lf 3020251149) (lf 1135024762163740688) (lf 3020251149) (lf 3020251149)) (node (lf 131955422773448) (lf 9150666020136072118318) (lf 131955422773448) (lf 131955422773448)) (node (lf 16980418733) (lf 13154058303) (lf 16980418733) (lf 16980418733))) (node (node (lf 5570207763) (lf 11275624488) (lf 5570207763) (lf 5570207763)) (node (lf 31339772796951) (lf 8043735265026314502172) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 900819985864589366) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 828739303156154380) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 103914386186389) (lf 1080977171206242382) (lf 103914386186389) (lf 103914386186389)) (node (lf 138551150198940) (lf 7822320299542938452008) (lf 138551150198940) (lf 138551150198940)) (node (lf 139103053766813) (lf 8265123239698251857992) (lf 139103053766813) (lf 139103053766813)) (node (lf 1958111) (lf 8560054952304818077732) (lf 1958111) (lf 1958111))) (node (node (lf 774711505958748292) (lf 927837185984806928) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1663051) (lf 954857684640202796) (lf 1663051) (lf 1663051)) (node (lf 1876133) (lf 107764958527508) (lf 1876133) (lf 1876133)) (node (lf 3326259) (lf 936846584934170674) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2885787659) (lf 3473785) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 7895963154052764991516) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 136351925076026) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194319) (lf 1004417079669555274) (lf 16175194319) (lf 16175194319))) (node (node (lf 1243039678052057092) (lf 13087653934) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558569) (lf 8264916056523206393896) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691900403601495457864) (lf 9298276008120105762874) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1153058410315186360) (lf 990899679557025804) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 8117288054694580748428) (lf 1117015865977405536) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 8265069178910537269288) (lf 1614019) (lf 1614019)) (node (lf 1843423) (lf 1135023662652096588) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 1044942876696182820) (lf 17249050849) (lf 17249050849))) (node (node (lf 127005875364007) (lf 16643981328) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140365) (lf 1008900880974053420) (lf 51132727140365) (lf 51132727140365)) (node (lf 1908841) (lf 107764958658596) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 990893079266000952) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 936857587298205766) (lf 1204359)) (node (lf 128105521160359) (lf 109956263641104) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092016033906830) (lf 116559910174766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 136905372803273) (lf 1004423674591936554) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 80999653353768227677749252) (lf 109964249595920) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583686673) (lf 10469605404) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076821) (lf 138551887888456) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 127556167467096) (lf 7852679251) (lf 7852679251))) (node (node (lf 12416376981) (lf 900827140340645946) (lf 12416376981) (lf 12416376981)) (node (lf 138001394393259) (lf 113260972589096) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 981901273039798336) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 828743701202665492) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826967) (lf 92364077334544) (lf 1826967) (lf 1826967)) (node (lf 127008023060679) (lf 95669054717996) (lf 127008023060679) (lf 127008023060679)) (node (lf 876645) (lf 8265123246295321624660) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 1044942876830400550) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 115461874974802) (lf 10000375941)) (node (lf 129205167038635) (lf 981897974504865808) (lf 129205167038635) (lf 129205167038635)) (node (lf 53331750395921) (lf 1116988373153087534) (lf 53331750395921) (lf 53331750395921)) (node (lf 1925291) (lf 122608701374524) (lf 1925291) (lf 1925291))) (node (node (lf 13892706443) (lf 107212853313564) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 1116978477548437532) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761367) (lf 136353669906516) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 7674584201973245181964) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111123) (lf 1135017070347386952) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 9150422822457658785832) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057741) (lf 1080973869248512072) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105595) (lf 7305658340891777351716) (lf 2105595) (lf 2105595))) (node (node (lf 417827) (lf 927836086473162768) (lf 417827) (lf 417827)) (node (lf 1477237858288345158) (lf 131952938975276) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1925283) (lf 1004413776973873164) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 107763548979242) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 1044949469739286608) (lf 13355835527)) (node (lf 3020201997) (lf 1117015860944044048) (lf 3020201997) (lf 3020201997)) (node (lf 1728595) (lf 116560447045686) (lf 1728595) (lf 1728595)) (node (lf 138554573144236) (lf 122610312052828) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 10403094675) (lf 107213658619944) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 8855337975369133785142) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528305946681) (lf 882808890453360652) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121508719730843) (lf 1008922877850550356) (lf 121508719730843) (lf 121508719730843)) (node (lf 532543) (lf 9150485872852442087464) (lf 532543) (lf 532543)) (node (lf 139103053717661) (lf 9298167929425630068808) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067577) (lf 828752497295687716) (lf 8658067577) (lf 8658067577))) (node (node (lf 1026915284114751620) (lf 1080959575597105168) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979639883) (lf 1116987273641459756) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274535) (lf 1004417076045676564) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 846777892800528440) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10403029131) (lf 3391869) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 9150341751067296202780) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 13825065024) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 1004423676739420234) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 13087752250) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058262908968) (lf 95668786282536) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 51133398212635) (lf 963880277192015936) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 7674737324360576057356) (lf 8389615707) (lf 8389615707))) (node (node (lf 8117414157133615890572) (lf 1135043458626453624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1026937276696404162) (lf 8265096200508301541416) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1843297) (lf 1117012562409111628) (lf 1843297) (lf 1843297)) (node (lf 1157563659344281824) (lf 936838888352776228) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8486285992611741450374) (lf 1080963973643681808) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 61028331806791) (lf 8265069181109560524844) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129453998121) (lf 1004423674189283364) (lf 62129453998121) (lf 62129453998121)) (node (lf 3490121) (lf 891820490975920188) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 108864805437510) (lf 1597579)) (node (lf 15637881001) (lf 981894675969933328) (lf 15637881001) (lf 15637881001)) (node (lf 62127843434573) (lf 131953073193006) (lf 62127843434573) (lf 62127843434573)) (node (lf 9150666052579048063176) (lf 105015306551346) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95118293049477) (lf 116561319460880) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362444817) (lf 136349911810076) (lf 4362444817) (lf 4362444817)) (node (lf 102762974726248130400632852) (lf 14630469708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7718199347) (lf 1044957723861254236) (lf 7718199347) (lf 7718199347))) (node (node (lf 1515669) (lf 1116999922454822970) (lf 1515669) (lf 1515669)) (node (lf 138001260044443) (lf 123156577386536) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817037) (lf 981902372551442496) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599005) (lf 945863683820109844) (lf 16980599005) (lf 16980599005))) (node (node (lf 2214830097) (lf 981877083783626768) (lf 2214830097) (lf 2214830097)) (node (lf 127008023044231) (lf 8264925065921484406828) (lf 127008023044231) (lf 127008023044231)) (node (lf 106994141370981130044981282) (lf 9150566962934502342742) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 8560235097389424853030) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 120959433146456) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 1135020364117164048) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62127843385361) (lf 8855337970971087274030) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846250155) (lf 122608835657798) (lf 16846250155) (lf 16846250155))) (node (node (lf 927837190347636870) (lf 981891931620196380) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 133603213598867) (lf 9150485866255372320796) (lf 133603213598867) (lf 133603213598867)) (node (lf 65426915254343) (lf 136354072559706) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130791) (lf 6936723446222775697420) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618171440365453450) (lf 119859854393420) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570745373) (lf 954855485616947240) (lf 68723570745373) (lf 68723570745373)) (node (lf 51132995575837) (lf 9150512912042392404040) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105535) (lf 8117315080136474017828) (lf 2105535) (lf 2105535))) (node (node (lf 1466531) (lf 1080958476085461008) (lf 1466531) (lf 1466531)) (node (lf 13490512069) (lf 819749695282135084) (lf 13490512069) (lf 13490512069)) (node (lf 1876069) (lf 1004423672578670604) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 93466273710122) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1384583) (lf 3195253) (lf 990907372917162066) (lf 1384583)) (node (lf 11611234469) (lf 6346436651858344083484) (lf 11611234469) (lf 11611234469)) (node (lf 63228026200147) (lf 136351656640566) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584211051) (lf 14966882420) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161207443) (lf 1080956280485314600) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 6420241649148895789096) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 1135007169977614390) (lf 66526426882133) (lf 66526426882133)) (node (lf 113643749955258445145505848) (lf 846753701665669132) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914654638221) (lf 1008923977362178134) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564855) (lf 963862685006004264) (lf 1564855) (lf 1564855)) (node (lf 1135030266232520860) (lf 963883575726948428) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 7674692301558441803812) (lf 8658034801) (lf 8658034801))) (node (node (lf 56628540203047) (lf 524304) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509461643) (lf 8265042159511796252716) (lf 129206509461643) (lf 129206509461643)) (node (lf 15638257863) (lf 1004423673115541524) (lf 15638257863) (lf 15638257863)) (node (lf 3244349) (lf 107764488273976) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13624270987) (lf 3539325) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 7379472334386467536924) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8043744303020015894674) (lf 15033172032) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1974385) (lf 114362027802704) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 622659) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 7379481348182792060968) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825607806998102042) (lf 1117002666804314176) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599019) (lf 7748569336651822268428) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614215221262) (lf 837755296490422288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 8043744278822639026216) (lf 1630279) (lf 1630279)) (node (lf 106389051217826615441096736) (lf 1135030259721961548) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3285391) (lf 990882084149723172) (lf 3285391) (lf 3285391))) (node (node (lf 2751782949) (lf 1008908577555300368) (lf 2751782949) (lf 2751782949)) (node (lf 100949364644900102929465358) (lf 9150548925446248644652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807456308923179341512744) (lf 860288695038050342) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3391821) (lf 107764756709436) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p28259 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf861b983e0a10306fc84044118aea1042207c575081d10562ba841485cb0d7c17242e986be0ba2175c35f05d511f61ba847c86530d74194432386ba0c8a190c35d064107e60dd81f883eb06ec0fa41fb837607ea122c1bd048941ee03e907a858306fc16042c5837e0b12242c375090911fe1ba847e83e706ec0f943a786e20e9a26cc57309b1135e2b984d689ab15cc26a42e386be0b8a173c35f05cd41fe05a907e859306fc16442c3837e0b0a163c1bf058d091e0de824687530dc41d443a586e20e921d0c37107410e8e1b883a287cb0dcc1f243e786e60f9a241c375090513462b984d089a715cc269458f8ade163a28cc5710a3114562b885148a2715c428945178ae2145a47ac37311e916362b7858c8b1715bc2c545918ade16428b1c37122c545ee17f915e8073173c01c5117837a445a885c1b9221542be2b990ae82ef06fc0bb50bd86be42f28bcc6710d2509fe0f981f90bca09fa3d0c7a102fd45de06d80d5221a43a23cac82f0f2a03ba3e8c86d0fa1427e84f82b4a2eb08bc1905173990645bc5915171826205b20eac1f303ea002c2d081d4a2df0a944f7516da20e218a8b5c05522c207da8b4c5cd06f9459e32186490b79459609d90a284f31d4c13c819ca2c701742f583a8a2c302e405a8024a2bf0d7c361810705cd45762b387690b01456e2a8858ea1c710d4871515985360a745085157a2ae122c24c8f1ea2af40dc2498f20a2ab1c042a7872889030dd4240513d821244f28a9c493207145462e386248f3b1fb43ce45858ace16128a7c4e909be2e028a6c5e10c49452e336866b0b7945261af810705c5451e41a886b90da21aa8a2c5e10c41450e7939043091a40f2240c6a9090145061ba836f096144fe097809d02d944f62b986c9072e135a89dc1af024512060728480a2730dcc32085bc807300e413480aaa26f15bc0d7876f0b1d0c961ae8324a26b06bc2c747c38fc21f0a899c1ab031605c2898c0db090544be895912d80a207e2895c5e90bca1d4a894c22f06450ad60db82b4a24f0a5c61b512586ea036c24051238e060c92869c76d21a544861ba8480a23f041c174511d837617840fa432786ba0c9a88dc35d0e060c9a88cc13102e5445e3208085048944562aa845485030d841404227836a01bc113511384fa444633c86750b792aee25c84ee8b2711243ba8592811f285c55d808f17b1409e1f783eb204d443e3a087370ddd443608484d4845b06d4039822ca217174402081d4a213033c01684930efe42c2883c82f0f29075e01c81d6a20b16ac2d6870ea10717ac84151038b8e17840e951018e8e1d0c3a081ef05d6064c1414fcd89d216027dccfcd060e3ee287fc75d06c943f62b387650882160a87dc09d02b2015401250f98f761ea287bc1d30ed61d4a87ac3710aea15cc1d446e58dc61b943a950f380e608aa3e4c8710f9143c60dc803d03a943be14882a7139143b6072848485a30d6c16850eb8b9602aa874c37100ae02f41d450e785aa420a872c02521160af417350e3888210a4514479990f21e620e9c6ff0dfa16f2055c1b903a5029e053800d015507de0dd81f6a1c301ec1f250838376420a86fc63d07ca0f8400e87050b79437609484fca13b15d405e909ca1b701ec1f3441386e20a04209805d075143662e386350ca9435e3f48839907620e286ac35d0e16434e3358752a1a315bc2a9858ea19f15c41ae870d0ea5433601f837a82ef1aa407282c482eb05d40c08176a1971764025838ca19300bc05146f18e061d4a376c6f10e721bb2863c20d04960712862c5cd1fbd3d5e1068f56a18706ac09150c182ca02820a9c153014142fe10681c4a17b1b3408982e6a17301dc85c50bb803e00341bd50b980ea42de08d8115033942d634686870ea542ce24980cf01e142c62e281c8a15f1b3408984d4a15b0db434b80cf08d142ae3d7879390a61e4a3bfc7af0efe1e4c07750a982fe20a443c87a0a14f00ec1bd50a58ce20a02851c7010a2942862b78592823b0dcc8504117823a045c0ce50a18c8202141f240d581ae03540ce509f8f9221c442e509d8cf6104a84dc36104fd41be2ba867b082d05660a68159013a067406a81bb014600940a6815920dd42662ba84128ff342240ce47ef90e21fe23bdc77b0fdd425e0dc81d4800b001400085d703c1200642c88008f7721c43dd484b82120672409c77f10251df63be884a8f9b1dfc3e647f18efa1fc284ac5d1211d1ede43987b684f70d8413d50938f6e21cc3de47b590e21ed2848c7cb0f7f219c3df508f8372075a846c8370f1721643c5465b821a044401246578cb6168c32b508b821e042c0125089820a040c01250878e0204cc28a50858b8e1a4a841c05d03f121d63ec888310e9420606c82c4a0ff1cfc39d823104fd41ee0dd8273047d24965238a4309c6290247ac12f02660f9a478c185031a05ca454c3b3200507160d881c4912b1cfc39b8131064922364468925112a0a5c478488d911a23d414988a8a0f3036401285b9058d41d683c907520f641f669a8441142d41ee21d84251ac141e683c8d7b146210f469b5079a0ee354e6a98437144541de2178433083628e283ac431086a107c69e488d852a0aac44650738e7e1cf4838c05520df01640ce506d852a0aac4ec506b8e7a1cdc09e8514a0d300ec1be5067806e03fa832c1a906c9) (ReplayFast.packedGroup 6 0x47be3be87aaa3db1a6441f51e991ea105a8f2c7e9107216128edc13123b5317e0d28c828f331c2c193430b88da14543a084d4859f1de43d481c884f3329454f89ef19064734664829f17721934665854313de2a7c65291e5239a33246418447195e0a4c6108671053e2ee41528b23016215b43ba856f0122067c487890d059e09e463742cf867a0d5c09386f923d21e5c3cc87d90f021f94185830d10c20b3c1118c5f03c609f28f5c22f2362063488d51e9824e0cbc0a551e7833e477c8dcc337237147966528a9f198a14e44f78091033e46bc6418769071a0a4c610829f177247848f1c64d199547865dc88330f32067c87f833d2372052c6378125025208bc65f870d064d477e29d875b0719477611787370e760c9c0c691b0a3b708bc8d891d78e860c9a8e5c6f9061946d60bb8324a34b1dd42c851738c6e0902889ccaf194a15242a98cbf07c60de48e54ec584ae3b12425c573109543fe8d7917313de469420c9113198a1dd487f5113a22646964f791af236a46943ba81ad23ae42828ecc8530fc9475e8da91af035a1dd42c791af088e32bc6528c83236a146c2a48cbf07a20a7c5dc834318de200609591c7105620041f851a593de33148da8c83053e2ee41a48ccb068631bc37c8769034e0cac8d28ca4a3ab03e407a8024a3a701ac22651d183c60ba40c990a4a39f207426451cd8556320a8a1c46d221943f63b2914321f943fe87f8ca4a36b27bc8da8bb9053e320a8e5c3d1204146d68da864d235d47262a3858ea38f1bec1e884fca38b02cc20051c38e1a14628e0c64b0b7946fe28c851708da158a8daca9f199646d4662853b0eb6068c19589ef194a10dc048838d106620dc3cc878b029605f406351bd89c246ee1c086bb020213228dcc6f90a761d6c8a151b7820e0b9a8dac353235e1dd42b79173121e2434641834f13de0a4c610867104f346c40c286712362064c0c6822f04fa079c322864b0b7a1c1c13c86a3065146ce3838135057e0ca28d8c22f213546be6648c83055627ba8d6c7990f4146ae38c879d8f3a21fa87fc43308423254657861b21fd46a610f8692a34f01440fb51a58a6e468e8a1838ca34317840fb519f8b9a0dda8cec1ad0aaa16428cdc1ad214146660998516a32f17ac1d351958fee21f28c9c1ab01f605ba8c8c74909ad463e186822321351e363c687e8a31b15548c2518ba1ae0e328c4c1070245461e03d80a8a25300cc8945185835a163a1dcc3810771460e027806c8f13200c3c451818ce2426a8bfc67b213545f601a917780a601b28bac5e1225945ae37c8718a2b717241bb51598dee13ea8a1c719225f214c41947c38f861e9a894c5cb212d447e07b8122a22743cc4f75109908620c2027c04d009e0672881c17f108920be37b882ea1ff19bc34950fb8066073a879c437194943be338827c8fbb1f7441e50e581ca1aa416350df8066425a86ec00b002e03fa869c36122ed431e01b90fa88270d84209427986c209e2860c35f21c942c601b90c084ff06ec13f507986be447a832c36122253f360dd912e910f06ec8b54885a2ae450a441c7611f9922060df907890f30d748ba48778ade456a439c29922b11bfe37f90d290e30d84894486d855243ba433c1bb220521861ab90fe90b306c4884483b8c5e43ca417c56921b920b601690b08fdb0dcc86f45838b86431a0e0c1b1038108a60da8228845706d411543db86d60f6a1c6c5670b050da61b4838c85a70d6c16941e1836607820e3c1b1038d070e0d881c2839306c40e442b7836e0ada233c35720c90d961ab836486db0db4233438f86d20e3a235c36d08d513f62b484fc87ff15b41ff47a38fda1e8a3f5c7ed0fd51f763f687dc8fa71fb43e9417f907605fa3cdc83b0f35202e41d880a8fef20ec416478d90761e323f0c83b0fed00263f080088f671f843d947cf8fc21f3a412c82f10491e1e4178786902b20bc40a485790b2215a404c85910111fd642c87f4903321b440c481d90da20723f9c86d0fe5214e43c8876905321e441447ff90f21ffa421c88310851e064418780904f220c413481b9106206a401c88310051f6644187d8908f214c43047d790a61f5a3efc8670fbd1f1e43387c68f07219c3c1482390e6208a3eac8730fa91f1643987c4907f21c441f477990e21de2407c871101d1cd64428734908b221c39a484391021cd22cfc8430b3d2106420859e907f20fc2cf47a7908e167a3d2c8450b3d05fe3d2817e8f471e9c0bf479f8f4605fa3c0c79f02fd00263c080088ef31de400444a9807e12a41be430b86b20c2a186c359061913fe2b484fe89f715a427d44c78ad6131a264c56b09910ff62b683fc880315b4200446986da11a22c0c5670b0115fe2b3857ea2d30dbc8b451658ae245928aec1a922b9428e2b890a28b2715bc2c951358ade44d2896c1bb225941a61b79068a21b15cc8865139837a44e2891c35d224544c61ba9130a1cf17ac87341d78372075a87ec1a721f908b6317822ca1db1aa487650db86e6436a868c1ad21a143861b990e0a1970da486550cd86de4332853c36f214d42961b090a4a10f153c843427d86c209f2141c3610505073e0dc81ce83a306e40e844178aea105a11fc1bd047d090e0de8242848306f4120437b86de0dea288c5710a210de61b7837886fb0dbc1be437786de0dda1f1c37307c5)) (q (ReplayFast.packedGroup 6 0x91a93cc35d06be0b2607286a9059149de31a8650a4eb00d41bd4de58b8e3792939ca13051230da11fc35d06c208fa8b9c35d06c245ca938c1650695307e6408293183d499e0eb835d030e063c133872724cd075e2e7826903ad49be1978c70a4db0c043774e0180f6028a3c1c7830f59371e6e38e00a0cf059c8334dc79b8e49ae035925ca4d317346ff526782de0d2a932c16d028a498e5498a9106622a82930c6d302b1497e393834e847f01e411f525d806a496e2e6837aa4af00b492b52598d3e034c1b652578efe071a702c8470f5d371e1af8dc718a22c341b08e04a4ab0d741af82c30582169400790969c1749541814e05851a302a6fec0351bcb0f241bd4dc7a4ae379492c8e05023e371c92d8dfd0b8a382a92dc4991c1537fe01a837c9bfb496408f8dc724b6495c6f2802d1bfe1b44077910710c649746fe8e0b0d321aca92ec35d06be0b0c34a86b31c15496e1ae835f019203341608dfca4b337fc39f874d0dd5495e6ff873f0e9a44a43734dff86be05641818dff05e20bcc58852558e7e1d34373525386be0d84928c05103e546be22391aea49f0d6437c8842a49b31cc1988c64a49706f40dd827ca49311ec26c51f78d4e47da923cc7513be10dc63f4c95804a458464a5245805a0702921c091033e052a920c1af0212163c39c84d6a47f18dc32851db834e02c48ed8584a47b02c440f881b101220c4200872f245948ee09e870d0a2948e63b586eaa3571d6c8d552378ee61baa91ac55324671dcc8c250518a3e0f4420e9050a4631dcc22790a0a45f1da491650738e7641cc140522d834e10f42c242d38d760404169522b8f661e9a652c337194948a637c91a2a44f196c26b522582261362911c6b70db54886096816c81bf038c06f819ca43f11d42af4ad78a6e14e428f8ad6a43b05cc88c812f0489486e1e3919e95a714dc29c853115a548660d685530b1928f690c8a57083a28f290cc4370842363a90bc35d026206721cac0bb0cde0e5290ac131064d421639b87070e1642142de521383c60a0a908c67b017a1052835c10120d5483e03c91238c6e090a186c3470619286620e8437085e2862314c1312245189e31385a10c5107b605c81ed050103f607b80fd0049308639b8c20a41b11b426a51e1a3c204dc160520b80f62432904c26b2325481e1318656a407113c88fc67b223d480613d819305d547860bb91e1058547fe31f8244a3f303ec0b851e38dee1c628f0c6a70a29476e1ff91cf901220da8e6c0d9058146d608984d6a35716048978716a3471d6c8d1517fa2c20a028b7c37506e6144a88fc0bd050141ae35d82d09993427488b89ee998b017c0329089223e0092403d1cf100d1f6e09b819c8f371e6c3ed4ca5824e1be48d5814a992b08c484d4c8383c609f413d874918bf064c1744c21827a46d48354b23845e27be05e917e82b327bc8e68cc902b21064641916f0526317c5918c21198a19c43ba86930c3632942198c94a39704b407a8170a34b06b48d25113807645a287fc35d23f143ce018804f0049332e2f383a698df1fdc09486f702fe12f427d4c5fa1e605625dcc0330b9e423a1cac39508292a7e414883282b305645dc8c83053e27ba487c079121b00bc0524159990627bc62f815921fe243c4868a9f22de0aac1498b2319923084338864d1996476c04f809d23c231bc19891cb198a06b43ba85910d261524322861b21b6427488951e18ce204c48ee822f064e1a4c84287070e16182c2de51cb990605643268ccb0eba32948ff90ff2016055413291cb0de61be41938c6ea3b705641558cc9052630843268ccb0eba19c48b78b2318be43fc487890d241231bc19886f90c9632948e58cc5035a1dd42c886930aa6186c1bb8ffaa39747fc8d1519d8ede46728d7c775214146360d5816c953f092464189ef18be056454f82ab0526332461086710c9a332c8c68089235e33143ba82652136061485051afa3be14ec8f0518d82b2193466590ff067a32940488edca2371d0c8d84cbf9062161265bc76f231920060938800995f04b4097802490f304d40ce48058212135a400c33723951fe64148804861b04c488d427981f6048a0acc27913de05640d68c83054a0aac14f82931646332461087750892111c3388caf0b1e32946108bb921fe06b4487890d0a3615242a98cbf196e0c34637813110f208bc900827d013e059c0f1837902ee2212186c3d1100105664f791af19060a7c5dc91e3198a43fc13c91af19061da44f78c5f053e2ee41528b230526308465291ff071a20cc429890f121a481c04f87f902b231bc8ed81852405056613c91af13de43fc64182a516460a7c5dc8293184233143b48c5f194a47fc1c6883310a620c43ec92070ff2027c3388361121e1be41988e3b241602f4852909b02b2088c0d58171024a0c32905ccc504f246bc641876913de317c14f8bb90526308465291ff071a20cc4299207011220dc3c58caf0162031a3fcc09d013e243c486815502c20d84035844d0aea02f43fc5207998a32948ff90ff1906243c4869209240e31ba904d1db030a4802903c769240b1be41988718a40704c443c91db02e203648b05201826221e411791db02da0364136803d22c147fe29b91e2a3fb1b143a951fb87a219a41ff51f98e0e0c948fbc6a30ea547d60d58170a3e700f484751f18c02) (ReplayFast.packedGroup 6 0x15ee39e874b0dcd13d673d8d851ce2123c0a38e751b0a39c427a857b0afa0ec45b68e608afb15bc2b88d511aaa351429180fb157d15ee2b785730ae20ef473084b91b3e368428f8d7289eb39d42b78e6f07de15e46be43f98ae615d42eb85d51c06458c71f43d79cee051c39e85730e9615d43738e431cbe395424a86d307f2380c27a84f307ae39341d583b11d0a38fc2d683a089eb380c0cb85730e9615c46cc896b095643b470d82eb023e33841668e2687af175c0d986d30b820dac2798e4d25e63a141eb86950b4a21043be860103fa080c27b43f99cbe395436984950b820dac6d285730ae215d48b18e3f0baa0ec41fc84f509e639341ba90ed25e63a1470d83d70d2a06dc41f885d0d6513de86f8df089eb065c2b9874b0ae236644b584ab21da3a142d6811f00d60b9c89643fb89ee13d488143f98ade15cc2b285710aea34fc6aa8d511a960fec1fc857d0af613dc27a84c1097e440a6c7c5730aea381c8b18e66959b15cc2ba8e0d22c639b21ebc56f0aea0f5c6c7852301f62b32742c5730ae24be273bce771cae051c750873d0e96361474686e71d2a1b4c74285730ae215d46c3cd9f1b0e0f446b94e8589722db47344e7981b20b1a735c21b21bd396e019908e9bc34afc1b24b7f8d2e2dfc859479f903a1e7a687c21325b52db62b985751a1d051e0a38e9f16da396a6e0c5a125352db66f084a316da3a3a0a3c1471b824ba473c856f0aea396c2e690a71d320f1c1df8e851cd60fa42bc83f51ac137ee6508a970a46327a6f0c1471b82444c72d4d0f80a60efc1d14147828e3a7c6878e5b1a3f17342544d0f9a1e347c2518e5a9a3f343c74784b116db2db42e68e99097249d41df8e6a9a1f02242b78189032215c42ad92e502d91e4e2e68785878e49d20a3cea525d239e403883ed22da347c6fd8de1028e026c3c287931a1d45b60148de11bf7396c9748e7907da2db46c28e8f09e61cf42b7874b0ae23a643738d750ae2138c6bb4d85894e4bca68fc2491cb6173468f82571bf5347e020908e9a1f00a40a3849b01e534162b9857125dd2dfe8b686b496db36142ba856f1ae23a14226857316fe01ac5b682a51a1d2dfe2b98b7f1b0a15d42b78d711d0a11340358b5f054a34125bfcd850aea15bc6b88e85089a15cc2b8806b25d239e41e88b7f054a347a6c2c5750ae615c45168a3514920f449748e789ae315bc2b985751ae2292c516841d146935c62b985751ae210ac21b8d5e9ae315bc2b985751b0a10846b852f981b6121297bc5cf21e1370e6de8dc10e7a1d2c6e186e724c14bd60fe92eca5e715cc2b892f181b611fa977c37521d94bb62e790de83a3173c10d81d0a5d7099c8f9c5cf23e54ba62b8857525cf18d41f052e58ade15c43938558a5c7014c1d14bed97ea2fbc2908beca5c31c3409e8326a5bf09ac0535197837606e4110514780ba465a441c5670a661abc44191470db54b763b886ee8de31db437852db85f60ba296cc04b03c14b5e2ef83a4a5ab1c9c96852d38e021442968c63704c61962967c6370ca94b3631a83e4a5971b4c2fd52c98b5607da963c64107cd4b062ac8563026614623e0c8150f8149f616a81f8a4ab0b5416252258212134a728c6cd24491f2e02983a88eff08d409c83208b3316640e44351843e048a130cdc704e23852128c26b06ba0d42114c261090e37bc6d78e191b66373c11480cd1b8e09ac72e869903fe49f2114ce191b8e373c72880cd005a38d43bf92af0b2e16649448e1104a20c1c92282b703b61f2c3df82288eff38646e780cd005a121c3bf4e519b8e07fc066802d25823972130d25504c23942962c01b01494b062e28699038e0ad43e487a884c336cc1b092c1182e0984961ce1104e2371a93ec02d0b8a49f40e352c19b9e126472e52bf8f021f8a93ec35d0f621ebc883884701e249f435a52bd98f2305c1438bae84c3098411f52559c6a36cc6d78e191b8e0d741b0928924aa384295dc6350cb14abe9578dc6a5730cc45d45255860e09c460647cf856e1f3c3d34e4b89e611a26d7ce4b1b5e37ba6d8c2711845097612e823e9b5f4ac40eb8db11b5e086c92a52678f6a07826d8c35d1b62099c933834c9b634a646d68dc706c236c413892b786c6303a95ac5c51cb94ace00a80a49c974ac46d98dcf24f2392c95a824925654ad611f8e1104964ace42c8e5ca5630d741af91cca55f07fc0e352ad8daa1aca955c00f0036028a954c4030782113a944c35d06c218dc94452a79b66094c70852a58d0617fa94fc289053e30d2945c2f113ed371e6e3929f25154a8e03780711c224a1c72052a184da18dc123529f86be0d8410c911c8f8718bc3e1822ca53b26ac5cb829317514a6e2d58658a533097c8b952979cb2170c6f7528ba516371a94acadf05262b9a949c5ab0ca14a462d98650a51f0aac14b8c2ea1c318d4870528ba5161cfc3a686e91c560562946c6d502b14a2e10a92529c170d7c705528980f2091a943c35d06c249fe3208085048d3a8e8f785fe9a7b170434c927e9433286483b8d3d0842288274bc35f06c238c62f5805d03f538ae7158e311d361b5474b4e318db21b5c7514e2b9c5638bc3698e30a50b185c37350db8c6a436a1bbc3bf06ed4a0e28090daa503014c1d343518e4e05ac1a8527f8da61264359527d82821c441a8527b86ba0d8431b9169001a))) (q (q (ReplayFast.packedGroup 6 0x216a21fc43f17b610b44d94bfd900a2ff2956c1a709da1614846d08d018d2ef62ec92d8887f10fc21289b6935b2ef415589ac8f8b1f143d581c4a127068419e886095e3037c241429d86fe135a148c29d05222bc44df828f174121ce43992ad21254cae8b190e904f5330e1d280b904f532b665689ed0856330a994c2a10546284a595cb4705e22caa94fc211040a3d02145d29f05420a8c14589c8a6472dc49918b8aa64f01640fc5319823206727b9cf771ee63e0298ad31505420a8c50152bf80f6029292cca5b053e34aa14ed31905460a2c14e898c90e74afc43982a124b14c9609e8328a64710745b2532180ba07da98fc0a5261302d4984531d9476295420e8a30a6371ae44415319a632268c14289d6a6330a2414d8b06a62f0a7c4f6531594460a7c67e529fa53e284414389d6a57f4afc43989a2a6271cec3a486ee9e7b3e041038f3ca1272bc45ea82a5137d0a469898291055226a20f0d09303c14c4e4c5829715bd1f9e0d491e482a701dc0a942d38fce1f441695311889e4c3e0d790a09cf739ec4d9530d8ef60da2437c7f510dd4c2e18a8244a61301e413d53078dce4c02982c1a909da4792981c9ab05562ea286bd15d21ae119a8f2c76923ca119a980cbd725ff0aac4e052fda5fa0a5c14a89b0a5fb2e6c15589a882d705ac05352fb81be121297cc73b25e71d24373512983c644a2972c6b90dbd4b6e1e1805325ad4afe14f829b168d4ab695689b1054e262a956c2a905562b9a952c2a313bd215e41b88570d094a6e1498ba0a4b30a8c4c9525380f20292924c053074948f607082c4a41f2d2c19f8a66a3f70054121497b92f626bc19b89c2a3bf04b407350c78376431a209d0e908251f0e1b587c2992b492c64a50858e864212860c5b921810e663628398a3b7170495648838eae220a8e3c427247946d621591da9f9b494c7e64e998bb63a628c7c02d038d378e2488de28de30d743785073817241ca8b6c0b323f53a1609591c683ab06e40ea410f821e3a12894c10725b5440e36292489bcb00ec6f250f98346477a878c76f10ed20ee0da883a905b06c441644678ed2119a6c4c0331b1143b6132920ea1d703a42cf4395888a0e52843c571210d1e3621080b1034a21843c680c69ee70ecc1d78f72a17f0d341a9813106512dfe2498b7ea13f2d6c2158b62a11f14041f3507782d203fa1ccc5bb0b72196c012839909ad3a9606a80fe9d471b348da4dfd8bb617743a94d4f8b9237f2441c4e9110534ee03c8075213528de1c691cf0801287e51b8d4f143e10ac69d4d89843a43aa51bca37087a109c6c44a3794a2108c51b4e9f80b60e8a74ec18b030605ba21dc43b1d3a109c21f8d8c9d3b10ec51c842514a93a6631885c70b7910ee21e843b084628ea747c5e307493a2e02b819c945341dc5148a2f084e3582514c43d084628a2218c431087a10ec2178a3088633a2c52a8431145d3a2e21f84331af53a160f482e89cf70a8c1558bc89c5f087489442039b8e080c1008e2e9cef2c7c58984e71631172e87885cb1c1539c68fb82c69cc30cbc54d4e4b8ce616f271bc0830a120f9a719c079048938b63b586e68fb715c43ed4e27824a06348c74e0d8932397a703c2a1055626f25bfc02d16fd37b613280a49bc7033c7254ddd89724962399c4fb0e661e025b9cb7309c62dda6ecc21300d9375e0668699213e34f26eac1b1105a43e441d4dd3883e2dba6e6cdcd1cbe126472a4dcd890e49a26e5c3470e51372606c80fe9aef170c1068d7723de071a6c7c32906992b362eb85d51b1e2b326e2c02d01dd363e2ea85d70e7a1d2c2f786e724c2363a6d4c2152259367e2d985a50cb136662b9857525c535ce25c8d9e9adb08340a3457d87ae36a42be83ab1ba221062e690a68afb37443c98de31ada15c41eb8da921b637541b581470b3e37142e181b10afa375c6e885cd1ae621043be8d778b8608349524d738ae20f5c6d490db1baa1d3c39e862b0c5e372c13286930ca935b62b985710d2e1a646ec92ef1b99357e1d88e548f7f0b14194459f87ae075c6e144f583fa442a1fccea303890f5e97483d709ea167c68f81470b861efc33f820d11021eac3be8e5507f2397c36985fc8f7f347c3df48818056170c12b90be8f7f00ac2e1856f0aea0fe472f8e5504ae083436981c50f561df430083ab0766112c724459f87ae13d42b785710b3e1efc12c8ded02d21c9c2af47bf849247ca2cfc3d709ea347c0a38d5f0b821a540448745033606447218e4d1be20fe41b58697007a4bac2e78e3723e6097c04383271c2606d431787c30b3e0c1c3df8e1b1076036444082c104e2425c0f48e029abf0f5c27a8d1f1cbd35462b7857508a134fe31b82448d2b129497944f587ae375427a8dd10d2a33861e38abf8ade15d422646959bae0fac1fa856f0ae615d46af8d611bba12e46ec84db0946357227acdd316da37421ebc089031206441eb8ddf1baa05bc27a457d8ae615d42eb85d51b92458c6e944f587da378c0a3873d0ade1d2c6ee86e70da62afc56485231af90f5e73b83d709ea15f41f68d850e7a1d2c2b886e70d2a338469f84f30912366269fce91092a35b2670c56f157e35f407d852315912afe2b88d768d2b0fb42b88e8b09e635da2bec147023e15ee2bd86d50da638b22bdce9d0db238ca27ac1471cf615ec27a86d31ce9) (ReplayFast.packedGroup 6 0x449a9c3d38714b54e2614b8c32947f108c51f49d593aa0a545075387a0da284a9c2c2ab052e30aa9bec0db09550076008801d01453cf63a48f3d05ce4df48a552e59eee4b947dd904f1e52375482c4c3f987e0a4c67e51efa3de070a9c1c7571a514cbe3a8874f01ba4cba9c0c2e7042a0baa9b9c08126e50d963b18364a6ff2ad467483371a514df601182c6a6f7178c1d45379a6f2146254eca9d19014de628b84750ac54dde09c8086a6eb11c426a53738c76091a913c5e307413cf608790c09cc33cf49134c6b9cc231aa691cc77238a303a68acd151a46139426f8cf4a6e313b42718c3ca6df13b42718cf6a6db171c9a44c6d8a8614bc6ba4c598d6e316254eca9d065e31b29b3c7510e861d3c39d9366a39f18e41f246758352473a144c67505113efe3a8874f00ef01dc03a819c85130a241424bc197824db44cc4f099e12093c7df536d883a265a98bc9a10846266298ac057074944a629c8b5c93ef2e342708b8285130a249a989f71a270a8498b49f7a6a64a949a9828905161d248948d2b13ee01ac508828b0cf6344c058865d262a4dac21393391a414dae3a493691009348e67f84dd1a3934566918cf709d634529b4c5e324914d9e89581fa988b11dc26c4289a6a60a243388c45053e2712622c671181d0a269a98289050e277a3f1cc450fc54d961b784aaa6c70634194487590ea45aa61bd36313b20a7c61b536385120a1c509536186fe1362884c6f9221216129afc5370a42327a9aec2571d9548060de81bb037e48023e5c7cb07994d6e3a4810f217a044c74788eb09b14d6629b8a36a39f108c1c091cf0b094d5e2ed8622a39f473c8e253558cda19bc3a486e102123cf426b914b00320e925cecb9d17914d4e33a929ca6a3069c215858497a30a8c835467d8b5a16cc33e4bcd979a2f2c1e88bd0a69f29ec1978ba6a69b0cac90a5341a6822f5a9a5c425138511be23784d48ca718c432942e5837606fc172473590521cd29a4c5db0c3d41ae31886549c9719dc72547d183521da417884e30b0a1f4441a4fa18eae1abc36d4f579e7a16f233ac6710cea0a8c32a411189aa134408883a49e7b0dd41b884d09e2b044c17590af11d706fc1ba86a90b7923a647488eb0b791f4635d81010e861d2440e87d11f41300e7ab8ff097ff1bec09584fa97f72fec60184e117fd2fee27684e517f53c4e78a81ff1e251cb679e820d0e593e86263906b08ae0acc355472d83fe3e82370c46f22191b76370872d0db94d1e23790aea68b06bc2c9534398560a24501534193820a4c5d14b9d973a0a4c4d94b9f973e26f268cc4eb1a313dee7bd828918654cfe18092dca67b0244776533b8d12428299cc4e50f390a8e99d9339050e0a7c151867113894cee99c82a30ce2303c14489dea6730a8c5d49339052626aa99cc671172d4cce4028b40853b042414e5331817e0672988c1092492135a983c4570a314c0603e8242a5cb3e6c1388fbaa2db3a143fcc7f922d91f86059879d82021f8238bc6f702521c5c3ce8148a55b1abc58c52958d5e305a936c24b1eed1f861c086bb0fc1496636a9056883749649368bf708362fba936c42f24d94a2e19e8a82a4b32f7c5ed841d17b13e7692c8f9ca4db108c5f34f9d9ef207fc7ce5259841a081c79c51e58eae1abc998519d8a7a0fca83ac091067a1e327bdca0f1e070a1c4ea4e7b8a9e46625cfcbd305262e7a4e7c9cf083a2752622c6b9249d2ff65fe8c43084231125fec42b086e31025fcd08d07192f860488a7e8f131e2406349a98036005c05f428597c22fe44d48299050a27224d4c9b1051a26a25fccbe113162634143899297c32f8414d82a5051e2e6a5f0d295053e0a2457e4bd582260baa5e0c577086e427a4dcd05d041a3dea4d6c101098d21560f18220887f093c75a42a390e601ac151443b83021452151c5c70e761d24373843f05160a8c21d867b100f1cec98847e1900e100221dc28b0cf617342e78749262a4964229843b1ed6095412b87e1053e295489481a909da4a2c8f247e1887634946898a110ec202c4956475f84aa096475c443f80d60a8c5ea85c70b421cec3a48be1137e0a4c5d0867b249210fc3738c0709da4c44600443f8cf61cec988874922522f044df8be10cf62fe4600922f106a20748de8bfc884b14ec19e90d685470a8c43943b9884a1d7c2f984e50d0a1f841dc42a38b8e1cec3a482a305424c1c151907500d610fa3b3ccb70cad10fe3b382ab054219ec2d0865d0e92492473d843f0be61a1442a886b1e0626b417892e509ca20144dc4f038e9244a2151c5c70e761d24373806b0545334e12b8f0085470a8c98a8e7a854741d433d8cd30b8e195c227919d014e49b41519329140e28144c085f3084a0254781526d814e10fc5e589b1260229f42f980911e0541d614592fc99a7171c39d874919a641d43739328a0eb0a8c1508a0f051619ec503842900d64c542298e078be613b482b4cd38b8e01ac97e867b0e7619743a48e7b20ea49b47038cd3260d49b673d873b0cba1d245e989b1034e4ce4936930099a717cc0d4933293ef27dc14f8cd2a3171da48c58466a67317cc999529b85164bf44df929b17a94cde27684230fcd4cce2769332a66b0c6c0ce53338eca215c2c253318a7a1c72997c0e103394cb609e813509054b6608982e8a4cf499c3d447e18fc2)) (q (ReplayFast.packedGroup 6 0x33a66748b7d0a422dd2635cc6b26fd350613a8d2099d314d46744a4b94963f8a5bfc5c516fd31363b08c4c88df1b142374877835e21da684c7011cf51b8636286e099bb1b3496c4cd98bd64c82668c10d220518a61a3862887f715a41fd4c6f8ad231ba3e7c1b70f9d1e560678794986335046188d5509b6352a594cb2919b233446844cd985de0bd466e4cd185e6334242bc85719b20bcc17a8cce970327dc5c04cd999b20bbc67f440988123a3a2edc6870bb508067ca82011ed93d5e2f185bc986335042748c309a83350c6a284e31a81374e1e780869b2f29ac598832f1675356631c83e09a93405c1d890329a47171c32a4d2180a2335a5e7c18b0a292d6e29685391b2d17969918b5b086a374a0fac5e503e92f1e00692cc96af299c59d853f167d215e59c8b5705e22c9a3b2c76510ae0e32571cae715e60bc45714b2996ce2cec1788b2896b72d8c2148b5a93f727ec5e34bc5891a125c8304a81979e2a041978bc499df45949664ce98a3a29c266bc5e503ed32fe34b86b4988b139427589528bb7176c620c5c70c4530c626f8d4896572cac5c84c1f968a29cc1978b3497032d5c5a984e316a127de4fb84e509da2e0260ccb57169e13a45a94c15837e4cba608c6a927112f1e55a8ce906662f4a556c5231ad12aae6ac82f119ad292e7ed83af1fb128de3a8874f08ff037c23f49fb93f62aac1968a8293f70ce41978bc693b740041f48ff89087039425848038a563efa297c6f7025214bc27d47dd81b61aaa3e8c7ff106519d687c87dd100119ae906855e86b304dc9bc42e585ca0cc419e8aac85cb2b741978cee853b31cc1498c10818f0a4c68e40b3816606bc39d933b183e031a092c1af0e761d2461840c7816606bc39d933b1a4102ce05990a705124e5c06382fb02b21d24337864b0c6219b48db88eb215e0b94059864d1882069c337865d13f6452c15d8c1906ae0a4c60a40c781664e5c063828902b2429c32686870cd64e1c64282ed232e192c3378c410cde04941ac8109053919ae853864b0c9a18c40d3866d0e9219ac0928c51224e23e4605466b852623b451b87d0816701ac14493970c9619bc33686310cba056452580b305f64d6c33a40b382b20a249cb937113d619bc9aa864d0cde197444789df016606a49474585864e48f419140b393ca276c4e289e913c202cc99c43598ec2069c2b3866f0cda19ac32e874913f6318c6288c77181e04948a583590d7210ac0848c0b18f213a42c288311006210c8e286fb06fe311463e4c198ec2159c63d8d2309c632fa60ac7610ace306461191091819302e3708f56946f4e1c14981a70e9227ec6058c2322964c6c3708c16853b069c3b0865d0e9231dc0588a37053a2a4a51bc7430cba1d240d58343223204c4192851b02ee4d8451b4125834e1d842b3866f0e86197463d8c5118ee46d427186b702020d6c05883cf26a231d441a883107a220743c08c7d098e049498347d18cde27ec3e88c14853b14ec14e8a36a213138c35b9108a51f1d244f889db11224c6c4f386e1182b192c8a547d18526306460a8c0b08561f4292cd06d12fe28528dad0a718ee31ec27191b4a49f062c0c980872111101631c840507c118ee3a8874f0c76091c9b9807d0339469635784e90a6646aa8cac54923093efe3ae83311d0a46548b54f3d90a645aa4fdc8ef052623ea4c0c1bd037209b24bfc97f13020cdc4fd487590ea2002063c2890e9e1d249c593970cde3efc04f809d0356031c17d8107232e043c9c780bf0b4e485c79e40c7818e3efc0d58289013a4e5c9c5868904d246949cd93909f7f493c08380c7035e3efa063c0c7214e27aa927d38b051209a49279390a14f31fc1498c1c989b1d8c9c14a57989a295a4bfc331067a25fa7dfcfbf214d36362108d8ca14f01940514c47a51e346c1498c46906f20dc5044fed9fd61b4c7f650599fce30ee92c9058906f291414a89d08f1718c432840c785124e5c853815918764e5c33790a71882069c0ac87610112161441b878b018e19bc05880af1829310621b842b18820a4c6814c3b80d6192c61d539b82aa19bc3a8874f00be0464998524f805e048408c939a9a47200c6918c8518c60dfc9278e510d6e31ea9cdcfbf0145429e9cb866f0aee429c0359354a14f4e5c0ac90a709da138c035866f0cda1d249888a1ca14f4e5c144866f00d615dc226864b214e40ba9ccc45520ad4e5e60f8d20a72b18c49c9c64f0b794e46110805126cd1c564298714a71f1d2408791b7017e4cbe9978024a71b088402f81faa71701ac9b6538981ca120a33ac15913d6277c4f089c513ca27a43b08674a70f0a4c9c2c2f118154236846857ea6db1a1c9b6537193be056417889daa6ab28645148a16a24f321463f931b18f141b64f8833d12f93756009801f0145348669089c4983f307c1558297181d34864f6829513bd312e1388dd49893110c9874c3fa70a30fa618c80508124282526ca0320da288a4e9cc31149a274a4eacc4913a930c6618829705263482624cc4b05564e22618cc31055631224eac9d514a929365058295149930ee27684e918760a4c9b7935519e930ee27484ed26e24d5461d4a4ba24e288427584e514864d54525512789c613b42748a1d26aa286a626cc4d0526349a625cd250526312a836c2951395313e9c3906d1a560a4c627506da0da) (ReplayFast.packedGroup 6 0x4aa472342959b664a8c1ae8199031e0d3c0a08097018a391c1e08403089a0f842a48a4c83a338d431692c303a238d431692c306c238441278b9683a30d746d981d124e208a20e8cdaf1c3239646e3873f06be1d341b081d11c4a1ba472e82cd0daa30a2002cdc71cb2081c71a862d258638441b080051b6600e41358def04962b7a002cdc71cb2081c71a862d258638441b082951c82093c41d8adf0f7a1eec13387b70f5237bc00285828c5b098c8b94295a546371c72c82070bae38d46d3835d06be0d849438e112586093c56f8afb15f2099c6f792970056160c3d487ab0f761df4115862d15fa2c1c4c682950c9a030c2fe8b0b05e21d8c3f1836485934a1c0448def254e00ac9518dc706c24b0c0ff8985009638f496d82c908063894723821f018a26324c2ce111b8e4b0c0ff93fe85934a1c9618dc706ba0d7c3a6836125b6177c1e1805308060e9c723898506c638d44e480c5138e0b3470c82c9221927266d99187045126166e3835f06c2309c4e482cd018a36bc70c485180623a940a890b68fc306140c6816f04d605c21ebc6690fc10da65618d6f0a7635aa0e7c3d710a2051c341874f0e7a1064349898506d237dc019819b039e084c70482811ada43b470b827105162e826b6c73d06d237dc0cd874f04260a041eb8851028e1a0c20c8693130a36fc062828b137d26161b48df710a243ac2cf814707ae10643a7873d03120644349868304d2099c6df816f1c7603140a28984808301049e643d79d060f5c72b485186d238bc6fb43d786d237dc2e8878486d337340a385c31ada0f5c1d5836910a21a0c7414851878e395a1ebc3d71082395a1b4ce571c422b342ff884910a21dec3d981c5000200b46ef8b6d1b0a39a4746836909723a526e6ce571bca0f5e72b83d71a9e35b21ebc3d70b8a3a821ebcdbf1cae0f5c6e6940287af353c1eb5403a806495a710ce210496385a710ce2104ae36fa710cea12812500ca039405049201e472b940b1c4250343e482b7060a34faa06c02d0b8a1ea40e3820d1bca051aa05c07904920c3c69f5409a80e09246ef82571b7e01e4858540784aa38eaa01c0cf019a500aa02c6990d2e500e7108d051d19500603793ffa7fe165c2ca81e183c208aa9ffc1c524ce1ea42cd87bb0455499e93381c4a7fb336405e93b2a7f7452c34953f98bbe0e829fbc03101fd04de09d8136a79f00bc9e753f5826606ac0b752918432189a7d0c5a5252121ee43d886b1f414fce09e870d064937fe6ff83cca7e3268421c8b8aa7df06bc8d753ed88ee135209bc13700494fae37085bca7d31dc430c875300221c129f3c5df2501449e33791270ea54f9620a807f238718d41f34709827a470a382c7050e1216f29f1c66f2131461e1359186997f17142478713197d4f8604183e6a7bf177436285bca7bb032492b53db875649d29ecc6330c6a14429ebc82310bd4f562d58654a6ff1dc49bf53d38ee64dfa9e8c40d2629461e01b9186a26312948984e01805e38029e7c07b00494f362e8837aa79701d403d9098a793083c8c753c781b600929e2c7750b154f0e360910ca30f05948c342b58d3e0ad284ac04121294f063b99134a6ab11042168caaa31706a48c54dd9806601446ec4d2fa6aa286469a842b1a5d470632291c0a77f19c442d52c7810a4b1a9d9c05d27654ef60d7858ca777184430385bca7731b0437452c5801e4b12838d07103f54e461d293b30b424e429dbc091012629ea5f0c09317c14ed6393858ea76717ac1d253b18d92135a921c37508e245828ffc31723fd359e33890a51ace09f2400c5ab0b461892161d1f705851e6e09388010f36490a9d7cc972756322a9d6c911120a4eae357815887cb04749d083e4a7531a943508752a74f1b143a986a509b11bfe37f8244a74b09ac0b553a3a59a04749d0c0b521350abe12b8881041a1eb43e382ae9acf02d41224bc78b9a2f1c1bd4d5d9a6235741c08d66a73f4b5c2ef931500ba42923e2c7c5055d4e76338939b9a7624329c9c5e103f14e4696a827c842f085c8a6538f8b8e187a9c5c6bf0d7a16f29c4c6472725320e0f18c8304be08829c3c6c305fe48da9c1c2ff20f14dfe36086e6a6f3185c96e5373888e19bc3ba8692a6c30f7420b535b811205b2623c16f011208a25a3c6c109ad2c1e14a8b0713460a4c5a34837988e20da9a8c3a1244e4cee2f38752987f086c8854a4d835a15bc0b790b70e7e163a14bcc3f14990a5614b82ab052a263214bcafd052e264a99cd147050219ec913532f8ee6163a097c0f901ea0d848b0819d025e4752991d24b004a4584028828097232d244d282ab17214c862f98b209f1b07fc1058f8c803306ec141401180220064036405780ae0e8a830c52708b24182855c02d038e03ae85580eaa6074c0c5db531ba51e103a603ca5b053e301a983cc79175e0cb463452d997ae4ca469552a589ba25621dcc6610771344e68992a519014ae62d69314a51f0e9c02b9098a47b2e9c95c8bba807f00fc1bc51c58c7a0f828dac7370e821b9a893c6110c0e074a884c10705d5440e0d790a78ee6428242dc61901e71dc434940ed806a01b2001c0f3000603b2342c5c70b5618cc372862082fb0f4433087590a561bdc342885b0fee202c27e817d07fd3d5e2e686509cf70dc47ab4d55965e29a41978b389a97299c5a583371659)))) (q (q (q (ReplayFast.packedGroup 6 0x224a4e6c2a5051a2732508c28f051a28424ebc9d7054a30d26d3c42116dd363e1b88397021a363a055c2130155363e26a847b0b7935b66128f33040e3d6a65fc2890cb230a63b68692984f2bac5e582a5136930961068f8c983b19c40594c1b93260bc44c84be18e721d243494795891a1e525eacd3f048201f414043df87be42625e3ccd9210627bc85e9162974f2e9c61d4bb39fce1a0c7f84ba78d0641025d0c21104163e024dcc9b9190201ac547ca8f162126e60358ba107820f0c58889df13720e4c2f58c7708563e724dcc9df0aee1b445888ba107820efc1e188fb11f20a6c5d4864d238232149238f9d1372420c9d58c79268e31ec5d1c4e3205d2e8603592ec972f19bc9bd4b7f804a06ac8ea922095fb1b0426a417d883e05f257ccff3041a3d62578c63704ca38ca56fc2f318a12a7e3b59126951f0aa44ef4a8d820e4c9a545c6cd17a92a261e3806c91c71cdc3928d8e90cb08dc3858328905708cc8324295852a458a389cbe113651ad60ce812105cd18b61f383c52591174631e850707cd129e20193b2892718449c543c5a58e27bc1f143bd8a0e4712130c1f9223a015484d425d823e08648ba915f0c49094e2d1878484a30f148ad42258d864e0a0a5c127066e052a0efc06b131d070682b821f1fcd06ce15589e6812f025c0a2c9a705562d2a04bc2a705522852037c1451c7200140378df304ce4252037c36100de304c0a28e390c5a0982037ce9b0b8a051471c862d1c2a07040028dc706ba06cc74987271a3e09441a68ddb1b7609240148c4b00de025c13881ff280239cc062825c83673a6c2e281451c7218b470a8dc703660d7439f818706be146c2c783bd04a6124c5da8ba711c62e9428f822503be076c5d981c323c21ea48f68e1e892705144158e3884a7051471c83bd030e1cfc28d858f0c5a38540028747031e0d845cb8c1d04a6147c6dd8c1b00764afc28b43bd828a38e43168e15000a371c124826b1b7600ac1f683ef04e207fca008e7304bb39fc02583bd1cc907060a28e391b8e1cfc0c383610382163c749862d1c2a09c46098539183907060a28e3906ba050492f414584ba376c74d81c11be600b42e28145094e4abc3d89107000a0d7488984930e263a4c2518e89216612a619e833718c5124e9448e151b8e0d846d84145838237cc12e8ddb1d360cac00287470e7e1c4439485cd028a41a424984a31d1105163a3832b0e7e1ca438881c11be609746ed8e9b000a0d740c3818f1b7605b40a28a9116fe3a2493c84a31c3e49ec1838e14838309746ed832b000a371c0c3818f06c2425494c82691c2a36ec13881c0894f09746ed832b06ba061c0c792651b75097600284a71be61744254835d06be473470f8e9b094e37cc19587470e7e061c0c78e930e521c4c6388c85060e0cbc70a8aa104ba05ca253c00506561d1c39f81871d361ad474484a710ca163c74987290e2632e46638531194d219668f80048d6b3a6c1ae835f000a371c3a3873f06c21ad468f8e928d6b1714195851b0e2632fc3948c8518c2308c4328c7103b61ecc19681c289271a5c24985c5005a1ad470292ae905718b41258e14901316b42d2862489fb15cc8fe417987a21bec0958e8509fa20ac0bc880907fd2a1e25a908f09610ef620183bd178d293610c936d0501272601893c6938f006c00a82c7058243942d690af074e0ea41e0909c931b263424d84971f0526367c384991efd13f61c68a9f09f9261605e93a915e11f8e281847c8f7b4ab459242b581a60ad23dbc5c303851e0e7b583eb1ed11bbe3a48d2105d11a062db85a90cb113663a084d88b97014c65784cd0339160e2758158812f00ac0e48783012d0d562e386510b56168c31042fd8b6e16a432842c98b6a169c32842ad8b420e9a00cc1bd00310a56857908284570d843ba86710ea5077630c877105fa1bba0e8c6c305cd011e657816c80872efc5e582f117e500161b08005008645cc70892c3049a2e5a021c0050656061c0c783610086097c1348e11258636cc0238e192562373c0e0c16d028a2a1a023cdb30656371c1ae8187031e0d7c1b08307184a0b34712821b0b96373c0b681451511010e002835d06c2010c961863704ca091c6d980471bde00ac00d8dc703fe09240e087a90f621e1c0e88e19023e0772113c5d70bfd07761b0835d258649fc720807106d609241958dc70366061c1af8dcf227e051406680970ef20a4c0ee8aa2808f010c0028e2506c60d741b092c30c6e091c00d81d11c32371c1af82cd18a1010e6f7800506ba0d840218e1124fe18dc1328e41048e36cc0388047023e4adc71240478056371c0ff824906560d740c383611b9e44fc0a281c115162a241988047151e0aac3268a8c83a30d741af82c0808f1eb43e387b10f0e0ab4197809680870cac1ae8361044609b40448daf1c320c1c60640059c6a18b49618e111b8e0d7c1b08005008636246f781ff04962b7c5cd8b99043e38941788ba30c324bf45d040438c5a4b0c7088dc7049209ac1338db31bde0b2401581ff1c8220ec3dd87a9256a0712002ce350c5a4b0c7088dc703b2369c1aa8e59040e00140e8824904d6099c6d98def04424a8c015888105da26143d487b10f5a012c02380430f761e1c3e38e3d107608ac1138e410c560a543268583055a0ac404b86810342049c6f04583818a) (ReplayFast.packedGroup 6 0x2ccc29b86f90662468a1c8c0971a220f041df83910cd22bdc21b829317462d02334cb3b05262c021c8c761034e19341bf839117820e5c46c88d511962384058866926b10e5e1c883970c8a192c326934506e230d48e086c5221a11dc973855912f62d745b5905116e925ee274902e81cb4d140728681960a0a4c5a240e596c619345c7864b223e43bc5b78b4525a208bc2108b3506623fea056d345052205f404b8d1107820efc1e1837121f60a2434987550e721cdc39e876d050a3704340826f223e42948bf90ef21d24e8c056818d030a064c05a8d3f221a11e4869924301ca048c2ac832505da05bc19587e112fe25ec7108b4492f7069c5e08ce91ed62fe48c582af20b51f864d089990fc2265a471cb8d16ce26940d3843711c6104c8778b491c6a2e543b48af30a6e08bc1c68b3710660cc479e48e3934a234e584829316910fe603b933085230a4404b83f904ca43bc688888b9622263c1498af687f300bc04b931f05090a46017817d012e34441b888df07f20a2414892c522fd0fe604b8d1102fa0f04029802f11162e2c4d18039077e0f0c1328b070492237c1d58371223e4c2413d827d1b9a2dc4012818503361d242f185bf0856434c1fc488b835e2c1c43990a104ca1cec13e48798b424a4a3f0d051133d1dde46982ab1115172e1cb86cd1e29157688f8cdd26f60ea414085e718bd104e3388c28852b2ea44d582a515c1077e0be8c811a5627b20beca8f054e0aac4c7409783be014c2f590f519b23a5c0dd83c106e2019c5468025012e04840be82731c0905f61b881bb0bd6104c02981df00ce009466c89ef052a458c23d93892106025c17f91c114b611e4071812121ea3a5c06f9243023e439c1e0855d0fc2146c2ac90a10e6e0ca43bb85cb190a05f464045cb854e172a3bbcb25162a2c3c58e8b171f7e2c422aec3c1012e048402985eb21ea0dc40ef81bb00ce009474b829501be33648b1924308f2104c23d8561277a420c17f91c114b61ddc2ae89ed054e263a3bbc9b918fd15761558d2a8827420c04b82ff0242047c873837100a6077c0dd8067004a17ac54690f519b23a5c1e083c310e60a24349841323020634471855d014a011a2aec09721060bfc0ac83c1077e077c66c8e9700a617ac87a8a8d06e206ec0338025012e048420989ef052a458c23c908305fe0a241e188730d261db49a291812486157439b90e706a60c8c1f1811f05da387c983926312f631ac4c484e913721094592441384e621e469f40978bd62a3403381df00a643d48418cd91d2e06ec1e083bf07860dc468d8097178e42f417381d104e635048b184130e721a4c62488730c6e08bc13183c514b604dc85b8a87095226345d3409786e2014c0dd85eb21ea33645468d1b03be019c01290831d2e0f041df83c305be036415e80e5057244ec0918295030a19ec4f78cc91c76098c8e0864f0dda12c43bb87530de6025c254ca9d1bca291204bc0971c12271c2549262938f37944f382ab05522d5c87e498993f60a6c1528bed17862f347dc497f95d60a7c59d497b92fe25ec50a8339131117965a18b2d1d0a2cf20bec2a9054e17d45038a0d02fa28122e5c2a5140228ec5298a5d1f7e28c20efc5eb00a62a3466c80b5003643d48418e970782077c84d8239010a02044e382c70826067409090bc83bf0dc402981bb19b2420c97685eb151a02d487a8e9707820f0c3a4873b0e8619c413a867b1c2e0a548b181df22224e5437385cb0272296c0ce8327024206bc1358087176629548628ba10bca30ea504cb1905520a9c5044e0998fe0aac15389a08b9700341b890e5236e04842e580771a4b0d3c13641df99b219ec8b1829506e20f0c0dd85eb0e92385c13a86710e76014c841800d25da2a3405a90f51d2e0f041df86a908de4be48db811f0242296c85085cb033a01dc09c826d069e1c9c0ef8a55931a291459084e914aa0a94692498d931a0aa415389de931b2c7c2748b1883bf38f44c68e0903bd263615482a7131a282271eca45131a2c824e3c6c7016a08e40428081138e1ad271dd1110b7a18dc84d4e398c6a2a1a71ac29b053e2d22712cedf018a402216ec2dd266938865398b6f20ea2e3a5d9d20d25cd2e9e5d38bb29c3f276c6f28c9a93b7276c7fd4e198e3e12d24c6d041041a26347884bed95ae2fb270bc73b0dce0a2243ac75b0a7621d270acf6104ae3b7a702c7db01be18b484e82948baf447c8e78e0487f33dac8198f931e3a175c01683f89c2303948574e0985562c42702c11d04f92bf63b9919a821b11c40868afc9bef33646888b069be71b049ba43df816e0f7a695c2a51641296e52d8b909a3706ac097812294b7296c15482a71425296e52d82a51a55301e0c2812296f34b64603932925fd29165228d1b16f137967ff8f190932401268dc2a51a35378623884b0970713a426d8b829bbf3f742458fe49bb73c9c24a8f229b9f179c36083a89a2307f49768d109b9b0dc413e89ef04f620ac3a4937b1b1e45826dfc77127f527464e8828f051a28224e8cc2f054a27426ddc5630abe140628084b09b67487c2b1465386b2157a151c281214a0a8c3294db1803602fa5eac63717a936be13191229a230f0c1df8a1194223cd41038f6e942308340ff8f9693af1084688482b8b6620aa436c86d1422275a61ac371072e4faa449c9230552)) (q (ReplayFast.packedGroup 6 0x77c05687e10d6a0edc01387710ea618fc122911f1ace0e9437882dc804f009c04b8011076e29540ef80ad0d6a1f8456783611b32014c036800d005e00c401a80330562061409081af035642949d99083048a42f43a9876d0aba34fc11d830f0d224264543898d0df31d7c7b0455d84462ba4579898b15ce2bbc52f8af509da10f419e86751ec20c3c57243b78bce25fc9248377a106447a158c053012e01b40068a550022077c05686b50fc20d846cc837705621bc437f42b19316366405686b500a601b4018802f159e2bd41588aef045626e431f82dd8b421962158cae715e62ba435a84ed245e0b740c693fd017a2bb415882ed0aba2b8a16ec83d0fd620c43ec810906c242944259083076e2b9416e921705ce297c1769092876f0cc437c4377812e3664008836103be02b43f086b500a601b4006802714aa0ddc1db911f017a09148d787530eda1eb459c8b4509da1f1c69f46f98df2389a3e3c361159e212c029806d0066042405686b51b32485c18a920f1ec11eb652a86dd853e263a1dbc0971b3200440ef80ad0fc2014c1d293b30b4216ac1db442582120bb40914027812e00440ef80ad0fc236640298027223e0e942d085ab0bce0ede6b386f10cb1039607289a086ef38d44d242b189da4cdc212832b02da297a013c0970f5a0ddc158802722ed0dde3d680971b32077c841897f00221f84122822b159e044c0568a9d0bd64ff452a924b06fe0dc42df85c30b8a18941db82571de238ec2378376876f2ba45778af309da1b7443783b68f5b1f8452a8ae1012e0044567908303be02b43f086b5153e2a742f5825504ae34fc17690bd061e4544771928d1dc10ac60ef8097015a00441b08d99210625fc3f082450ea61db41158acf27fa1ad454f811327662a7452a867f04de014c575811f0562095c12a8691213234fc0898a8f00da0d4c01a8edf1c722632158cae915de2b9c57a8af3038a13b43d684250f8e297c158843d260a2a3c52e4aeb83be025c056801106c23664841897f0fc209143a993b3153a295435a8acf0d2242f4664830f15c209549ae4a8f8356485a122d08312fe02b435a863f0489295604b801103be02b435a87e106c236640298a550c6e232c3b88753048a447c5ea8a8f0749091605686b5159e0d846cc82448d6b43bc9fe909a848b4ff48418113153e091418e831f0d6929563f080970022077c0568d9914aa16ac2f385eb1ace2a3e3788dc094ab1f8404b8011159e0d846cc9249223e02f44f790830c6e25fc0898a9f048a2a3c04b801124922a743f0911f21060b2c87d8a55041a08445758af71d62047c8738ea71d5e3ae46eb8ebc95d7492488f908305963d4c08f90e71e1a3d447b08dd71ec9295604b87e122a243ec5758a5515ee3d8a52ac25714a92bde12c8a5495d7025c54e91510fc243ec75d8ee104aa295254ec02f22ed2a3e18783150d6929563f089ab054a2ea250cc33d24c5276e93792628fc3077c04b80110fc24ff48c085eb015a492c1b891c1159e08cc841897f153e044c8d893b306c2014c4ed909927da18b24edc05300da00c40078265088e1a444ed49ed8a822b1a4edc97f1b32192c326826313da302c2ac8a9d02ea04fa4c6cc19131a2e342758b76931b13b42738b7a8fc3077c04b8d99002202b45678a8f223e4b6c02983a514aa06140c990ef045e26340368033006a00c401785e7016a06343f048e389da139c68e48759a32349a3f0c76d0eea1cdc877822f0446447c34882630bae05b48df866b1422238c3f08a1910ea276c6aa8c1f09da40ba43acb3116d229ac5b18d9710e9286650c909e931b179c1b0898d0ea6193422691050b1e140c26a4acfa28e447c9714a8f815a232c3b88a8f017a4b6c3734a8fa14a46c45479082953f00348bb4a9d82261ad487284d4951f4f0c872917a94bb2c3c1988b2494ab447c747828094a71c8c38f87528cd719ac2b14a3b8a1604fa008c88b002221b250ac4ed1965283620192cc8023025c66c805300da00cc4458011006a28424e6c9cd185a0a3c5024011942a025c96d85df015a00446cc837122a21a3c2e3868d11962a7c85a93e9072242145064a1580a6025c036803500092836882870f25021a949e14a01a752120a4fdcb3905262bfa334c669132d27b632580ad06e24a048e0870509f926364c68692938f1dd48c249b9a35e49224cfc34322e126264c4816c931b177c8a8498982624a824bfc5e70d9a4a024bdcf8903fe3e92470d0b702dd2366886928091ab147c29c8531159d232e2f386c125011dde612929f1ad912a6281870e872f14dc2988b7c815b19bc9b44097812e0f0405683c302fb1dc49798692812f025c6888b0702fa0f0c0568053012e447c6e78e2c82fb025c68880ad1bee12a443983c300a60dc4033839704c609941188b7f02f90e5e88f8dcf072e09f2254c77711bd05f604b80ad1bee019c029911f10e60efc1e18371037a08c4844802502fa047c376417d90e608bc131863711960ea46f9817d0951232e2d08650872f1cec37343918c6218cc3a94291a05e0fbc77640ad80ce02b2072c29f168902b604b8d1102fa2c8414880971a220f041e1934511c602b44c7864b0c9a025c68883c1077e03940d38391223e19c492590ef17824b44117839711962da45af8b3b1662138c1988e24919740bc2718b41170a) (ReplayFast.packedGroup 6 0x137445d420f83860dbc1ba846102920e141e883d908c624ac10788b488c7137448243d986de0dc41b9848707b20e0480a4385917e154c1c2446186de0dc4048845f07a224bc1c08ee488bf0dc41b983751dea12e477e43db885219843b243d99256154c45a438f996e0b2212ecaeb1109083e0b4888481530edc48380a904ba05241b98375041e0e3c1ed848709b615644b8870907b2246a1edc90504ba262c45843d9866223ea1c7c0a904ba0524458855707170d9c16e84db126223ec1c1c06b114a0a9446e436792ae138449588fb060f01ac44f82cf854a236a0a4c367029232dc45d84dd035e22d42c98889008a23120a4c367059e23244ad81ad09ba052449b42cf86ce0b3c26f84e511760e0c49542cf86ce0b3c0d7893b09ba052449342cf86ce0e2c4ac82cf27560c1a1c5c20f06ce0dcc1ba838b0ac21c2447d833111650e2e1b7837306ea1bfc57e8383070a0b24437890509ba11645749022870b255426e892e870706b40a443678aa622c212ec1c304ba24040488890860f0dbc1ba903c859f0dbc1b8848b0972407a163c36f06ea3bac2458ef284bb0dbc1ba825d09723baa12ec36f06e23b92116d02309724052107c36f06e20dd47fe84b91fed05fe2b4817f0f42211441484ba84030f4441741498b260b22054c51b015205a40a481c3876e241a0a4c32b0b72008c1b98375038622c416387091212083c094856b01d20dbc1b883751122067c47781490f2e08043c084bd2031083e1ab88fa8403209c2b584b909821cca0e1c36f06e20dd47e284b91f8102a6054848700460dbc009837520ee22120d8c24b04ae3b1a069c1910ea502a68a0890480e31bb40ac400786de001c038821d043641047ef904301371bb4946409981a60c1c15b9091045901c654f8006809304c41904045855623ea003c8e50a3622341b3836f06e20dcc1ba8e531c9e406c81290371eda070c10780e9000e13e422f846101523bb401580710402047c16781c903623f7c02480450f620f543c3809b0132067c3c0879715ca0522100c36f0b8a410a0d8c02b03620b3c0e4838b245502a610780a911c9001e10788e506de3db41ba903706e640941b8901b07b202a4776802b0402165c2cd859d03921ea43bd880f08d6001c1c783d3076e24f2100c36f1eda23940e1820f01523bb4015838503620dd481b8373204a0dc480d888d06ce097423190430b8a07243d487ef107e0e0c1ed40a9803e0dbc00981670152047c13582011fbd0f66472820f070a0dbc7b681c3090e0dd481b8373204a0dc480d888d00460d9c1c4845d07b2097401590671dd90e161b78373204a007c009807300e20e121ecc36f06e6409400f83670026165c31782cf070b3ecc776816704ca02a212ec1b104ba0e141c080090ef2205c3d483d884bb06c41ed825d0ffa1fec1c487b310260f662cc846a84bb00243fe83da841f29740e1420195ca3ffa0e1c36f20860dd41b790370f860acc7b68373204a0dc480d888d0756169c1b385af0b8a0f64790811f1fbe23dc0e1820f0402097482048f786ea0dbc81b869f0566169c2d787a90f5e1f2442382b523b60b34820825d1f290b3e0d882ce8f870dbc1b3888d06e2406c1b9902506ea40dc7b68fc720860f6434b85c5036216e401182c5058e39441828907070e1f0c47b8fb2859f00ac03882ce91ef0dbc2dc8fc700460b1c1878fff15ca2bb21ecc6970b8a06c4016882d019e1ea43d9880f06da11a41c383890f4e0f643bc48e586de0dcc1ba88f7204a40dc279891109562392488c37506de240e81b848f208523961b9837512aa1f848b782450a22256c0c087370b1e1f1a446c901111a239448144ad81f612b2481c245121223dc295851f122232dc48548f786de40fa472c8e501122234480851b02ce224447788f71216154c58448f7886e069c84648ef81622bcc481855d11dd239644689010b4e16d41b7837315fe2cc428d841911ca2864393816902c61964328899f11f6245c224890b122223dc0d49228922f146c49b89170eba45ac43e883922ba24c42a98ae291cb169c2da832b11ca196413688fb12220cc444888f7045e0a4c47748e591ca193447e8b0f80d6077a446c90106de0dd458784ab1baa2cc45998a19166a1544472864d08a215744464b358b4e16d41b983750ca223ec4ed88fd0e124d142af4b3386ea0dbc258811b0956169c2da83730e4e19441a787090abe164c47e4b3186de0dcc596d02f204a0fac7764b0f8046004c07f8b0994ba241250cc36f1ffd276e50c89da960b4d141644af795ee157a57fd03f204a0fb47764af78e120d3a579c0af11212bb61b78fdf023e3c82575c023002641da574c929089a0f4437f892e95cb0d8c47d4ae394ba24aa0eec6c303b92a7e2d38013212d297e3a087370dd529761b7837522ae410a52ac51f22d913ee0b484b0897712ec27d498d86e20dcc158498b81f64502437c37106e619bc223840e907b151c3f042db85b607e23f0c37306ea4b4a3ecd1b921f11f1e3e385410a76255a3e3c8bb0a6623020a5c091029505e628f81788f5b02445fc46ff8a9209122aec67b0ab91ad61c091bd09c2471a2aec37106e602f420b43b786e20dd491242dd86ea139c27584dd12de4f0c4af42b18cde103a122c13322dd025e05e906e804f0bfc8c4401180a6025c6cc801106c2))) (q (q (ReplayFast.packedGroup 6 0x4d415c44c78d4a1f8a260c5c3279108ae2b7822a897b1af471643df8ce60f7a25dc00704de00648b04125824a4daa233c6c7218110a629f8b5a8803186499f43ff93de4caa1fdc41906ff1dd4987430591f20064149888e85fb1dd486841b9826615348c94179826606ac8fc401d82122d1a00cc8ed003a006417e84bd085612ec4534019911e23e400e842911da130415583050ed2006425e84bb11be0dfc1958331065e06e44ba88c31302492c87089430cba34240bc896886ff02c40d38019037606f4925827b0e9219743a1818d0326480448a837f05da0bc48cb897300d64b6c5a389330d6a25821bfc76906ae119c8c587e90a36202c20083ff06fe0f3c26b851712c225a435d810107f5130647682ab037e06ec0de924b21de09ec3a19363123912f600c81bb037a43bc4a7401d803a23b425d896d11460aac49044bb837606f4877442991da06ec0de90ef0852229c152892288530a9c44942fd803a23b400c842905fa228a214c01d11da0064220842d12990bf6214889a8373239c491832d1239006605e867b003100760de81bb11da09ec92581850e7643bc2c7801d0aa20bf200ec8ed037606f4877924b0e7609ec0c2858f003a151c17e401d91da06ec0de90ef24961cec13d81850976163c00e8561037216a42db81bd0caa1c9c13644bb8e7646142aa82fc895b3acc1278f468913092c12b8ec088d710d48c544638ee61b9a230c71d0e561c6a15cc2b90651117e4d2899d09c626821fec5e1043244b21ecd14f16e50f4633886ee876f110421a89b4871f06140c6816f02e2027c1a6438b800e1c1c38593ba870b122c81c4383892a122481e4375866e32121b9c1a30a7210dc3d6437190da2c1a1b7c5190a261c042b14367800e064c05b80bb1392048a183ccb9067a2a6216eca0914890b3e2e3865085931dc494242c78ee2186437442b38faa1eaa122c7430e51083e3ad858082f7131c0bd915883871d04394417f90f647920a5d205225e45720a4c41d14a901163ad833b22ba44bc8f140079122001c14f88fa80471dbc43b40138aae12ca003c013000d007e38a883280270edc00f836f06ea12ac00981490046091400f80452782255c0a5817f12e1052e122801f008a4f044ab81491182008c00987e112ce14a40a5417f8f8e052a022c1c3003e0dbc1ba84ab02fe137c122801f008a0d9a0e1c1490046004c107895901fe070a122c17f09b6007c1b78375095624120bfc01f06de0dd40bf84ab12a5083e1ba801f26c905fe0a488bd003e0dcc1ba817f12be06bc2c788fb265e1d5439b876f0342258c288896512ba0cf42a086af178a1c5a0bfc487029222f401180130a6a052e07f801f06de0dd4791848d207105260a48907003e48cc0a5838a8293052c0bf814883870dbc1ba888482ff052c0bf8367003e09141ba804509be25bc4b5913712ee4eb48304045808a255a0a5c01f06de0dd4256414992c6007c0a58c4512be24b4022d1371609007e0a4801f008a070c49882dd12ae0acc16341c3876e070c00fc01f008a004c05182b311f60c1c47d8149076e241c26d838282930b249a28045059221bc1db8907003e004c05181410dfe0e141078927029224a2107c045059e0dc410742cf803e004c167420f876e083c4834371876e241c26e82c90eea21bc0228089003e004c05181410aa61bfc8cd838508c6227c20c88fb07a202c41c081a50f120ff21b3c367126a137c495436789ca4a92167c55301450b26022801f00260e3c05142c79baa0112159c1672281026634f809884bb06ac0b6822d8316048a0e1c8fd09c2241a0bfc4db09c625620a5c95309d2258a057c6190dd902a61338658808b02a4022890a8153070c27088fd0386136c02285a70b6a02a432880af04ba22c2057c0af0386052c44840a9815e146c0bf80a906e20dbc1e68419112223ec04881a30ed223bc5fc40a9912208b403580a9115d09762ab8366845b070c26d88fb00d6262c167417f8386138c26d80af008a146c2dc85a70b6a16bc30b868f12b226344558a3d12a205fc0488093118e23a42ab854d01f606ac4bb896b133e23ec7df891e82ff0dc41ba8eff09723bda093c3b3203902be02281c312821384493806b1132235c054c2a511f5011605493450592070c05493450ede20f42a88c49008a02bc09388a1113a05261e8822c815f02bc163894a824f154465b836f06ea02440a4825d117502be0e1845f07a20b1c4aa4045928a011444c40a9838602a4093892709ba02bc2a8893a815f0acc49384e50a360f642a98545116e251c49f894922f6440c4898419113204041ad86f70252067c23089390aba21bc47989450cc602bc3ac817e88c3067c080835b0dee04a42b580b1070231bc3d1887d101a100439788fb067a1c621ecc927041f137449d4127841e070c093889f09ba225a107c1c3024e083c2a882c8845b0dbc1b8837306ea08b2107c36f06e20dcc4378897113a13741c0889f0a8a22841e89014824f070c093820f08c21374231886f059232dc2a883d888c7252c2a988b888c322d44948cb710de0b22107c1c302970dbc1b88091029612e4772414b86de0dd477541278386146c1b98375041e1c242a2883d0dfe0f640488127058e24aa093c091033e02c42b5837106ea13741c0891912b63be46da8127029612f48d643d9916a) (ReplayFast.packedGroup 6 0x4b8c71f836b0d2a397c3d28da50e7a1d2c2b882ed023e12c46e884570b3e323c0ac8c8d19121b9c7178c731be216dc3b480cd0312159442e88630f92441c15b800302560cbc37d8191231512fe2b78c9087531a5472f87a5097e018427b8e3f0752051c2e086d30d664f5c27844f7905601ac25f86951cbe1e9441784f11046217c35985bf0b8a13da417ce5f0da6051c1e5882f1c9120ae25f856f0aea32aa2dbc5c50d6512fe39e874b0aea16dc37382c925b60f2c71f8e490ade15d441784bf26aa27922dbc56f0aea16dc96d83cb1c7e39244178d7109c628f46b245b79cbe49840a3436b8d2a397c3d2873d0ade15cc3a5882b028e1b9c2e086d30a4e1acc618885f00d61df4492836b055216da415c6950ae615d496d8e3f105639241e58c8b196215bc2ba84e10702360a41ec4e11b2920ae2ba92db1c7e1a54415882f87ea4ba4721482b8aea32a240ac5710aea0fac9738e748f0313a426f8cba8e8b32cc2718cb08c43169431046959cbe38340c481cf0916374434a8e4c8e6b15bc2b9857519560e0465d45278756149a2fbc21b25d90dae2b7857306d60f64166cb8317190ad616682b4875315cc2ba85df075116de56692ca8a4f357c2b9857525c638fa27fc4b9219512fe2b785751959112e27684e31a990fde2f985f714ed0dae2b7857307b22dea150c02d1aed066e2728d92832312e41fa84bf07ee1cd427f41898a361d1439e81890e52112a0c4c36b03120d24293851b032248220cbcc431a0e0a4c5174189833615bc65085710336065c1b58189054216dc035874f0e7a15bc2ba84db089a46a471445b786d6146c0c891930b6e194601792b300d916de28d80fb05421d3c39e84b51a9e0f1c349451d96d214845b04279802a01b20c4c19b0ae206240cbcc9f0a3a326a0c4c2ed032e062413c4527833615bc2b885b71aea35fc2938d6a8b6f16dc299851d1af116de6b785211ad1148e2798acb0a422b12279c5230a7635e2225c19b0ade15c41e9c7fd194d0dae0cd856f0ae237ea150c19b19462eb41508c74836f06dc29a8aac836f2b1428e8ac2836b16cc2d2865483374ba40cd81b50ade15d41f483ed036e112c40a41b787d206dc6a783cb1c9106de97481b503360fa40db8d511c9106de974819b07d206d40db836b16da398a1b5c56f0aea0daa0dbd2e9033606d42b78575036e0dae1e3844a836f0fa41b58147159a1cf43a585710aea3a0474386e70b821b4c2798e7d1b0a34142be8e1d036e1a6469e885d107e0f4c1ea8d8a89e715cc2b884f31ae5066e72181b50ade15d40cd844b1cde21041f78db6833706d40cd856f0ca216ac2d185b30b6e0f1c7378e750af21e044ea4651836a146c3a2873d078e39bc2e683ef0caa19446db826b0e51075e2e68654836b20ac3a7873d0d26075c2ba8571036a0f843c98e429057075c2ba8571036a0f846a78e42902b205472441d783ae0fb41f4856f0aea20542268e48902b15bc2ba8841089a36e20ebc8150d1e0fb46e188150d1e051c56683ab0cfe075c1e3802f1be21e5c2e1820d1c2617fc12591ee902b0fa43a7873d102a39220dac74f0e7a06d441583e907da39246dc8815108120ae31a81b51cde0fbc6db8e4310821d3c39e881587921a4a129c00b256506d631a81b50b461e1472141b58d1e0fb46e18253157e00bc0da47a58d2e1a642cfce4d1a0a386a0dac6371c2606d40cd91810d1e16ac2d985b70e1219fc2b9857107564b140528485002a393472f836b028e2b342d5862b0b821a5c41f87a5109220542ff8de303fa0834103859f03ee3cd2395c6bf0d7a1c222b4c4830dfa1ca2104c67b0aea0d844c242038c961cac30587088403080c1044129825215a405890a9040120a6330877a8d771aec4d648178102048498c48138a6e462a406ccd91d45202e05b80bb01f91ff69af8ca10a5632f23fdc6c10dd51fe60d5919301f608b23f7c7f90401063e0c78187188d1fa602d8e8a8fc7184c30685968fc311cc25547d58e3605ba320c0850c82090a3e3c0bb00491f0e0d391a48f670a7c4ca41798a9a05e23d6c09f013a16623d0d2391c5a1a7c372479780f237b201dc03b01491816067846886330c641a743d7981e31cc63b8c5107ae31ea252c4a52249180e2a2858f030648320bac34902e9165630285950c051e262f1933a800f001c6df4787800e346a3c0c0071c751dee003917e8927001c2494765800e20aa3aec00713911d6600393ce8e67001c9c44705800e1c12397c00727bd04de0038136808f001c023472b800e4fea38ec00726451c6e0038cae8e2f001c9c5412f800e04ba38ac00727751c2600391c08dff001c60a46ef800e493a35ac0071c951a7e0038e988ce7001c64a4663800e475207ec00701f9198600391108cbb001c879465b800e3312317c007110d16f600391668b77001c8a545b9800e41922dac007218d16be00388668b4f001c87b41d3800e074a2cec0072115166e00390888b33001c32d4025800e00922cbc0070b79160619e909323b211822aec55d04963b122aecf4b049e3ada1e2c11d078a35649d045558d4a140c2424547a1460d3a104cdc71bf208246f445138d824b7224ac7430d25034e0c780d282971d740a54385892a0e12100c52b040114463ae9204868b0d148f544f9806a2a2226dca291a5d119e2dd84668573)) (q (ReplayFast.packedGroup 6 0x75c126863700c609247ae85cd0f0a12262e68655082619621fac7b305320a6c50141d7891220bc0eb42558356212a0ebc06303ae19c4244863704ae095418282490b5e359c852911f1d7e08e40c681ff118a171c346868f115615ec2cb85dd0bbe433c1f183f513320a7c59e45af80c6075c244863706c20c1412488c50b8e17842cb86590b5e149c36383fc918b018c0eb88c50826075c324825704aa1e1476b47b38f662ce2462c4890c6e095c12a8249118a1962463c2bf0b2d23162e68ed683af1224124890f03ad230e30f88bd8e2e1592457c59b0f49075e244863704ae095412481d71dad12261258255091222f412a848900c609249ce88ae917301ac00848af849201ac43948a1850a186c94d40078b4216ac2d68007197d12b619f8d00849b12b412682591d59018e45088b900c6092445788411bde23064868121023201da457c8b900c60924460824d04b23ab46d588ae918322e403182491bd63acc12788af1e8d22fe0908119033922ee0358284917322e4450825521da22fa45cc25504ae228412484892246003492d8ed6915f448c40bc07d102d228603588a68df30b54718428b8cfa1a7a057c6871155018e1248063121e092494d88af0516229c03188a1224618dc0408241015e0a2461b88ab0df23d8a145c24900c6243c145475f887a31fa145c249115e018c12b929b114e22848918637010209040578289186e22ac1458ee087eb3b6c76c83f51db91be636c86f885171b643af406380c622ec4578f47049e3acc4208f5c80c7229c14588bb115e229c7b1822100c6092494d88af117637ac45388a1116a22e47b048bb917622bc45f48bb9176229c145c61b051522fe1258489117b21047d54287a6860a7c14389ca91770924453929b049622bc11080511f5e383c45088b504963eb445cc6d9186d22de3b893130d2522ce9ea861e915f093412a88af1bce229c14588b30c32088402888b58c321dc488781dd0aea07ea459c8a7051609641268255115e3ab4459861b10823d22459c8a106c649cc1268255115e3d3c36c8f4c916301dc05248af914e0a2c05788a70516092431b824122460204876825911420d8c12a828924e622ac75d86d51d7922ae182860b0b8e1a342bd8596914f092414248a19142095412682591e8a43b4758475f8ebe3852452c71b0339228e06c802491433d4c12582571f4e43b4765489f831a064c07340a1860a028444ec59b2185226e5d28ba911330bc40ac4897826e1452449c8050ccd224614782a5181d223e2e2918e911b28741498cf6832306440ac4877810601fc32e486993320e044ce481b9396280c14689948fa7169c16247cf8322414c7e78fbb20120264827479d887a28fa36fc7050a2d1a661ae838b097d06460c884ed09ca32ea333cbfb17c62f742718bde8ccb04e409a80248be31bac35e82c4884f4c5c213843d16dd133e2678cca806f00dc08a811b00ee21dc051814d009d15b62e3927686133524817410b8216039a168c6d1275613a4299906281a31adc3b1879d0ada46ec17881010cce1994410881b0fa61fac43482d106ca488c36f869901a20c242f887ce91130d7c083819c910f0d840d5884b00ca1c6a43dc2390272475c84d4877860a01dc01b8663014521be2a2920d0e72163a436c76f23911e7e26585030a0a12fc09584088adb15b41ad84e502021e7c8dd48678d5e1504230485f835e2176084812290a312ec141405980b201540ce482f805e0924929448f9e463c7c2478f269057187496b4823810206723f4cb0d02b20bc4588412b82561fa23c4c12b0f11205e09588168f4304ac3d042c382560b0a1fcc12b07f1205609588e0872304ac1c847c9825628023d2c12b151d1e1e0958a528ea704ac3c3474f8256214223fc12b08fd1d2e09593a68e7b04ac738412f825604ba03bc12b00ed1cd609593a88df704ac9a846f1825641c2372c12b23051a1609586848d2b04ac752465d825642da2dbc12b1bf916d609586f08b4f04ac8fb459f8256485a06fc12b01bd15f6095865c8af704ac87f404f8256013a2bac12b225515ce0958fcc8ae304ac2da456f82561b922b2c12b0b4d149e09590b48a4704ac86a44f7825642e208bc12b022d035609580d4897f04ac3a9419d82560672166c2cd16f50ea60d58e9d02450ade146828f14150a8609593a925f5050e38b86ea81e32b5c29140cb8196050c07841cf8b5a1a841759381234d062602882192341051e19e918a825706240e7873d0ae61d2c2b8857502562db401a8ce125ce45a46a784a3028e1b9c1508e871cc639bc7408e7d0da612e46c342a185421cf43a5812b1a9e1b9c0a3856f0aea35c415b86d306d728f46b28a33085635f215bc189039e04ac01a916909462db415b8e6c85431cf43a5812b1a9e1b9c0a385750ae24b9c6708b6d0e9e399c73a83f506d60a846fa80390d26086c341857b1b210a860c481cf025600d46a78147159a17341bd83ab1a3e0a842be436b82562db473385750ae24b9c73a83f51b7a2054095856f0aea35846a78ce10e9e1cf487186931ac50ade25c8e908257395439e85730e9615d409583ab0a4e4b8c0a38e3f0e6a38bc27084ed1be20564375830105fe2c6c1fe81ff1c0504ae1d4856f0ae604ac0c8cc9109c63232095c73d0e9604ac375815882570ea425f85750ae6) (ReplayFast.packedGroup 6 0x4bac0508249087e239431b93010cb906c60508045049206c48b98d8904ae092c1278daa8363011412482850c322284050868d0d1e171c6c486550dba06c498788f68dbb42ec8914655849201146c480a1087e011412482850c161a1c34685c7060a18dc2cb830f8e6a0c54442892681430114343824901424e6c14240a1808a1a1c182806304920c3c69d90b10e160484050430f80c60c3c0b292de861f011410f80450c3618643478063274a4f1447b90ed0d0e09240508d892796136c18744278c221dc430386e30aca1a641a64423923a1b72072c0e5084e10f42118654914f00bc03647e381024c2a050c02f01411c2e1a880650b350bae36382ea853f4dc414f8d1487330e646c78cd08e0f1c2c38387e285af0d2c0af82d70651148e1a5832880f701ec20b43158e6a12c2187d26d1f750a262e388b2850f1d2439d86ea8483384485e418f8bbe4ec20afc35d097e148c18a41538e9a065426b40a5869613f2022c045061e229a022c24900c609040178153125622ec1878841274a01143b6872117724b7c052815f02ca01d40c78889033a0a6c08c8220808b0924120806311760c3c0228841274a00bc0a992df014a37040af816500ea22240c788c1271901161248063061e22ec4958241116a0a2401792bf274a054c10d92eb0b9e0a1c61b8e2b014201d44798495278a4f2c28b892309da011482c48f3a74a00bc0a9869125be37048c28255250224da45ac93311691b567ed84cf8daa40d2120c92b04821db418288bb061e018c12486490e42190c93a84cf126224e4144892511e60a1a49cc7170dcd249602989058eda249425f48f7850e30dc27689228483092448288f7048224ac45d830f050e30dc2768923035e46bc6e0925d249223ca482c8f712560c3c45ac3010442014445a48f78492018c01982411266173c975821b060a22ec1878287186e13b449181af02464b4432c86350ddd090603788bb061e018c124890503621904120912311ca01f41438929051224e447b909925c64ecc4258121044124e618788bb12560a1c348925d097e23cc4bf878900b64e34090819c92530c04376490580c624cc2e7821b061e30dc9688f091252241249bc659089a18d420b4931849224c249accd31eed24c68b98930916b088496e874d116924ce10d86ec9263095c1258dee84af379c12b8dac848318fc120492f81ba1f4a496c70d264924ae124830f253524a636a8fbd049e3c1a164c7170591249e63c829f13cd22ee124830f117524963c483a70d8a16f221fc43f0496095c7614241862e09023cec735224101163ce843d143e108c2908045140d248e7bd829f1e05125639b849487b304ac1d342cd87b20b32378c05903e50a6e2ba86f085331b1c25f40e581ca0a6414d8a0e920f0d8413e909b00aa241a490c05503f112b600a84ac923f194c012430f861e247614c829b13bd0c3e18786dd8dba2c4200cc67104de00641b087710e2e12fa1b9c0b106e5246e00883cc920f15d40fc443f887e3d22187cd13061e46040c289ef00c601ac48384130eda1c9c48d49079a260c3c87781e303ce460402a819304de006403182491b521d4c1a9434b8c660c563838596861f09bc00c8d13062a1db432486370ce20d840318721097e1b1c393824911ca0c3c6b3907b15e2079c6d4865d07520d2a187c063062a344c3b687270c92092447284130ce209bc00c8361061e08e40358e5b00ca166c38e891d0442079c13985bd0cba241a48ec2150242447c48dc58f089912b600584ac9233221464d48af89fa1b242cb431584922ee4689867104de0064031824900d60d4c1a6830f04720c5402f80650356166c331871d0b5e039c4579243159e494c0b784a3123522be035826f1a2619c4032805f0492018c1a6823900320d4c33188af223e24648cf81ab062a05bc9c8891b91e6244248cc24900ca494a479c8f3122a095c48bcee507623bc21d9cf6b07663dba48acf6707623dba3e1c42b1a051cc60d387c30e62220a489c317069924464f0829f18e5242e63c8cb91966204c64d44498eea112434949099d9e1b4c76949078e6a039a24bc499092e411a482cfa9049e3b3a365c78907491b1e36586c70b2d16be137801906c208e418a85ae920304dc28b48fda1c623f231ec63d097d23f621b931c91f73b3412b8f5491f305dc912481583562052457c26f003209cc11c88ae91ef3dcc12b8f071df60ebc78048f39dda095c7b648ef97aa09f2476c6370b2d06c60d88eb9049e3d32474c72706a5239e25f83290b4e1b3a472c315010234fa470c7210e4a12fa46fd11f0899018e03184cf84922ee202dc05b099d237603e80be9193232446e90130dae403a46ec6d50db2404246dd00307623fda46bc6590dfa165a374c7170dd1024e04a8093130523267eb8fd50da63f4a462c3910f0e1962455c6cf0f0d20be0d5804685b717a416d47b383b2371c2d382df0722165a1b7c36f0ab516be2cd819c895b005c38e41d7831a06140b8406383ae018c124939d03ae018c1248bd12735122624484ad155d122619d8339158109665a484e3168109360b081550339075e12685af04b2075c6a78eb4849b075c2d78259049a497475a424d83ae16bc12c824d078e3ad2126c1d70b5e0964126863700c609242448eb48b5f075c2d78d4f1eb9195614c8a068b5f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c0ce812d0abd17d60ac85f9162617d464945f98bf24c8231cc63907cd140628084b48c7318e431e442d946210b21f6cee907da4082518d0e3146210ac6b149a3a7e210dc21a89a2951308441058f78950b272c3c348b3867e0ce464246df8dbe3d52421c0d910850b7645982dc8c7710442079211030a064c31d4a7f86be1b0c1c84a779c5a195a38ad1910e2929ce7ef8fe307623f62532c539158124464888bc8923f054c457429986be0a6228bc76b028504de09b8517010e247a52ec64f12610dde1bb92109417448444244b38a1a12ca119c233141529564f79117012d188e2d585a30c45294e015802d1d5110b65178d61085a35ea526cbf1076e2fba522c3fd21060f3251fd2c727e649fa310c5ad0c4118c63188d2287ef0fdc56d85f914e928f65d08c0288832d944cb844116c528a63a087430bd9287e0f68672943344142ba4a158b424f52505c1ef0b2d282625a84b10a8a1212502ccd90bd60ffa459c4871165280616a85a70b7526e600c8c268f8340748208fc91f6a40ec6ee87c110751e6e2e1820d0f3524d60c1816c800f16c400346998ee21a621b3c18506cd24be9a289b8808f0c14023412f835604ba1f4c41907d12286450934e92571ce449a4195832a24ba145c6870515032e01480ca839f1aa40e744f38a7213ca3f0c54b0fc11dee925877a8ecb168c3b246858a861a122dcc3050b710816102892a90f702d443d49e5877e45f24e8c3c327cd27363248643060a165a2bac1d90ae91f1674793908f3700643e245cb8b963a8a125c24b18951a1619b879a8c6318c434249cb80324d4a3e1ca050f86341a4e4cbc116c516ee32583050e1216ec2f64951927e25445684669939a19a24d6d0bd03de23aa4cec92317ad263605f819c918f009409ac135118d125e4c684971bb526660d5913f1139263681f904309363c824c5d2e125dd261603e80810cb925de4e88976930312c425a854d090925de59f899b05262c0a40dc81b051e0a946154279801a09e24bac4ed175525ce382852692e3331c63f833d153525be5a0838116791f464ed87d092db342c29d8ab092d731343ad8d2c92d30c14331918c8fa349346804045808a06ec171438d87e21f441c643e987d223da4b3cb15124a31d2248c491207925962518480814b1dc40df868701491b7e1068fea894b146425286de8293303c6318c7d18fe052463b49638e6a13524b0c72b25b9257e4a88ad90a7a2b42463c305118e0c9a4aec78303390386070819c91cb23945a9918b167108161028dc68337066c6cd492b9256371a4adca6916b20cf459c47bf803604e43df4959956e0bcc5514957853e255658f87e71621254e08488050e9a1c524a8c53f0a863672148c291207d238e4718cff09d233d2463c237118e0c924a7c50b0abd0dd61ba8c629217242c183c30718f125362cc84d49297020412349498042363a4a3d04722a6123a49fc57715a624fa41ec4e709da20f2127c24f0969251654a8c73067a325a4a1c9db1a95250606f87c8927f0da42998535159524f629b8539157116f6324876d0b7a074c27e46e98c32465c3b686490c861ba249dc7851fbd24de5dc822083a31db40ec8dc703760742457c8af097d06c61af876d036124765dd891d1751244e4898bd2926b06ec3a086c70ae524ce33388930e8222ba498c7171c5924ae0ff8de8924f11dc2ac492585ea0562491ca85067a302225ec4bd1c5a1afc2de491d867a29ea489d28b180924465f2833d14fd15d66e3857491f71e241ec480d901a2a2a199cce706662aca47bd031204e3bba479c8bd22a123965ac8b530a7629a246ac18b010e1672460ca9306762a8245dc51f0a7229c245ac33315250c2629b83089167120444248a1865a0ce454847e9827604e43874783826e4f823a5c7831d690fbe16290be87d30fbc1f48ee68a5306dc6ba8d6b0a522b1a0dbc8d5036d0ebe1d78a6b0a6229b21d7c53522510eb65c3852d14e50c262a18a72824f0c24093901b075e4102093c3ad024d1b7669986dd1a711c563a593b10b2d1c2e36485ec89f7157c27d85588df719c469046dd89c634d232ac7170d31157653b8a6505e2299a21fc59b004a035409144278c7e12fa1fac7710dce1d341fa4423802a07ca1fac7710dce4dfc3a086fa861f2a2c9d98ea2853f1fa40ac82f515bd093e2aa84b083a307ac0d8c6430c92074c14c4111952a14e464840e582b2285464540198032344a052c5a70e29028608881932131011636382e680330114127801880c71b1c8db401980c6074497581b101420114346868f014a0fd400c89ef230215740c280e5087e347c2c840198b8e18dc00c872125a102960d88045061e011410f80450d1e06c412483050c16171c31b8597014a484434683610d0e1cd42d3861900c6074497580a1244a4c3c10c8a4d0236452403e865b122228a447d829f1269095e0c98c0683a301140e8824f8c36108a0e8c1b106c20114343868d0b8e0c14031824904ae093c8c090ef032602e42f0914d27261ecc21381d084af06c40228257061f08648774257808a353c02283050c16171c31b8597008a1a340d883610d0e0c3a127c63700321c84489401986c21a342e380190b6e4542052c3610d0e1a3434785c7273e02f466480a5267106c605080450b8e018c12488a103624bac866893100c6) (ReplayFast.packedGroup 6 0x1a63b7801100a6191c3278069196e0f04850858b060a06140c3872307320ffa391c7270782014c323864f0e46231c70090988f9722e43e5826317312e6e0089369223e02ca3e5c7cb04ca2e662168296926b0d8414b47cb8022086c136805305da047c0908065008e0a5c117811087ff178c1ff80b287331d240598e7b04620e6449a47238e3e1c8c45787890f95231e1368393223e074c4639099016e1f1c09a92a08813014c1e08409172b1c7c39188af171b1e249404b83885a38c25bfc6b918b114d62558535090910b64f7842c929316e48d98b5c885b10b49d985a119850ffe13e8b5d07fe1d244a44b478ede21b438081870b6d16460c285908e5f1cbc402418f831e2d1c9c74b7b9afe14b46d14b6da4fe18ea54ac49716d9231e182927f010a231a29ad37d0969044654a81108a5314d42944b5d897609ea21acb5d1aa610e421a8a20960302041364a6194c202445804a23835e1dbc9da44dfa1ba1a546d880fe8917313c4e984df106d05ce0b99119129511ae6f28c8a8553122c7ff42a788d60aa451182a714052dd64f792c7012d06ce65a81b318f12dce65189e3055631d25b8c09d16ab027c012446b932a2ce41558b548223321c6498c73192204442354a9598ca31cc1978a9492db14d48004525a5f202ca214d147215e38c20dbc1b70a4a10a249ec93d12d92d6e3638b5a9537104420780bb19ad263663c87e7196523f602c82d913190aa615482a519f910b64f793b30b724ae413d441f885a23f420f4307860e0dd454d848e8d571ccc0e986aa82eb155c0ba4b6f831a06140b64b6d8ac60da481f47dd84fa16e413d87490e8612ec06c87dc941f07640f98dc7141e43725b5c4bb21352da6886874d16812d9e03f92cc93b70d741ba48f793c231cc1558c9283eb33640f981f500aa105a1bac9db06ea498a20fc8f71472107c98e47c7816e1f1a5b2c05508291ad635a870a96bb10c483e8d36848b1cec12243ad91760eb20e1c73903852d6e884830296af33bc9734b4989d613746d0470b87361c2a503ce37140d29ae59a84d482bb05740a8819c89531c7c35284a8943317743c349039a2e30bc673916d1a19026681e902b1f9602647db43eba0520fac7784541a39a420435392148a7f17142e1904883ef28640fb4385870a150429f8b68870b29e429e8a6a87070e0c1c2452999662a6429c8c9a87070e0c4814429836e10a42944b43a78642bc1814b418212135459bc739166d2cfe0ec90831b8e135c39c871495374b846088b3e870b40fc1c290468a6b2a6c2988535152d2a6e54d853f19412cfe19183210d4a4cb2292c5290a4a14fc56a49518ffa331a1b4c95106d12cde3a08749115d066e0cd8c30966b1d043a4874d115d2cce31a93e0833720f40cd4b31892e326a589c36108a2025c4aec635080e25722add1c30ab60fa2584c16102aa0fe255ac5a10b5616b473c806292b32d4c5978b590cea29a228cc7050a311ef63de81588abb25642ae4aa794ce02444c948e592b623924cbc99715ca10f45b1495992b20bd41778aa692272ad44894a83937a02445414ab5961234a419f8ab496130cec19c8ad893db24fc4f68d7e960f23240ac471382b231fc1788c5a8af7056463c82f118ad08de2bd82370e252c1666a8cf105e234e2581c01917392bce5cd82f117312a863639078904701f4411491182b2314c1788c728e2715ec550409381b21cf2047c093011d122624489108127024c3894aeda7f20e9c00a80bb2386426250bca1719e20a4c61c475f8ebe277a503c407033927264e48ae0841f426450380bb074d007e3ad801f041d18fe18e863e95d74fcc2ac407b80ea01ea574d06d13bd109e4c98979067a269a11fc23f084e38ca572c433085e268246ac19311a92b8e03f819c939327245924a7d94fa02444d84adfa42a4b848e2442b97de2f9c21589b493930cec5884337866e272256dc72709692a7e25884cd153d27ee4c9918b134101de03b80a29037206c4fd4ad791120a7a569cddf1fbd258e0c785970e5e258a23ec73508f9287e3388a1e846f08dc2cb49fb93f626523e1c3ed0f85273e33483ed051a273a568c92d0abd2b36338877a8f034a3c9fc474582b21e043a243379782369c4d042e585ca0cda17cd1390af6445a159c2f90566071a31fc63f0e1d2b2e0b380a687434ecc1d0405b80b6105a562c1091d464ec40fc4ac3874e4ce48fd49a38bbe105a220c9a308812b0660d89a4957f2c6c0ac84e3163d0f662ef83d88e8b1d140ac42e98d8e0ba21d0ccdd07423a7c2f382e8954719ec5514ab9969a2ace4ca843716a52ab6363815e954702f41414aa18f32165a54fc4b1096a132c33542618bc20982545c09708990c6e18d813e9213242476a4a0f829e0162503c6b5081d143628684ae866f2a2c67583371a59251e4a383a6915322a47ff49d7a49a325a47bc4391b190fb61f68437083a281a1f6c9d7141d0fa61f483ed11ed10a62148ad0952331d454b833d194d29763238a5c891740142458ffc951f3fe47fd83eb1dad2a2e1728ab6928f44143c449358cf64dea336c18b1269058e0b181570339167631a8e368a2b1c1428a40e18b3a12ba06ec0dd01c1126e33685ec892321cc8528284891f251c247849b0921245648a8f6c94631b0c37347db83fe3e6231ec5c323e207122cec35f0b3a)) (q (ReplayFast.packedGroup 6 0x18407d817916b606ac2cd871b004a0c0c0b8835f1122247c4b6c6091a9e1a3434383150e11247e182864b0c8a0c0c363891f13ca128c07382bd05aa16ea48fc3cd108630d450285e291230c1432586450d8e0d7c13286910d121a3c22283c7078212fc5008b09062a44041a5870e905f0224182806700c203ec417488b82b226b44f584e313d10e360d3838c8e8b2c4c0ac44678a722e3a183c89111150a364c789df051a2712114c22918e908de5fe82930f8508a61498c1281132ba4587806b268a191432588db060a019c03090df046e119c3a2808904520c1c181811902421b1c03b871b02e2156448d860912e50c1e3a2826508ce08dc587806b00ce4d141828b5b12361a1c183474588ce08dc587864b00d6437c0308067268a191446d830504da1d14181812106be1b1c02388170ac600441e686090a4e1c142ad8b308e8b192c9a2864516b6246c2b183c30e5e14a63a28a9488cf08dc587864b00d6437c0308067268a191446d83050d221a24222846701120994114830716b606ac38d830302320fe40b8829921de07bc5e143078ac6247c18344678c8a192c34486910782254c347841900c2019c9a2846705da0c0c0908e0b0d8e011c500896c88cf2d6c2b18745174e40fa11bcb0f0c9601ac86f806100ce4d1432288db060a047c294891b0c121a341e186870e121cbc11b8663013a27ca11bc56301fe006c06b8467046e0a7c3a28b9a93e7019c18280f507fe27ca294c11f161e192c03590df00c2019c9a2864511b60c1434886890d1e11141e089530a52198c04e89f28a53158c29449f384da045408f806100ce0c1407a875311ba27cc0378205157d0c1e1838de512ed067e0cf8062978f03d42b8496d8ac6242c4b6848f06ea4fcc23e4bc598460a4c64249ad935a27aa5e1c7050ab114a607f80d90a51236e18282c911b526164c280fc91b7236c3e586ec978319343e542c98c9619141644655974e19525d9c6a50e112e9e5d38cb3198e14f46504ba7974e326c2998ca6974f14c429b8cb897472e8c655842113d52e8e21b89ac8cab19546594ba184e623725cec64b0c8a185c38b92dc85430d749708321031a0a82574c5cd00ce0df245ec647117929ae635843724b114a603181590a520a7c535489f8506227c428497191922c4c5748a91086e25c25cdcfd31fde24fc6354adf8b8647bc3004a378c3a1bb24d6c9df13e2052c4ee4655997231a40a58c788c23184432a492f966a302a279c4f3146d23ce08e8ade914706bc497470b8cee1c2a254c63309511d961828764837f06fc45148ed837a23b2068c4e501a1239e2ed88f28f670d7447344a58e0a129232ac7710ca9067e0df87b28253067c09448d5935a337225ec30509790ba646a82e895530cb4554412d82e204b40998484949b2dd49f98a54916b272c13e929a876f0edc52648a19142318c45a8ba8973300649814ae380322eba21ccb3315c6470a1dbc439076e10dc4df4439937a10e46004b9583c63372330c66121352dee25d83708ae307646e38570931344fc4c44b358e722cd25adc06713312c4e82c8b131fd918868a286210b712c4e36b86d920b916661a58326830f25342cc81868dab1b548194b018a360fa254dc8d505c529ae7fa8fef0da63fca52ed2770ddd27ce1828061006e1974580802485eb0bd417989f28df344ec03386ee8b97172c75186f9101928de6368b7a82eb1734866817487270e4c33b840e944742642088677074d24d692e8068923f34ec84d81d70145236e30e81de81db014407648c78036039c23a83e6917301dc13647cb8f96077a0fad083012e07d23e5d26b00d110d684e8cd9153500a621a8029005a3ada21acf0f00563aaa218c43108691d1e93480688e4746cc1a746ff90161052355c1e50ce519e633981fa80d301a410f81de8bc72d6c181459191b63ffa2c4d2550b5a49f2034c06903bd14fe514859680d301a49cb4525910a20da034cb0f00d2149409388f68a4b085488f8b0f089d122e29f8f710b823dba204c27d050209945b743ff8f8e10521ccc27d06e10b061ae82c0868b08c45ae41878e7229aa034c8b900d2014c43c83a50022085488f93968167436c136406980d2191c3278305068a061c49880b2830f1cec1d5930f089e061c33d837081670eac22a812726d2004433d80b2868b0c1452e8121023e0c1403483ab0c8e193c1cc812708aa113c3b7802310da2dd44a9834507fe20da1ccc121060a191c32783990ede4c3c2c7800508110e66008864f0c8e01a41d58005073208549cb8455085a447c9d1826507d22dca14bc5e32501061e1d5844f0cf61492088c74f02d901a61828a5d11ee0a5c65b81110ea20464090806700ee01ac1b88297226e288c088812110da01a43a4880500c2019c011806b079a061c33c83050ea2205c13b87490c9e162451b86ff0d550a5e0888069079a114433d806b06e10446245811100d21dbc987844f024221b45ba829689170c14088876f0c8e193c03591370e3e0a6418143ff88fa22121a2c30506c21d1c037891f091504461ff82ed023e0a9c14b8215068a09f4140826304ca2dbc08843ff80d20f34182806b02320484033806116260dc2034c069060a29721ccc3051729061e976826c80d3191c3278011043608543e5806917361dbc1828935052e2e5490185910501) (ReplayFast.packedGroup 6 0x1dc413f4161814e058445842cd90860b02164c8b311810b0616087d2857b006494e42bb939200644dc8ae715ea204c57742b9950a123a147d181124209f213fcb970d250966031823780320a52114c7e71769081600c8ae08353018c32b41998452278a0cbc3eb2065042e568834e81c30d0c2af40d796822ecc457406380d6018a044c3d312a1018e0448263060a038406b85c700c6193432387250286171c310837080c7035c070808900c2019c03186170b8e09ac1318305059e49dc3c586330dde042c3b283708217065c0c4406381ae018c9a2835480c7035c1e183cb011201841e485c701c2098c133830506aa1914304868d0d0e165c397806302720ff414f810b21de0b340d482d51fcd04e60cf8aa082170c1414f810b1fb6066420a833680c70c143978597040a169c39a806307fa43bc14f8ad312ee042e39a831501f61bfc25580fd15ee0d3c09c87ed0f65035e070808904c60c1408580d70c8e1c9c327913712620dc44f78451083e2c4c52d40d781c21bb406b41978ea62dac1a782b90591035e06b8089032e4c3c39d873901c2042c131887904b20e620cbc19701ae042c070844116262e420cbc0d70112042c070826304ce0c141028777032e4c3c39c873b04b216842d58f57046d09660338061234e07e45468b6b236e036489d41978112099c07080d702921ddc0858263032d08de1e68a4519b2281446a8b40832f21e420f89ef234d052654486de81af0224030810b01c2098c182887901ae0dc43a98193151a09ea06bc08901c2042c0a48443035e0f1c033826b04c60c141a78371032e08dc496856125ce163c37c873701fe035c19442379b92217c16e419786ba019c03081970c6a2d9c1f087830cba14020cbc6f901ee03f425d937682930224085826308a227bc1b8410b821602240d580610686191432580e1060a05240838259154105263258645021602249a2830501c22e74195826704c609ac1a18237032e09fc07d814884ff2c7c14f8b1103560ea4091851b0326042413f918b23020b5422f427f96220a7c86b8b1e832f042c04481ab00c20d0c070826304ce0c141028777032e041c12cc1230ea62ad48d3423783564d1403084190d221a241e0895304fe09641af823684b30a7c4ab8b1f059a096428d87f884ff06ac1028777032e08de03181070126048a0cbd25104fe064c3a9410b80ce01840708089046e2f849bc84950c9a0d3c9a2826b04c60c14085891b077e065c08383d105720ffc1474197892a0a7c16490ef057a263a085c08904c609ac070864d268a0d3c11b8be126f2019c03084950c8a192c13383050eee1bec349875505760efc1648063020e0ae41888b6b004a0ffc085819712ce24941f68a88832f14440cb8d1f1da203147f441978246065c0c28dd28217042c0ac42c986ba09fc0fc818d030a064c2d683292102048a15dc3cd148a336415c8a1e846f193404480e1268a1914325826b04c6099c18286910d122e741e38237131e0aec3a086c7053e241c15ec66911a62424553829314c10aee1a7835d097e433c189855f01e2018c14f8fe0851f05645318b15131e2c7c58b8c4d06e508de1a7835d0eee24ac25f90cf0626157c0788063053e2be20cbc669054a0a3c11b838d1865042e4e78b1281c31f2c044810b01c2171c5e0826b060a19149a286090c2e1a34343870906060d7c14c87350e0a047c0d583050792018403384fb0fa9042e3e580e10d0e1a3432285c701122f0430b8609060a0d3c556830281c31f2c08f810b0c9603840a4c0111bfd03860448bc1057606ac18282c90606041c195826304d60d0c32586450216019c03087d50a360d7c38d819d268a153448f8a1f0f8e172c0a487c306d60bb40cb823701c1065e3e18ba321ae065a0a4c2ed029227ec3408259057905264458669054a052216ac669086e1a02085c11f060a192c322808917820aec16483030d8e1a441af8689097e06ac1a1826b04c6018403383c707821c6c3ea8a01095212c4442810b16d625da15dc7cb0112098c18282c90a522f8424a834f06060ae40308067004a04e419482d5057600442dd45e59f0a07fc7d145298d121a449a286450c960224182834f06061b1c0af90cf227a047c2af83c7096a14a22f1c57503f513ce00d8135048d0f4e1e987fd0a3e3302233c30908ce29e2078c4f301e22b1c56c852b15a90226044864d161d03862f184e301c1178e4fe8a49149e28d44018a2c84b3462c12c4511854a0a3c49e8c32835326444cd89a11326269c4d28ac10d7206a444142bd834e15fc41888270a220a4c15e8b0a8a23179459d42bd834e15fc41988530526144457d40e194a228e45178a59100627fa044c089161e192c46d806b105e019c03090df268a224408c812106060d7c45c830306be048408c864b21be26141828817004a25b43c989e501c2353c182864b0c8a0c0c36384950c7616ec15e85e28c770d7c16a863a81c3063407180e08c77067446383250c762e824b6c4b5096238e42af85030ca5224646d8b0f011201ac41780610c96437c4c28645060a25cc4b690df02b225cc9a2889112e223243bb86910d120f1c1ba892b097e12d4386855e930b0c1408f8973006e2614136497386be276c14f8e22912305645318b11164a0cf4464482f80d6022458788db060a20bc132809f013a))) (q (q (ReplayFast.packedGroup 6 0x1a342e383050c0e1c1431c855b01e222141588d5d02d64132052c68f06fe09e4310853f04c21914249864d1a9e1a1c2e383050b6e181c1c580a507861c142ac888512ee1c741c790a48b6f171c8a68809110a25dc2dc85a984c610222b5c68d060a171c34382610c8a353c4a986210a7e093c2494491944a28742718a2085c30dfc0cd42618d1e171c13086590a7e124c38f8687060a239c2ef86fd0e821c046a7868d060a188413c865112a618e41f480190a6a04dc5f442618a7e1a3c34686870b8e0c142d585b30c6a18dc1c888010d861b0413082e1041e09e42f2849089271a342e383050a4e16dc2498624842f178493e939322f6085a29fcd4f000913ce00c8b03062213b45cf44bda4ba0012050c5df0f0202844b1448584ca10b2224c051114d0f0e8bd83fc86b72bcc188435594c60cf458842e3915e1142170c5ab0c6e0a3a168c3050f5a19b20bac06302e90aee07a91de82eb05d48cf41b586c24e5a0bac84102e905ae515843d1ad5056e47e86f0822f06ac42587a51295038e71980e2822300bc37240e38fc605ba061c4550d1e12f4321864d089a0c14061874d00de006433385471125030e22a844d0cde0c14321868f097a19344578b8d0e52152c45782990186202c00c84170cce226c59981171fbd030e4578299059a1ca42a584b1090a038c1e183071ffd016e0c9805a810304442e6808105ba030c32b8455089e06bc011876f10da082408f87248223030c94d408181864a6c1b082bb02b605ac2e386ed0222030c0d78657089e1dbc011886d0cf602f42c782d1010206d2168c1af0e9e217a15dc16b0186115214fc031024505ae035815b818621ca09bc48722420e0a088c0c310e6030c3b380c300d61152061c5c70182030c32486910d1216a409b811102d60a7c0ad814f069a0d7402785a90cc6197415180b723a60a12151c115025d0a7e01886ed02b2232400c82bd175e2eec5da923d095a21ec16881bf094904460b581ad230a2b2c0a881690dda05647158111009e0af40c9812e82d71bb40b54137818603ec2e380c10dda1924065864906a5030e2e380c10dda056406180c10c921a442e3813721a20d4c16488c8826f171c06080190b9a030c37686490b4a106409b8bad17762ed444d8ba909e606ac091885d06a904de06081371d46337400881e3057904de06085cd018616a42d281371302003c0e3c01b113904de2e380c11c56173c00c85cd018612c425a86490d221a242d4855f1b7636cc28184bf053e014416f86df05c2071c053868900d6019409183530a7e061409b41c785c6071c545429f8eee088457040c38b8e173c06086490d12173420c86ed0b42030c14f8019175e2eac0ac8bbb09d64eac821429f8dda1124030806b03f20a7c3bb82ba838f1bb4030806b020e0b8c3a9816b86a6032e1648b068187041c09181ab06a60b2400c8de5175d030611b82fb023e17343248237042a168c06180c100320af45d790ef1ace0a8c6f28239121a18a2060c5cf0b8e173434482dd046e08542d185bf0b420af48778d670472243406040c38b8e173c2e6868905ba08dc2df85a10d7212d40b580c1803212c422b8487042a07f45d58ba513561d545d89281122a294c0e387b1220e0304272830102b10306080856b06b61aec7908eed1042030406180cb0f451d566f0872f80ca1dec15e46b98656192416e823705da0c04571801902b22e9435c8bab02b22eb45dd84eb02fd1c964428ae281373c5c797809b1e591bfe33d909d258e426a37cc1bb225a29fc09c46df8782451a128c25127a516362c6858f0eea113a357c44d05fa113a342c4eb077502060f19213010245220e9c3610eda12fc2da81d303ce359a279c2c9102507862ec81e0869718dc00d8daf224606f41a584f28c07171c461443b8a8a11b4301858f0e8210ea340c40f082a064c21c463f8c3618640cd868f06fd066e0cd8c31107a2d2231dd09d012e111456744858e6a22bc242462996de0b220fdce3116ca07ea310c00f002e01b2304c6890b7917a632680688bcb013405f45cb9a2a0a945208a1b09ca291a2e4c39b09ad16ee4468c3c89b32d345978a69132a1a145ac429b812e105c0c681850326136414d435786b60d5c667442396ea108c1f345998e161c122a3c39b125d14fe31b8305089a370429f87c7158514fe226853f149a4c0229fc44d0a53105c5268a3e8a2311b4078424ba00e3e448088f611e36092c7d6410b896a12c40bb810a867f17241bd42ad855a0dea18dc31b1a5a0cfc55b450f8b9a01a2284c5a70c7e12fa280c501258d0786138804b03c112ce26585e70d421b3a23cc479004912a63318122894b18a457541b5836a2854455445f894a1582228c789074d110e3578b2487db105c069c08307da034a220c1bb00ba009220fc3050b310fb628783e687d72b3c5ba43e1a58e142425943d391323172173c011024d0b26164891c85c70b8c17385e9234d0f468a382831546489a06ec59b01fa048a040c35f1112037404043c9a476151a18dc92306760ce456e408181020c6a1e1c32511410efe503841687330c1419288650a7d0dce2f2820d040e3cfa183c0190ccd039e0c980e70f8d0a36183828c83b727e44ec81db13490dae017807686ab040c4c04337803611c44a643139d4623e2188c01926810b76035825885ab) (ReplayFast.packedGroup 6 0x121c001878f101e069c2bf883510d603ec0d5876100260db434b808c8027049458a898f0382007c009417588ae050424380030f1e203c4c781a7163a42b43028179210e1a7419591ab1649007e21981a7098a15fc41a87f30769004e004845701f6007c00981750409007e0a08009090e026c001878f101e080c856801e84072c9458a898f086604940d381c10afe20d440e86b709920e1c004809b0282121c001878f10661ffc46888cd08ca007c356820281372c5409281ad163e070407d8f2b042e128c04d421781f60494790409b801203ec58a898f086604942bb81ab0756233c0378f29096212bc22a844d0cde026c31089e524ea00d408c85a30f8e0efa04dcd4f0135080e41f83d507e1023634d84650db6109458d401f8282002424380030f1e033c58a8125131e07040d38b2501161a7400f408b901e11a437b801e80132c544c78433024a069c0e0857f1066214c3ff883510321fcc0d58b1904060564045845727862c6c22c845b163a04cc8438b25011a00241da408d8d621284230919d01d20cac9ad408b8406056458a898f086604940d381c10afe20d440e808b03f612dc35d848122f62c32045cb151632263c2198125034e07042bf883510321274074820302b220740d593c316361aec0138b0c80132c64101815908ae4f0c58d845d0756467c592875b162a263c2198125034e07042bf88330ffe20d43f988390aee159c46888cd07120e1c2618217011602343bc8009077621243d385fd0dea19fc32f84551c8a211210bcb15131e10cc1f94203840604941d5820fa33e410a101cb190aee080c2fc8443003219345704203962a2c644c78433163e04940d381c10afe20d43f98684838314dc28f8531164a2c7458c8179069208120d6d0d10eea077a092cb15075604940ac84eb09ca13b458c8b1b163e06ac0e081090046154c31385f510de2c9492089e5163a14ac8224125841e080c3b883ab163239dc26e81ad235e2bf48ca8b1b27a609449e1801d024a181c00293151281083e1d58203163239dc26e8773035a2bf48ca8b1b04a24f0c00e8125000a113c2058940840748d458f84e103f72c6c008801c838313ac2768b1905fa2c7a0d8d11b10e104f663a8a97065e319a08ec18503260a7a07bc193005e22c2073c3610c861924182868903a62cdc567869113de447c1f5863b14aa079c09e82f9068e273439386a107910286924812680e7286c69884371a8500de01b821f006e14fc347868d0d0e171c18280730c8a080c39a8b41014102be25590cd095d0286346868f006e0c1403982030d0e0284057853f0e6a4f1430d84db1a9e12ac31f902e815f028429f86870d1a1a3c01b830500e6080c39a86450c16186c2e389d100ca017c15887830a2a083a050c6870a7e1a343478037060a01cc10185a70e6a1914326860b0c36028471b80af041e0dfc08e83dd13a2019420a83ff0b36039c15d80f70ac5047601b868f06fe182c18285c70d0e186c0508073015e083c38286451c6e1a3429f82030b4e1cd4326811d259a0ca4006833f10ee221418a863f0ca904ee8a3921103f502be03986450d0e1a3429f868f006e0c1410187350b8e2d02050c53f0d0e1a343478037060a01cc10187350c8a186c2e380a11a9e1a3c01b860b0c361a1c3c082b10b8e01cc326853f0d1a0c1410187350b4e092430c80af04ca09ac0ac837f09b61f3a057c30506fe02bc38285192582060409d865a815f157c2ac84fb01f60972039c68f06fe01cc01b860b0c32186c29f868f0d1a1a1c2e38305015e029429381b10d9e1e042d982b109b6353c00c8933205d06c629f83050b8e00dc30580a50a4e02bc03986190c361a3c3468687166e13f431b81b10562136c2f783fd0b72006427981c11f763e6c138835a836314fc18285c7006e182c0528527166e18dc34385bd015e01cc30c861b0d1e12cc2168d4f25b642641ef8185036212ac1c192bc83630c1432d92c081432cdc05084d0815f171c01b861b0a7e1a1c34683050c1618d42cb873503621a3c0528659115e083c3f09087014e02bc31f801907060a445f440af8b8e18d432c853f0d0e1a3418280370c16165c39a868f0c360294457820f210e01cc30c87271c6e02bc0c888a10032226c7e9420f95da07869f292e6836318d4866837b233e196400684af0a960f9a039c261042e0c1434380370c1606c430d853f0d1e171c05286591b3e149c31586350c6e1b34107878106fe1b3430c861b03fa136c1c782df0032199c825904f1f763e6c03981e0871f08648a44261842e00dc305868d0d0e171c18286450271085e17d803785ba00da069c0a50e521962052c63311ad00de29f868f0d1a1a1c2e3830504c219142498741006e177c38487050e6a443457640378d0e098401b80a50d1e0dfc13c86210c9a171c40d871d095a484401984db01a6085c877822304c608bc20487d109b23e3c0ff8f5e81a71a3434380d304ae4292069c5c70bc21be48a640a584f21884018871d103500de29f82610c8a124c3a0864d1a9e1a3c3468687060a02943108279006200dc1bf8115023615f438e818d01a619a41f4815d129d0296008853f04c21914249864d1a9e1a3c34686870b8e0c14310827906fe254c2b5879d014a43242b1838f10120b8409b829106d205ac82a438f8ac61a3c86487410a7e)) (q (ReplayFast.packedGroup 6 0x1cac200423b853a2782115c66f089908a621b89e0844b03ec44e42178456237a107c10906d508161aa8b24840700dc349420189aa134c2f383a483f706ac3ea41db8b9a4aea0e9cf6b0b8640ca0e5c02f060201b20d6c4871415001e84e81ad253619dc20785df000e06b633b840f002219dc84c80b7031a103c1cd839d0bbe17ac1c9909d0b62074c13f864d092a1dd40d682210396010412f826704d20094193896906ea0d6432980f1200106b60c685df05aa168413f8775092a00642f5821b023e49d40ed826b21da0c9c0c881b504964b9492681ad0ebd076e0ed82e1165a06620edc1fd0032174c25a8029142e32442dd874b165a065c2718ade83a742749cb41c1a23e17ac908411780c649d2085c10b0a8614dc55e410b94ca355a069c599115d019e2e3936d0c3e286443c4029815e00dc92e8127015a047c10a80291b821cbc6f09280805300dc92e8127015a1a4c3ba885b042a034c5f080af0c96191408b90ef00520664219842f13d500a692e8127023e12c4029801904360854182802925064b9408c81910cd6151c584402984364974245811f003208540fe826d0052019c97283b3038a1ec4883848705f6042c0a080031e39019e5438dbb00fe019a08bd25d042a047c280925d006e049c13182650eea1cec32280d3092a02bc0e092e3153e10245b7866d022d07063ba830527c62dbc32980650f8d06b619881ac836b2f144f841ad981a0a4c4ee40d38e7e034a057c06b015e192493a40c3844215d49c640af8c9a272c05785570aa21c7c393806b0c921db401b80c30d25034e3a88692815f02bc069811f15b5034e3b6864d006e01ac0d689cb0d26008c22686490c86034c2d6870b0a6a00dc3b6864d00d6272c3498023089a02bc1828701000a0464090806500be257448041ad842a02be32486430c9a0c140d68689015e1d040e982bc815f19345dc81ad0d1201ac324876d006e08840ec85751b8e273439a80ae835b190c32481ad0c9a00dc65f41ad860a1c5c16341a7831a06140b740d3860a034a059d2c7016506265d4889b0451015e8a38aa300ae0f420bdd3491346187a0bad3ab02c500e60da80370072047c6e381d9044209a48f94039806e00e470582010e7e371c1af874d06c21b9c71588d303b5058e0ac8c6105e2321209ac597025b07ac55041118eea45e2037c1ab2461019e08c8162804f009c6428bbb065a31c2013c711247a0cd419d8c62802706ac182835d026201bc013811100261e940918351009e1b8c09681750c261c1c30680670ade04d425d80250f8e205c33e87be826b21cc1a1813482eb06ac098835d0dca00bc4cf8872825b0c1430b86990cde19c413c80be8027044403781250206064c0d5802702320ff452f8287025a0d1c0ba828307de1af4009417580de046414381ab004e04441fe812503260c140ba800d00ce01940bd861104760a120bdc6230502090a0bac06f0232297c0968125050e04440c981ab060a166c2d7823d0c224a6a096c119024a0974487921482230444376412583560c141a1899f227e027c2cd411182620c040888125236a0ca443992f90ee21b9c35f86bd01e603044764125822204c41a191b5064904460d5806f02620d740278301060a04442d985a5057e24e43b888730686267c89f8b5482230c040d5806f004e0b1416e8620813710ac04d89bd083a26da04dc421086e2fda03ac075171e14ac5b140758a3e1472037c11f01ea04c41ae81ab060a01bc04580150cba0a8c03a88f10686026c11286c303124b7494d409b86ba04c432e806f035603d4045807511e20d0c18280150546026c18686ed14be1efc85f86a30025026e0d5835d026203d4045806f00f201f440a408b860a15f2037c169011601ba046c1310a820c82045c0f901ea04c41ae81ab060a0894444805909761f1c46e8189221e4852037c16901f603e407a813106ba06ac182808b0f8e167c12a859b00de12941928049112a1dfc6248743221e0f64294406f82d20d741628541050e16b42d286a3010a01ba045c305026205a4046835d11e6022c1628541050e16b42d286a300df1594037408d8ee202342f88324811b0e2c887408b82620c14252832515fa443c383844e80df05dc162831d0d4648dc960401f959e4842009c30513961a6494d4009824a0eac0048b1f035a2c5465b8b25163214f40098549041e2c740378b19119e4eac8818773003e4f0c58d8459233e40da00fc01f0b66169439a89390d164d5a00fc6210905004e91993ab20c5002658a898f086606ac0928141075615dc0d381c1001215fc24380fb013620d44188003103a209c3c887df0026007c592855720be415435784550cde1db4045846d10ba2c741768bff12aa00641a0408b8aae03ec2bb81ab16361aec586835f020e048c17689550e6a0cac096401f87562c5409281ab131e10cc00480fb034e07042bf8835103a004c00f81591062209c037808b16361adc0bd8b1d0266153408893f481172c5409281ab131e10cc00480fb034e07042bf8835103a004c00f885d06060044751401f804e2c3435d81fa8027050400484870136000c88388630f1e2c544c78125034e070407d83ab08ae033c0ba801302b24f0c58d8465003e2c9404586b3096216fc93a401f8aae12ba009c125162a263c21981c10012026c0ba80cf0282) (ReplayFast.packedGroup 6 0x1439a424b800a1b92123c0050d29090e002884a842f001432e404f800a013a0e3c005097d0676002819c836348342368bce8333018c4204147800a208c123413f80c621e422780a1054d03c631b80630cb1035e03181da808700640218bac81a3003400d833e8087010c0cc80d101e2429405c90ef01be19c406b83050cc616a2078c21505b5037e006834481af01dc068c7cb008501de0cc82db008601dc117821521dd01de03180770eda0d3c643819905b6010c03b80d101ae2b3c08482db033201dc83f87750eda1cdc39c80430ce2019410a833f223e085c2eb866b06b2136c07840d78e6e1ce43388215223e085c2f6835481a3087c16d40b18c8a192c3388305045e46c4877818d03ce165c0af86a30a4501de0028199060a19c432680d70086191432580631522080c20c82ed00ee056463a88ff13c631546538a97190e06840a3909319421f9422381af10a6326443380b101a2326c64e8207115e2cd4370925d100a24bc166858d0e1e0e7c3e281b081af090c16d40d5860a04fa03bc2db05f6010e5b982db033201ac01b80770086193420980e70669010e16d806500be0664182807705462dcc3388043038e0cfa021c19905b6017c182807705460d7c5b9803710aa01ac00c8bd9177e010c088937305fa217c20c8be717d22fac26e83812376207c3fa83b48087006416d806b17b226d40cc805f060a01dc151835f16e600dc42a806517de10f4021829d06c1010e00c82db00d62f641af819916e600dc42a925d13de10b422693bf0086292a03bcb73003201dc3268bac80ef00140cc830505b603545b98037032601940c2807706be08840f3806b017a4c5425d827324ba006406b8bcb17b22fd453d833d06a6164206bc7090e4609b206ac00505b606641af8b73006e08840f3806b24ba019433883052302035c0d781111146092c1b6833f0462037c06a834112310db631b82f181021962125c19916e60d7c16d803710aa01ac92e80190c9a1ba45ec804314e5035e5b982db006e01ac0cc80d70c9a104c09dc0e70899035e0cc82db16e60a741af803710aa088433880d717c20b6c0cc81e700d64974032805f060a04ec08484d7221a492437f909d07ba11e209dc2db0332079c567813b024e136c36e902e81af2dcc16d803706be066442a9181053a092c035925d08321a4406b8acf14e61b747ef40d7800a066418282db16e6460431b829d06be00dc11081e710aa0194035805f0ce2006408482f102360d8432580d685e30014411843e8497088c16d806b24ba066400c8043160a08bc131813d1152092c1b682f119ca2ac468386751a150db66668aa519b619d466f424b9466092c6be436b800a06ac452436197962fcc5ec925300862fbc5fa9305028e0cac0238a7a86bf2dcc16d8199042643bc1aec25f17710d1600d834486ab49740504341835e196a19fc6ab0ef50b7e01b917885b72c5463a82a513c50ade0838752828f14ec0a3424b959233b48f38d80840f1dd4125413f8c322582070c64b0c8a1dc401b83051271025e04481fd012e038400289cb00a20b6c0408206812f025c070cfe304163dba04bc08900a200140fe80690d121a4404480630bd209c432281f701c2004413c88a7012e0adc386850b04da091c13988be812f0014031806904e207f404486890c8a1a440fb85e901c20adc3a0811f04f218844538805208209b41468273012e46c445f844d220a04fc8688da9270e0b7c2e542b78e8202240fe92d5023e188440285890aaa40a48208019203a40ec79284b9091a0adc3e040e18d221a2425385d10a0e005407080b283ef00140dd8299067612fa070c00505b612fc28383bd16ea4dcc07081f683f322240fc4207918a1e1c348865683ff001401a83c70f0a486c13c86e50b460f9c71b850c81df0c144cc4089867e02242fb8a10811300d42e6837d03fa0cfc61f8207023e0a341aa872d0b9a00d44bd849901de07fc09084a306e6077c56680170c4211d427c8593082602220ffc1ff12f612640fe801106823df4067869709720db440887f127b613fa077c019060a3d0442c882d005a3e7c3d8910701de03240668f8b0d5220a4146435b800a22c21aac1fd1e4a442c78943518b7e39ac24543418fb63dd219fd2f50eed011e0d58046840f4bd4103820d1e8628440fe872d0da6083410382111e66047c78584990b82004479b85d507621e4c79c86830bf6213c4268825108e13c455d84ef1a7a15e479d84b71e6225941b9433b8e2e0c0a049c0050e721d043a4832701250cde00c841a82c30b7492e8f1880b700140178161014e482c02d8335996e1132198c22f12910cbe34f9312836308bc190818d03610cb602f80650cc903c60788a91201509061208440845708ac22a4005800a01ac25e4005800a0d84142832580c6497218ec05f00ca009217cc03725350b863e3841085bf121c263888485ab33d45a782a514350b1e1d591770b210afe256806c8003175415f863d1092000498642bf8baa0ec430042bb8f6200b43ca429d806e1bb2060c64b0181003e0078336807300e427b405b8e92016a141c6c90b9109fe05b936080ab01545d042718c96143a0fcc1f90b5a06ec2d0866103e509860dd8b3e82a7054c38a418f806e063a128c5b1156908ce2ef8780837b06f4119424b8a8a44d2121c305047b)))) (q (q (q (ReplayFast.packedGroup 6 0x2e6202dc0d3023e0bb40528305196e1db432686490c8602bc16e911300b603ac19587211396080c1c98419060e125c4c640eb814a02bc889864d258a1db40e181d7048a45542b485b5047e0ae48c092bc80b70b7432686490eda272c101805b06f9037601b828881a70c0405240bf80fa34fa052c019052a19340ef407380e605ac21784331485027614f8352813308041d14093813a024a04bc0e1012e1a3c12982dd03961bb204bc03702f9024e18283c1005e166c8648009078e1132040c43b0e721cdc0d840798806014c03c406f8726034c28387050a0617ac037407b8ee61fea03cc44d077a161c1c4406f9ca20a6a030c3cb08a9015e1d3840d0485013e24381ab060a467c01a806100d61f541518284809b4ebc4eb9004809300b407581c8804f0c1425d8231065d00260049345196e06a2004c0090092047c027855300f632dc1828dc10cae367c451837f0eea1a2434780c106fa0294476802702620ca416b831300261b3a013c027069a164423540098092047c02785490aa601ec65b81ab00ae1884037899f009a002c019806906fe1dd4344868f06b22d0c44283a505aa2454004820d012d013602b92ed009e06ac02b824b02ae01b4026805100de012408f807b00d242944c4406f805e05541254057809201ec02b93ef00d1015e02785530092046417e821500be047c2a4807b00ae0d0c03780bf003601a41bf87750d120d644428107193501be03790ef00d101be13b85a880af012408c805f060a019438d8215023e06ac0b683610f2e43bc3e54049809e15242a9807b196e06ac18280dd00ae06340c9804d03fe048c3a988dd01f2059c0b4866325e201b41f88049049201bc03c808115a603dc04991cd02ea0262049c06d04da0c146ec8d0f01262a6a07bc06d242a02343a08d0f04d9020664592e303660c1413680370c8a192c6ec8a7305d215ea03cd2e30086401403c80370b224eba03cc44f151d01be182823d00dd012603c81ab00ae064c091804f02d2152406e855325e201ec65b8049004e0aa2024c057009a06ac0c9812301f201b40278169060a1d4c0ff88dd031a4854046879900921cdc353930f010204d203cc04f00ae064c02683050ea6154c95e405780ae06ac02780f7068a048c2a4855301ba0cf403d8079020a04940218525020f146c1bf8419110a305c481829313cd041602780f7068a06ac03c80dd0a92154c19e807b0207221495e4079809e03dc08281ab068a048c0818305004a015c08380791a764604403410780ae013c2a483c5035603dc1a2812302060c140828025196e1bbc118836d00ae013c2a483c5020a0c140d580f7068a048c377818b231a32dc1bf9206820b013c02b81ab01ee0d140918107031601ec65b800d00ca00bc8c6810502ba2bf41bf8627027e21ca0aec587089e42948c0857304c647fa082c0650519015e027854901ba4fbc02b806507d60dc202bd3ef0356013c07b83450a92154c06e833d00f604148cd8a230e764b1c20a80570a49041602780f7060a32dc9f78587020a004c2a480dd074a0ab2082c04f035603dc1a2812302060c1401293ef020a027403c820e820b013c2c381ab01ee0d14091818b01ba152465b8305231a041420183a507220c5c377410580f6013c07b83450a92154c06e81ab067a22149f78123020e15ec082929114e62dd411d4105809e03dc1a281ab0246062c8c693ef196e0c1408292070ddd04169f7807b009e03dc1a285490aa603740d5833d110a048c0838587080a4b1c0ca889f106d03de182800b002a04140ae889c809f06ac2c7858d0e7603dc0ff83a900a60414027841702660ed21d4c1ab0b1a03dc0ff858f0e761cdc65b8305053e0d1409183a9020e040c899802f0eb2009420b809d00f24a042d683ee868b0c1407c811506d507fe0d583050326013405b84a881ef06ac4e3811f03fe06340b787cb01ed07fe08c81ab07e604cc1da81fe85fb0c14032805f06d507fe08c93bd0356163c39d858d082e0f1c032801080f706ac8cf8035068a154c90c90d100f6163439d8119078e0bf402f80bb03fe105a17ec1ab233e154c01a858d00f6046417e830506d602f49cb43c7860a102c029836a868b03ec01f432f8b360672156cfa1065e1bb42b6841681bb15242a983050356042442f80f501f20d1402687c7040244c42d686c5262101ee18281ab0aa6486486880fb10ba1fe439d8123005e041406e84b5078e1634156807a853f04240d5829f06d50ffe60e820287fb04242698367082d0fe63ba820286732a0419c8aa8841f272c84d929a800b001410743f3800a22fa069c00501a5022e002808a80cf001403343f1800a21da1eec005104503de00280f685c70014171415b800a056a1ecc0050c110f56002860287a3001434043c9800a114214dc00505350f0e0028630877f001428442b9800a0ae21ddc00511790ed6002843882bb00140ae43b3800a137a1d8c00508f90936002824c874b00144a3439f800a16f21cec00511c10e4e00288ae8723001447d438f800a10fa18ac00506290e2e0028904871300143654387800a1bc212ac00504a90e06002879e80b3001402c437d800a2312095c00502550dce00287a0858700141614361800a0fe21afc00507210d6600287c886ab00143c34345800a1d3a19ec00508fd0cd6002873c85b7) (ReplayFast.packedGroup 6 0xeb41849143171e1b243998236818f020436889f70a36016402780748103146c9e08023001205642728081008614b42958a788103031c071854316c202045af40e394de020453840c7971202045c240c58b4a16cc2d6932704c1023618280e2811706ac89f816a80b304cc091403f82b203dc07284e91921009e0638063035603e401f80c5018e023401380e90ce20afa013c0c7035603e407a803f0116009c08f8059031a12ec3178251070d023601f80f501f22dec07c8027007e03ec0468275057d023601380c700b32f1c046826d007e06ac0a7805903f103ee0638027178e0314046803f01f606ac074826d029e222450740e984c603a2013c03f01f206ac08a8027029e092a013c027007e03d407c812f16ba0dc2097c027022a03e407a829b011a022c063803f01f206ac1258279029a4a8208ac063018d009e06280c701ea03ec07c8009035604540138231029a04cc0318acd223e0f8c1bc8453041104560638263018a031c0d580e984ca18dc0b940c5818e00fc07c81ab02a2018c125408d807e4bda045c11f0262031c01f80f503564bdc04580c7068603d4136808d0ae20312045c2350115031e11b803f823e0594494803e818b03d48a480c520f100fe07d804f02ca03d407c8009060a01ac02f8115068a04bc3e380c701d20c143e383a1060a1f1c01f844d024d03a6035805f060a0454097823a818f0454074818b0402115c11d82a300760aa41568c17057213b406342b98526290a156c4eb09ce295a154c8e310e90a8e9b8857b0e2608f42738295052648b441a8819190a4eac299849e8317066c01d80eb26e208f414983d682cb0a8c18280f502ca017c5b84165831603d40d5808b055205940d5819305460f7410e826c8553062c10b41658546013c0c580f9006e03d40d5830502ca171c13182a914ba0672154c4bb272d0a8e02780370cad062e0c6818b05f90a6e3388850852b1da44b542778c9a1d1a114c42f045104d62d882768043006409a400f8042003a096c2fb02590a3e3768744851310dc1c640a187560282142c64f077509de2d086b483672ae40d9899684a71cdc1014095a76e270404a898684932c4c172424593da0da2120c127047508fe48b8eec847b303c9c28158834306840d2897c847349dc1f4423385020b640ce422d8a66462a107cc7d190a14bc549420987d2010a015cf6b00563ba2041c6bf0c0e126a012c7c7004a020c84c41f38ac6225a003c0bb081a001c1d34083810606720f2ccdd048239820ebc019175506260ac8bb512ea06220e5c813008506c63b593b9228d047601a823a800312e40004041823a01020c0c2dd24b9026e00c809a82fb175431e4071919201c20bac181091213b4489416b860a0974017889c8297202c12b411d80d6442a08bc1b1150103c62e38174818b1ce43a08749242a0cd201ac23700c6031401a8671126900d6062811f046e018c00882bf04fa16a401a8223045e098c03485e9006e022426c89430b21031611b8063023a08dc031925d046e018c2ed93130ce208dc03182a70bb602243a490790022447c52d80c502d62cac1558b3d07724cca062c671046e018c15385db0022292c338823700c6480a01dd0c5127600ea055c033015500ee7ef811702ce3f9c0a5837f0076045c19b403b829619bc0788fe7022e031476793cb0075052e86292750032045c0ca83b71fcd03c67ef81cb1fe23f9c08b90c50032272c34189bf040612544d887750eda26f40ed817d138629ec0eb851b0296435c93a80f1269a26ba0ebc1171fde466429089ba822f431408b8fde8397353c7ef40818a8a02020e4c5ab0b4605d2091c10906150266205809880eb01d45b081231711070e1cb8b8f0a7a2dda0d9cae5156506c619c8332832b4d145874181863626720bed34b136105ae56082f502d505d601b861e82bb48445b6410d881e4264119810d0f8d030601b80c0823b0afc08e828081831bb40ba867101e61dc418280c114620c040ae41758ee20c142d585a1127105c618280f30ee20a74060893882db3a8c857838118222034104830e82d7269450982ef13f101e61e0807882d3037c2eb412d860a16842d5812c808b23ac022416780d608da0aec771051e18dc49c4157801211320aac18d07d904fe21181f482770604116413584164912092c37703e5048e29b8b86820f113413c80092191041625582db0a6903de2c180e481df002405340c7818e291a075c91126e210f438940e38e360d82067c06306be348c53b40bf819e0122052cb6f05f9013e052864d009e4e5a052c2bd009f02fc0d5804f014a0d24032824523960cfa05fc0bf0356013c1828131061a0d1c11c80e302e241cc33140bf817e272c0d5804f014a0c14477909b03ca06340c9812f02de01941ad40bf8356013c31b8af1017e48743f1821702dd038e3818dca809f038c027876d05bd013e5cc854f014a06ac032804f02ce054407a808b067e12ec013867b078a021a027c0a5009e019439380ee81c70294075864d01c503ae052806b196e04ec88a404f81d60d240278b9881c701ac88a405b9d3a06ac0b7818d05f9013e07583470692016c08f80a50eda02bc39386490c86013c4e5839c809f0c143a48b3503564fd40b780e3076206348c092bd009e123a075c05b023e2dbc33682fd0149016e02d80d38f96)) (q (ReplayFast.packedGroup 6 0x1a403980d30d221934344812100be019401b83510436146c24381fd000a02c4339834f06ea03240b092571eb90016034807301a61a443268689062a0464011805f042a086c00284b108ae0bec166864504e20c1401b82ed02b206d43ab808307e6023c1958263069e24b419486f30e3221f443f87f70fd6083c0d08860811f09b446e814708160e62041c32d12963492002c02305f6034c348864d0d120b34031826b04ca4aac09084b1062a00141508a0906ea06447ff407380d2020c0398063233e125a039c02300d201cc041808f05f6034c32686890d22018c8cf864504e20c1401b85630ac222149b985050a060b6c0e3839307e612cc0d689a901620d3c1ba85910099023e069806900e61a24322803702e1020e06980730d1201a4322803702e2034c039869101a601a4326804300460bb40ac8c791972279c54c87630342150c04882930b02329494a80b118d101ce034806301a6467c32682ed06fe158c24b8073121501a6041801901a601a401180af175d020e0698069004602bc16e919f014e0c0400c804314f605644d58bab09d64cf2034c0d301060b7401b879301ea4dcc6e082c906a60bb400c804300d2023c4d98be517b61e345e440f580460b7404180f50592106400c8301031103d617d802281070b74069818105920d4c01b81d711523fea036c215004501a6924859080ab16b40f5813480470154036802304ee08da02ac055010601a407b925c8107195c02ac08300aa01b43ba800911d244d2041c083060a09c402a803700261a2403687750c8a03d43a093730c9a03dc0d7800906320d3c13c815f02b603040f7830281070c141388055006e004c344806d0eea191407a937304c6193407b90ef00120c6413c85e507e5015601b8237010601b43ba82710c8a004c344844701f607dc07b806d25da112413c862102320484136913500aa067418f8a3a810708dc00982370c9a03dc036844701f6022410281070c8a03dc976925d01121a24326826d010605c43de9004810703dc08c811f24ba1914326827100da1dd41828207062a03e438483030106232c23140fb801201b207cc6c7077e0baa07bc19500db01b43e582368147014c1e4406d846e01b403182710c8a028c115844d0d2203e404481f70e8203dc181812100220a3405e8155046503de138864503ee1d0408f864d012e0bfc84181f5027e03dc13f85d127ea433c1a740f9823e038407c80a30d2209c4182864500c608ac18182990d8e113492e82790c4204842e880fb049e151c40240fb8d2205b431d828c81f3018c92e811f092e12d458c40a3802601b601b87cb0785004e03682ed0c9a018c5f0925d06fe0b9c05181b3169a016459c8b5301f22394009918a8147018c92e827900da192c7358645060a0224224805101464b34021874b041a065a051c2e7086a0494316823b242227bc56781bd08ee2da2036c64b0c8a018c5f088b724ba0dfc17380f901121bec6ec80510146052403684db0062095c20a40f986fe49745a6823b023a00443389211274611244028b81165903de337864b0c8a0c1417f80970e2e030466c81d5027e09fc86792a081eb0a6419d81c680af06ac84e863511ea04ac02b40e9831a47a2059d0dd048e03fc06d809881473364841914711aa42ba033c03700cd016e013805a8117009c045407b82ee439466e898a80cf01840ca80e9043e01ec03385c7043203da03dc5c7050e4d22033c061032a03a410f821d0b8e0c1403d86470ede0f540a18b470bba019c1ce858f0b1602cc0c2817b089d01ee07a8061032a03a410f85c7059e21e47d09277039206bc91b88cb00f60c1499790a7089e105c0c682570296117a030c061005e03a410c80f501464c249cb40f581d2086402782cf0cae1d949cb406181d203d430a821900c203de96788b480c303a407a8615043e086418280610eca145c1674061860a03a410f80f50c3a185407b80f900c2010c6a789d5047603ec3c5923f165a139c270883713a6019402f86ef031e043441540fb8c1e185430e821f043a0c143b58727050a01943fd826d052e0a2c170834b02b903e631a851724ed03de07480f50c2a018410f8043060a353c11c83e90ed618d40a140f580c203a410c80431a9e019c1f490d900c605a462789d5047613b41484067961e019a074c2591a9e03a4034887281d3189c31182cf18821dac35f86ea8027004c4eb40e58656275c8ee80b081c71edc9228f24818f0c9c514841e810324fc4af824480b30204027805880eb009c8fa40598102016400481c280b3016429b8b1f0012020202cc0810012020428d8075134e2e3c21b814517262e3c5a589a7060a06e40bc832b05262c2c33880590fce08dc1768d3b013e089202cc059170a06e4271809702b10206072808108ce031c53c852b01c629c2063c0e50102150c29680c717110396040838514da150c5be40c78102119c06380e392f2299c10382ab14e9031e04084670a86269c5a5820705562e4a040c237018e02045a289a10c9a0aac5c540c78a3644da040c3af117614e42bb851b12f210dc0638159019e09640408a68819f193411b408181020fdc3139398818f22b43b580c722ca4b4c25584af16ae4f642e680fd219a1c5c1ca80ce818f11cc182870106e61d2435f8285046d020604083050da213b44fb86e1018e) (ReplayFast.packedGroup 6 0x966808d5b08961f9a010c9d7122200846808d5b1a8e13a43f3400f801e0c72010c911004235141168cfe80431cc4645401d8a220202000c0011a9e047c1474003800213d40008d4f000a0522000c06700060074009800500c60004056885b0daa056200ed0330002000c9cb8021003a00140318fdb085a098c12f8ffb1ed6074c015806306c631cc10885f3056500760029397000240cc0108ee9005e00941d5842d159e00741378fdb172a00b47b58221055e09cc1b18ffb0072000c000842d00a608bc5678305110e0d3a01cc1b107a500b6001825b005900be81985c12069009600e8003004a3dac10d8267005b3f6c7fd8363190100960fe826f11020abc3d5877d044e17fc2ca8f930ba61b440f18da91fb601ac5554021a72e000400180630909007600880018002000c00e803700c6090200ed3970003001400e92ed00010076000821d202e09bc0008127206617540fe86d5206a170430088490f6a2ef41098f92800348441379017060a00647b5801d004a07f402f80212066074c09380051fb600b478e80390eba40bc81686d9000100b68198003003213043d487bb00c100860128021043e3f6a010c02500be007480b82ed1ed601240fe826f060a000c00c802f04323e4c06f85d90096166c9338021005a046c78e406184ca43847d8883b2041009600e800300c6112401a401d800a00747ed802502b2000c03080630b8e453401a4061899e40ca012cf6b1fb6082c0159017003201b481984cf004900767b58fdb041600ac137901700321b440128061202e484400c8f6b00563f6c10586d1004a01bc00c8f6b00563f6c10586d1004a405c01b801d164225bc155886880df3f6c7b5802b0006018c0368037054d01b6105826f0032018602481c50f521ed45de82191f2501262e29034804b405c819812702f9000e11b80250426000c0248061000a3f6c819902f0db22de2001c1670092018400189cb07f21a4c3b6902f02ea0d4c7fd404980c208dc002802503fa272c00c80f300da28dc024406d8da23dac8198127202e175456f4049800a06c432b400380c2009400c8141004e3c740368f6b03a6000c05f8049205a03343548fc280db084c11b4003846e0184002806d004e06ac02f8f1d1396216c0a08025037607f400c8f6b03a6019407180bf00921c6c3d8902d0192441c18e8003090e448436a8243016a0c42036c04f0cad018611b8219004b08dc4e58061043a01b413e8281030a064c05c807d043e008688f826f060a3dac7c981fd1fb64b6c80b8bbd0f721ed43e687a900423c7401880250eba3f0c15a902c80db0be4030c23700b7001449b400d8dda0034124405786ea0cc49cb4047869e0dd42c8403f889e00a622686912269009606c81bf07ba2d72011c11b0062047c18283f1080e0e3a00fc11b0c42009c9fb90f1023e10c40308455051d00561108236801b29ac09e400b826e0e0c06d8496800f0b4c8494005800a001c15e4005800e00140278dc10016060416e80d30ce200dc03690ef050218dc98a82f1024e075a005c9ef0c6e001c002804f05e2008c04782dd004a0012003c0230602001c002806302ae008c10d806324ba001c069806300460014006877509b60054021873b006e002c322804f0cfe0bb4093802b047609bc1f280e5032e1d2c580879b2316324200ac00b01a60014031804f004600dc0cc826b024e3fec072823a801b466c034400b800e034c031803707ea018c00380050046002c132826325c6047c16880a48017001c069800500c60c14011842d0012009c0d5925d00be113403281190e36023417e816f008608ec2f2807f005200fc5964007800a009c0068005000e002c0498007001a002c2058005004619b417e400d80c609ac00a400b800a0c14005801f030644fc2cd400b81a61914002866f01d2002c006809f12d1007e0698645000a19bc074918d04e2018c069837b0c8a0c14003869102a6001433780e9004600dc9b981fd04d2099404b8075091627bc0a08305049a1f1c00f84870476064448a93dd1e41007e064848b033608ec48a90ab1e41001e069803700c6007c0cc826513de09040028063003e027c13580d3004600dc5f09373009e0c14029871b00ea001c08c8283008e1c2200ac01f000a013c069801500461a44138864504c627bc1958419006e4dcc337830505da038417d805b0ab201bc0cd8159131a010c5bf817f036900560698325090e008c002801504ce009c01b9373009e0c140fe83010372019408c81fb06d613ec24587c708e2064479093dd1ed9011e237892709a9007e069801f004600dc24a9373000a011c02b839b000f001c08c82fc808f00140698047035619bc01b83d10372467c120405781a60c143848005004e19141388015009e008c1d3892f02120bf40d393d10ab211dc96040478382009602b9210803f00140128cc9003e02f40988254804b034c3378023006e125400a8005009e0c14039811f24ba0bec0d58065008e046401290bf02ee210c08140738c6e190498093e2802b005c00a8305063a008a002c11f000901a622683fe800b01a4192800500e6034c034864d00c6008c1768077005212d203bc077010700dc4a2823b0222042c6488c730452462a002c0050602008a002c073000a020c25a408f83ce447a041c32500d1001603483250046))) (q (q (ReplayFast.packedGroup 6 0x4422386910cde0c1400283cf0c6a005400b82f1053a192c021802b26e21c4c0b182950a6e0a2200bc0090022001400a84450d1e0034032925b002d00560048011088a1a3c006800524ba005400bca73000d005600280090022005409d829d080e005c0d58ad6802f005431a80110d2200341828009088a19bc178864b12a6001414e925d088e1a3c00b804300362e0402c8dbb207d006e044820b1bb2245200bc0090022111400340158c6a0044348800d060a0024222866f05e2192c4a98005053a497420384470d1e085c011859d00a202245c08017207d004601b8009001a19bc15880150d261db40ed8010802b018c003800d0756006a008c3cd0021002600a823700d6001c00483ab001a00dc00dd25d024d00261d58015001a1a3c3c9801b089a03bc11f8009001a010c00c800514e629f41b188e90b21006e1d58028802f01640214015801a001419280150d1e007400d8a730036018c6ec80e1000a192c3228033004a1a3c044826904be099c22683250c9a00341828009005a017c00b8046805b0c94326800d058e109c594855d012208fa012c305154100760318007008600543478325001a00145398005053a056419280150d1e0074326800504421b44012805100c61134006802d0012011a016c063089a1a4434486450c96193418280b1036a002401585e3047a1c341498c7d18ee1fbc54940258da2001434886890c8a192c182802526e100ae0028025825a04e200ec00500c60054226868f064a00340838009003629cc48a823f0416263c021809114c5006e0318006802b0c940318011801a001c01b8126801b004400681668023003400a8037000a00448bb8a9d0062097400d85130196006c00891770062188405689e500a60c14324876d0c860e2c3808e1906b22da200dc015000a00340088a9d22ee00c412e80ad13ca014c01b8305250216b42f38dc106aa0e2c2da8e190016045c0384011806e001400d83a10cde004466e86cd00aa42bc00e81d1005500468a38010803b001400d83a1001a0054002866f04061db401b8be1021e077418280210195006e00a800d060a00442f5805d228e4ecc7188b830cde02f431b839f05e24f8c66480850cde0c141cf82f1040600dc5f09373000a0424010866b18420f9a008c037000a24dc006c015006e0c14002864d0c96018c322829d0022006c24a8be1004a0884550837f0116097c0208053003a0e9c2d68585001a2c1a00ec08b06fe0c14550810916d219ac00e807b06460dd480580eb1fa1009601b801100362f8432280630c960c1400285eb00ba451c9d987090cde01940128b6908f619e2012d1d10226073c857401b8d221a2432280630c960c1400d85eb00ba451c38482e30d4a2da200dc6910d121914031864b060a014c1718741003616b435288d88037001400880370442097c182826900ca018c01686ef0c8a1a24325869100a60b8c2168aa10c9a0dec00a808b053a1c2400d8025023603f4059401b860a1bbc029801b0fd20b040438321030a102c04c82570e1e4b8c23683b2805b100c03c803e804b001412b826904be022c0318a0d071e06bc226870b160e0dd4548819125c2157c57f4015806e009400a8013046e00560358025006e00540179147005a2f84886402f802a00ba010c1ff053d005601280ad00a600dc18285cf04ce02ac0108be1071600546e09280804b00dc01280110d2200141e086df2502028c110872104ce3702012c0110d221a2401b8039073a0d7c1e080151bb200b4857802505e1005600a910c80731b2418286c50e120f641788637000a00dc36683c1170624da00ac01509961a441af803b000a00dc11085cf0151005601b8039002900ee056839c807300141338221002500560028037007243ec00a4039806e016a017c005006e0882016c4cb099a00dc18280050bd601749d9866f073a00b41b3809c805b001432580250c8a0112015c66f060a1a4416d835f0e120bc2012c0050442098c5c140218e86094a00bc665018d003e0d48430800f001447b823b001e08dc1828007214a43bc0c980b9044608bc00b802101121d4c26c4021806e23da00bc8f7001e033a003c8f7001e001c3108016800f23dc11d8671001e08dc01b864d01820764182877526e60024322864b00864ecc4a9802106ae215c003803b140634046798aaf19ee333c68a8101040e04a467c402183de067a003c8f7001e215c0158021144e260c0038a1c80430a940d2815912b62d441698364802f08ec47b80c1001e08dc1828021004a215c01d801717020a942484017a106005a015c8f7001e2c9c15289f4804b23dc0078237006e004c20c86710c9a03041828a1f03da00c401982b704ae46048d8801104463a8c4ac82a5092228f2010c03700261064338864d01820c1459c8cff1a0233ec0108ccf143e07b401882b704ae2abc8d887d919c5008616582f3210600ec9b78017958a03140f88708801f075c11d8671006e003c182864d000a035464189110056192c068800900ca0d041a7837b0099003e11d800501aa00dc18286710c9a320c488802b13c2010c325864501a20094032859b067e0dec00b8c91001e008439c8b3501fa01a4161863b13de0f84463402b808608ec05891dd0d220d0c041402593c210dc648400f92220c144eb89e10042003c01281cb18e5) (ReplayFast.packedGroup 4 0x760318009276610a4475845507bd006e03380038006088200bc30500410036182800c802b0c140f24013860a061a001c003002300249cb4003800a000c12b8dd906ba09ea001d2eb23e600446ec864d003e073432680028023047c01380111b121bb40654011823e38bc0388dd91c5e02240138033040a07340048056801b01940d7805f071d000e01e8b9904be1f749cb400180023aac7808f050006003475b888f05763bfc3d89107093237140668ec90d5203243d787d7000a3b3436b82f705960b12006c0411dd1002e32b8009801a002c0318009032a026a006c00b00121064006866f056200dc349876d01ae0f32005c0090832003401b800b002219bc15886930eda076c09380068023004426d800880170014182864d006e002420c800d092a004c00884db0cde105400580bb03fe01941b3814b03e500461fd80088017002420c800d0cde0784158400980220024222801524ba013c1828005053a19343218649088e1a44337800d12a6005c0e3837d073a16d437e8701001604140db81170336403200bc0150c9a08dc00a86430c920c14363874100221a4400484450d1e001432680e71772030a00ac0090cde003400a8417016e06340088445088e1a3c182800507fa07fc1b3814b219249741b786ed0086066c57f40158012)) (q (ReplayFast.packedGroup 3 0x4edc98d81a30a720f6c4db4013846e003e007800500ce1bb2007c0630012003c313800908aa0054003400f801e018c0048005002616842e385cd0b9e193c001938d08aa014400381270142451c5c18b23002e098c1ba80708027018c002801b001e018c0048455000e019c032837b024e4ecc8a3805d0bd638c45c1801d0cf2034431b88ed08f6004a00ec67b26cd003e0318007003e018c004800f08aa0056173828d01da00d2007c06300121154007800500c6007c00181e9025a0194641837b00c6001409383a712fe42f400e8014801f0014031801f19060024327800f08aa2c4c627401f80c60024078812d0c4d) (q (ReplayFast.packedGroup 2 0x1400480071732077c118800304e60032003c2dd000e0b740c0800913de10b422781268003003c0b3800f0016003c004804f002610c422a80dd014e010c00c800700022edc5418e070129004e00286ed0ed6004c027800f001200142f785c70c1e10c422a906b21b2029c0218019176e00043fd8a7b1506) (ReplayFast.packedGroup 0 0x19c00882dd0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28259 : (runProg 6 (evenMask 217) (s28259,get4 s28259 0) p28259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h34 h68 h72 h76 h88 h90 h96 h102 h108 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,(R Z7693 u34 34),(R u1 Z3 1)⟩,⟨Z972,(R Z4846 u72 72),Z972,Z972⟩,⟨Z2002,Z5412,Z2002,Z2002⟩,⟨Z2671,(R Z6254 u34 34),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),Z5081,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2133,(R (R (R Z5539 u26 26) u90 90) u96 96),Z2133,Z2133⟩,⟨(R u24 Z2877 24),(R Z6636 u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4388 u26 26) u90 90) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1440 76),(R Z5213 u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2326,(R Z5716 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R Z7017 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4757 u72 72) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1770,Z5299,Z1770,Z1770⟩,⟨Z2477,(R Z5816 u102 102),Z2477,Z2477⟩,⟨Z3327,(R Z7284 u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R Z7741 u34 34),(R u65 Z31 65)⟩,⟨(R Z1018 u88 88),(R Z4864 u72 72),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2034,(R (R Z5429 u26 26) u90 90),Z2034,Z2034⟩,⟨Z2695,Z6436,Z2695,Z2695⟩⟩,⟨⟨(R Z294 u72 72),(R Z4032 u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u24 Z1197 24),(R (R Z5114 u26 26) u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R Z2162 u34 34),(R (R (R Z5555 u26 26) u90 90) u102 102),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2952 113),(R Z6700 u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),(R Z4538 u96 96),(R u76 (R u68 Z608 68) 76),(R u76 (R u68 Z608 68) 76)⟩,⟨Z1494,(R (R Z5232 u26 26) u90 90),Z1494,Z1494⟩,⟨Z2351,(R Z5740 u96 96),Z2351,Z2351⟩,⟨(R u118 Z3212 118),(R (R Z7132 u34 34) u108 108),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4780 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1812,Z5324,Z1812,Z1812⟩,⟨(R u113 Z2525 113),Z5858,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R Z7389 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R (R Z7760 u34 34) u108 108),(R u65 Z71 65)⟩,⟨Z1071,(R Z4883 u72 72),Z1071,Z1071⟩,⟨Z2050,(R Z5473 u102 102),Z2050,Z2050⟩,⟨(R u113 Z2745 113),(R Z6538 u34 34),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4176,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1282 u90 90),Z5156,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,(R (R Z5580 u26 26) u90 90),Z2198,Z2198⟩,⟨(R u127 Z3050 127),Z6935,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z671,(R Z4608 u102 102),Z671,Z671⟩,⟨(R Z1525 u26 26),(R Z5262 u96 96),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2367,Z5768,Z2367,Z2367⟩,⟨(R u127 Z3253 127),Z7185,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z885 u26 26),(R Z4797 u72 72),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1851 68),Z5349,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2543 49),Z6092,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3524,(R Z7588 u34 34),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3847,(R Z7839 u122 122),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1110,Z5058,Z1110,Z1110⟩,⟨Z2090,(R (R Z5520 u26 26) u90 90),Z2090,Z2090⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4250,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1387,(R (R Z5194 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2247,Z5645,Z2247,Z2247⟩,⟨Z3097,Z6989,Z3097,Z3097⟩⟩,⟨⟨Z712,Z4682,Z712,Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5280 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2399 u102 102),(R Z5792 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3270 63),(R Z7243 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z940,(R (R (R Z4816 u26 26) u72 72) u90 90),Z940,Z940⟩,⟨(R Z1918 u102 102),Z5379,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2624 113),Z6160,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3613,(R Z7648 u34 34),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7713 u108 108),(R u1 Z18 1)⟩,⟨Z979,(R (R Z4852 u72 72) u96 96),Z979,Z979⟩,⟨Z2009,Z5417,Z2009,Z2009⟩,⟨Z2679,Z6280,Z2679,Z2679⟩⟩,⟨⟨Z247,(R Z3980 u72 72),Z247,Z247⟩,⟨(R u24 Z1185 24),Z5090,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2137,(R (R Z5543 u26 26) u90 90),Z2137,Z2137⟩,⟨(R u118 Z2888 118),(R Z6654 u108 108),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4404 u26 26) u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1453,Z5220,Z1453,Z1453⟩,⟨Z2330,(R (R Z5723 u96 96) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3164 127),(R (R Z7030 u108 108) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4767 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1774,Z5306,Z1774,Z1774⟩,⟨Z2495,Z5828,Z2495,Z2495⟩,⟨Z3392,(R Z7291 u122 122),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R Z7745 u34 34),(R u1 Z40 1)⟩,⟨Z1045,(R (R Z4868 u72 72) u102 102),Z1045,Z1045⟩,⟨Z2038,Z5441,Z2038,Z2038⟩,⟨Z2699,Z6468,Z2699,Z2699⟩⟩,⟨⟨(R Z298 u102 102),(R Z4040 u72 72),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u24 Z1201 24),Z5131,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2180,(R (R Z5559 u26 26) u90 90),Z2180,Z2180⟩,⟨(R u113 Z2958 113),(R Z6891 u34 34),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z622 15),Z4560,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z5238 u102 102),Z1499,Z1499⟩,⟨Z2355,(R Z5749 u96 96),Z2355,Z2355⟩,⟨(R Z3226 u122 122),(R Z7153 u108 108),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4784 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,(R (R (R Z5329 u26 26) u90 90) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2529 113),Z6032,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R Z7429 u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,(R (R Z7767 u34 34) u122 122),(R u1 Z103 1)⟩,⟨Z1076,(R Z4889 u72 72),Z1076,Z1076⟩,⟨Z2073,Z5496,Z2073,Z2073⟩,⟨(R u118 Z2790 118),(R Z6544 u34 34),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z406,Z4188,Z406,Z406⟩,⟨Z1287,(R Z5163 u102 102),Z1287,Z1287⟩,⟨Z2214,(R (R Z5584 u26 26) u90 90),Z2214,Z2214⟩,⟨(R u127 Z3061 127),Z6964,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z694,(R Z4620 u102 102),Z694,Z694⟩,⟨Z1546,(R Z5266 u96 96),Z1546,Z1546⟩,⟨Z2378,Z5775,Z2378,Z2378⟩,⟨(R u127 Z3257 127),(R Z7192 u34 34),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z889 u26 26),(R (R Z4802 u72 72) u96 96),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u68 Z1860 68),(R Z5363 u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2570 113),Z6108,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3553,(R Z7594 u34 34),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3858,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R u118 Z1121 118),Z5063,(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨Z2108,(R (R Z5525 u26 26) u90 90),Z2108,Z2108⟩,⟨(R u63 Z2826 63),Z6588,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨Z1392,Z5198,Z1392,Z1392⟩,⟨Z2254,(R Z5659 u96 96),Z2254,Z2254⟩,⟨(R Z3119 u122 122),(R Z6994 u34 34),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z716,Z4698,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5284 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5797 u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7249 u34 34),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z951,(R (R (R Z4820 u26 26) u72 72) u90 90),Z951,Z951⟩,⟨Z1926,(R Z5383 u102 102),Z1926,Z1926⟩,⟨(R u113 Z2635 113),Z6186,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3618,Z7669,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,(R (R Z7726 u108 108) u122 122),(R u65 Z22 65)⟩,⟨(R u24 Z988 24),(R (R Z4856 u72 72) u96 96),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2025,(R (R Z5421 u26 26) u90 90),Z2025,Z2025⟩,⟨Z2684,(R Z6310 u34 34),Z2684,Z2684⟩⟩,⟨⟨Z262,(R (R (R Z3996 u26 26) u72 72) u90 90),Z262,Z262⟩,⟨(R u24 Z1189 24),(R (R Z5103 u26 26) u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2143,(R (R Z5547 u26 26) u90 90),Z2143,Z2143⟩,⟨(R u118 Z2899 118),(R Z6672 u122 122),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4420 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,(R (R (R Z5224 u26 26) u90 90) u96 96),Z1479,Z1479⟩,⟨Z2342,(R Z5728 u96 96),Z2342,Z2342⟩,⟨Z3177,(R Z7048 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z750 79),(R Z4771 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,Z5310,Z1796,Z1796⟩,⟨Z2504,Z5835,Z2504,Z2504⟩,⟨Z3415,(R Z7348 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3758,(R Z7750 u34 34),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1052,(R (R Z4873 u72 72) u102 102),Z1052,Z1052⟩,⟨Z2042,(R Z5458 u96 96),Z2042,Z2042⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z6490 u122 122),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4136 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1205 24),(R (R Z5139 u96 96) u102 102),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z5566 u26 26) u90 90),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z2982,Z6905,Z2982,Z2982⟩⟩,⟨⟨(R u79 Z647 79),Z4576,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R Z5249 u102 102),Z1504,Z1504⟩,⟨Z2359,(R Z5754 u102 102),Z2359,Z2359⟩,⟨(R u63 Z3237 63),Z7175,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4788 u72 72) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1826,(R (R Z5334 u26 26) u90 90),Z1826,Z1826⟩,⟨(R u113 Z2533 113),Z6058,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R Z7446 u34 34),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3800,Z7799,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1081,(R Z4894 u72 72),Z1081,Z1081⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R (R Z5510 u26 26) u90 90) u96 96),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u118 (R Z2800 u102 102) 118),(R (R Z6550 u34 34) u108 108),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4199 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1364,Z5174,Z1364,Z1364⟩,⟨(R Z2236 u108 108),(R (R Z5599 u96 96) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z6978,Z3071,Z3071⟩⟩,⟨⟨Z704,Z4644,Z704,Z704⟩,⟨(R Z1550 u96 96),Z5271,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2386,Z5781,Z2386,Z2386⟩,⟨(R u127 Z3261 127),Z7216,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4806 u72 72),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨Z1873,(R Z5368 u96 96),Z1873,Z1873⟩,⟨(R u113 Z2577 113),(R Z6132 u34 34),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3575,(R Z7633 u34 34),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3866,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1130 24),Z5068,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2113,(R (R Z5531 u26 26) u90 90),Z2113,Z2113⟩,⟨(R u127 Z2841 127),Z6608,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4328 u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1401,Z5205,Z1401,Z1401⟩,⟨(R Z2268 u12 12),(R (R Z5708 u96 96) u102 102),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6998 u34 34),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z720,Z4720,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5289,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5803 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z7256 u34 34) u122 122),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z962,(R (R (R Z4825 u26 26) u72 72) u90 90),Z962,Z962⟩,⟨(R (R Z1945 u34 34) u54 54),(R Z5387 u102 102),(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨Z2661,(R Z6196 u34 34),Z2661,Z2661⟩,⟨Z3644,(R Z7679 u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7735 u34 34),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),(R Z4860 u72 72),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,(R (R Z5425 u26 26) u90 90),Z2030,Z2030⟩,⟨Z2691,(R Z6410 u34 34),Z2691,Z2691⟩⟩,⟨⟨Z270,(R (R Z4016 u72 72) u102 102),Z270,Z270⟩,⟨(R u24 Z1193 24),(R (R Z5108 u26 26) u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2152,(R (R (R Z5551 u26 26) u90 90) u102 102),Z2152,Z2152⟩,⟨(R u49 Z2921 49),(R Z6680 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4488,(R u76 (R u68 Z599 68) 76),(R u76 (R u68 Z599 68) 76)⟩,⟨Z1483,(R (R Z5228 u26 26) u90 90),Z1483,Z1483⟩,⟨Z2347,(R Z5734 u96 96),Z2347,Z2347⟩,⟨(R Z3201 u54 54),(R Z7118 u34 34),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4776 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1800,Z5314,Z1800,Z1800⟩,⟨(R u49 Z2511 49),Z5845,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3452,Z7367,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7755 u34 34),(R u65 Z67 65)⟩,⟨Z1063,(R Z4879 u72 72),Z1063,Z1063⟩,⟨Z2046,(R Z5464 u102 102),Z2046,Z2046⟩,⟨(R u113 Z2738 113),(R Z6514 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z4160,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,(R Z5147 u96 96),Z1273,Z1273⟩,⟨Z2191,(R (R Z5571 u26 26) u90 90),Z2191,Z2191⟩,⟨(R u63 Z3025 63),(R Z6912 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4592 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1514,(R Z5258 u96 96),Z1514,Z1514⟩,⟨Z2363,(R Z5759 u102 102),Z2363,Z2363⟩,⟨(R u127 Z3249 127),Z7181,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4793 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1843 u4 4),(R (R Z5338 u26 26) u90 90),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u113 Z2537 113),Z6076,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3503,Z7464,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R (R Z7826 u108 108) u122 122),(R u65 Z128 65)⟩,⟨(R u24 Z1090 24),(R Z4900 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2084,(R (R Z5515 u26 26) u90 90),Z2084,Z2084⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6558 u34 34),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R u65 Z440 65),Z4222,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1375,Z5189,Z1375,Z1375⟩,⟨Z2241,Z5615,Z2241,Z2241⟩,⟨Z3091,Z6983,Z3091,Z3091⟩⟩,⟨⟨Z708,Z4668,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5276,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2395 u102 102),Z5786,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3266 63),Z7234,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z917,(R Z4811 u72 72),Z917,Z917⟩,⟨Z1891,(R Z5373 u102 102),Z1891,Z1891⟩,⟨(R u49 Z2610 49),Z6148,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3589,(R Z7643 u34 34),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3875,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,Z5072,Z1174,Z1174⟩,⟨Z2122,(R (R (R Z5535 u26 26) u90 90) u96 96),Z2122,Z2122⟩,⟨(R u127 Z2850 127),Z6620,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 Z496 76),(R (R (R Z4378 u26 26) u90 90) u96 96),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5209,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2313,(R Z5712 u96 96),Z2313,Z2313⟩,⟨(R u63 Z3128 63),Z7003,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4751 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1760 u102 102),Z5295,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2465,(R Z5810 u102 102),Z2465,Z2465⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩,⟨⟨Z967,(R Z4836 u72 72),Z967,Z967⟩,⟨Z1989,Z5394,Z1989,Z1989⟩,⟨Z2667,Z6222,Z2667,Z2667⟩,⟨Z3661,(R Z7689 u34 34),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R Z7694 u34 34),(R u1 Z5 1)⟩,⟨Z974,(R (R Z4849 u72 72) u96 96),Z974,Z974⟩,⟨Z2004,Z5413,Z2004,Z2004⟩,⟨Z2672,(R Z6256 u34 34),Z2672,Z2672⟩⟩,⟨⟨(R u65 Z238 65),Z3881,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,Z5084,Z1181,Z1181⟩,⟨Z2134,(R (R (R Z5540 u26 26) u90 90) u96 96),Z2134,Z2134⟩,⟨(R u24 Z2878 24),Z6640,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4392 u26 26) u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5215,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2327,(R (R Z5717 u96 96) u102 102),Z2327,Z2327⟩,⟨(R u127 Z3154 127),Z7019,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4758 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1771,Z5301,Z1771,Z1771⟩,⟨Z2478,Z5819,Z2478,Z2478⟩,⟨Z3375,(R (R Z7286 u108 108) u122 122),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R Z7742 u34 34),(R u65 Z32 65)⟩,⟨Z1023,(R Z4865 u72 72),Z1023,Z1023⟩,⟨Z2035,(R (R Z5430 u26 26) u90 90),Z2035,Z2035⟩,⟨Z2696,Z6450,Z2696,Z2696⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4034 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1198 24),(R Z5116 u96 96),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2167,(R (R (R Z5556 u26 26) u90 90) u102 102),Z2167,Z2167⟩,⟨(R u113 Z2953 113),(R Z6706 u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4542 u96 96),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1495,(R (R Z5233 u26 26) u90 90),Z1495,Z1495⟩,⟨Z2352,(R Z5741 u96 96),Z2352,Z2352⟩,⟨(R u118 Z3217 118),(R Z7133 u34 34),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4781 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,Z5325,Z1813,Z1813⟩,⟨(R u113 Z2526 113),Z5865,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,Z7392,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3769,(R (R (R Z7762 u34 34) u108 108) u122 122),(R u1 Z100 1)⟩,⟨Z1072,(R Z4885 u72 72),Z1072,Z1072⟩,⟨Z2061,(R Z5477 u102 102),Z2061,Z2061⟩,⟨(R u118 Z2781 118),(R Z6540 u34 34),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u24 Z367 24),Z4178,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R Z1283 u90 90),(R Z5158 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2203,(R (R Z5581 u26 26) u90 90),Z2203,Z2203⟩,⟨(R u127 Z3051 127),(R Z6936 u34 34),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z676,(R Z4610 u102 102),Z676,Z676⟩,⟨Z1534,(R Z5263 u96 96),Z1534,Z1534⟩,⟨Z2368,Z5770,Z2368,Z2368⟩,⟨(R u127 Z3254 127),(R Z7187 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z886 u26 26),(R Z4798 u72 72),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u68 Z1854 68),(R Z5352 u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2545 49),(R Z6100 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,(R Z7590 u34 34),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3848,(R (R Z7845 u108 108) u122 122),(R u68 Z177 68)⟩,⟨(R u118 Z1111 118),(R (R Z5059 u26 26) u90 90),(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2093,(R (R (R Z5521 u26 26) u90 90) u96 96),Z2093,Z2093⟩,⟨(R u63 Z2815 63),Z6576,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4259 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1388,Z5195,Z1388,Z1388⟩,⟨Z2248,(R Z5653 u96 96),Z2248,Z2248⟩,⟨Z3106,(R Z6991 u122 122),Z3106,Z3106⟩⟩,⟨⟨Z713,Z4688,Z713,Z713⟩,⟨(R u24 Z1617 24),(R Z5281 u102 102),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2400 u102 102),(R Z5793 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3271 63),Z7245,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z948,(R (R (R (R Z4817 u26 26) u72 72) u90 90) u102 102),Z948,Z948⟩,⟨(R Z1919 u102 102),Z5380,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2632 113),(R Z6168 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z7649 u34 34),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,Z7714,(R u65 Z19 65)⟩,⟨(R u24 Z981 24),(R (R Z4853 u72 72) u96 96),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2010,(R (R Z5418 u26 26) u90 90),Z2010,Z2010⟩,⟨Z2680,(R Z6290 u122 122),Z2680,Z2680⟩⟩,⟨⟨Z251,(R Z3982 u72 72),Z251,Z251⟩,⟨(R u24 Z1186 24),(R Z5091 u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2139,(R (R Z5544 u26 26) u90 90),Z2139,Z2139⟩,⟨Z2891,(R Z6656 u108 108),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4408 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z5221,Z1470,Z1470⟩,⟨Z2331,(R (R Z5724 u96 96) u102 102),Z2331,Z2331⟩,⟨(R u127 Z3165 127),Z7037,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4768 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1775,Z5307,Z1775,Z1775⟩,⟨(R Z2501 u108 108),Z5830,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3395,Z7329,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R (R Z7747 u34 34) u122 122),(R u1 Z41 1)⟩,⟨Z1046,(R (R Z4869 u72 72) u102 102),Z1046,Z1046⟩,⟨Z2039,(R Z5454 u96 96),Z2039,Z2039⟩,⟨Z2700,(R Z6474 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4044 u72 72),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨(R u24 Z1202 24),Z5134,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5562 u26 26) u90 90),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R Z2961 u122 122),Z6894,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4564,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1500,Z5244,Z1500,Z1500⟩,⟨Z2356,(R Z5750 u96 96),Z2356,Z2356⟩,⟨(R u63 Z3232 63),(R Z7163 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4785 u26 26) u72 72) u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1818,(R (R Z5330 u26 26) u90 90),Z1818,Z1818⟩,⟨(R u113 Z2530 113),Z6034,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z7434 u34 34),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7777 u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1077 24),(R Z4890 u72 72),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R Z2077 u102 102),Z5503,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u118 Z2792 118),(R Z6546 u34 34),(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u1 Z411 1),Z4194,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1341,(R Z5164 u102 102),Z1341,Z1341⟩,⟨Z2229,(R (R Z5586 u26 26) u90 90),Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z6971,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z695,Z4624,Z695,Z695⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5267 u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2380,Z5777,Z2380,Z2380⟩,⟨(R u127 Z3258 127),Z7195,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z902,(R Z4803 u72 72),Z902,Z902⟩,⟨(R u68 Z1863 68),(R (R Z5364 u96 96) u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2571 113),Z6112,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3557,(R (R Z7596 u34 34) u122 122),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3860,(R u76 (R u68 Z187 68) 76),(R u76 (R u68 Z187 68) 76)⟩,⟨(R u118 Z1122 118),(R Z5064 u102 102),(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2109,(R (R Z5528 u26 26) u90 90),Z2109,Z2109⟩,⟨(R u127 Z2834 127),Z6592,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),Z4308,(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1393,(R Z5199 u102 102),Z1393,Z1393⟩,⟨Z2256,(R Z5661 u96 96),Z2256,Z2256⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6995 u34 34),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z717,Z4704,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5285,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5798 u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7250 u34 34),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z952,(R (R (R Z4822 u26 26) u72 72) u90 90),Z952,Z952⟩,⟨Z1928,(R Z5384 u102 102),Z1928,Z1928⟩,⟨(R u113 Z2636 113),Z6190,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3619,Z7670,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3703,(R Z7731 u122 122),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R (R Z4857 u72 72) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2027,(R (R (R Z5422 u26 26) u90 90) u102 102),Z2027,Z2027⟩,⟨Z2687,(R Z6312 u34 34),Z2687,Z2687⟩⟩,⟨⟨Z263,(R (R Z4006 u72 72) u96 96),Z263,Z263⟩,⟨(R u24 Z1190 24),(R (R (R Z5104 u26 26) u90 90) u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2146,(R (R Z5548 u26 26) u90 90),Z2146,Z2146⟩,⟨(R Z2910 u88 88),(R Z6674 u108 108),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4436 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R (R Z5225 u26 26) u90 90),Z1480,Z1480⟩,⟨Z2343,(R Z5729 u96 96),Z2343,Z2343⟩,⟨Z3196,Z7050,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4773 u72 72) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,Z5311,Z1797,Z1797⟩,⟨(R Z2505 u108 108),Z5839,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3417,(R Z7355 u34 34),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3759,(R Z7751 u34 34),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1053,(R (R Z4874 u72 72) u102 102),Z1053,Z1053⟩,⟨Z2043,(R Z5460 u96 96),Z2043,Z2043⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6492 u122 122),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4144,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,(R Z5141 u96 96),Z1235,Z1235⟩,⟨(R Z2187 u122 122),(R (R Z5568 u26 26) u90 90),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2989 u26 26),Z6906,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z648 79),Z4578,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1508,Z5252,Z1508,Z1508⟩,⟨Z2360,(R Z5755 u102 102),Z2360,Z2360⟩,⟨(R u63 Z3240 63),Z7176,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4789 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1835,(R (R Z5335 u26 26) u90 90),Z1835,Z1835⟩,⟨(R u113 Z2534 113),(R Z6062 u34 34),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R (R Z7448 u34 34) u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3823,(R Z7818 u108 108),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1082,(R Z4895 u72 72),Z1082,Z1082⟩,⟨(R Z2081 u72 72),(R (R Z5511 u26 26) u90 90),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u118 Z2801 118),(R (R Z6551 u34 34) u108 108),(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4210 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1366,Z5177,Z1366,Z1366⟩,⟨(R Z2237 u108 108),(R Z5605 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3085,Z6979,Z3085,Z3085⟩⟩,⟨⟨Z705,Z4652,Z705,Z705⟩,⟨(R (R Z1552 u90 90) u96 96),Z5273,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2387,Z5783,Z2387,Z2387⟩,⟨(R u127 Z3263 127),Z7227,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z913,(R Z4807 u72 72),Z913,Z913⟩,⟨Z1874,(R Z5369 u96 96),Z1874,Z1874⟩,⟨Z2594,Z6136,Z2594,Z2594⟩,⟨Z3579,(R Z7638 u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3868,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨Z2115,(R (R (R Z5532 u26 26) u90 90) u96 96),Z2115,Z2115⟩,⟨(R u127 Z2846 127),(R Z6610 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4336 u102 102),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨Z1403,Z5206,Z1403,Z1403⟩,⟨Z2300,(R Z5709 u96 96),Z2300,Z2300⟩,⟨Z3124,(R (R Z7000 u34 34) u122 122),Z3124,Z3124⟩⟩,⟨⟨Z721,Z4722,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5292,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5805 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7260 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z964,(R (R Z4827 u72 72) u96 96),Z964,Z964⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z5388 u102 102),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨Z2664,(R Z6214 u108 108),Z2664,Z2664⟩,⟨Z3654,Z7682,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3716,(R (R Z7736 u34 34) u108 108),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),(R Z4861 u72 72),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2031,(R (R Z5426 u26 26) u90 90),Z2031,Z2031⟩,⟨Z2692,(R Z6412 u34 34),Z2692,Z2692⟩⟩,⟨⟨Z272,(R Z4018 u72 72),Z272,Z272⟩,⟨(R u24 Z1194 24),(R (R Z5111 u26 26) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2155,(R (R (R Z5552 u26 26) u90 90) u102 102),Z2155,Z2155⟩,⟨(R u49 Z2926 49),(R (R Z6686 u108 108) u122 122),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4500,(R u76 (R u68 Z602 68) 76),(R u76 (R u68 Z602 68) 76)⟩,⟨Z1490,(R (R Z5229 u26 26) u90 90),Z1490,Z1490⟩,⟨Z2348,(R Z5735 u96 96),Z2348,Z2348⟩,⟨(R Z3202 u54 54),(R Z7123 u108 108),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4777 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z5316 u96 96),Z1808,Z1808⟩,⟨(R u49 Z2514 49),Z5848,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R Z7378 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7756 u34 34),(R u65 Z68 65)⟩,⟨Z1064,(R Z4880 u72 72),Z1064,Z1064⟩,⟨Z2047,Z5466,Z2047,Z2047⟩,⟨(R u113 Z2739 113),Z6520,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4164,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,(R Z5148 u102 102),Z1274,Z1274⟩,⟨Z2192,(R (R Z5573 u26 26) u90 90),Z2192,Z2192⟩,⟨(R u63 Z3037 63),Z6914,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4596 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1515,(R (R Z5259 u96 96) u102 102),Z1515,Z1515⟩,⟨Z2364,Z5763,Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z7182,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4794 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1844 u4 4) u34 34),(R (R Z5339 u26 26) u90 90),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨(R u113 Z2538 113),(R Z6082 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,(R Z7469 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,Z7827,(R u65 Z129 65)⟩,⟨Z1107,(R Z4901 u72 72),Z1107,Z1107⟩,⟨Z2086,(R (R Z5517 u26 26) u90 90),Z2086,Z2086⟩,⟨(R u118 (R Z2805 u102 102) 118),(R Z6560 u34 34),(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨(R u65 Z441 65),Z4228,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,Z5190,Z1376,Z1376⟩,⟨Z2243,(R Z5621 u102 102),Z2243,Z2243⟩,⟨Z3094,Z6984,Z3094,Z3094⟩⟩,⟨⟨Z709,Z4672,Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5277 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2396 u102 102),Z5788,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3267 63),Z7235,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z922,(R (R (R Z4813 u26 26) u72 72) u90 90),Z922,Z922⟩,⟨Z1897,Z5374,Z1897,Z1897⟩,⟨(R u113 Z2621 113),(R Z6150 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3595,(R Z7645 u34 34),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3876,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),(R (R Z5074 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2125,(R (R (R Z5536 u26 26) u90 90) u96 96),Z2125,Z2125⟩,⟨(R u127 Z2852 127),(R Z6628 u122 122),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u76 Z498 76),(R (R (R Z4380 u26 26) u90 90) u96 96),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u76 Z1428 76),Z5210,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2318,(R Z5713 u96 96),Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z7004 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4752 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),Z5296,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2466,(R Z5811 u102 102),Z2466,Z2466⟩,⟨Z3318,(R Z7277 u122 122),Z3318,Z3318⟩⟩,⟨⟨Z969,(R (R Z4838 u72 72) u96 96),Z969,Z969⟩,⟨Z1990,Z5404,Z1990,Z1990⟩,⟨Z2668,Z6224,Z2668,Z2668⟩,⟨Z3666,(R Z7690 u34 34),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3682,(R (R Z7696 u34 34) u122 122),(R u1 Z6 1)⟩,⟨(R u24 Z975 24),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2006,Z5414,Z2006,Z2006⟩,⟨Z2673,(R Z6274 u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1183 24),Z5086,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2135,(R (R (R Z5541 u26 26) u90 90) u96 96),Z2135,Z2135⟩,⟨(R Z2880 u54 54),Z6644,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4396 u26 26) u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1447,Z5218,Z1447,Z1447⟩,⟨Z2328,(R (R Z5719 u96 96) u102 102),Z2328,Z2328⟩,⟨(R u127 Z3162 127),(R Z7021 u122 122),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4765 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1772,Z5302,Z1772,Z1772⟩,⟨Z2479,Z5824,Z2479,Z2479⟩,⟨Z3376,Z7287,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R (R Z7743 u34 34) u108 108),(R u65 Z34 65)⟩,⟨Z1038,(R Z4866 u72 72),Z1038,Z1038⟩,⟨Z2036,Z5431,Z2036,Z2036⟩,⟨Z2697,(R Z6454 u34 34),Z2697,Z2697⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4036 u72 72),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u24 Z1199 24),(R Z5118 u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2169,(R (R (R Z5557 u26 26) u90 90) u102 102),Z2169,Z2169⟩,⟨(R u113 Z2955 113),(R Z6708 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z618,(R Z4544 u96 96),Z618,Z618⟩,⟨Z1496,(R (R Z5234 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2353,(R Z5747 u96 96),Z2353,Z2353⟩,⟨(R u118 Z3218 118),(R Z7134 u34 34),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4782 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1814,(R (R Z5327 u26 26) u90 90),Z1814,Z1814⟩,⟨(R u113 Z2527 113),(R Z5914 u34 34),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R Z7396 u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,(R Z7763 u34 34),(R u1 Z101 1)⟩,⟨Z1074,(R Z4886 u72 72),Z1074,Z1074⟩,⟨Z2062,Z5484,Z2062,Z2062⟩,⟨(R u118 Z2783 118),(R Z6541 u34 34),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u24 Z369 24),Z4180,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1285 u90 90),(R Z5160 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2204,(R (R Z5582 u26 26) u90 90),Z2204,Z2204⟩,⟨(R u127 Z3056 127),Z6939,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R Z4612 u102 102),Z688,Z688⟩,⟨Z1535,(R Z5264 u96 96),Z1535,Z1535⟩,⟨Z2375,Z5772,Z2375,Z2375⟩,⟨(R u127 Z3255 127),Z7190,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z887,(R (R (R Z4799 u26 26) u72 72) u90 90),Z887,Z887⟩,⟨Z1856,Z5356,Z1856,Z1856⟩,⟨(R u49 Z2550 49),Z6104,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3546,(R Z7591 u34 34),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3849,(R u76 (R u68 Z181 68) 76),(R u76 (R u68 Z181 68) 76)⟩,⟨(R u118 Z1112 118),Z5060,(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2095,(R (R Z5522 u26 26) u90 90),Z2095,Z2095⟩,⟨(R u63 Z2820 63),(R Z6582 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4260 u26 26) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1389,Z5196,Z1389,Z1389⟩,⟨Z2250,(R (R Z5654 u96 96) u102 102),Z2250,Z2250⟩,⟨Z3115,(R Z6992 u34 34),Z3115,Z3115⟩⟩,⟨⟨Z714,Z4692,Z714,Z714⟩,⟨Z1629,(R Z5282 u102 102),Z1629,Z1629⟩,⟨Z2401,(R Z5794 u102 102),Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7247 u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z949,(R (R (R Z4818 u26 26) u72 72) u90 90),Z949,Z949⟩,⟨(R Z1920 u102 102),Z5381,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2633 113),Z6170,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R (R Z7651 u34 34) u122 122),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7723 u108 108),(R u65 Z20 65)⟩,⟨(R u24 Z983 24),(R (R Z4854 u72 72) u96 96),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2016,(R (R Z5419 u26 26) u90 90),Z2016,Z2016⟩,⟨Z2681,(R Z6292 u122 122),Z2681,Z2681⟩⟩,⟨⟨Z260,(R Z3992 u72 72),Z260,Z260⟩,⟨(R u24 Z1187 24),Z5099,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2140,(R (R Z5545 u26 26) u90 90),Z2140,Z2140⟩,⟨(R u118 Z2896 118),Z6660,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4414 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,(R (R Z5222 u26 26) u90 90),Z1471,Z1471⟩,⟨Z2339,(R Z5725 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3166 127),Z7042,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4769 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,Z5308,Z1789,Z1789⟩,⟨(R Z2502 u108 108),Z5832,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3397,Z7340,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7748 u34 34),(R u1 Z43 1)⟩,⟨Z1048,(R (R Z4870 u72 72) u102 102),Z1048,Z1048⟩,⟨Z2040,(R (R Z5455 u96 96) u102 102),Z2040,Z2040⟩,⟨(R u49 Z2713 49),(R Z6476 u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z300,Z4122,Z300,Z300⟩,⟨(R u24 Z1203 24),Z5136,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2184 u108 108),(R (R Z5563 u26 26) u90 90),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2976,Z6902,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z645 79),Z4568,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,(R Z5247 u96 96),Z1502,Z1502⟩,⟨Z2357,(R Z5752 u96 96),Z2357,Z2357⟩,⟨(R u63 Z3233 63),(R Z7164 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4786 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1823,(R (R (R Z5331 u26 26) u90 90) u102 102),Z1823,Z1823⟩,⟨(R u113 Z2531 113),Z6042,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z7439 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3797,Z7778,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1078 24),(R Z4891 u72 72),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5504,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u118 Z2794 118),(R Z6548 u34 34),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4197 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5170,Z1343,Z1343⟩,⟨Z2230,(R Z5589 u102 102),Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z6975,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z702,Z4634,Z702,Z702⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5268 u102 102),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2381,Z5778,Z2381,Z2381⟩,⟨(R u127 Z3259 127),(R Z7197 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z903,(R (R Z4804 u72 72) u102 102),Z903,Z903⟩,⟨(R Z1865 u108 108),(R Z5365 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6120,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3559,Z7608,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3861,(R (R u68 Z190 68) u72 72),(R (R u68 Z190 68) u72 72)⟩,⟨(R Z1123 u88 88),Z5066,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2110,(R (R Z5529 u26 26) u90 90),Z2110,Z2110⟩,⟨(R u127 Z2837 127),(R Z6600 u122 122),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4314 u26 26) u90 90),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1394,Z5200,Z1394,Z1394⟩,⟨Z2259,(R Z5678 u102 102),Z2259,Z2259⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6996 u34 34) u108 108),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z718,Z4710,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5286,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5800 u102 102),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R (R Z7252 u34 34) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z960,(R (R (R Z4823 u26 26) u72 72) u90 90),Z960,Z960⟩,⟨Z1933,(R Z5385 u102 102),Z1933,Z1933⟩,⟨Z2645,Z6192,Z2645,Z2645⟩,⟨Z3620,(R Z7672 u122 122),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3704,(R Z7733 u34 34),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R (R Z4858 u72 72) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2028,(R (R Z5423 u26 26) u90 90),Z2028,Z2028⟩,⟨Z2688,(R Z6330 u108 108),Z2688,Z2688⟩⟩,⟨⟨Z267,(R (R Z4008 u72 72) u96 96),Z267,Z267⟩,⟨(R u24 Z1191 24),(R (R Z5105 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2148,(R (R Z5549 u26 26) u90 90),Z2148,Z2148⟩,⟨Z2912,(R Z6676 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4458,(R u76 (R u68 Z593 68) 76),(R u76 (R u68 Z593 68) 76)⟩,⟨Z1481,(R (R (R Z5226 u26 26) u90 90) u102 102),Z1481,Z1481⟩,⟨Z2344,(R Z5732 u96 96),Z2344,Z2344⟩,⟨(R Z3198 u54 54),Z7065,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4774 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,Z5312,Z1798,Z1798⟩,⟨(R u49 Z2509 49),Z5841,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3418,(R (R Z7357 u34 34) u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3760,(R (R Z7753 u34 34) u122 122),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1057,(R Z4877 u72 72),Z1057,Z1057⟩,⟨Z2044,(R Z5461 u96 96),Z2044,Z2044⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6494 u34 34),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4152,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),(R Z5144 u96 96),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R (R Z2188 u108 108) u122 122),(R (R Z5569 u26 26) u90 90),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R Z2990 u26 26),(R Z6907 u34 34),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z656 79),Z4584,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1509,Z5254,Z1509,Z1509⟩,⟨Z2361,(R Z5757 u102 102),Z2361,Z2361⟩,⟨(R u63 Z3247 63),(R Z7178 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4790 u72 72) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1840 u4 4) u34 34),(R (R Z5336 u26 26) u90 90),(R (R Z1840 u4 4) u34 34),(R (R Z1840 u4 4) u34 34)⟩,⟨(R u113 Z2535 113),Z6065,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7450 u34 34),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R Z7823 u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1087 24),(R Z4898 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R (R Z5512 u26 26) u90 90) u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u118 (R Z2802 u102 102) 118),(R (R Z6552 u34 34) u108 108),(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4218 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,Z5183,Z1369,Z1369⟩,⟨(R Z2238 u108 108),(R Z5608 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,(R Z6981 u122 122),Z3086,Z3086⟩⟩,⟨⟨Z706,Z4656,Z706,Z706⟩,⟨Z1553,Z5274,Z1553,Z1553⟩,⟨Z2390,Z5784,Z2390,Z2390⟩,⟨Z3264,Z7231,Z3264,Z3264⟩⟩,⟨⟨(R Z914 u90 90),(R Z4809 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1879,(R Z5370 u96 96),Z1879,Z1879⟩,⟨(R u49 Z2597 49),Z6140,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3582,Z7640,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3873,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,Z5070,Z1168,Z1168⟩,⟨Z2116,(R (R (R (R Z5533 u26 26) u90 90) u96 96) u102 102),Z2116,Z2116⟩,⟨(R u127 Z2847 127),(R Z6612 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4360,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1412,Z5207,Z1412,Z1412⟩,⟨Z2303,(R Z5710 u96 96),Z2303,Z2303⟩,⟨(R u63 Z3126 63),Z7001,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z722,Z4726,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5293,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5807 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z7262,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z965,(R Z4828 u72 72),Z965,Z965⟩,⟨Z1978,(R Z5389 u102 102),Z1978,Z1978⟩,⟨Z2665,(R Z6216 u108 108),Z2665,Z2665⟩,⟨Z3656,(R Z7684 u122 122),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,(R Z7738 u34 34),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),(R Z4862 u72 72),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2032,(R (R Z5427 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2693,Z6424,Z2693,Z2693⟩⟩,⟨⟨Z281,(R Z4020 u72 72),Z281,Z281⟩,⟨(R u24 Z1195 24),(R (R Z5112 u26 26) u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R Z2158 u34 34),(R (R (R Z5553 u26 26) u90 90) u102 102),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R u49 Z2929 49),(R (R Z6688 u108 108) u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u76 Z603 76),Z4502,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1491,(R (R Z5230 u26 26) u90 90),Z1491,Z1491⟩,⟨Z2349,(R Z5736 u96 96),Z2349,Z2349⟩,⟨(R Z3203 u54 54),(R Z7130 u34 34),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4778 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1810,Z5317,Z1810,Z1810⟩,⟨(R u49 Z2518 49),Z5849,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3458,Z7380,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R Z7758 u34 34) u122 122),(R u65 Z69 65)⟩,⟨Z1069,(R Z4881 u72 72),Z1069,Z1069⟩,⟨Z2048,Z5467,Z2048,Z2048⟩,⟨(R u113 Z2743 113),(R Z6534 u34 34),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4168,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,Z5153,Z1277,Z1277⟩,⟨Z2193,(R (R Z5577 u26 26) u90 90),Z2193,Z2193⟩,⟨(R u127 Z3045 127),(R Z6916 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4600 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R Z5260 u96 96),Z1516,Z1516⟩,⟨Z2365,Z5764,Z2365,Z2365⟩,⟨(R u127 Z3251 127),(R Z7183 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4795 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1845,(R Z5341 u96 96),Z1845,Z1845⟩,⟨(R u113 Z2540 113),(R Z6084 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3519,(R Z7480 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R Z7831 u122 122),(R u65 Z130 65)⟩,⟨Z1108,(R Z4902 u72 72),Z1108,Z1108⟩,⟨Z2087,(R (R Z5518 u26 26) u90 90),Z2087,Z2087⟩,⟨Z2806,(R (R Z6566 u34 34) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z4240,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z5192,Z1381,Z1381⟩,⟨Z2244,(R Z5623 u102 102),Z2244,Z2244⟩,⟨Z3095,Z6985,Z3095,Z3095⟩⟩,⟨⟨Z710,Z4676,Z710,Z710⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5278 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2397,(R Z5789 u102 102),Z2397,Z2397⟩,⟨(R u63 Z3268 63),(R Z7238 u34 34),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z934,(R (R (R Z4814 u26 26) u72 72) u90 90),Z934,Z934⟩,⟨Z1912,Z5376,Z1912,Z1912⟩,⟨(R u113 Z2622 113),(R Z6152 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3596,(R Z7646 u34 34),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3878,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),(R Z5077 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2130,(R (R (R Z5537 u26 26) u90 90) u96 96),Z2130,Z2130⟩,⟨Z2855,Z6632,Z2855,Z2855⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4384 u26 26) u90 90),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1429,(R Z5211 u96 96),Z1429,Z1429⟩,⟨Z2319,(R Z5714 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3151 127),Z7010,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4754 u26 26) u72 72) u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1763 u102 102),Z5297,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2467,(R Z5812 u102 102),Z2467,Z2467⟩,⟨Z3320,Z7280,Z3320,Z3320⟩⟩,⟨⟨Z970,(R Z4843 u72 72),Z970,Z970⟩,⟨Z1999,Z5405,Z1999,Z1999⟩,⟨Z2669,Z6242,Z2669,Z2669⟩,⟨Z3670,(R Z7691 u34 34),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3683,(R Z7707 u108 108),(R u1 Z9 1)⟩,⟨(R u24 Z977 24),(R (R Z4851 u72 72) u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2007,Z5415,Z2007,Z2007⟩,⟨Z2678,(R Z6276 u108 108),Z2678,Z2678⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨(R u24 Z1184 24),(R (R Z5088 u26 26) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2136,(R (R (R Z5542 u26 26) u90 90) u102 102),Z2136,Z2136⟩,⟨(R u118 Z2886 118),(R Z6652 u122 122),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4400 u26 26) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1452,Z5219,Z1452,Z1452⟩,⟨Z2329,(R (R Z5721 u96 96) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3163 127),(R Z7028 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4766 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1773,Z5303,Z1773,Z1773⟩,⟨Z2494,Z5826,Z2494,Z2494⟩,⟨Z3378,(R Z7289 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3733,(R Z7744 u34 34),Z35⟩,⟨Z1044,(R Z4867 u72 72),Z1044,Z1044⟩,⟨Z2037,(R Z5432 u96 96),Z2037,Z2037⟩,⟨Z2698,(R Z6456 u34 34),Z2698,Z2698⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4038 u72 72),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u24 Z1200 24),Z5125,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2171,(R (R (R Z5558 u26 26) u90 90) u102 102),Z2171,Z2171⟩,⟨(R u113 Z2956 113),Z6884,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4556 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,Z5237,Z1497,Z1497⟩,⟨Z2354,(R Z5748 u96 96),Z2354,Z2354⟩,⟨(R u118 Z3223 118),(R (R Z7136 u34 34) u122 122),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4783 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1815,(R (R Z5328 u26 26) u90 90),Z1815,Z1815⟩,⟨(R u113 Z2528 113),(R Z5915 u34 34),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z7423,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3774,(R (R Z7765 u34 34) u122 122),(R u1 Z102 1)⟩,⟨Z1075,(R Z4887 u72 72),Z1075,Z1075⟩,⟨Z2064,Z5491,Z2064,Z2064⟩,⟨(R u118 Z2788 118),(R Z6542 u34 34),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R Z375 u4 4),Z4184,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1286 u90 90),(R Z5161 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2212,(R (R Z5583 u26 26) u90 90),Z2212,Z2212⟩,⟨(R u127 Z3057 127),(R Z6941 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,(R Z4616 u102 102),Z689,Z689⟩,⟨Z1536,(R Z5265 u96 96),Z1536,Z1536⟩,⟨Z2377,Z5773,Z2377,Z2377⟩,⟨(R u127 Z3256 127),Z7191,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4800 u72 72),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1857 68),Z5359,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6106,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3547,(R (R Z7592 u34 34) u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3854,(R u76 (R u68 Z182 68) 76),(R u76 (R u68 Z182 68) 76)⟩,⟨(R u118 Z1120 118),(R Z5062 u96 96),(R u118 Z1120 118),(R u118 Z1120 118)⟩,⟨Z2107,(R (R (R Z5523 u26 26) u90 90) u102 102),Z2107,Z2107⟩,⟨(R u63 Z2823 63),(R Z6584 u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z455,Z4302,Z455,Z455⟩,⟨Z1390,(R Z5197 u96 96),Z1390,Z1390⟩,⟨Z2253,(R Z5656 u96 96),Z2253,Z2253⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6993 u34 34),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z715,Z4696,Z715,Z715⟩,⟨Z1659,(R Z5283 u102 102),Z1659,Z1659⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5796 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7248 u34 34),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z950,(R (R (R Z4819 u26 26) u72 72) u90 90),Z950,Z950⟩,⟨(R Z1922 u102 102),(R Z5382 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2634 113),Z6174,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z7668 u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z7724 u108 108),(R u65 Z21 65)⟩,⟨Z985,(R (R Z4855 u72 72) u96 96),Z985,Z985⟩,⟨Z2024,(R (R (R Z5420 u26 26) u90 90) u96 96),Z2024,Z2024⟩,⟨Z2682,Z6306,Z2682,Z2682⟩⟩,⟨⟨Z261,(R (R (R Z3994 u26 26) u72 72) u90 90),Z261,Z261⟩,⟨(R u24 Z1188 24),Z5101,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2142,(R (R Z5546 u26 26) u90 90),Z2142,Z2142⟩,⟨(R u118 Z2897 118),Z6664,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4416 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R (R Z5223 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2341,(R Z5726 u96 96),Z2341,Z2341⟩,⟨Z3175,Z7046,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4770 u26 26) u72 72) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,Z5309,Z1791,Z1791⟩,⟨(R Z2503 u108 108),Z5833,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3412,Z7346,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R (R Z7749 u34 34) u108 108),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1051,(R (R Z4872 u72 72) u102 102),Z1051,Z1051⟩,⟨Z2041,(R Z5457 u96 96),Z2041,Z2041⟩,⟨(R u49 Z2719 49),Z6482,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4124,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1204 24),(R Z5138 u96 96),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R (R Z2185 u108 108) u122 122),(R (R Z5564 u26 26) u90 90),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z2977,Z6904,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z646 79),Z4572,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,Z5248,Z1503,Z1503⟩,⟨Z2358,(R Z5753 u102 102),Z2358,Z2358⟩,⟨(R u63 Z3234 63),(R (R Z7166 u108 108) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4787 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1824,(R (R Z5333 u26 26) u90 90),Z1824,Z1824⟩,⟨(R u113 Z2532 113),Z6054,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,Z7441,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3799,(R Z7798 u108 108),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1079 24),(R Z4893 u72 72),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R (R Z2079 u72 72) u102 102),Z5506,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u118 Z2797 118),(R (R Z6549 u34 34) u108 108),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4198 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1344,Z5173,Z1344,Z1344⟩,⟨Z2235,(R Z5598 u96 96),Z2235,Z2235⟩,⟨Z3068,(R Z6977 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z703,Z4638,Z703,Z703⟩,⟨(R (R Z1549 u90 90) u96 96),Z5270,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2384,Z5779,Z2384,Z2384⟩,⟨(R u127 Z3260 127),Z7199,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4805 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1871,(R Z5366 u96 96),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2574 113) 118),(R Z6130 u34 34),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3561,(R Z7613 u108 108),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3862,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z5067,Z1129,Z1129⟩,⟨Z2112,(R (R Z5530 u26 26) u90 90),Z2112,Z2112⟩,⟨(R u127 Z2840 127),Z6604,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4316 u26 26) u90 90),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1399,Z5204,Z1399,Z1399⟩,⟨(R Z2266 u12 12),Z5707,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R Z3122 u108 108),(R Z6997 u34 34),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z719,Z4716,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5288,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5801 u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7254 u34 34),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z961,(R (R (R Z4824 u26 26) u72 72) u90 90),Z961,Z961⟩,⟨Z1939,(R Z5386 u102 102),Z1939,Z1939⟩,⟨Z2647,(R Z6194 u34 34),Z2647,Z2647⟩,⟨Z3642,(R Z7678 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7734 u34 34),(R u65 Z25 65)⟩,⟨Z1005,(R (R Z4859 u72 72) u102 102),Z1005,Z1005⟩,⟨Z2029,(R (R Z5424 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2690,Z6336,Z2690,Z2690⟩⟩,⟨⟨Z268,(R Z4012 u72 72),Z268,Z268⟩,⟨(R u24 Z1192 24),(R (R (R Z5106 u26 26) u90 90) u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2149,(R (R Z5550 u26 26) u90 90),Z2149,Z2149⟩,⟨(R u49 Z2920 49),(R Z6678 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z594 76),Z4476,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1482,(R (R Z5227 u26 26) u90 90),Z1482,Z1482⟩,⟨Z2345,(R Z5733 u96 96),Z2345,Z2345⟩,⟨Z3200,(R Z7113 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4775 u72 72) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1799,(R (R Z5313 u26 26) u90 90),Z1799,Z1799⟩,⟨(R u49 Z2510 49),Z5843,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3451,(R Z7359 u34 34),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R (R Z7754 u34 34) u108 108),(R u65 Z66 65)⟩,⟨Z1058,(R Z4878 u72 72),Z1058,Z1058⟩,⟨Z2045,(R Z5462 u96 96),Z2045,Z2045⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6496 u34 34),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4156 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),(R Z5146 u96 96),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2189,(R (R Z5570 u26 26) u90 90),Z2189,Z2189⟩,⟨(R u63 Z3024 63),Z6910,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4588,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5256,Z1510,Z1510⟩,⟨Z2362,(R Z5758 u102 102),Z2362,Z2362⟩,⟨(R u127 Z3248 127),Z7179,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4791 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1842 u4 4) u34 34),(R (R Z5337 u26 26) u90 90),(R (R Z1842 u4 4) u34 34),(R (R Z1842 u4 4) u34 34)⟩,⟨(R u113 Z2536 113),Z6072,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R (R Z7452 u34 34) u122 122),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R Z7824 u108 108),(R u65 Z127 65)⟩,⟨(R u24 Z1088 24),(R Z4899 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2083,(R (R Z5514 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u118 (R Z2803 u102 102) 118),(R Z6556 u34 34),(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4220 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨(R Z2240 u108 108),Z5614,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3087,(R Z6982 u34 34),Z3087,Z3087⟩⟩,⟨⟨Z707,Z4660,Z707,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5275,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2393,Z5785,Z2393,Z2393⟩,⟨(R u63 Z3265 63),(R Z7233 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4810 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1885,(R Z5371 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2598 49),Z6144,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3585,(R Z7642 u122 122),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3874,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,Z5071,Z1171,Z1171⟩,⟨Z2121,(R (R (R Z5534 u26 26) u90 90) u96 96),Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6616,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4376 u26 26) u90 90),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5208 u26 26) u90 90),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2304,(R Z5711 u96 96),Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z7002,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z723,Z4732,Z723,Z723⟩,⟨(R Z1759 u102 102),Z5294,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2454,(R Z5809 u102 102),Z2454,Z2454⟩,⟨(R Z3316 u96 96),(R Z7273 u108 108),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z966,(R Z4835 u72 72),Z966,Z966⟩,⟨Z1983,Z5393,Z1983,Z1983⟩,⟨Z2666,Z6220,Z2666,Z2666⟩,⟨Z3658,(R Z7688 u34 34),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R (R Z7740 u34 34) u122 122),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R Z4863 u72 72),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2033,(R (R Z5428 u26 26) u90 90),Z2033,Z2033⟩,⟨Z2694,(R Z6430 u108 108),Z2694,Z2694⟩⟩,⟨⟨Z290,(R Z4024 u72 72),Z290,Z290⟩,⟨(R u24 Z1196 24),(R (R Z5113 u26 26) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2159,(R (R (R Z5554 u26 26) u90 90) u102 102),Z2159,Z2159⟩,⟨(R u49 Z2932 49),Z6692,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4508,(R u76 (R u68 Z605 68) 76),(R u76 (R u68 Z605 68) 76)⟩,⟨Z1493,(R (R Z5231 u26 26) u90 90),Z1493,Z1493⟩,⟨Z2350,(R Z5738 u96 96),Z2350,Z2350⟩,⟨(R u118 Z3211 118),(R Z7131 u34 34),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4779 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1811,Z5323,Z1811,Z1811⟩,⟨(R u49 Z2524 49),Z5855,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,Z7385,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7759 u34 34) u108 108),(R u65 Z70 65)⟩,⟨Z1070,(R Z4882 u72 72),Z1070,Z1070⟩,⟨Z2049,Z5470,Z2049,Z2049⟩,⟨(R u113 Z2744 113),(R Z6536 u34 34),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z349 u72 72),Z4172,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1280,Z5155,Z1280,Z1280⟩,⟨Z2197,(R (R Z5579 u26 26) u90 90),Z2197,Z2197⟩,⟨(R u127 Z3049 127),Z6921,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z669,(R Z4604 u102 102),Z669,Z669⟩,⟨Z1520,(R Z5261 u96 96),Z1520,Z1520⟩,⟨Z2366,Z5766,Z2366,Z2366⟩,⟨(R u127 Z3252 127),Z7184,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4796 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u68 Z1848 68),(R Z5343 u102 102),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2541,Z6088,Z2541,Z2541⟩,⟨Z3521,(R (R Z7482 u108 108) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3843,(R Z7833 u108 108),(R u76 (R u68 Z175 68) 76)⟩,⟨(R u118 Z1109 118),Z5057,(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨Z2089,(R (R Z5519 u26 26) u90 90),Z2089,Z2089⟩,⟨(R u63 Z2808 63),(R (R Z6568 u34 34) u122 122),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4242,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5193,Z1382,Z1382⟩,⟨Z2245,(R Z5624 u102 102),Z2245,Z2245⟩,⟨Z3096,(R Z6987 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z711,Z4680,Z711,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5279 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2398 u102 102),(R Z5790 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),Z7241,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z935,(R (R (R (R Z4815 u26 26) u72 72) u90 90) u96 96),Z935,Z935⟩,⟨Z1913,Z5378,Z1913,Z1913⟩,⟨(R u113 Z2623 113),Z6156,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3601,(R (R Z7647 u34 34) u108 108),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3879,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),Z5078,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2131,(R (R (R Z5538 u26 26) u90 90) u96 96),Z2131,Z2131⟩,⟨Z2859,(R Z6634 u108 108),Z2859,Z2859⟩⟩,⟨⟨(R Z510 u90 90),(R (R (R Z4387 u26 26) u90 90) u102 102),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u76 Z1430 76),Z5212,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2321,(R Z5715 u96 96),Z2321,Z2321⟩,⟨(R u127 Z3152 127),Z7016,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4756 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,Z5298,Z1765,Z1765⟩,⟨Z2476,(R Z5813 u102 102),Z2476,Z2476⟩,⟨Z3324,(R Z7283 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u24 Z971 24),(R Z4845 u72 72),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2001,Z5406,Z2001,Z2001⟩,⟨Z2670,Z6246,Z2670,Z2670⟩,⟨Z3672,(R (R Z7692 u34 34) u108 108),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28259 ok28259)
