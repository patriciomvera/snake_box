import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s26650 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95662008287256) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 113258019799064) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995624981) (lf 9150666047623862812768) (lf 51132995624981) (lf 51132995624981)) (node (lf 8121147509) (lf 9003001974662858768392) (lf 8121147509) (lf 8121147509))) (node (node (lf 2751602697) (lf 100059853537315) (lf 2751602697) (lf 2751602697)) (node (lf 855780147877691534) (lf 9150368779262130241576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555816989) (lf 882810540257738772) (lf 53332555816989) (lf 53332555816989)) (node (lf 3227907) (lf 9002776801278559600660) (lf 3227907) (lf 3227907))) (node (node (lf 44533509398541) (lf 1080983764853276707) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524816023593) (lf 123156980039726) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443613413) (lf 129749620613168) (lf 16443613413) (lf 16443613413)) (node (lf 3309875) (lf 1062958370958917668) (lf 3309875) (lf 3309875))) (node (node (lf 3959660571) (lf 119856431841296) (lf 3959660571) (lf 3959660571)) (node (lf 565257) (lf 13825065024) (lf 565257) (lf 565257)) (node (lf 8855513644349823500462) (lf 666607514862911496) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473761) (lf 990900775847247920) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1597575) (lf 136352529055768) (lf 1597575) (lf 1597575)) (node (lf 22542605918217) (lf 11274616860) (lf 22542605918217) (lf 22542605918217)) (node (lf 16443482325) (lf 666607518017028104) (lf 16443482325) (lf 16443482325)) (node (lf 16846315739) (lf 945832893064970252) (lf 16846315739) (lf 16846315739))) (node (node (lf 9597722763) (lf 1597498) (lf 9597722763) (lf 9597722763)) (node (lf 11216124835161333678120) (lf 1116985074618204200) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 778331) (lf 107764957872164) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 891794095449096212) (lf 3490065) (lf 3490065))) (node (node (lf 5570207763) (lf 1008885487810838544) (lf 5570207763) (lf 5570207763)) (node (lf 532543) (lf 1008901982364893230) (lf 532543) (lf 532543)) (node (lf 925799) (lf 891820491177246788) (lf 925799) (lf 925799)) (node (lf 3408193) (lf 1098969576328527910) (lf 3408193) (lf 3408193))) (node (node (lf 270351) (lf 229400) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 117656066375744) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 891787497707962376) (lf 7852679251) (lf 7852679251)) (node (lf 3482023) (lf 9002902918560800620594) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 136352529055772) (lf 4630814725) (lf 4630814725)) (node (lf 101166412513416) (lf 475164) (lf 101166412513416) (lf 101166412513416)) (node (lf 14430036119) (lf 945830694914506760) (lf 14430036119) (lf 14430036119)) (node (lf 974959) (lf 7231952416195958210572) (lf 974959) (lf 974959))) (node (node (lf 1206980094371930116) (lf 10939760704) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1466517) (lf 8855419032465845207080) (lf 1466517) (lf 1466517)) (node (lf 876645) (lf 860285396503117862) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 828753594659684388) (lf 3522845) (lf 3522845))) (node (node (lf 46731190542357) (lf 783705503892357136) (lf 46731190542357) (lf 46731190542357)) (node (lf 1614019) (lf 117659958689846) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 990900782491205702) (lf 15906726091) (lf 15906726091)) (node (lf 3359055) (lf 945849385739485226) (lf 3359055) (lf 3359055))) (node (node (lf 1237135) (lf 927837185984806936) (lf 1237135) (lf 1237135)) (node (lf 5436465169) (lf 13825441870) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681444) (lf 882780298319101960) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3441021) (lf 909834882237677636) (lf 3441021) (lf 3441021)))) (node (node (node (lf 79187223900077411688054791) (lf 1080956280485314600) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1941675) (lf 1008919572671741980) (lf 1941675) (lf 1941675)) (node (lf 104576584825608357357961242) (lf 860288693293219852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658067577) (lf 9003074034455920082956) (lf 8658067577) (lf 8658067577))) (node (node (lf 11745239183) (lf 16643981379) (lf 11745239183) (lf 11745239183)) (node (lf 101717107957927) (lf 954858784151781422) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925315) (lf 891817740988891178) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 134148203610148) (lf 3195179) (lf 3195179))) (node (node (lf 12282159251) (lf 9150404794865009737744) (lf 12282159251) (lf 12282159251)) (node (lf 5839052807) (lf 131948912050234) (lf 5839052807) (lf 5839052807)) (node (lf 131957302051044) (lf 1098993770618060882) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424599) (lf 882806686598234160) (lf 3424599) (lf 3424599))) (node (node (lf 303139) (lf 113254932676632) (lf 303139) (lf 303139)) (node (lf 120410953392339) (lf 136354475212896) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147447) (lf 891787498379329544) (lf 8121147447) (lf 8121147447)) (node (lf 878297594512916496) (lf 1098989367538090058) (lf 878297594512916496) (lf 878297594512916496))))) (node (node (node (node (lf 90119) (lf 4496818200) (lf 90119) (lf 90119)) (node (lf 100616656707719) (lf 116556554731544) (lf 100616656707719) (lf 100616656707719)) (node (lf 64327672045637) (lf 105012756471820) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 7231790286609372577804) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 756683911430455428) (lf 12215148598) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8781505959233624260750) (lf 7600878305864728363048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 68725987057749) (lf 105013293219860) (lf 68725987057749) (lf 68725987057749)) (node (lf 3318163) (lf 909808493555744788) (lf 3318163) (lf 3318163))) (node (node (lf 82209907429036952849072136) (lf 1080987068958376032) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 7822347324439237607470) (lf 12416639145) (lf 12416639145)) (node (lf 1892455) (lf 882803389875388466) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 120952453726244) (lf 3424567) (lf 3424567))) (node (node (lf 14698111123) (lf 9664692240) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063694914) (lf 15033172032) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584194609) (lf 7305577260705321746440) (lf 7584194609) (lf 7584194609)) (node (lf 3162467) (lf 120952453726256) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1335443) (lf 100066497314844) (lf 1335443) (lf 1335443)) (node (lf 3288670247) (lf 11677319196) (lf 3288670247) (lf 3288670247)) (node (lf 16443416725) (lf 860278797419986952) (lf 16443416725) (lf 16443416725)) (node (lf 68727732084829) (lf 765688905688498188) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 11476885643) (lf 1335360) (lf 11476885643) (lf 11476885643)) (node (lf 63225878470707) (lf 117659019165736) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827035) (lf 111063492804644) (lf 1827035) (lf 1827035)) (node (lf 3293461) (lf 9002920916466635718676) (lf 3293461) (lf 3293461))) (node (node (lf 10403094675) (lf 79169132396560) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 100059853570102) (lf 1564855) (lf 1564855)) (node (lf 925737) (lf 107764957970500) (lf 925737) (lf 925737)) (node (lf 3522881) (lf 7748515307749944885286) (lf 3522881) (lf 3522881))) (node (node (lf 778267) (lf 783718697226534936) (lf 778267) (lf 778267)) (node (lf 100949364644900102929432590) (lf 1080987063388209216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 990866690986508296) (lf 16577896691) (lf 16577896691)) (node (lf 3309941) (lf 1098976173398556722) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10000375941) (lf 878301994170105896) (lf 10000375941) (lf 10000375941)) (node (lf 101166412513416) (lf 123151745286172) (lf 101166412513416) (lf 101166412513416)) (node (lf 15101255893) (lf 1004423672310235144) (lf 15101255893) (lf 15101255893)) (node (lf 2105591) (lf 882782498147827724) (lf 2105591) (lf 2105591))) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (node (lf 2007225) (lf 9150666016837537234984) (lf 2007225) (lf 2007225)) (node (lf 942187) (lf 891817740720455718) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 1062940778772611108) (lf 3490079) (lf 3490079))) (node (node (lf 10182981046450943836164) (lf 7895990169053459496976) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1613893) (lf 12214829110) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 1062958370959122502) (lf 16846250187) (lf 16846250187)) (node (lf 3178833) (lf 7305793452179133595690) (lf 3178833) (lf 3178833))) (node (node (lf 2214830105) (lf 95665833492504) (lf 2214830105) (lf 2214830105)) (node (lf 7584096337) (lf 136353669906516) (lf 7584096337) (lf 7584096337)) (node (lf 13724936103172250566740) (lf 990866690986606600) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3383707) (lf 1098986069003206724) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 95661806960675) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 1080980466318344220) (lf 1433647) (lf 1433647)) (node (lf 121510733439131) (lf 909832137485139980) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034801) (lf 81369229459476) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222791) (lf 963883583041880142) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 1116988373153038382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8929278100447367282850) (lf 105015306240048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 882806686598234148) (lf 3326251) (lf 3326251))) (node (node (lf 14429905047) (lf 1080943082922786832) (lf 14429905047) (lf 14429905047)) (node (lf 127008023044231) (lf 14227767354) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584210991) (lf 5460866824533992112136) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 945857082320945200) (lf 3391835) (lf 3391835))) (node (node (lf 1368227) (lf 131948912050200) (lf 1368227) (lf 1368227)) (node (lf 120410819158163) (lf 16644014200) (lf 120410819158163) (lf 120410819158163)) (node (lf 7986667575) (lf 9002902895471056437256) (lf 7986667575) (lf 7986667575)) (node (lf 107212047859728) (lf 1098993765584617552) (lf 107212047859728) (lf 107212047859728))))) (node (node (node (node (lf 1106053) (lf 1597464) (lf 1106053) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1080983764853276696) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12544308438262509764628) (lf 105015306608690) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114361) (lf 7748299120674179547148) (lf 16712114361) (lf 16712114361))) (node (node (lf 92368641532038) (lf 963877534855512118) (lf 92368641532038) (lf 92368641532038)) (node (lf 35737416622097) (lf 819747499480105000) (lf 35737416622097) (lf 35737416622097)) (node (lf 12839492374438441861204) (lf 1062930883168428052) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3178765) (lf 1062930883168043028) (lf 3178765) (lf 3178765))) (node (node (lf 720655664502898824) (lf 79166716444688) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 136351858475176) (lf 927837189072076846) (lf 136351858475176) (lf 136351858475176)) (node (lf 6912794663) (lf 1062954527366152242) (lf 6912794663) (lf 6912794663)) (node (lf 3277113) (lf 1062970465587003428) (lf 3277113) (lf 3277113))) (node (node (lf 18143888187405) (lf 8855401004873196158992) (lf 18143888187405) (lf 18143888187405)) (node (lf 99740291233317385788735498) (lf 1008919572671742016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663541484) (lf 8707529810309797806088) (lf 140753663541484) (lf 140753663541484)) (node (lf 3342691) (lf 1062964968028782640) (lf 3342691) (lf 3342691)))) (node (node (node (lf 872488965) (lf 13086752796) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 1080959575597105180) (lf 26940786647049) (lf 26940786647049)) (node (lf 1761367) (lf 860288693024784392) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 882782497342357516) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1155085) (lf 113262784528448) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 136350717116456) (lf 12282388627) (lf 12282388627)) (node (lf 12986944728738600452128) (lf 120952655151140) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424537) (lf 1098959680724140052) (lf 3424537) (lf 3424537))) (node (node (lf 14161207443) (lf 1080943082922541072) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705568800) (lf 12214337590) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449976939) (lf 990899676537126980) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 1098969576328790054) (lf 3293509) (lf 3293509))) (node (node (lf 86441664369572614215221262) (lf 927833887449874456) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532684431) (lf 131949717749824) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 6789149491433807593480) (lf 16577880243) (lf 16577880243)) (node (lf 3449251) (lf 891813886658396216) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 11275624488) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318601250) (lf 13825064988) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15034138836) (lf 1098983321566609416) (lf 15034138836) (lf 15034138836)) (node (lf 2056431) (lf 909804095912099852) (lf 2056431) (lf 2056431))) (node (node (lf 5301739535) (lf 14631067738) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 100067235512366) (lf 1499191) (lf 1499191)) (node (lf 1990885) (lf 990896932522786854) (lf 1990885) (lf 1990885)) (node (lf 3227941) (lf 101158828245028) (lf 3227941) (lf 3227941))) (node (node (lf 116558232961156) (lf 783705508321542160) (lf 116558232961156) (lf 116558232961156)) (node (lf 125358554259650) (lf 954863184882860086) (lf 125358554259650) (lf 125358554259650)) (node (lf 1941613) (lf 115461539381328) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 990885382684540970) (lf 3162451) (lf 3162451))) (node (node (lf 2214797329) (lf 981884780365135896) (lf 2214797329) (lf 2214797329)) (node (lf 12396716473473078771728) (lf 131955757547606) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 136905641205973) (lf 9002812823478508863496) (lf 136905641205973) (lf 136905641205973)) (node (lf 3506559) (lf 9003002007648207601732) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (node (lf 61026184060967) (lf 136347764326428) (lf 61026184060967) (lf 61026184060967)) (node (lf 120410684874907) (lf 1062954524816015372) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969217) (lf 1098959680723779604) (lf 8657969217) (lf 8657969217))) (node (node (lf 9346855575561) (lf 1080977173353726030) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 963865983540789294) (lf 1515577) (lf 1515577)) (node (lf 827461) (lf 108864469516336) (lf 827461) (lf 827461)) (node (lf 3178801) (lf 891820483057057828) (lf 3178801) (lf 3178801))) (node (node (lf 31337759285257) (lf 963849490866372624) (lf 31337759285257) (lf 31337759285257)) (node (lf 1035945575395639430) (lf 16643981370) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194343) (lf 6789032397843495747592) (lf 16175194343) (lf 16175194343)) (node (lf 3244381) (lf 891820483057057840) (lf 3244381) (lf 3244381))) (node (node (lf 1315106069458231330) (lf 14227767320) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8929206034056162730178) (lf 8855446078252865290324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130743) (lf 945830694042075144) (lf 16712130743) (lf 16712130743)) (node (lf 13087408144) (lf 8707854110164899299410) (lf 13087408144) (lf 13087408144))))) (node (node (node (node (lf 1597573) (lf 119859854393368) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 131949717749784) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916693) (lf 860264503768612872) (lf 14295916693) (lf 14295916693)) (node (lf 8389615707) (lf 76969035464716) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885787659) (lf 1116992774085738550) (lf 2885787659) (lf 2885787659)) (node (lf 62126769446953) (lf 954855485616947240) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832845012) (lf 105014769303588) (lf 14832845012) (lf 14832845012)) (node (lf 3162383) (lf 7748515297854340235284) (lf 3162383) (lf 3162383))) (node (node (lf 87970662154376) (lf 79169132363792) (lf 87970662154376) (lf 87970662154376)) (node (lf 11585104751532957909034) (lf 8855401021365870575662) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16577781927) (lf 105015709139000) (lf 16577781927) (lf 16577781927)) (node (lf 3506491) (lf 828753594659766310) (lf 3506491) (lf 3506491))) (node (node (lf 85837127537679366701088780) (lf 9150666003643397701648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 981897982089117834) (lf 1117009263874179136) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17181843694) (lf 74770012209160) (lf 17181843694) (lf 17181843694)) (node (lf 3244397) (lf 882803388868755506) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2483134469) (lf 117660831105052) (lf 2483134469) (lf 2483134469)) (node (lf 3825606697) (lf 954863182198259740) (lf 3825606697) (lf 3825606697)) (node (lf 14430134471) (lf 891817738707189768) (lf 14430134471) (lf 14430134471)) (node (lf 1056863) (lf 990868890009862156) (lf 1056863) (lf 1056863))) (node (node (lf 9887580933094851559428) (lf 131952334995520) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089971177395601554) (lf 8265096200508301541416) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 17248821469) (lf 134153237332004) (lf 17248821469) (lf 17248821469)) (node (lf 3375389) (lf 8707854076080038838292) (lf 3375389) (lf 3375389))) (node (node (lf 7748434236364146507923) (lf 8264898028930557345808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 1080963973643763766) (lf 565315) (lf 565315)) (node (lf 7449960491) (lf 1098986069003329604) (lf 7449960491) (lf 7449960491)) (node (lf 3162443) (lf 882798990016774186) (lf 3162443) (lf 3162443))) (node (node (lf 1564833) (lf 92367298560024) (lf 1564833) (lf 1564833)) (node (lf 1071978770998018190) (lf 119860592590926) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 8707628889501600137224) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3219847) (lf 1098979471933440056) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 927848736896958504) (lf 2617368583) (lf 2617368583)) (node (lf 15772016811) (lf 15033171996) (lf 15772016811) (lf 15772016811)) (node (lf 1794139) (lf 860278797688422412) (lf 1794139) (lf 1794139)) (node (lf 1958111) (lf 1098955282677628940) (lf 1958111) (lf 1958111))) (node (node (lf 5301985295) (lf 16107462768) (lf 5301985295) (lf 5301985295)) (node (lf 65424633258023) (lf 819750798014988334) (lf 65424633258023) (lf 65424633258023)) (node (lf 1990887) (lf 860285396771553322) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 5369102372) (lf 3162407) (lf 3162407))) (node (node (lf 3691192343) (lf 7822239221555506102288) (lf 3691192343) (lf 3691192343)) (node (lf 1026937276495052932) (lf 1080963974449463350) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639378441399517284) (lf 129755190755408) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293523) (lf 97861903990832) (lf 3293523) (lf 3293523))) (node (node (lf 6509830161) (lf 475160) (lf 6509830161) (lf 6509830161)) (node (lf 102157552558725185994768402) (lf 131956025983066) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1117027414004498644) (lf 9002839845076273135624) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 107212047581200) (lf 1098987168514834502) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 1677795335) (lf 1080971124630487086) (lf 1677795335) (lf 1677795335)) (node (lf 91277957943850287122169870) (lf 95668786282536) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9224371956933029609626) (lf 860280997248581652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17248952545) (lf 9002758786880050085908) (lf 17248952545) (lf 17248952545))) (node (node (lf 26939175837705) (lf 981902379597906006) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339772715033) (lf 95665833639982) (lf 31339772715033) (lf 31339772715033)) (node (lf 7315693605) (lf 115461539381296) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 1062957271447273508) (lf 3162419) (lf 3162419))) (node (node (lf 10330428896601853558792) (lf 79173159223312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 663623) (lf 1117012562409111610) (lf 663623) (lf 663623)) (node (lf 16040943791) (lf 8707493781512778776584) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 990899676335603760) (lf 3318163) (lf 3318163))) (node (node (lf 56628003266567) (lf 16107044888) (lf 56628003266567) (lf 56628003266567)) (node (lf 8929206034056095482002) (lf 1080981566635507798) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 8117513223126915891208) (lf 16577781943) (lf 16577781943)) (lf 1080971122617221136))))) (node (node (node (node (node (lf 90117) (lf 107214597963800) (lf 90117) (lf 90117)) (node (lf 100617059377319) (lf 1008922871206674456) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158341) (lf 1080987064193646688) (lf 64327135158341) (lf 64327135158341)) (node (lf 8121131065) (lf 9003074032256896827400) (lf 8121131065) (lf 8121131065))) (node (node (lf 2751668233) (lf 100066497396790) (lf 2751668233) (lf 2751668233)) (node (lf 1071961176664260774) (lf 783718702461075496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725718605909) (lf 882786897200971796) (lf 68725718605909) (lf 68725718605909)) (node (lf 3260675) (lf 828743699055116308) (lf 3260675) (lf 3260675))) (node (node (lf 44533509398537) (lf 1080983764853276739) (lf 44533509398537) (lf 44533509398537)) (node (lf 66524816023577) (lf 131953073193006) (lf 66524816023577) (lf 66524816023577)) (node (lf 15906676933) (lf 134153237332016) (lf 15906676933) (lf 15906676933)) (node (lf 3326259) (lf 111056043720740) (lf 3326259) (lf 3326259))) (node (node (lf 6107144219) (lf 123154966773776) (lf 6107144219) (lf 6107144219)) (node (lf 663561) (lf 14227767360) (lf 663561) (lf 663561)) (node (lf 1974385) (lf 6567707497755597504520) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 111056043720752) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1204363) (lf 10939760664) (lf 1204363) (lf 1204363)) (node (lf 2751782949) (lf 954855485616750620) (lf 2751782949) (lf 2751782949)) (node (lf 14832803989) (lf 74771018842120) (lf 14832803989) (lf 14832803989)) (node (lf 16846250203) (lf 1062926485121433612) (lf 16846250203) (lf 16846250203))) (node (node (lf 10403029131) (lf 117660831105082) (lf 10403029131) (lf 10403029131)) (node (lf 11216124826914795094032) (lf 92367298756648) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 778327) (lf 107758515421220) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 9002902902068126203924) (lf 3178773) (lf 3178773))) (node (node (lf 5570256915) (lf 1080943082922508304) (lf 5570256915) (lf 5570256915)) (node (lf 516155) (lf 9150666020136072118318) (lf 516155) (lf 516155)) (node (lf 991335) (lf 891820484734795844) (lf 991335) (lf 991335)) (node (lf 3440961) (lf 9002812839971183280166) (lf 3440961) (lf 3440961))) (node (node (lf 778273) (lf 116553869918232) (lf 778273) (lf 778273)) (node (lf 61028331806791) (lf 1008926169741606976) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679219) (lf 909801896485879816) (lf 7852679219) (lf 7852679219)) (node (lf 3539313) (lf 9002920932959310135346) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9463472261) (lf 783718705078321192) (lf 9463472261) (lf 9463472261)) (node (lf 12349415590) (lf 524316) (lf 12349415590) (lf 12349415590)) (node (lf 135804116164807) (lf 990866690986729480) (lf 135804116164807) (lf 135804116164807)) (node (lf 974943) (lf 7748461250260765179916) (lf 974943) (lf 974943))) (node (node (lf 9731940491) (lf 13825761358) (lf 9731940491) (lf 9731940491)) (node (lf 2007219) (lf 8855446054063609479208) (lf 2007219) (lf 2007219)) (node (lf 942181) (lf 860288695038050342) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 882796790993436708) (lf 3359007) (lf 3359007))) (node (node (lf 10182728842672787832836) (lf 783705504295010320) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1630403) (lf 123157516910646) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 990900776048754758) (lf 15906726059) (lf 15906726059)) (node (lf 3440975) (lf 990885382684278826) (lf 3440975) (lf 3440975))) (node (node (lf 1564815) (lf 1008901980485435416) (lf 1564815) (lf 1564815)) (node (lf 62128917192783) (lf 117661971955796) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724936103172250681428) (lf 891787497708060680) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3506557) (lf 945863679390908484) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9597689991) (lf 1116985074618228776) (lf 9597689991) (lf 9597689991)) (node (lf 15906201741) (lf 1080977167783411740) (lf 15906201741) (lf 15906201741)) (node (lf 104576584825608357357895706) (lf 882810539720867852) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067569) (lf 81367081975828) (lf 8658067569) (lf 8658067569))) (node (node (lf 13892722831) (lf 16644595832) (lf 13892722831) (lf 13892722831)) (node (lf 101717107859607) (lf 963865983540740142) (lf 101717107859607) (lf 101717107859607)) (node (lf 1925283) (lf 909832139498405930) (lf 1925283) (lf 1925283)) (node (lf 3244331) (lf 97861903990820) (lf 3244331) (lf 3244331))) (node (node (lf 14429642899) (lf 79169132642320) (lf 14429642899) (lf 14429642899)) (node (lf 56630687883271) (lf 136347495432250) (lf 56630687883271) (lf 56630687883271)) (node (lf 1957999) (lf 1098993765584724050) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 891813885987192880) (lf 3473751) (lf 3473751))) (node (node (lf 319523) (lf 117653516058648) (lf 319523) (lf 319523)) (node (lf 133605092925651) (lf 15033401440) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896951) (lf 7748524298456525225992) (lf 7986896951) (lf 7986896951)) (node (lf 819744752043212816) (lf 8707854105766852788298) (lf 819744752043212816) (lf 819744752043212816))))) (node (node (node (node (lf 155655) (lf 13086752792) (lf 155655) (lf 155655)) (node (lf 127005875314855) (lf 981902372551442456) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132995510293) (lf 105013293342740) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130745) (lf 7305577262904345001996) (lf 16712130745) (lf 16712130745))) (node (node (lf 79174032212100) (lf 13087719478) (lf 79174032212100) (lf 79174032212100)) (node (lf 35737416622121) (lf 8264961092519480180776) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555767837) (lf 945860935041040404) (lf 53332555767837) (lf 53332555767837)) (node (lf 3326211) (lf 81369229557780) (lf 3326211) (lf 3326211))) (node (node (lf 79724190736521) (lf 123158389555296) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 7896134300734210031662) (lf 16711622839) (lf 16711622839)) (node (lf 909415) (lf 891817741525762098) (lf 909415) (lf 909415)) (node (lf 3473719) (lf 129749620490276) (lf 3473719) (lf 3473719))) (node (node (lf 14698111115) (lf 8265069165716397735952) (lf 14698111115) (lf 14698111115)) (node (lf 12175256455500754599946) (lf 16107044928) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129722499121) (lf 7453151213295266594824) (lf 62129722499121) (lf 62129722499121)) (node (lf 3228003) (lf 129749620490288) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1597587) (lf 107214597963804) (lf 1597587) (lf 1597587)) (node (lf 3825541159) (lf 927837185984806940) (lf 3825541159) (lf 3825541159)) (node (lf 134705007206597) (lf 860280996443275272) (lf 134705007206597) (lf 134705007206597)) (node (lf 70926889558125) (lf 7305676342096147333132) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 13624369291) (lf 548928) (lf 13624369291) (lf 13624369291)) (node (lf 11289668611578869858322) (lf 119858042454056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827031) (lf 12818448420) (lf 1827031) (lf 1827031)) (node (lf 3326229) (lf 945837291111841812) (lf 3326229) (lf 3326229))) (node (node (lf 12013707411) (lf 9663905808) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 12214288438) (lf 1564847) (lf 1564847)) (node (lf 991273) (lf 945863686705791044) (lf 991273) (lf 991273)) (node (lf 3547567) (lf 9002893904764476096550) (lf 3547567) (lf 3547567))) (node (node (lf 188431) (lf 819747494782369816) (lf 188431) (lf 188431)) (node (lf 131405532717255) (lf 1117015860944044096) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 1062924286098178056) (lf 16846332147) (lf 16846332147)) (node (lf 3342709) (lf 9003074055346641010738) (lf 3342709) (lf 3342709)))) (node (node (node (lf 13221601413) (lf 92369915953192) (lf 13221601413) (lf 13221601413)) (node (lf 12349415560) (lf 131948912050204) (lf 12349415560) (lf 12349415560)) (node (lf 16711868629) (lf 1062954524547579912) (lf 16711868629) (lf 16711868629)) (node (lf 2105583) (lf 7453376395475658784780) (lf 2105583) (lf 2105583))) (node (node (lf 1140973579) (lf 14228676692) (lf 1140973579) (lf 1140973579)) (node (lf 16443187349) (lf 1080956277868068904) (lf 16443187349) (lf 16443187349)) (node (lf 106994141370981130044981282) (lf 909832139229970470) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522847) (lf 93461709930532) (lf 3522847) (lf 3522847))) (node (node (lf 10182981046451145187332) (lf 8264925050528321617936) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 5704818693) (lf 8265096208204882935862) (lf 5704818693) (lf 5704818693)) (node (lf 16846250155) (lf 1098987173548294214) (lf 16846250155) (lf 16846250155)) (node (lf 3211601) (lf 882798990822244394) (lf 3211601) (lf 3211601))) (node (node (lf 2214830097) (lf 100059853537304) (lf 2214830097) (lf 2214830097)) (node (lf 6510223377) (lf 14228095060) (lf 6510223377) (lf 6510223377)) (node (lf 136905641320661) (lf 1062924286098276360) (lf 136905641320661) (lf 136905641320661)) (node (lf 3408255) (lf 8117513256112264724548) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11208351879) (lf 95668450885678) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 1080987063388209180) (lf 26941189349415) (lf 26941189349415)) (node (lf 138003542139083) (lf 945860934504169484) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034785) (lf 945837291111481364) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892706439) (lf 1008919577168183374) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 11677466670) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 105015708942384) (lf 1876069) (lf 1876069)) (node (lf 3359023) (lf 891813885987192868) (lf 3359023) (lf 3359023))) (node (node (lf 13745439023113) (lf 9664200720) (lf 13745439023113) (lf 13745439023113)) (node (lf 1035945575865442498) (lf 14362001466) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927727) (lf 630578717038575624) (lf 7449927727) (lf 7449927727)) (node (lf 3490139) (lf 990893079265738800) (lf 3490139) (lf 3490139))) (node (node (lf 1400995) (lf 136347495432216) (lf 1400995) (lf 1400995)) (node (lf 133605361377491) (lf 963883578277150798) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 7748542312855034740744) (lf 16712130803) (lf 16712130803)) (node (lf 89619861864464) (lf 1062970465587003472) (lf 89619861864464) (lf 89619861864464))))) (node (node (node (node (lf 1138821) (lf 113262784528408) (lf 1138821) (lf 1138821)) (node (lf 8486322024707362447522) (lf 1080987063388209176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832804051) (lf 105015709261880) (lf 14832804051) (lf 14832804051)) (node (lf 17249018041) (lf 8707529812508821061644) (lf 17249018041) (lf 17249018041))) (node (node (lf 92368641532036) (lf 1008906383028650038) (lf 92368641532036) (lf 92368641532036)) (node (lf 62126769446959) (lf 11274764328) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709890978005) (lf 1098983322371915796) (lf 123709890978005) (lf 123709890978005)) (node (lf 3244301) (lf 1098959680723877908) (lf 3244301) (lf 3244301))) (node (node (lf 79724123619464) (lf 783705503086870544) (lf 79724123619464) (lf 79724123619464)) (node (lf 32439015923739) (lf 8855392014166615818286) (lf 32439015923739) (lf 32439015923739)) (node (lf 16040911047) (lf 1098983324385181746) (lf 16040911047) (lf 16040911047)) (node (lf 3359035) (lf 1099008059235991588) (lf 3359035) (lf 3359035))) (node (node (lf 51129505521685) (lf 9150548910053085855760) (lf 51129505521685) (lf 51129505521685)) (node (lf 129207314800843) (lf 1080977167783411776) (lf 129207314800843) (lf 129207314800843)) (node (lf 140753663541484) (lf 9002677715489687502856) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211625) (lf 1098993765584617520) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1409359877) (lf 1335324) (lf 1409359877) (lf 1409359877)) (node (lf 3288670245) (lf 1116988373152940060) (lf 3288670245) (lf 3288670245)) (node (lf 12617996332616565440534) (lf 828737104602660872) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020102025499227619436) (lf 909804095509233676) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 15944059559947) (lf 116559171977280) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308953267) (lf 11275305000) (lf 16308953267) (lf 16308953267)) (node (lf 12987084341976450695200) (lf 129749620351012) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473689) (lf 8117513229723985657876) (lf 3473689) (lf 3473689))) (node (node (lf 12013756563) (lf 6420223621556246741008) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705503264) (lf 954863182198341686) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 8255283307) (lf 1062957277017636932) (lf 8255283307) (lf 8255283307)) (node (lf 3342661) (lf 9002956955159259398182) (lf 3342661) (lf 3342661))) (node (node (lf 1319067) (lf 1008898681950502936) (lf 1319067) (lf 1319067)) (node (lf 1071978770998051014) (lf 136347764326464) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 8117315064743311228936) (lf 16846315731) (lf 16846315731)) (node (lf 3506553) (lf 945857082321141816) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1006706695) (lf 11274838056) (lf 1006706695) (lf 1006706695)) (node (lf 10994736874783047434250) (lf 14227767324) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16644751572) (lf 1098953083654496264) (lf 16644751572) (lf 16644751572)) (node (lf 2056383) (lf 8117477196528920117260) (lf 2056383) (lf 2056383))) (node (node (lf 5301723147) (lf 14631329882) (lf 5301723147) (lf 5301723147)) (node (lf 31339772796967) (lf 7822239238048180518958) (lf 31339772796967) (lf 31339772796967)) (node (lf 1876163) (lf 1062954526560845862) (lf 1876163) (lf 1876163)) (node (lf 3260709) (lf 107756703318052) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 819734300911386640) (lf 1237015) (lf 1237015)) (node (lf 116561454579844) (lf 8855401025763917086774) (lf 116561454579844) (lf 116561454579844)) (node (lf 13429788193594314408036) (lf 120952453726271) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195219) (lf 1098971775352045610) (lf 3195219) (lf 3195219))) (node (node (lf 4362346521) (lf 1080963973643681816) (lf 4362346521) (lf 4362346521)) (node (lf 1728595) (lf 136353804124246) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 7231952413996934955016) (lf 16712114405) (lf 16712114405)) (node (lf 3539327) (lf 945864778902536262) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 6715398561528040243240) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029675210) (lf 1098983321835044876) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657838145) (lf 747678905225494548) (lf 8657838145) (lf 8657838145))) (node (node (lf 26939175854093) (lf 113260637421646) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737953558569) (lf 1008901980485582894) (lf 35737953558569) (lf 35737953558569)) (node (lf 827429) (lf 111063492804656) (lf 827429) (lf 827429)) (node (lf 3211569) (lf 107757508788260) (lf 3211569) (lf 3211569))) (node (node (lf 84626873552489231146975240) (lf 1008885487811166224) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8486466157489704943750) (lf 1015866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 630578719991365640) (lf 16175194319) (lf 16175194319)) (node (lf 3277149) (lf 909834881834975280) (lf 3277149) (lf 3277149))) (node (node (lf 10773348921001831055364) (lf 14362001432) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8043744303020015894674) (lf 1008922873085821012) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880279) (lf 990866690986868744) (lf 16577880279) (lf 16577880279)) (node (lf 927831143100301328) (lf 9003002015344788996178) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 1138823) (lf 123156241842200) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 783718697226534940) (lf 1384489) (lf 1384489)) (node (lf 121510330785989) (lf 630578720997998600) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615675) (lf 828739301008506892) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033271307) (lf 1116999922186387510) (lf 5033271307) (lf 5033271307)) (node (lf 62125695639569) (lf 963862685005905960) (lf 62125695639569) (lf 62125695639569)) (node (lf 15034196180) (lf 12818186276) (lf 15034196180) (lf 15034196180)) (node (lf 3375377) (lf 8117450179329202356244) (lf 3375377) (lf 3375377))) (node (node (lf 1204243) (lf 9663873040) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 9150566940944269787182) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15503777959) (lf 945860937456959544) (lf 15503777959) (lf 15503777959)) (node (lf 3522875) (lf 882796790993518630) (lf 3522875) (lf 3522875))) (node (node (lf 10478164982626875818004) (lf 1080943083728535568) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1053955576127045770) (lf 116556554731584) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 17181843692) (lf 801715503818375176) (lf 17181843692) (lf 17181843692)) (node (lf 3260781) (lf 8707746006181656166450) (lf 3260781) (lf 3260781)))) (node (node (node (lf 4630618117) (lf 119859854393372) (lf 4630618117) (lf 4630618117)) (node (lf 3288670217) (lf 1080963973643681820) (lf 3288670217) (lf 3288670217)) (node (lf 16577650899) (lf 891787499385962504) (lf 16577650899) (lf 16577650899)) (node (lf 1007735) (lf 1098955282677366796) (lf 1007735) (lf 1007735))) (node (node (lf 1206973497100812292) (lf 131954482479168) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1515699) (lf 954855488301465640) (lf 1515699) (lf 1515699)) (node (lf 15101304993) (lf 134148203995172) (lf 15101304993) (lf 15101304993)) (node (lf 3391773) (lf 9003001981259928535060) (lf 3391773) (lf 3391773))) (node (node (lf 1220629) (lf 8855193839290336739344) (lf 1220629) (lf 1220629)) (node (lf 581699) (lf 1116992771199598646) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 909835989198389318) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 891806189405732906) (lf 3244363) (lf 3244363))) (node (node (lf 1269911) (lf 95661404307480) (lf 1269911) (lf 1269911)) (node (lf 8781650092016033906830) (lf 123159127523406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 9002776794681489833992) (lf 2007157) (lf 2007157)) (node (lf 3375485) (lf 7453376426261984362564) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764852231) (lf 963862690173468712) (lf 4764852231) (lf 4764852231)) (node (lf 15771984011) (lf 16107044892) (lf 15771984011) (lf 15771984011)) (node (lf 51133398278219) (lf 860280996711710732) (lf 51133398278219) (lf 51133398278219)) (node (lf 1958079) (lf 8707809035685718540300) (lf 1958079) (lf 1958079))) (node (node (lf 81605370723237347941498886) (lf 16107724912) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93694038668630720082395158) (lf 95661807058990) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892547) (lf 860288695306485802) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 115454224236580) (lf 3211559) (lf 3211559))) (node (node (lf 5838675991) (lf 7896026197850478526480) (lf 5838675991) (lf 5838675991)) (node (lf 1630279) (lf 524346) (lf 1630279) (lf 1630279)) (node (lf 1639378441600868452) (lf 134153237332048) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3342675) (lf 945853783786012720) (lf 3342675) (lf 3342675))) (node (node (lf 6510092321) (lf 116553870163992) (lf 6510092321) (lf 6510092321)) (node (lf 102158438002440724053245970) (lf 136354072559706) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023543) (lf 7305793433487435923464) (lf 2023543) (lf 2023543)) (node (lf 756694357259911184) (lf 8707854103567829532742) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 1677795333) (lf 1116988376039227438) (lf 1677795333) (lf 1677795333)) (node (lf 91277957943850287122137102) (lf 7895990182247599030312) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 9224371956382669815962) (lf 105013292957716) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303889133792) (lf 765693303735009300) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 44531361882121) (lf 1080981571400237142) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136297) (lf 113261375242286) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852564549) (lf 115455096930352) (lf 7852564549) (lf 7852564549)) (node (lf 3195187) (lf 1098986069003108388) (lf 3195187) (lf 3195187))) (node (node (lf 10330428900450345598984) (lf 113259361976336) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 581641) (lf 1080987063388209210) (lf 581641) (lf 581641)) (node (lf 16040911055) (lf 9002641686692668473352) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 1062957271447273520) (lf 3375457) (lf 3375457))) (node (node (lf 88858040197222780681601030) (lf 16643981336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1744981) (lf 8855446081551400173658) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 8707809033486695284744) (lf 16577650871) (lf 16577650871)) (lf 13086457880))))) (node (node (node (node (node (lf 155653) (lf 4295254040) (lf 155653) (lf 155653)) (node (lf 96218610196615) (lf 1080980466318344216) (lf 96218610196615) (lf 96218610196615)) (node (lf 46734814781461) (lf 1117015861212676192) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259515448) (lf 666609713080860684) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 92918464454791) (lf 100060054945846) (lf 92918464454791) (lf 92918464454791)) (node (lf 1071961176664260750) (lf 819747495453573160) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398294557) (lf 891817739512496148) (lf 51133398294557) (lf 51133398294557)) (node (lf 3285391) (lf 882786895388868628) (lf 3285391) (lf 3285391))) (node (node (lf 82209907356971112272592904) (lf 1117012567442522202) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 66524279021593) (lf 136351119769646) (lf 66524279021593) (lf 66524279021593)) (node (lf 16443547845) (lf 860288695843356722) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 1062960569982205988) (lf 3359031) (lf 3359031))) (node (node (lf 3959644171) (lf 131951059927056) (lf 3959644171) (lf 3959644171)) (node (lf 1477224662940811272) (lf 14362001472) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 62129856946225) (lf 6789068426640514777096) (lf 62129856946225) (lf 62129856946225)) (node (lf 3514795) (lf 990902974870536240) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 92369915805724) (lf 1335435) (lf 1335435)) (node (lf 31339370061863) (lf 1080956277062172700) (lf 31339370061863) (lf 31339370061863)) (node (lf 16443416773) (lf 105012487553032) (lf 16443416773) (lf 16443416773)) (node (lf 138004951548122) (lf 1098955282677268492) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 11476770955) (lf 123156241842234) (lf 11476770955) (lf 11476770955)) (node (lf 11216124835161333628944) (lf 113260972589096) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 778319) (lf 108864469516324) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 909808493958610964) (lf 3227925) (lf 3227925))) (node (node (lf 5570453523) (lf 1116971880478343184) (lf 5570453523) (lf 5570453523)) (node (lf 516151) (lf 1080959576402952238) (lf 516151) (lf 516151)) (node (lf 991333) (lf 909834889686761540) (lf 991333) (lf 991333)) (node (lf 3473729) (lf 828753596270444582) (lf 3473729) (lf 3473729))) (node (node (lf 221207) (lf 123151744991256) (lf 221207) (lf 221207)) (node (lf 100949364644900102929465414) (lf 1117012562409111616) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8255332435) (lf 74772159692808) (lf 8255332435) (lf 8255332435)) (node (lf 3178869) (lf 945853783786258482) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10000343173) (lf 878297596123529256) (lf 10000343173) (lf 10000343173)) (node (lf 11342758024) (lf 113254932676636) (lf 11342758024) (lf 11342758024)) (node (lf 118211661586583) (lf 990896930509520904) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 9002839847275296391180) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9731940485) (lf 13826023502) (lf 9731940485) (lf 9731940485)) (node (lf 16443138197) (lf 9150593959243499175976) (lf 16443138197) (lf 16443138197)) (node (lf 876647) (lf 882810541465698342) (lf 876647) (lf 876647)) (node (lf 3440927) (lf 91264834125860) (lf 3440927) (lf 3440927))) (node (node (lf 10182981046451145187346) (lf 95667175669776) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1663171) (lf 131953610063926) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 1004423676470984774) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 1098971775351783466) (lf 3457359) (lf 3457359))) (node (node (lf 8191210140627507527822) (lf 1080959575597105176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750412305) (lf 123159530176596) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724918087124272316500) (lf 74772159791112) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3539325) (lf 990899676335702084) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10134560903) (lf 92369916493864) (lf 10134560903) (lf 10134560903)) (node (lf 1941645) (lf 1117005965339246620) (lf 1941645) (lf 1941645)) (node (lf 121510733439179) (lf 882782499154460684) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 882786895388770324) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222795) (lf 1597564) (lf 11745222795) (lf 11745222795)) (node (lf 100617327796375) (lf 1008901980485533742) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990851) (lf 1062954526829281322) (lf 1990851) (lf 1990851)) (node (lf 3260715) (lf 1062947375842476068) (lf 3260715) (lf 3260715))) (node (node (lf 12282159239) (lf 9664151568) (lf 12282159239) (lf 12282159239)) (node (lf 127008023109831) (lf 8322023482) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 1099008064269221996) (lf 7584211047) (lf 7584211047)) (node (lf 3539287) (lf 909828284765110320) (lf 3539287) (lf 3539287))) (node (node (lf 352291) (lf 119852807749656) (lf 352291) (lf 352291)) (node (lf 118211795902611) (lf 136355548954736) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986798679) (lf 8117459179931387346952) (lf 7986798679) (lf 7986798679)) (node (lf 878301992559493136) (lf 990907372917112912) (lf 878301992559493136) (lf 878301992559493136))))) (node (node (node (node (lf 155659) (lf 1335320) (lf 155659) (lf 155659)) (node (lf 127005875364007) (lf 1080981565829988376) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327672045589) (lf 12818571300) (lf 64327672045589) (lf 64327672045589)) (node (lf 17249018101) (lf 7453151215494289850380) (lf 17249018101) (lf 17249018101))) (node (node (lf 756683911430455428) (lf 927841589735833654) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941189333009) (lf 8855256902879259574312) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725987057693) (lf 990896931314827284) (lf 68725987057693) (lf 68725987057693)) (node (lf 3408135) (lf 945837291111579668) (lf 3408135) (lf 3408135))) (node (node (lf 88520417976457) (lf 1117024659922944112) (lf 88520417976457) (lf 88520417976457)) (node (lf 136901614297257) (lf 8265069182209072152622) (lf 136901614297257) (lf 136901614297257)) (node (lf 843847) (lf 909832140035276850) (lf 843847) (lf 843847)) (node (lf 3506487) (lf 134148203872292) (lf 3506487) (lf 3506487))) (node (node (lf 119857170497674) (lf 7896161305839299887120) (lf 119857170497674) (lf 119857170497674)) (node (lf 12175328513094792527882) (lf 16643981376) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7583965233) (lf 666607517010395144) (lf 7583965233) (lf 7583965233)) (node (lf 3260771) (lf 134148203872304) (lf 3260771) (lf 3260771)))) (node (node (node (lf 7158066364012550996100) (lf 13086703644) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751782921) (lf 954858784151683100) (lf 2751782921) (lf 2751782921)) (node (lf 134704470204565) (lf 105012487651336) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889492573) (lf 9002776796880513089548) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 13624500363) (lf 1597504) (lf 13624500363) (lf 13624500363)) (node (lf 11289920813158002606098) (lf 123156577386536) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827023) (lf 115461539381284) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 990873288056635412) (lf 3375385) (lf 3375385))) (node (node (lf 14161191059) (lf 981863889643995152) (lf 14161191059) (lf 14161191059)) (node (lf 70922862534705) (lf 954863182198292534) (lf 70922862534705) (lf 70922862534705)) (node (lf 13282196226605658701864) (lf 945863680263340100) (lf 13282196226605658701864) (lf 13282196226605658701864)) (node (lf 3178821) (lf 945847186716491814) (lf 3178821) (lf 3178821))) (node (node (lf 778263) (lf 92363272028184) (lf 778263) (lf 778263)) (node (lf 113813078204559) (lf 123153624596544) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 1098953083654012936) (lf 16443662547) (lf 16443662547)) (node (lf 3252619) (lf 7305793459875714990136) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 92369916002344) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 136347495432220) (lf 1400875) (lf 1400875)) (node (lf 16711950551) (lf 1062924286098661384) (lf 16711950551) (lf 16711950551)) (node (lf 2105535) (lf 891789697402585100) (lf 2105535) (lf 2105535))) (node (node (lf 1140973575) (lf 14362632278) (lf 1140973575) (lf 1140973575)) (node (lf 2007189) (lf 819750793585803310) (lf 2007189) (lf 2007189)) (node (lf 1892581) (lf 105014501179430) (lf 1892581) (lf 1892581)) (node (lf 3178789) (lf 93463857414180) (lf 3178789) (lf 3178789))) (node (node (lf 14295408787) (lf 8855220860888101011472) (lf 14295408787) (lf 14295408787)) (node (lf 11953940565910645915652) (lf 8855392018564662329398) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 1098987168514957382) (lf 15772246187) (lf 15772246187)) (node (lf 3260753) (lf 7748515309948968140842) (lf 3260753) (lf 3260753))) (node (node (lf 4362346525) (lf 12214255640) (lf 4362346525) (lf 4362346525)) (node (lf 7583965201) (lf 119861129461846) (lf 7583965201) (lf 7583965201)) (node (lf 16712114419) (lf 1098953083654111240) (lf 16712114419) (lf 16712114419)) (node (lf 3441023) (lf 9002956971651933814852) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13355835527) (lf 95662008434734) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349391) (lf 1117015860944044060) (lf 26941189349391) (lf 26941189349391)) (node (lf 121510733373595) (lf 945832893937762316) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658034753) (lf 990873288056274964) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892968591) (lf 1008919579315667022) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 927837185984954414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 893029) (lf 107764957872176) (lf 893029) (lf 893029)) (node (lf 3457327) (lf 101160438923300) (lf 3457327) (lf 3457327))) (node (node (lf 31337759301653) (lf 927820693310537744) (lf 31337759301653) (lf 31337759301653)) (node (lf 963883583311200390) (lf 15033172026) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449731119) (lf 6272523563778688778248) (lf 7449731119) (lf 7449731119)) (node (lf 3539291) (lf 1062950674377408560) (lf 3539291) (lf 3539291))) (node (node (lf 1466531) (lf 8322023448) (lf 1466531) (lf 1466531)) (node (lf 120410953375891) (lf 1117005965608026190) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 8117477194329896861704) (lf 16712130791) (lf 16712130791)) (node (lf 107212047908880) (lf 1098999263142838352) (lf 107212047908880) (lf 107212047908880))))) (node (node (node (node (lf 1204357) (lf 116559171977240) (lf 1204357) (lf 1204357)) (node (lf 8486285992611741450374) (lf 123153624596504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14295916741) (lf 107764958093380) (lf 14295916741) (lf 14295916741)) (node (lf 1153058410315284664) (lf 9002677717688710758412) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1138699) (lf 1008913531129298998) (lf 1138699) (lf 1138699)) (node (lf 62125695688721) (lf 11274813480) (lf 62125695688721) (lf 62125695688721)) (node (lf 123160135155924) (lf 1098959680724262932) (lf 123160135155924) (lf 123160135155924)) (node (lf 3293453) (lf 7305793440084505690132) (lf 3293453) (lf 3293453))) (node (node (lf 87970662170764) (lf 819734300642705424) (lf 87970662170764) (lf 87970662170764)) (node (lf 67623924949035) (lf 9150539919346505515054) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911015) (lf 882810542673657912) (lf 16040911015) (lf 16040911015)) (node (lf 3391803) (lf 7231889380094826070054) (lf 3391803) (lf 3391803))) (node (node (lf 51129237020685) (lf 8855446040869469945872) (lf 51129237020685) (lf 51129237020685)) (node (lf 120410416439435) (lf 113258019799104) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175186156) (lf 747672307484622856) (lf 16175186156) (lf 16175186156)) (node (lf 3342697) (lf 1098999263142838320) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 1597468) (lf 2483101701) (lf 2483101701)) (node (lf 3825541157) (lf 100059853537308) (lf 3825541157) (lf 3825541157)) (node (lf 12618104422856248672278) (lf 882810539452432392) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020102025499227619420) (lf 76971183046668) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944059559941) (lf 123156241842240) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308920467) (lf 8265069178910537269288) (lf 16308920467) (lf 16308920467)) (node (lf 106390194929471084095471648) (lf 129755190755364) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3490073) (lf 8707809040083765051412) (lf 3490073) (lf 3490073))) (node (node (lf 14161240211) (lf 756683906530738192) (lf 14161240211) (lf 14161240211)) (node (lf 96718788228421268019740704) (lf 963870381587300406) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7315742795) (lf 1062957271447494724) (lf 7315742795) (lf 7315742795)) (node (lf 3424585) (lf 8707854085975643488294) (lf 3424585) (lf 3424585))) (node (node (lf 1319063) (lf 1080956277062172696) (lf 1319063) (lf 1319063)) (node (lf 999912930287337614) (lf 116562057658446) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 8707610875103090622472) (lf 16846315699) (lf 16846315699)) (node (lf 3539321) (lf 990893079265935416) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2617319431) (lf 13087604776) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 14362001436) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16644833494) (lf 860268902083624972) (lf 16644833494) (lf 16644833494)) (node (lf 2023663) (lf 945832893065330700) (lf 2023663) (lf 2023663))) (node (node (lf 3154239495) (lf 15033720928) (lf 3154239495) (lf 3154239495)) (node (lf 65424767508531) (lf 8264961095818015064110) (lf 65424767508531) (lf 65424767508531)) (node (lf 1876131) (lf 1098983323579875366) (lf 1876131) (lf 1876131)) (node (lf 3309861) (lf 108856349163556) (lf 3309861) (lf 3309861))) (node (node (lf 1677910035) (lf 819734301314039824) (lf 1677910035) (lf 1677910035)) (node (lf 125357547602052) (lf 8855446061760190873654) (lf 125357547602052) (lf 125357547602052)) (node (lf 1639371844329750628) (lf 120959097602128) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3227987) (lf 8707854088174666743850) (lf 3227987) (lf 3227987))) (node (node (lf 6509830169) (lf 1116992771199516696) (lf 6509830169) (lf 6509830169)) (node (lf 50033618231379) (lf 14362312790) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114389) (lf 828737103596027912) (lf 16712114389) (lf 16712114389)) (node (lf 13086515228) (lf 990900775847329862) (lf 13086515228) (lf 13086515228)))) (node (node (node (lf 1122313) (lf 954870335063883822) (lf 1122313) (lf 1122313)) (node (lf 61026049777679) (lf 783718698031890472) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191345281055680184474) (lf 105013292859412) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018097) (lf 7231871355800711905300) (lf 17249018097) (lf 17249018097))) (node (node (lf 44531361898509) (lf 113262784905294) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558553) (lf 1080959575597252654) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852630117) (lf 12818448432) (lf 7852630117) (lf 7852630117)) (node (lf 3244337) (lf 945863679390810148) (lf 3244337) (lf 3244337))) (node (node (lf 10330320810210796666888) (lf 1080943082922835984) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 5436399685) (lf 1008922871206674490) (lf 5436399685) (lf 5436399685)) (node (lf 16175194287) (lf 7748263089678137262088) (lf 16175194287) (lf 16175194287)) (node (lf 3293533) (lf 107757508788272) (lf 3293533) (lf 3293533))) (node (node (lf 1315106069256880132) (lf 14630469656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8929188018558074372242) (lf 9150666041026793046100) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880247) (lf 1062924286098538504) (lf 16577880247) (lf 16577880247)) (node (lf 1008895936393117712) (lf 9003074078436385194076) (lf 1008895936393117712) (lf 1008895936393117712))))) (node (node (node (node (lf 1204359) (lf 131952334995480) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 819747494782369820) (lf 26940786663461) (lf 26940786663461)) (node (lf 134705007206611) (lf 666607515869544456) (lf 134705007206611) (lf 134705007206611)) (node (lf 8255266907) (lf 891789696731217932) (lf 8255266907) (lf 8255266907))) (node (node (lf 2885804043) (lf 107214598537270) (lf 2885804043) (lf 2885804043)) (node (lf 62126769446929) (lf 1008898681950699560) (lf 62126769446929) (lf 62126769446929)) (node (lf 1826911) (lf 105015306240036) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 9002893894868871446548) (lf 3440913) (lf 3440913))) (node (node (lf 1812111379) (lf 927820693310210064) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 8855446057362144362542) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1108016365720617126) (lf 1062954527768805432) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 91264834207782) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875817996) (lf 95660598853656) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1053962173196812426) (lf 981902372551442496) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 828737101985251336) (lf 1990771) (lf 1990771)) (node (lf 3342701) (lf 9002893911361545863218) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2483200005) (lf 123158389325852) (lf 2483200005) (lf 2483200005)) (node (lf 3825541129) (lf 1116992771199516700) (lf 3825541129) (lf 3825541129)) (node (lf 14430134423) (lf 909832137216704520) (lf 14430134423) (lf 14430134423)) (node (lf 1007727) (lf 7748434228663000907788) (lf 1007727) (lf 1007727))) (node (node (lf 1206980094371930122) (lf 136350381572160) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 12416606357) (lf 8265105207707556298792) (lf 12416606357) (lf 12416606357)) (node (lf 1153045214564941984) (lf 860280998456541222) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440925) (lf 9003074038853966594068) (lf 3440925) (lf 3440925))) (node (node (lf 15944596496403) (lf 9150341744470226436112) (lf 15944596496403) (lf 15944596496403)) (node (lf 614467) (lf 100063880151094) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 945864786217418822) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 909820588183650346) (lf 3293515) (lf 3293515))) (node (node (lf 1269903) (lf 95661806960664) (lf 1269903) (lf 1269903)) (node (lf 6510223439) (lf 131955220676686) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867123) (lf 801715503818473480) (lf 68727597867123) (lf 68727597867123)) (node (lf 3391869) (lf 891820483728162884) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2617434119) (lf 963877533915988008) (lf 2617434119) (lf 2617434119)) (node (lf 1053937981793255562) (lf 16643981340) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51133398278171) (lf 105012756086796) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445859000902036996286) (lf 9002956940865608237068) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956875) (lf 16643981347) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 11677417518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1892515) (lf 882810541734133802) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 120952453464100) (lf 3309863) (lf 3309863))) (node (node (lf 5838659591) (lf 8264961079325340647440) (lf 5838659591) (lf 5838659591)) (node (lf 5839118407) (lf 113254932676666) (lf 5839118407) (lf 5839118407)) (node (lf 16175177963) (lf 990907373118521426) (lf 16175177963) (lf 16175177963)) (node (lf 3391829) (lf 1062947375842476080) (lf 3391829) (lf 3391829))) (node (node (lf 15100813457) (lf 131948912001048) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020455122562727954) (lf 14630748250) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147495) (lf 882780299124572168) (lf 8121147495) (lf 8121147495)) (node (lf 878294295977984016) (lf 945866977925791818) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 22541666230281) (lf 107214061666350) (lf 22541666230281) (lf 22541666230281)) (node (lf 91277957943849737030778894) (lf 8264925063722461151272) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1810525) (lf 860285395295158292) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 7231889370199221420052) (lf 3162371) (lf 3162371))) (node (node (lf 26940249612301) (lf 117660831416406) (lf 26940249612301) (lf 26940249612301)) (node (lf 66524279136281) (lf 116559910174766) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852564517) (lf 120959097602096) (lf 7852564517) (lf 7852564517)) (node (lf 3227955) (lf 108857020432420) (lf 3227955) (lf 3227955))) (node (node (lf 10330428900450345582600) (lf 116557896908816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 663621) (lf 1117015860944044090) (lf 663621) (lf 663621)) (node (lf 16040911023) (lf 666607514057605128) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 1098986069003108400) (lf 3408225) (lf 3408225))) (node (node (lf 88859811120685952419553314) (lf 1015832) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132995625029) (lf 9150593986731289870426) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 9002956938666584981512) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 95660598911000))))) (node (node (node (node (node (lf 286725) (lf 10939269144) (lf 286725) (lf 286725)) (node (lf 127005338443943) (lf 1117009263874179096) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327135158293) (lf 1117024657305698416) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130805) (lf 666609713886167052) (lf 16712130805) (lf 16712130805))) (node (node (lf 92918464454789) (lf 107214598045750) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664227982) (lf 100066832859176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725718605853) (lf 909832138022010900) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293443) (lf 891794094777827348) (lf 3293443) (lf 3293443))) (node (node (lf 82209907429036952849072140) (lf 1080987066810892384) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11511308769138242404392) (lf 11677958190) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 134156258156740) (lf 882810542271004722) (lf 134156258156740) (lf 134156258156740)) (node (lf 3408183) (lf 115454224498724) (lf 3408183) (lf 3408183))) (node (node (lf 6107389979) (lf 136349106503696) (lf 6107389979) (lf 6107389979)) (node (lf 1663051) (lf 14630469696) (lf 1663051) (lf 1663051)) (node (lf 7584194641) (lf 7231790284410349322248) (lf 7584194641) (lf 7584194641)) (node (lf 3539297) (lf 115454224498736) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597579) (lf 107214061027356) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 95661806960668) (lf 26940786663433) (lf 26940786663433)) (node (lf 14295802005) (lf 74773166325768) (lf 14295802005) (lf 14295802005)) (node (lf 68727732084845) (lf 9002758782482003574796) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624254603) (lf 524323) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 116559507521576) (lf 1466419) (lf 1466419)) (node (lf 1843423) (lf 108858027065380) (lf 1843423) (lf 1843423)) (node (lf 3277077) (lf 8707773011286746021908) (lf 3277077) (lf 3277077))) (node (node (lf 10134659219) (lf 79173158895632) (lf 10134659219) (lf 10134659219)) (node (lf 516143) (lf 1116988373421981742) (lf 516143) (lf 516143)) (node (lf 991345) (lf 909834883244310596) (lf 991345) (lf 991345)) (node (lf 3506497) (lf 882796791798988838) (lf 3506497) (lf 3506497))) (node (node (lf 221199) (lf 131948911755288) (lf 221199) (lf 221199)) (node (lf 100949364644900102929465358) (lf 119855089664064) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 945830694041714696) (lf 7718199347) (lf 7718199347)) (node (lf 3277173) (lf 990889780731052082) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221568645) (lf 819747502097350696) (lf 13221568645) (lf 13221568645)) (node (lf 101166412513416) (lf 117653516058652) (lf 101166412513416) (lf 101166412513416)) (node (lf 9076798001593970114710) (lf 990866691188293640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 7305793435686459179020) (lf 2105595) (lf 2105595))) (node (node (lf 79174300680324) (lf 14227767331) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515669) (lf 1008898683830009896) (lf 1515669) (lf 1515669)) (node (lf 942183) (lf 882796792805621798) (lf 942183) (lf 942183)) (node (lf 3473695) (lf 990883183660941348) (lf 3473695) (lf 3473695))) (node (node (lf 10182981044251920580612) (lf 7822203192758487072784) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1728707) (lf 136351656640566) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1062958376529264710) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 9002812842170206535722) (lf 3490127) (lf 3490127))) (node (node (lf 1318945) (lf 1116988373152940056) (lf 1318945) (lf 1318945)) (node (lf 62127843434513) (lf 131955623329876) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 945830694041813000) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3359103) (lf 1062957271447371844) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208302727) (lf 107214061125678) (lf 11208302727) (lf 11208302727)) (node (lf 15839084684) (lf 1008922871206674460) (lf 15839084684) (lf 15839084684)) (node (lf 138003542139091) (lf 891817738975625228) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067521) (lf 891794094777729044) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706443) (lf 963883580894396494) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1080959575597203502) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990819) (lf 1098983323848310826) (lf 1990819) (lf 1990819)) (node (lf 3309867) (lf 1098976173398310948) (lf 3309867) (lf 3309867))) (node (node (lf 14429642887) (lf 1008885487811117072) (lf 14429642887) (lf 14429642887)) (node (lf 118211393151111) (lf 13825065018) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 1099008059235991647) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 101160438923312) (lf 3359067) (lf 3359067))) (node (node (lf 417827) (lf 123151745286168) (lf 417827) (lf 417827)) (node (lf 133605361361107) (lf 16107143280) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986798647) (lf 8707754990291166740488) (lf 7986798647) (lf 7986798647)) (node (lf 89619861815312) (lf 1062964968028782672) (lf 89619861815312) (lf 89619861815312))))) (node (node (node (node (lf 77978150488493595035746308) (lf 548888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298439) (lf 1008926169741606936) (lf 127005875298439) (lf 127005875298439)) (node (lf 64327135043605) (lf 105014501302310) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 666609716033650700) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 92368171745412) (lf 954870335600754742) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688745) (lf 9150404808059149271080) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725718556701) (lf 990873288258060308) (lf 68725718556701) (lf 68725718556701)) (node (lf 3457287) (lf 990873288056373268) (lf 3457287) (lf 3457287))) (node (node (lf 720655664502898824) (lf 136350381604984) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622825) (lf 8855364992568851546158) (lf 16711622825) (lf 16711622825)) (node (lf 843815) (lf 945860937054306354) (lf 843815) (lf 843815)) (node (lf 3522871) (lf 990907372917112868) (lf 3522871) (lf 3522871))) (node (node (lf 15944730714125) (lf 8855391997673941401616) (lf 15944730714125) (lf 15944730714125)) (node (lf 12175328519691862294538) (lf 1015872) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 111225898279995991998988336) (lf 8117233999950018412552) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3309923) (lf 990907372917112880) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1089541) (lf 10939269148) (lf 1089541) (lf 1089541)) (node (lf 31339370061861) (lf 1008901980485435420) (lf 31339370061861) (lf 31339370061861)) (node (lf 9003002017000365523092) (lf 860285394489851912) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329366109) (lf 828739301008605196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 7453250302387237781643) (lf 113260637044800) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920815357025861650) (lf 131952670539816) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1843297) (lf 115455096930340) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 1062930883168305172) (lf 3408153) (lf 3408153))) (node (node (lf 12013723795) (lf 1008885487810871312) (lf 12013723795) (lf 12013723795)) (node (lf 11806208975238511067168) (lf 1080963973643714614) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1925227) (lf 990899682979577924) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 990883183661285414) (lf 3260741) (lf 3260741))) (node (node (lf 516111) (lf 11274616856) (lf 516111) (lf 516111)) (node (lf 131405532717199) (lf 1117024657037197376) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 747672308155727880) (lf 16443662515) (lf 16443662515)) (node (lf 3424633) (lf 882806687403638840) (lf 3424633) (lf 3424633)))) (node (node (node (lf 882786900221427845) (lf 11274616867) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 32438747488267) (lf 8322023452) (lf 32438747488267) (lf 32438747488267)) (node (lf 16711950549) (lf 1098953083654234120) (lf 16711950549) (lf 16711950549)) (node (lf 2056439) (lf 9002902897670079692812) (lf 2056439) (lf 2056439))) (node (node (lf 3154255887) (lf 14362894422) (lf 3154255887) (lf 3154255887)) (node (lf 134152768077972) (lf 819750793988456494) (lf 134152768077972) (lf 134152768077972)) (node (lf 1925349) (lf 945860936248999974) (lf 1925349) (lf 1925349)) (node (lf 3195173) (lf 97859890708516) (lf 3195173) (lf 3195173))) (node (node (lf 14295408773) (lf 9150368766067990708240) (lf 14295408773) (lf 14295408773)) (node (lf 125908377182341) (lf 9150539923744552026166) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234301610) (lf 1062960575552520266) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293521) (lf 9002893906963499352106) (lf 3293521) (lf 3293521))) (node (node (lf 6509830173) (lf 954863182198259736) (lf 6509830173) (lf 6509830173)) (node (lf 62128917192721) (lf 123159664394326) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662549) (lf 801715505831755784) (lf 16443662549) (lf 16443662549)) (node (lf 3473791) (lf 8707854102468317904964) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11208417415) (lf 107214061174830) (lf 11208417415) (lf 11208417415)) (node (lf 26941189316623) (lf 1117024657037197340) (lf 26941189316623) (lf 26941189316623)) (node (lf 138003407855819) (lf 990896930777956364) (lf 138003407855819) (lf 138003407855819)) (node (lf 8657969249) (lf 1062930883167944724) (lf 8657969249) (lf 8657969249))) (node (node (lf 1187857) (lf 1080977171206242382) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 954858784151830574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 958565) (lf 107758515421232) (lf 958565) (lf 958565)) (node (lf 3506479) (lf 990893079265738788) (lf 3506479) (lf 3506479))) (node (node (lf 18143619751945) (lf 954842291477413904) (lf 18143619751945) (lf 18143619751945)) (node (lf 1035941177349128326) (lf 16107044922) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 630578717843881992) (lf 16175194347) (lf 16175194347)) (node (lf 3195229) (lf 1098979471933243440) (lf 3195229) (lf 3195229))) (node (node (lf 1315073083908046852) (lf 13825064984) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 133605092909203) (lf 8855419056655101018196) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130775) (lf 9002920909869565952008) (lf 16712130775) (lf 16712130775)) (node (lf 10939924496) (lf 1099008059235991632) (lf 10939924496) (lf 10939924496))))) (node (node (node (node (lf 1335429) (lf 116553870237720) (lf 1335429) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1117024657037197336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16443416787) (lf 115461539487826) (lf 16443416787) (lf 16443416787)) (node (lf 2056315) (lf 747674506507878412) (lf 2056315) (lf 2056315))) (node (node (lf 1006739467) (lf 1080971125167358006) (lf 1006739467) (lf 1006739467)) (node (lf 35737416572945) (lf 927833887450071080) (lf 35737416572945) (lf 35737416572945)) (node (lf 15034196186) (lf 105014500835364) (lf 15034196186) (lf 15034196186)) (node (lf 3326221) (lf 882786896194338836) (lf 3326221) (lf 3326221))) (node (node (lf 87970662170760) (lf 79168729710608) (lf 87970662170760) (lf 87970662170760)) (node (lf 11584834533905444192282) (lf 954858786836348974) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16577781959) (lf 891817741928415288) (lf 16577781959) (lf 16577781959)) (node (lf 3440955) (lf 801731996492890150) (lf 3440955) (lf 3440955))) (node (node (lf 10477894764999764770828) (lf 1008885489690476560) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053962173398212802) (lf 1080980466318344256) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 140753663541484) (lf 765686706262540296) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178861) (lf 1099008059235991600) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1409392645) (lf 113262784528412) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 12214255644) (lf 2751766537) (lf 2751766537)) (node (lf 12618104422856248573974) (lf 882780300131205128) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227553884) (lf 945832893065068556) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 9887580933094851559428) (lf 123158389325888) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 133602945163411) (lf 8855364989270316662824) (lf 133602945163411) (lf 133602945163411)) (node (lf 12987084341976450596896) (lf 129749620613156) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3522841) (lf 9002956945263654748180) (lf 3522841) (lf 3522841))) (node (node (lf 14161436819) (lf 92368640737296) (lf 14161436819) (lf 14161436819)) (node (lf 1597507) (lf 981884780365217846) (lf 1597507) (lf 1597507)) (node (lf 7315742763) (lf 1098986074036666436) (lf 7315742763) (lf 7315742763)) (node (lf 3457353) (lf 801734195516145706) (lf 3457353) (lf 3457353))) (node (node (lf 1319055) (lf 1116985074618007576) (lf 1319055) (lf 1319055)) (node (lf 1071978770998050958) (lf 117661569302606) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 8117333079141820743688) (lf 16309182643) (lf 16309182643)) (node (lf 3187075) (lf 1062950674377605176) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 927833893154439208) (lf 4764803079) (lf 4764803079)) (node (lf 11745452171) (lf 14630469660) (lf 11745452171) (lf 11745452171)) (node (lf 16644833492) (lf 105012755988492) (lf 16644833492) (lf 16644833492)) (node (lf 2023615) (lf 990868890010124300) (lf 2023615) (lf 2023615))) (node (node (lf 5301723143) (lf 15033983072) (lf 5301723143) (lf 5301723143)) (node (lf 30239992635415) (lf 8855256906177794457646) (lf 30239992635415) (lf 30239992635415)) (node (lf 1925351) (lf 105014769352746) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 111055640854564) (lf 3326245) (lf 3326245))) (node (node (lf 1677910023) (lf 100065222246416) (lf 1677910023) (lf 1677910023)) (node (lf 1026937276495052932) (lf 1008906380411404342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1639378441600868458) (lf 122610311200848) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3277139) (lf 882803388063301680) (lf 3277139) (lf 3277139))) (node (node (lf 4362346513) (lf 4295442456) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222141603906) (lf 123159932829786) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443547861) (lf 8117396129536604045320) (lf 16443547861) (lf 16443547861)) (node (lf 89619861536784) (lf 1062958370958999622) (lf 89619861536784) (lf 89619861536784)))) (node (node (node (lf 13745036271623) (lf 1008913530592428078) (lf 13745036271623) (lf 13745036271623)) (node (lf 91277957943850287122169894) (lf 783718698434543656) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9224371956933029675162) (lf 860278798225293332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249018081) (lf 7748380189865518874644) (lf 17249018081) (lf 17249018081))) (node (node (lf 26939175854089) (lf 1008922871206674499) (lf 26939175854089) (lf 26939175854089)) (node (lf 66524816023607) (lf 1116988373153087534) (lf 66524816023607) (lf 66524816023607)) (node (lf 7315693637) (lf 6375997488) (lf 7315693637) (lf 7315693637)) (node (lf 3309873) (lf 990899676335603748) (lf 3309873) (lf 3309873))) (node (node (lf 10330428900450345598996) (lf 1116971880478670864) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 581701) (lf 1080983764853276730) (lf 581701) (lf 581701)) (node (lf 16040943823) (lf 8117197971152999383048) (lf 16040943823) (lf 16040943823)) (node (lf 3342685) (lf 945863679390810160) (lf 3342685) (lf 3342685))) (node (node (lf 1368103) (lf 15033171992) (lf 1368103) (lf 1368103)) (node (lf 8929206032956583854226) (lf 1080980467123880020) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577781975) (lf 1098953083654373384) (lf 16577781975) (lf 16577781975)) (lf 1080953530431176720)))) (node (node (node (node (lf 1335431) (lf 136350381572120) (lf 1335431) (lf 1335431)) (node (lf 31338833174565) (lf 92363272028188) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832804037) (lf 860268901815189512) (lf 14832804037) (lf 14832804037)) (node (lf 8255135803) (lf 76971182948364) (lf 8255135803) (lf 8255135803))) (node (node (lf 5033517067) (lf 1335354) (lf 5033517067) (lf 5033517067)) (node (lf 11215908654132681310224) (lf 1080956277062369320) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 794719) (lf 105015708942372) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 7453376399873705295892) (lf 3457297) (lf 3457297))) (node (node (lf 3422724115) (lf 963849490866044944) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 9150593962542034059310) (lf 1564735) (lf 1564735)) (node (lf 8121098343) (lf 1098983324787834936) (lf 8121098343) (lf 8121098343)) (node (lf 3375425) (lf 1062940778772693030) (lf 3375425) (lf 3375425))) (node (node (lf 270359) (lf 4295196696) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 1080981565829988416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255348851) (lf 882780298319003656) (lf 8255348851) (lf 8255348851)) (node (lf 3285391) (lf 891810588123512882) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630683653) (lf 136350381572124) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 4295442460) (lf 101716168335497) (lf 101716168335497)) (node (lf 16577650887) (lf 945860934235734024) (lf 16577650887) (lf 16577650887)) (node (lf 1007711) (lf 9002812825677532119052) (lf 1007711) (lf 1007711))) (node (node (lf 1206980094170578948) (lf 136352529055808) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16443187379) (lf 8855401018067335692328) (lf 16443187379) (lf 16443187379)) (node (lf 843877) (lf 105014500917286) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 91262686642212) (lf 3490077) (lf 3490077))) (node (node (lf 15944596496389) (lf 6715398548333900709904) (lf 15944596496389) (lf 15944596496389)) (node (lf 680003) (lf 116560447045686) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 945864779774967878) (lf 16846266603) (lf 16846266603)) (node (lf 3342667) (lf 93463857463338) (lf 3342667) (lf 3342667))) (node (node (lf 1564827) (lf 11677319192) (lf 1564827) (lf 1564827)) (node (lf 7583965263) (lf 136353267253326) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 828737101985349640) (lf 68727597867093) (lf 68727597867093)) (node (lf 3416479) (lf 9002902928456405270596) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4765048839) (lf 1008898686447255592) (lf 4765048839) (lf 4765048839)) (node (lf 1400973) (lf 1015836) (lf 1400973) (lf 1400973)) (node (lf 104575551798932480008470554) (lf 860285394758287372) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105473) (lf 8707854071681992327180) (lf 2105473) (lf 2105473))) (node (node (lf 9731956871) (lf 16644333688) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 927837185984905262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990891) (lf 882798991828877354) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 129749620228132) (lf 3162411) (lf 3162411))) (node (node (lf 5838921751) (lf 8855256889685120040976) (lf 5838921751) (lf 5838921751)) (node (lf 6912925767) (lf 116553870213178) (lf 6912925767) (lf 6912925767)) (node (lf 16175177957) (lf 1062964968028889170) (lf 16175177957) (lf 16175177957)) (node (lf 3359063) (lf 1098976173398310960) (lf 3359063) (lf 3359063))) (node (node (lf 15033704592) (lf 524312) (lf 15033704592) (lf 15033704592)) (node (lf 102158438020456222074355730) (lf 131956428636256) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 7453376393276635529224) (lf 8121147479) (lf 8121147479)) (node (lf 783715955024183312) (lf 990902974870585418) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1677860873) (lf 107214597996598) (lf 1677860873) (lf 1677860873)) (node (lf 131403384971431) (lf 8855220874082240544808) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057755) (lf 860288693830090772) (lf 68725987057755) (lf 68725987057755)) (node (lf 3219847) (lf 765693305882492948) (lf 3219847) (lf 3219847))) (node (node (lf 44532435656717) (lf 1008926176385433690) (lf 44532435656717) (lf 44532435656717)) (node (lf 35737953443865) (lf 117659421818926) (lf 35737953443865) (lf 35737953443865)) (node (lf 6778560549) (lf 129755190755376) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 990900775847247908) (lf 3277107) (lf 3277107))) (node (node (lf 1269787) (lf 117657408552976) (lf 1269787) (lf 1269787)) (node (lf 5436383241) (lf 1117024657037197370) (lf 5436383241) (lf 5436383241)) (node (lf 16040714415) (lf 6272559592575707807752) (lf 16040714415) (lf 16040714415)) (node (lf 3440993) (lf 108857020432432) (lf 3440993) (lf 3440993))) (node (node (lf 88859811084653856798556166) (lf 1080977167783411736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045651) (lf 9150666044325327929434) (lf 64327672045651) (lf 64327672045651)) (node (lf 2039929) (lf 8707854069482969071624) (lf 2039929) (lf 2039929)) (lf 95668450738200))))))
set_option maxRecDepth 524288 in
private def p26650 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ee437946c98f6e1b2206dc7b701b519f63db867c8ea31edc3a846458f9e19123c8c7d30c891e3e3e586448f1b1f44322478b8f9a19123c4c7c70c89132e3c684ca8d971e2c26546c98f12132a363c79109951b163c784ca83631b240d846c38d8e06c234cc6cb03611a3e36281b08d1b1b0c0d840db8d32036a030c68d00c11a2e3478060801f1a2c00746878d0e003a341c683001d1a06340800e8cfb19f4007431786460c5a18dc32306350c76191831c88c312842304435894610d2219c4a3086510de2518436874b12941d243a9894a0ea21c5c33d07150e3e19e838e87130cf41c443dd867e0f72853c49f096512c624f84b086b30d041ac4f2983b63ca21abc34106ad39b60f48e6ca0c3146c830506d83b241b2827c673209d414e1a29052a0630ce481850a589f207d2851c06920794136191904ca0b30d1482c435586820d52049c32b012542860259010a033013480c428386560a0a144c32b05110eee25683ba88e712a4239435386820d4a1a8c34106a10e7e1a2839e87330d141cc4397868a0e5a1dac4ad07690ece25683b2877312b41dc42e986520ba2176c32905d90bbe19482ee87e30d1c1f8421783d2085a109c1e9042508660f4821887f30d1c1fc43f3868e0fca108c1e904210dc61a18370888f12ac22342e786520b9a175c32905d50ae60f682b884bb07ac12e437386860dca1b7c34306dd0dae1a1836a86db0d0c1b6439b868a0e6a1cec34507390fde1a383f688f712a423d4477895211da23ac4a908e911e62548478897b129c25e50978686425a819c329206510b6026842ca13f15d42cc509d8efe1ac63d886b0850b084410b85150509022614080e901c20222234c46903891c263d887089e5701ac0e24e759cea3caa84dc6a90f51426628c861486b3140c1ac509780e6146c1b9509581d203940164f29893e19cc2594e778ce6122c0a08f3320be42421fac34707e939d673a8e77081e3ca273ac407080639d2849c32b01c2024a848c1cd211f06040cd4fcb880e3f2a360c72b0d81422e0ed908a9def061c30f83d508c122c64588ef51cca100477b44b7893e12da1abc04706ad3fce2b8856f09d13f463bf87af8f621eba799c49f039e122c25942fb85f63ccc4d682f713553cce18182fd15090bee18282fb0602272a4eacebb1fa210147f943f58b6e0fd24dbc9d5136d3cae73c8f33080a3caa846cf7d1d2610147c943f5826e0fd2845c49f0ce612cc82883329e1f14dc04c84cb04a61e44374c71d0dd127564ea82ff05ea2a3a4eacaa105f22cea4dbc9d5136e0bcc4f54e6d80ce085a735c5190a2a1972156c1e705592bde14a8af6916322c473583fd1cd922c620584051e1d21661a383f49027216440982ff1161422640882ff1159421e022808ea10b0bb40b2808e850f0cac1435083850642062be857909d109560f2809904a941fe5ec8be708fe2f7a83ec6630c6941ee01d907989ee0d32398c7790e6141de090803d080e40b481381468d531de435446ab8e3a1aaa83ac4d709b21892803c51b200d0ede25380e3076d41ce2b48327052a033c13c507181c20452837c667066141b624f866f079e12d2835c4f90a6e079404c81f504a641a636f86cca0cf077482e46f9813e094a08cc7b70df1044e08c81b70225419614782991285418e071811085bb0c9416e504f8642413a830c2e1200d1bae3e486eaa0bf1df435dc7bf0d7541760708116a0b73b6478e82211b8908560f48214a0b3029c1cd500783d2401a82bc1a7020d41560c18462a03b12b4076901ca0a7029c1ce50518e4e1e0e3c28782a09f076c19a504d8c3e061c18d4355809a0d52825c2ff05f22cc2824c5750b2d411e3cc86d0a08b1d7c3e486aca087134c267839ca08318bc2ac4031806203ec05d503f846607ca81ec4d3099a0dba81dc62f081a171a0fac1e1007207d281cc5350aa940de0f081f48f331eb43cc50358f2e1552819c5fb02d20baa39cc7390f6e1cb2818c4fb007e103c1a6502f880e04840a4502d89fa07d2815c1cf036212cc36187c90ef540a60a490278da61a9e3cf86a6a04b1ce43db8690a0471ad43c287b2a03f15cc2cb459b836e06d4143865505d9024e2ba82868123024c00880908ab70d1480f45578ab613042ab45958b2a192c2cd50218a6a156280fc54d015a0e6a093c129024e071280ec57f076d406e19582848f2712b42bf83ba8eaf12b41db40078f6e1ce2000c0070002143c0ff442d868210b236fc7b70dbd1a1634287568cff19fc3c946ff8d0a1bfa80cc341084e0d4a37dc73b0f5a1d5236dc6db0f721bea80bc6890dcd1cf63dc86da885b1414216835685030cac14046898d121cf280ac6db0f721b82809c34106ad1b663db86d8a0230d041aa46fd8dfa1b8e3d686e2a01f1e0434fc7a10d3d059e0b18167005940360b281610059402e25480e301be00b41f4847708ea15241cd5009819e0a44084500780e6085a800c1af034e186c18e863711771c4c3e487ba86670c84199486f810a021c01641f383c207ca3fcc7f911761fb414a886e8ff3400443c82910ff13ffe7ff88aca007400c802c3c9077e2eea801cbdf07962612800c293053a1f827ffc8730526236a7fec06b00de07127fdc293053a253a7fccff91ff600c401a8e049ff73fe46be80391ad13fe60198037007a35aa7fbc1db0661) (q (ReplayFast.packedGroup 6 0x186c18d51a98ce646928d3c1cb0ef61e04346869f031e04128d2c1d9079612da8d1c5e902be0b7a8d0c48d0339467e0ad85df0869467636b86c6a337466c11d82371da1466e6df82331b39466624691190e36429a387c4b723221c3c3c35197a01a00b415882eaa32b105c2234a6387920ef45315193839e060c24090c7a18e429a597c527165d461e17e9186a013186c804519185fa05642f082dea31f0c8c30d85670f1146360b48446a31707540bd51898bbe18128c3c15922ed04d609a8131038946161f08454a307011c047518193fa12344d0517f808a05428becab315264464510517b82b2056c5a051798026006c04751778cd6442e0ea910a96ef186c30c8b76a2eb191c2cc517380fe44aa8b8c57f01da0ee28aac15f22a945be38a8720a2db2f841e48be4a0e7075c83986710dd61c7c19a505783961a8435f9056a153057c2f481b10e1a0b720cbc49f02b642a425b40f783020c8c0e580f7032e03cc07c868f0d6205ca07bc6bd0d721ac434680f702e545ae3288476a2af15fc8ab516985020704177516780fe05ea8b2cbe1091a29728b1c04501150b9e0b082e6a2c31d143c0515f89120754857d0a7215e18d2858c6652161457684a8286a2b70d1c1a28474a2b3158c869515781da0a1a8aac5e905b9444688887429e1f3c3c35e515382be17a483c5151831207128a7c1bd0ead43a60c0861b21d206728a6c7c50c69452e12b901aa2930c8c389868d0636054c15382eaa28f06f423c514384060a0c14086552285451610182872287070417650bb81da42ea8a0c6970e6544fe34386e6a27b098c824513ba15e429a89cc1bd022d44de0238352a2531ac43918334a18301c4220851706e106660e4814102fa43040cc4f33839e05048948f32a26b1d843bf513382820662898c333033a44be35f87268dff055c0aa82ad0dfe1a0a896c1f7049144ae0ac817aa25342740be479d8d2e1e721d3c56d074d16c62d8865ca24f15b413c46c58cfe1b3a344c6890d894496034808aa2471b3481b51218302067288fc667066544760e590ed2237123433284b4a233060430d831ca22f076c33984b6a22b199c199863722271e9c390409384060bb40e08092a2231d8421b510f80fe0422869c0c9034e434a886c1d900fe442e25b909d02f544260258352a20f01d40fb82448d3b1ac434e51058302067435d877d0961440e04380c50225440619890bf02f543fe80682eca1fb03641d450fb83ee0b7a87cc59521ef099408950f58abe13a2879c0c5018600b2878c47b08f20f8424d50ef82be10da876c61b03020c8c2468665039e127c3bd877d0e261aec3d3831d0636066c0ce86370c6a3bdc04c85370b46047c2aa87970dbe04643648253055a179c2b587888acb046436482ad0bce15943c450eb81a20dec1d450e98c6e1f1636087c4a1cf097413350e5849a099a871c067042942c685884b4a0af415c0ce50e18a060d4286fc15b02f543760408108a1b7146c1b850d9837a044286bc183090e1864231506d839e41b286ac1410335434e18e824d2035432686490d18e4e1e0c25b50cf8ce20cca866c6a10e4d432e070901aa19319cc199506da0da431e82f819ca18b038485e50c38ace0d741d447a38e521e8a860c6bb0d5d42fe35a872687ab060c30c83d508c142f62ba901aa17715fc80d50b98ada09ea85bc24d0162154413350b58c321182859d0a7216318dc857c7a70ef942b639387831e5142ae3c4877aa1531a343bd508580c601940e250838d0e1b1283cc1b10f1941de2b983b8a0df034408450658ae6166282aced309f63b82820c665207f1234853503b88063a12816cd7d080e36b2815c0e50501402e2ba8282a0130c7438dc71b0f0d3fde126831c9e1f1ac40bd4ef78c6a13d431b49b781ba402a3e9c1e51e1d1f4624f902a850b07a414247cf865242123e6c32b210512ce33584b28f9713d481d47c989ea41023e3c4a11ded1efe17d89b68f7b0a6c83247b9864241ba3dbc1e120ed1ec619c90788df314ec37c47ad894241522cdc1b90b351e8601e902c8f0b13f481b477989e640fa155c1e7055507be0f081ee866b0c8419a4279864e09e2128c1e504a1094e0f2825287230cf41c8476b83ae402225ac49f09690b7e19282de8403078c10041fd83c607f20ffc1e303fd07ee0f181fa84f70c9c13d438d867a0e3216dc32505b50c66191831884fb0c9c13e4277864e09da0f8c1e103e10abe0f382ae8e570c847fb433186420cc2197c321065d0d3619c834c87b70cfc1ed43d7867e0f5a1efc33f07bd0f6619f83d888bf128422f44638942118a1d3c4a5074d1a6639586988e531cac394471b8e561c6a387c72b0e1d1ade39586b683631e140d846bf8f0a1afa3a3c7850e8d1c763c2876a8d431e1435046b58f0a1ad2007c71d001d1b5e38e86d68d2f1c7434b47038e3a1c0a343c7790d0d1dd63bc87748e9f1de43a746958ef21a523acc7790eb11a2e3d0868a8e8b1e843a247378f421cda376c7a10dd91d863d887608e6b1ec439a47a78f7e1ef23b4c7bf0ed11d763df875c8e2b1efc38a47898f921e22346c7c90d191d9e3e487668ebf1f243af47418f921d02389c7c90e251c163e487048f3f1e7c3d347738f3e1dca388c79f0e211dc63d687708e771eb439d46f58f5a1bd2349c7ad0d251d2e3dc874a8de7) (ReplayFast.packedGroup 6 0x33341bd83811a4130fe2c48cf0985f0cac615c54d015a097260fc6d703dd306666883da867700d40f740578286333402b84eb0a0a140c1958329099a084c10d821900ce133c00d825d09a2007415c833b00220d4c1bd8ca51a96351c20f8653006a35041ce862f18ee34ea19dcc51189630e46128c2b185e14dc19d850d03c2168c36486cd03e10d5629b86c880af050c02b832906560d54850901106a20044017804707f6105420f8211183e30646128c3f188a086c0f78121032a40a28e9c29d052a2baa8e4c9fb19ab47245a34c8592d62514149898480af01d40a18ccd06520cac1aa90a120220d440088013002a00bc20a841f0ca6084410c821b09ae136412e839d0572335402b837b1a8234f4642845b14ad472617a82fd171932166338c85032a3502813c4d90571408625280d90361343648a82f71231338e08f902699a31d6436a4c3d8b4e1b2202bcc871a76338c61e8ca91a1a0cec0f2809900ae047c66891ba99ab31546338c5f18d2306462b8c5b0676079c08f8057013e334e0f78cd18d0e1b52667c41f0979194e32981bf082a107c23b4ccd86520cac665c51b00e60862662c03d02e2409a63bc4f9206e411c8104143999a33140a1901918ed33260458cc38036031a64bc04109fe31661a687330dae40da614c6cd0daa1b4400386950f320e3405d83c70aa92d3e897819a885710e41b8414388560fec0a18cd5081e101c6628ccf169e13441a99137002a30a48f08858981f11948294b4f8856050c8ea8cd4828710ac1fd9205192e00f45a78c0f19a2102c662850506ae472436a86a9028606548508c58981f303c21584cd0a0a33142028ccf070230a41bb8cc9198310e465ec06906e1303e8f886cd000e10ac1fd832b181e33142028ccf0b5a0ddc664843907e2216422c846500460074665837109ae097465e8cbf813e14ec1c74c0fa3d210aa5afc50506a12d3e5a7861106520c445af8c29181e10ac1fd838123a5303e282838119892d7e64b821b23761b443cc861108560fec8ef8cc5197e13cc2028ccf0b5a176428091ed19a52d3e661817118522d7c18182f5085605041fd8329147a174c1ab920e8857481464b803d16be0ca48f886cd0daa1b4c08c86a90f3e05240a3842b23f2335466082c9181e330c17a8303169e174c8ec4cc1a40a47c436681190da61e7c64b803d0daa1aa40a48147085647e466a8b5f05920b0c6618cc105ea0ab28fccb5f039a48042e385c50cce0c0c1988cc30e460aec3848cc123220ab28ecd1f9185210ac64b803d23b233448f886d50e6210841ab91fca3f3325c01e920523f247c2215cc9723b2334427584ff09fa33142158cd4a3e3325c01e903709d613fc66291cd2391476664b81e123e233543d091f119aa480464b9205007a1b5436986a90f3e05243e591d8a3e3481464b803d23e230a48e491f98daa1aa40a3817123f147266148c97239246ea8fcc2c9198547c664b803d23ae331427f91f10daa40da8f8cc9709fe00f48f7c731069947669038cd296bf325c279920b007a40dc36a873123de335416491f916be0d348ec4b5fa41647bc66a82c923f22d7c66883fb0816477c66251ef96be334464b84f3241600f481b86d30f3e1b54354920524021f2c2068cd3240e05225afd1ef24222d7c8848cc496bf484c66a921123de11f464b84f3241600f481b86d50d5248148f8840f16be051a909d1ef192e196c32682c9198608d41328cd30b2632fc1218589153d484620f920f998a33361be8ccca3df483c66291ef083e484490790e1198947be9088c59192e13cc905803d206e1b5434a8cd1032a09848f78cbca423334c32d864d199a16442c38b8aa41f325c279920b007a40dc36a8731197e08cc8188cd50592090c54a51f1992e32fc11984f3241600f481b86d50d5248140a48a1f081e090c1648cd4a3db47b48f8520b98ee0b1c905520d883e0d62905c2cd192e330c11a864d0cae335430a860304862a828fccc97185208dc661824723f110ae2158350a40f06549034c0f858633042d38417199d2d7e05881c9181e0c7c194832b16be2bbc599818102b2067412f86b9197a32fc904c26d0d19481e1328c58a403168c9008cc0a40b048408f8ccf198204de19481370b6e0ae2901c5410ac14806194859d0b420ae409b8ccea3ff02c487251fd869a33128f6c53723da32f28fdc693017547e60b889aca3ef168c08f91f5055a1c0408c86a90f4a051c18185c4a3eb0bdc17a91f3828e426c2e251f18b1215528f7c099017d47b6195852f0a6a09740568ccaa3d714dc12a46938d261b428f4c3fb06a1479e2818356a3cb1b3c33f86d10f3213cc2c491e4a04f051c81381eea3cb15548f1c4c50a59478621c837b1991477e2828356a3bb00f40a3902703e5476e2d3812507b5476666291d78a0a10941ab51d587f6103c8e9c3511989474681b85c5239f1e7c36951cd808e40428e5c5a30b8947261188cbea38f0ca419591c580ce08428e1c3230c361e228e0c7050e3d0fbe26c836f07dd46fe0f581e905050fbe1f784468b6b19d42c945b18b6a16c28dec61b0c6d452e0169095229546ee01e81eea373141485051b78cf246d60ee84bca367406c1438259040e13a21d3c0d9074d46c632486550b2546be2ef815b086d42be33290aea35b037406f802ca19b433419a51ab8302))) (q (q (ReplayFast.packedGroup 6 0xcac68e8ceb18a3090c135858914fd287602b81f706520bc41698243055607f45428a1d151a0c4c13581cd0ce244c2606c25f00ae07dc32d864d065231e42078ce70592099466d8ce519ae164c12182d3043e162454649ab855a0abc1698313033a44bc3dc473389fe010402b81e302861e82398c1250b4e0f72397d0210f191ba604a825c8d8b09ac63d46a780823162138c7290f6909be02b831f04de09c483c459f8cda0cd227dc1fb1942167c64f8c9d0d4e0b1c1648c751972168c27d803f0672315c606805704ca097c65a8c99193614dc135872f0f961b14399834c8d8b047c02b831f0d561ba4381809d0292051c12882ad030207240ac86c48e5f00fc8f787a88d8b1a3435c819c813b078c04e8059001d1a9e16382c918ea103c65c459f98ae327402b82d305e207dc194832b04be08ac64c8c9b048609ac53942fb88b60f7214fc1711355091e0fe84c7055907ee12381fb058632e20fdc24718ae07ec12f8c9883f7091c09b8cad0b421b1462b8ca1080607ec8138c7506520ae408d801d053e171401f82bb193e0bec3538149028e07242cf42fb8e5e40c214fc4030b420ce402b81e30f4a1e7c36f875107b60f742188459053e414c65492150df10a7e02b81e30a5e135c26583710a2232920fdc1fb04ca32d20fdc1fb18a20a7a0fdc1fb053f0b0463a41fb89be0bec64c82b509ca04dc65681ed00ae07dc19582bb193e326c112826b053e07ec0218c25048205c44d4429f85f6326429b809504a61cc437341fb80ae0bec64c826b044a00fc20185a1005a0144063873101de1b7437b81fb23ea0a7a90ac26b1935484e36c81fe8d8b1b14123c7b1048d484610e8c5ca41f010c6645207802a008c06351f188aa346e22984210979167e2dd8137054e0ca417e830316522ccc0c0842f08fa067435c8713063646ac2cf85c68e631cc48184ce3843a33b261ac26b05410bee1958ce2857b100c68d4247848e0bec16282bd06fa193432b861500ae07dc1218c34a3bf180c2e24c3586521efc68c42fb848e0bec1be8c8885f7091c0208057044607bc36a873120620df41618d5a848f015c11181f118c61b3436886cf0db21bd433f8247186a0bec69991df00ae143c111852d23e20b0c69b42fb80860bec66e920719da015c287822304d607fc1518051241703bc045520799da163469442478d9a1b6463180570a1e088c02a81ff048e34cc17d920599ba48061358cec85f70cac2a18ce2848f015c111850f00ea1b3c33f824723be14b2123c05703ee0ca48f88d37057e091c17d8d14a3e3180c15d8d14a3db116c1c751d983e2352e823855499a3316c6178c68999b019c8b14c77852a0a744de4c51823e048464e81371959312e04c809b19ba30bc6924c39808207cc0a1d1ef0da9015e02b81430f6313cc362c4f11941050e0a1805718961b14666864d0652195c1958cd10bfe1ec430a850118a230e469091ed06f6135c61a8067043130e66288ccd008207cc1bb86cf0cfe30e403a8d4a98733334194832b18ee30e429680670b0647c410c4c51843608d411b91c718611ec60a18ccd0f62352c0a187b100ae33346288d209a970ddc1c08c3899a3050c02b8c4b0d8a352c8ec838119a135063a2876299a31b1462580411a8207cc367867f199a0ca41958c7719a2019c3d88219099a135c90085830ac14806296860306ee345a668cccd19a1350610d82371a81476602b814323b207c40a18ccd00ae348428686cf0cfe4804296860306f634543d88c34a403050c66680571a420ca4195858306f630d403391fd843247e626691f189ae15828f6cccd1a4214340f885610d9e160c8f0c67f0a59352e0a1805718961b1466683290656352c6908d370a1a0dec2808c35238e019c3d8821b0432345426b84d90bb207c42b083fb0852105c36a86cf0b06320469586a90cfe14b401e81211a16051a6a5cccd06520cac02083770702352c61c8501238e019c10d821903e6136436a87310bb20fec1a651d9843608dc8e38c34a3ab1b5c0f85027865204ac15c4d47a04605da69ec29d052a2bba69dc43108a5342e17e83031661338628085d8987f1cbc2d1879f0b891ec611f91c68d8b30fc66687b11a42328469986c518a30dec61a46c5999a348428691c7047e086c6768d150b12180c0f886c50a591ec661f8ccd0f62168c1bb8ca5070233346a38c5123aa34ec29b8c2f19c11ec661f8ccd06ee32946858d47008204dc8138d3d0436100c0f986d50e621ec2813c32906560844109801d204d30fe61f91d8a3bf162467651d9a3b234dc1618d06a3b333341bb8d0b0586352a671c0a504b904b60968150988b026405d4c3f86520cac6228c4b18ee30fc69b8c351a66471c11f8067043633b468a82190b12133426c81f10d9a1b3c08c867f0a5a17fc2ec83fb082e10a46958c810b4e049401e8ce305fa0ab261fcccd187e0ddc6a34c3f999a314469d8c2f187e14dc1bb8ce0987f47542ce85a7187d34ee66683771a7530fe61f821b1a8130fe6668cd1008231dc66683290656019c10c84cd03e61b3c33f8c3f0a5a0ddc2ff8d4b1a7a105c2ec51d580820ce463b81e70d8e1b5c6a0821b03dd350666691c719a30ddc61c4c77999a0ca419585090a1a08640338c3898a314d40208ccd206e1b443cc8555187f0ddc61f4c4b999a32841bb8ca4988b) (ReplayFast.packedGroup 6 0xcee11b833a863f0c7c1b080070f2e091c734436184f60e841b7837b1ccd0c7e29a809b046e07cc36686d50da2001c34a8799071e00c42ac84590906126475642a98706383a123c53502df161c2aa4077899e13ac266802f0026004419f807702de091c7098e051c2a07842d082a90d9a001c3a8831f1c1a14d4364850d1c160dbc1b883a108620f6c006838c863f0e7422c83d706f610c41b88e0a855308dc0f74247848e0aa2155c2370b42049460c833a85530e0c7574247899e13ac26683831cd20e0c758823703e61b443cc86cd03c20cfc2d0824705560dec15442ab8a6a1b2429085548553168411b81f30daa1a5436687511d3e0dc421883db001a02ec07c8e88848f168411b81f30d9a1d441c1839d08b20f5c218837106f63a820fec62f092105be2758d911afa364c6b485a1214a1b3436987510f3e171c2e2862f0c06363c6c282bb0552360a03bc4cf09d613340178013002204840b785a100ee091c6d58d6b03fa1d443d28dab0b421f2c6d4849b097236942c38bc706f216446d0857306dd07f619f83db07ba10c422c8371073a36846d1850d013614d44638361210501de2d0812109d61334155831f03fa168409084cf09d613341c180770eb20dec362427b813614d41c640778f5216842e285ff00ee1a8c3a8856480ef1ea42d085c50c02180c2ff87330b8e189c1c18121067e40bc0a38191031e05ac26386851dc61c040f382ad055e0e0c29586610dba01dc287805503fe132c134853704ba3b3203bc6f70dce0b7c383870b0e0a1c54376871f063a0cc429b80990996094c341850b0a3e035403b82a504f51cce2d08121067e32dc6598ee50e660ab415789ab0f52171c2e286610c3617fc30085650eb61aac81781470322063c0ca816b0c6e1f043e187090362400404e860305bd26ae2d081210eb20f6c218837106f63c02399c5a10e0204643ac87a50db717142ff85648d8b0f6c21883711df90c7e26684eb063e168409086c50f4a1ea43a886a907b6051c218817106e20dec15d8eea8d8b13ac18f85a10b8a180c1c182bb1dd915962d08121098f34ec1ed431f8b4204840fec23703fa07ca155c2ab047608dc70c42ab8b4204841bd838305560f6c21883711c990aae3ad86d703de387a0b7c12109d61334017801102de38946bd8237055638fc2d381f30d9a1d441ed843106e20dec72742ab8242389411b8cc5057639120b7c16f1c0609ce1c18fee82df0484017816f1b5a429436686d50ea21aa40a481951c0209cc6e882a98e62116424c42739b5a0aec6ec823504e505be275816f05430e0c786416f824200bc19f81e1046e07cc66286d50d2a1aa43668147029205bc150867d01322da45c18bcb2232199c8b783308543002403b80ba84e72a9c15d824a84df1b5c3d042478b4204840f087a103fb1b3436987510f3e0f6c2e284310bfe114a0a1c5fb2319017610e81f2801713ec02e800b09fe01041fd8c5880bb002c1fd84fb03f6015c6838c631902017416982d705b234540a182651a6609cc01e81fb1a0e047c631825f19ba40dc36a86a90292051c0e486d10dea1b4c3cf86cd023214dc60a805703c60c7c19585a3055e171c3e58313062a18ac4d5819d19da09bc43686b9043a1594150414389fa09ca02ec05719c600f408f8057028607f2005c4fb03f6015c0058d0718c6320412f803d023e337402e8247240207f2128c4fd0b4607cc127c2ad02321b32123cce300ad07f612386cd03e6130c25f82ad0db607f2123c6d90232091a02ec4fb00ba318c0fd8d0700ae0b4c68a824f04a209ce1648d3684a3015c12f8cdd03c6101c2068d2b1a5e09943d08d3319da1b3429b821d0dbe1b6437c82531a4a0024607846503fe137c1f8851108723482127c05718c6050e12f920480bb318c0a181fb1a0e015c631805d05a6345412f8cdd023e078c1958ae115de0b241548d3704ca1e846998a2d162e1b340e6862f023226aa0a1c25f19ba480402b405d84be337402b832906564804569400b89f607ec02b804109fe002c62f8c55023e017462d814318c20b4c10f81f30d9a1b6408c82ad098e16742d3820118d6014402f8c67065610e41b8885909ae008c12e41438286103c1648c72828713fc0208057028648440f9405d823e302427f80410672094402e8c6105921ccc639405d80ae078c18f832906560b4c10f8b2d15a62ccc0f9831304d609cc12786d50d0e28e45a8805d039a447c346871e84a3047c27f8041080a102c2078c6b18de31cc2d6825105923182128c05705a6087c0f986cd0db2046400382ad0556132426381fd0402093c028805f18ce10e41b683f107421164232839118d1002e02b81f70cb61934195825f192e002c63e8cd9081e344c16482651a0a3444674821f0b263142005cc97181a015c111850f18ea1b14646800b18fe09441648c9284a313fc020833900ae078c2d1840303e6322c36686c90a5e14ec6078c868017015c287822309fe010416981f30d9a1b6408c820100160ab42d182508d8b015c287822309fe01042048c93059231fc16981f30d9a1b6436281fc98eb047c205840f04a3015c11184ff008207cc36681190db21b7c36b833904a128760e6913084a3015c28781e30cb619341328593143a31d41648d651a0614dc13586c704a20aa40fe4c758cb619342c9805703ee)) (q (ReplayFast.packedGroup 6 0x7843d090690df11cee29585c48e67101c2e2470b95860ef455b46c5808e1b12380d1cf03e50d560f284ed06a91b0636087908dfb02c413346f780721de2376c00704f51b8e2878055045a07fa365c5a705a60ab2363c1db0ce642b419a4495883e1252362c23f0d87019c0474359809a0d620fac4f303e917762d085dd205d1a9625384a9092d1a2e3b0868e8d0f168c2e3468380aa19f2255c4ab095a0d8a340c5032141191620f83508c6710541ab40d7878627e2069c0d301ae19f22f2d1130c65177684d85c68ad7082c274456581b2449a290d0a1021d118e1b6836b00221334808438f8a820e5a1b1c06906d90d7e2ef815b0cda0c0c19a826f8e461ac43b0817b04ab0dec21b415d83d2090a091c07321b5035624f84890b7e12cc7e8860480c306cc86c405b8aaa1484030805b008e01346be81210b420fec01780130246368c1ce845907ba1d6c35580d48247011c0268d7d07f600bc0ae40d5a05e0654352405b80c214842aa80d50246016c27e85a107f6011c0178013214a1b1436681950ea20f7422c839d083e37b43768df280b700bc06a852109fa15541fd812303c21684023833f0f421edc36686d50da61d44354879f07ba0f6c81785c70b8a12840ad8191031e065433086190bbe18dc3e087c30ec21c7421b846301361a1c02d81b1083e310a0fcc05f03fd048e06a852109fa01842d0855507f6011c026802f002640dc366875107ba11641ce8d8b08b6048a06ac5210aaa0fec2d084fd005e01340238121206e1b4c3cf85c501aa180c6c240d5809a011c09081250576360a030c5210aaa011c026802f0a5e018406a81211afa362c3c286cd000e0abc091c41f1b1d03562aa852100c216841fd8047009a00bc00880d51afa362c0f084fd0136448c26b852f067e1d44364867d07b610c41b1856481ab14842aa804701aa07e412a826f04aa13f402380d503f214bc2d083fb067e1d6c36383db0a1a004426b843106e201841fd8047005e377c1c7812284ab011c030852f0b42368c12a87550e761a94157c09b23d909561fd804707ba116c35241f983c207946d585431b2d035603083fb008e00bc06a81e103f1035627a852f0b420cfc12a80d50d910956017806107f6011c36687a103f3368c0aec38f0d490356017806109ae16841fd804700220cfc3a883db08620dc406a867d06c6377c3418123883e379206ac09b06be377a030c52f0b420fec023804d005e004419f85410a9a0abc15381231afa36ac6cb812109ea079404c86e304aa094c06a80610d91035602387970d85018619f87510cfa0f741ed815d01aa07e41b1904d0e2a0182091c2af054e00bc026804707f615342a0852f0b420cfc0f084fd0bca40dc09081230d9a1b4c6108c1d1b2235fc36f86c90f3e41ac12a85c70b8a15ac30d86610bba1e3c38a831a855f011c02682af0bca04940908d828bcb0fec27e8011005e011c2d085410a9a40dc369879f0b8a171c33086d10f320784297833f0d9a1b243a884d707ba0f6c25084310c320dc434087c90bca107c6db45e58bca078404c906b0cfa0c9c2b5815d01aa07e41b1868b0c891a066dc8de701320d8c33e42af802200bc026804707f615342a0852f0b42309c6be8c231b56365c6cd812109ea079404c82af06261b8c12986810f321b0e3e486a5883e36a2340c1210b420cfc3aa86a50d961a041ed902f02ba03540fc836303221b0a371c4d70a5e0cfc37386e30eb21a1c36583db08620d8c37b42af855e1bf48f546f786e23682290c047005e01346c981211b5a15541fd85211c061c043624521808e1bdc6f78dad03c201346c98121189e314c2aa83fb005e004c19f8541073a116438586df0ea20f741ec84c904c236ec04c825504a619f406a815d0a421b5435481490322063c0d887190b491c2e2aa8047009a364c090802f0d460fec38081488def011c0268d930aaa0fec01786f7071f026c090819508b6052435180070ea20e3c383c4c907b916962d285a706351c060ca86f7883e3802376c09b0a6a30a2361c68b0d851b1681490a48d07101c2d08121032a116c81783dd0ea21a8a2b2c3711b1115663ac87008aab00c41a8452189e640da150c541073505be26b821480ef15341ce40318096011c026802f0026004426684eb099e1414281834f00ee00c420382a11c0640b46bd90a50da21e6429084c902de37da290d0a50da21e643668751024237dc1238def073a11641ef843106e2147e1bc8de885430044009802f00620a8420383831cb1131e187845685430044009802f0062101c26382a0899708ec77044c78022004c0178031098e101c13944c78022004c0178031046e13ac0f986d10dea101c1c184c7099e3e342c482a304d2439a263c0f901f63e3218fc09b01750aa622b84bb0cea1972018c0311b2235f46c98d69214a1b4436787990cfe0c7c15485871b190aa627582a8863f08cc6c042a98aae15542df91e2806313ac26682a9063e00c41b0c3831d6100c626784eb099a00c41c18e68806300c41c18ea480630e741cd823703e61b341bd84590ea2168401883df08620dc41c18ea0806308dc0f9837b0daa1a541ff800d00620d8475044bb88ae17bc2284361846e07cc36a8695006212a41b883ad19123ab42368441038a12ec24d431f81360c7c737833b0daa1a5474880f90175) (ReplayFast.packedGroup 6 0x46f2910c48103061f4282fc48d20be329290fc487170d487633081c9028216fc908521b894a470a90cc1cf0302413438d8316a2eb45d4223488785fa0c0c59c480b90160bf4443516983d607a40f691688e8707b417747358caa08248198169189e16dc223443386ba056c87e87430d621cd43b08175070a10142195217877a0d7425b916121f9479600f836e9de703641de8762981f303c77943eb87d616e2727c1d9078a12da138c1cd0f7209c48f2425582b6177c0e9866d0f72393c391876104a93c060e48f01066148560da84bca42705040e9848f0f723c0639187270d621afc780521182b217846a3416585d60ba40b28214a40b070408b5201838204528fac2a707c513862708580993b186c64e51ef83d207b41744f019e0205da8f6d1c30c361eec31a51eba35a0712516c57b145942b60e890aca3cb19842df8604a13b0f043b144b189160504258909d02e9478e32d8659024e05428efc16310dd47660af8d3a886b1ebc21a85bb23110f8e328865507c6173c2dc51cf84060c3471543e787ce11ca8e0c04902a146ce101830d0491468615982e8a30b192c32a830f230916de0f683470b6e13a28c9c2b305d54636021808ea30b173430a44358bd2057c32886550ec21c2421a517587c6115a8b9c1eb03d234aa21ac43522aa0f4c15385b8a2bf186c2df8634a2a30ef45e0514b88f644ee0dd844698b3056462c513181b21d8e0af87628f8b1f140cd51278bbe1cba891c15b1c9d1a2e1938bbf168e2f4c52e8bdb094a03640ac85e91a7607240c1868aa23f0ef44f7511b83ee090a18cc61b0631444689d91bc9acb0c0c6b2476386ba17a43b1510d882611ea86cc45521b2115a880c665221543ae1848fb0a1b7056474f4fb19f620ddc7d74fbf882a111a607cc0f06f23efa86cc3e10285430e11982291d8935f66048d7d048903560ea80d50b7e18ec64e4d69861e35a2856c07f0e89351e6a38604a153186c8a4509b85e2092a841c66b096d3d4e0b482ee9e633d4c1358f30a0f7441c8c3505fa0be429a822c2b9059d1d8e88883a88e8b056c83486b7a08a05ea242c48d018106860ac835d0bd210dc3b187650e8a1adc24281a102f541ce1018fc98612090a779cc0f1f91307660e8ef2a0d3056c834506b847608cc6d24c5b82b2316a834c35d0bbe10da387c1d50e1d413633784b697230efc5c8502d8bae141a814c6671c9d409e339910aa04704cc0e250218cde0f2488550159bc60ed2379c26905461bcc36781f0a01f461422b50018cd63f5e0bd90230c0938ae0b482ec9adb35b41bd8e2a9fa310541a94fc7808207ca7ded2130d993ede00e808a9beb37d41bd8fd69e1f0f2c33581d9096e403c08241f98a2207e2786c1cd0f711da63b487208d8300e462286938d2607ca0cfcf0f033905f624f86c1194905e60be819f02f13c060d2819a9de3060430d8dba9dcb103c64b4ee386de03a41404ea59c0201cc2bf8c4e9d3f19b47274e898b1a16247db4e67936a2a7c17a8a8c9c9f074c8804e458592141c712c41f06a53836023808a9c1701942234e0180e608526cac2291b2937be5c983bd175135ae33681d31ad537b65cb80c117e137a64f480c1142537960ad815916a5378e038844106e1377e0b384549bbb16247e34ddb8b1a16247574dd98586141a6ddc5e102b241e205ec1d3077a02f26dcc06700ca0bba6d1ce1f01f236926cdc66b1b2f075425b4d8f82b2442a6c5d01503fd36162c4858d1e15360e20f91089afb01cc1b74d1d802634726b5d19123820cc26b4c64b0caa174c30a4d6583a602f269dc35d086d34de0ed80bc9a5f070408740c19e52414439540bd8ce6434439540038182000c05e4d2b81c20a02690c27f0b01347600d808a9a2701a41b74d118292003405f4d05823e1e424dbc1bd136d2b4e1e68ad299cf13e48ec4ce5a37e452a671d0812365336625190a8998b19448ba419783aa065a65cc4ef23bd035633080d4996708cc8f24cad847a3312652c1cf23413276332915e993307448b94c8d87964432577c1cf15dd1f0624087c0991700e40f94c87807a07ca17dc40105f5091e276824699030a748394485877e430a1eac48507a912ce24f84b2841305941044c7f839a447a63ec1cf223531e619c907a8df3079437c47a183c21e82395c6730e5531d6071907698e706cc0de811498df0de41be8ef08d4f13fc20586a68bbb101c2ee4c6b8472466a634c0990a6e094a633c4650739317e034908698b7178416e4c5981060be48c54c558caa19442dc8ff298a30e0c1bc8de287df01c41b64163803a058c1f74c4f8a260dba621c06d038930a6614898307822eea614c3cb077a25ea611cc2307960f244c24c2393060f345ef420984120bb2604cc2306f6308c60483791bb9308e6118c091bb5308e1c083831f7930761bb837d1df9303e1bb837d1fb1303628781fe98130df41bb8de09667015c110821d185912b625680e303892c5e0e9817695df12048534771839a075c0e989108eab1dc43aa4ad38ace034439386a10e8e43ac0844a2d8aee13a24d5c6510ead231e055846d07391f2e25491508f93077408a47c183061f023e1c1cf03351f060e7819c81a7073489040bb81a2034c34880ba8bbb00f42ee47918b460ab217dc12105f51e1601e902903e51c1e3359192855f116c38382ae8eb3)))) (q (q (ReplayFast.packedGroup 6 0x462c80086ad0d621e243bf90a70c523a7c5d8439582fa2f92183c48d222105f6293817c836714042b0417d942602140548b1f13d60994798887b0a7a01d4900881b060e090c38380e319b20acc158817d03662df44378a2d0a061404160866f04c202bc1c38395092e491c5bc90a70ef61df43b386bb0f860504519842f07a6117c5d282931635206e1788309164e40840ac8b3a902b196c32c812f20451c460ee817d81c60452054c0a903ba05f41338d2f01ba04520e3c671066106d6175823f05dd067e872827c815305f450980850ca2099c12685471a5e30ac06e80a9033e06d40e382f1060e15ec1da8371249243c45c583031046269c4ee8a111432060430d831d0e362bba0e3ca1302fa06d40cf82671a5e037403a86551bd204540e38711035606940d6815914760c2439b8ba916f6300c874861b0fff452438f473797ce2e2c2428a5a8e233a7c5c545819d3e2ea20dac527033f05f4133824d142601d458f89eb1e62067c0da8baf16fe301c1969198860f160428a8242836b284c58f807502fa099c126819f05e234bc06e8085043604540da82431b0a1c1c66c82a705820b446ed91bb0da61c446be8306833f2c7c79889eb138e48e43378b2720420f245d98b63034a402425b417d94262df408680c30162021c04280750c96195440a81bb107e1c1c178823f02fa0bbc25e847d059239140cf802910f606342498737103a201c14987fe8e6f1cdc5c88e9f21d20564597872710521afc0694737918220bc441419f8c96284c08684bd08fa030c5be883f021602c403a865b0ca219642b1865510de04d40c485b9093228b4224819f0e6e23d45c8866d116643a429381ad0e3e2d4c4ee91c314311cde39b85271bc91cde74f8b85121a290a0cfc9c7149a067a383c65505d60e1666c824282fb284c0618b7d102a20fc0dd810d021602c403a865505e208fc17782c70592115422b83e313a605f426a8029239a06341f0842f08fa0e1440d8806870b1c1c0ac83848e0f3a7c92688b882fb0fec5be81bb02fe01d410d865b0cb2158c32a886f023604d40c48447092e0d6c2898d13085e28b41a484eb070a05f46f48d8523ba376a0bec15902f90e162938a3a82fb3a7c3838661070a28ec5d48a4b16ee0c942f0817c870b36146ed8785039205ec35987371afa0e124e9d245247120fe0f6813310dd205650980c3021a042c5be80870cb619640e29015107e192c509810d097a0b2423e823f05e2196c0858659038a054c5be80c30162021c03a8651061220542a2916510de059c09a847b033e22cc5c28a43121a23d647a89e8921b07243a28527172522ce5c88e9f21d21c8c3b0852713fe274c5a991d91419067e4e389eb03922de40cf481582a615ec2bb8de317560ed4829849310f620544608883100e20be417921d1165205674f881d0b1a205243dc90d117a0a4c43d483f9426021c0618b7d0cb6042c32c810d038a405441f8ddf22cb13742718580a02b0574121900d248520fe2bb857b0cb6284c0858659021a07140a980c316fa021c03a865105e24054829845502ce10f423b847d107e459445c8807249b408445a51659d3e206e060881a907f20fc48650e98cda0cc25d5c1671bc6114c1da849320a52df61a1924c94db2eac6028b7d14da459433390e8a2cb45946025247a2ca2fa2509c11304ca284a16dc15905b52d661498b0496ab491c23d4a3b96722d6451d848516a9491658f8f31163e27ac3378b27176649145b1524d868a1384925c0e3076948e691c8baea49319ac3368ba8a48f11e41f4849aa48b060482f483f963e22f4593883ea48701bc66c524197ce123452d4d7d879235f25a9c5df0bc22d4a91ccb1f13d612146034b27852612145934f3183b63cc290ccba91ad62d526f4c823230237a2798c1cf03aa267a47ec209232d0c1e4f58307243223f26becb8905262c02697c54704b9292691c8a48974f2ea40ea89e89733144c1b54a17836a34ba4e3c9c7142d2c562668ba69427284c0ee811701be2ba2526c159168d28ce5cc8293162927ae5198a4c938f27ac14989c691eb23d44ef4b91839a074c4d382931339284e32a845508ae044c0618a130aee038c5c89205076a111c1f0839c9723284c22a836715d30914125830919b1284e08985951722135c26790a11af923f61498ae891eb0a4c4df48239426279c14989c2903f0c0c4714763913a23d43b188fc902b07ac40a8823103e1ffc2df8f30a47f45d422a5205836a48128bac655088e45d41a38ff2a47b279c0e48a48a477289c87e8a4494cb115c22a865522ea299422384150a0e3fca6f7c1eb04cd2e462c08515048929be6f78b9107862e02519ca33052629ba91cd23914d52e9e26785808e0f2eb45278707174d48e61498a2e96f3060c0c08b78a32b11ec91b44e189b6138266cc65b0ca2196432591948a8b15141cd4c018302336258fcc0117560a4c58f5237892e10ba91ac0a301420712036c06d06dd48ce2958a9ea32b39ac10c51398bbe47b2538c1b3227129968ca8454947b29945388a3d14da05641de9100a4632e241de8b80a3d707742b885730caa1f246398113038203746898447068e15cc32d86590caa3fcc0b3816323d548be210841318a948b617e921ca45747bc441522986061212900c1b52401489e1818254a44b0c0c90952239176) (q (ReplayFast.packedGroup 6 0xea40a9815906b61ffc2238309206638ac2db81f70abe067a494c303052224bc2428929145524be5888929878a3592490cbad05222c823ffcb3d05222b62378c8b301ee15cc05485630caa1bc44b989211296265c497896713161dc4181895d0302186c25280d90f720c243ff46f1916603dc2b980a90caa19ac79886f1123224444898917124e247406c861b0302123424f895109091bc63358583043626244b4892912860a944b689630ff2123419386f101b2060430d877b0fa204648578713133205543c891aa92d30c0c242892a9167239c4594951a14e0bc444c91490ef524c6268817c8e6f43b43fc40f7815218a439b8951015210f448691d3127e03dc5c5487b891e43523fcc661207d03de18481d10ff21954181829114622b9c9128b130f721c7c38991ab13360a9c09d903305d61d8c0a984a301ed1cde054862912a2206c054894f087a21ec184873712ea24c44a6896906061ee48b781810c360c8c2b1865523564464153826d20660bac3b181530946269e2ef90788e6f02a439b499b8caa0c248f791ab22320a9c12682e9059e099c10585d70b9e14f4274495192a2474c41149998e0a1c4c8c8826b22312656911911892a302a4314843d105220bc4ba80a90a4e10f2417c15905fa2542414c82f105126464e4829113d9257640e89731316265c4ae896703a612944c7c5e123861c7c8744979a33e46241e985bb18a92076336881c92ef03440678b0c92df010c0634961a43e2e3a4afc29116010b8e12582e304891cde39b894492a335ac8838e9e924734f44918b96929f074c0e48928927f22dc1488b2492470a44589490f921e25ba486c0a91219243e4c78293128d243605e920f15d123d603a824a91e70f1457d82911701206e40d897891231e9c318482f91220a74417470f8cd641ec38748e9902a00b232cc65b0cb2490c795821891cf2e34460c291160922fe32a91ef0c960bac91792149123224459c48b797620a5457c48b38152261a44dc043011520a64aa882912bd226644c8d0d06060bf44aa489992ee249417a896091230a54567488d857616e243dc66d0cd225d2417c29115ad20a6149893e90472c0c1488b8a90372544149899a8ec71d8c40d89488e6f0a4c4b544698e6e11a23b1c823052a0a445cf47378ec60a7439b482395e20a7458c446988d2265240dc97105262642401c9e70522270a3b1cba905222c7221ec43d0ec62ebc1488b228ec73fec57b443d887a2662314c62918ee246414989128e6f0a54579462993d2248c14889c488d3252c1498972887b3fec4bb4255856616e20b1c527129d02f60088cc28153058c05480bd142609544068087070a47ac06188110ec509560b1880d142602a405e8163102246dc2298087070a0774042922f1fe6200c314922e82c702a405e8385236e284c2b9856f0ae219540b1873708a610f417891ef08d21f2406e825488d319540b18a13015202f421e82f123de15cc2b791b70ae20e1439b84530186095612a88e3060622b221ec573236e021462780871c4a10f42b98085189e43aa21ec37906fa0c247d64255a45e3fcc15b886e82c702a405e83851426021c32a816304aa10f4178830305fa202c91591eb01861d8a21ec0a9017a09542248163142646dc043838503ba02142b98c4f0ade01d424c843d23d622a474f8159111110f632d86590216416440d843d08d1206e328865522951d8e2b9865523be3fca12ac1631a160952345c2fd1661095605480bd1426058c34582548e8b0c94600468b8b2a09942b9856f236e114c24983970846021c7128085189e03bc10d8c6f06f20df42928fbb1d2a391c0f8803d013647ea314c10b102a43ca12ac0a9017a284c2298163010a15cc62791b70842021c7128c0f1f62307427e858300ea03bc10d81f10da21bd415281d304aa1d14466862921b6224212ac085236e021c71285730b2a313c7d882650f9203242b1868b0c521d8c12a88e88d17239c12a88f28c530e148db82bb245d058e34580a9017a0e142b98a13010e021432a881b0c521c1c8f58ff302c643ca40dc0bd0d16112452e8bc9171a484c5f44803856a46b43e4468b815202f48db8453092615cc3458b04817b02a405e85730ade15c41c284550e6f0c2439a43858abe165205ec0bd05e2284c04283848b03202c17b8802817b02f44fb8a13015202f40428573189e447c2ca855f04ca480491f8d37100d02f6509808519b21cdc50980a91036157c0428573189e021c03a88230b0248044148455247e009405e482980ea15cc41491871aca220c91f458184ca206a05ec573017a45d42c081531d3e22da05ec0bd116920a69189151077a121452848238abe15cc6278075147a238c414920117c2208c012923e905307242af8573189e030c41180b10aa229b2411c4550b0222f4242890e903b19845d640bd9d3e056444980bd1119206e2ca80a88e6f0bc41214707917e0bd444d4629917a0bd444c458182ce45d2054c0a913f202a429389c6872b13542b0417d8a7a1582054c0a90a7a05f41328711162a15820bec39502fa284c054808500ea16041218cd924921544314830314962ec45d48ba7060e2d82314c6550e6e2ea46018b910f723a7c38f8b7b035606940d690a88b030e54509817d00ea158c1788309249228ec0ac858102b21784192849f03aa) (ReplayFast.packedGroup 6 0x27260238e249317430c4c549bb937640141de8bbc938f005c00f808e938b01a462749c1a042409c54f49bba00a2f7a474c8311afa23a4385491386fa244a4d3c3771da92696023920c933b01148f1499b8a0647324ccc3791f010cbe0bd90bf065d256628983ab1a2524be033892e923b41c449749139cea088c48940b9832a052400680b88fcf24743f3908c8e1725643854997932e3a4c2048e84932f10342058f7c93232e0c14582991625262e76c82231e3925e66288fd306f637c24bbc1dd20c5252e070810e928f252c11b894684271454109494382b62cd2488c91105160a6458e49179286245a486c90d153925ce4da89ad052626a24b6ca8514e60a4c546458f8b1e1faa4b4c4152025259e28a8d2092c726bc54a82f5150d25760a08f0092b7372c11b8ede92b32ab41e18aa4927f24fc6d582231b6924fe11b893e92ab163c86749539ae20e0472049519ec20e046df47a3810605ea1afc1d306bd163e3d1858e929736cc1118da89293386473181951db9251e1168ec6928708ec1198d94928326bc5588303152924fe1168ec88dcb1e7c3724929846a24a2497c515042924a61118db0924f10640964925a0aa13f427f8f7c922f249448b8d98924b08dc1168ebe924308d46cc491da11a101c2078f76922f08dc1118dae922b16842e349139dea39942038efa92232ea41478af2921b2b0c1498a7c91e72abc474c28b1605239e4738dc507023dd2473c37d0706370245fc8bf1b860ddc6e048bf86f60e047b848b791aa0f2446c48b386220aec7a948af8aee414c9254899955e0efc55248859f5e0e046ea488187922aba436c61108ad21ae295852917c921a60f688e88fcb13e40f947358fca3dd41bb8f7e8b031cd42c0483197160f245c44821839e4412405ca5b077e2942404c1811439201622b8fbf08a9200e7d8837d06f23eb2400cb8d1706290c4ef8b8b166219a40a081c905fa48423ffcbc70916296a2c0cf312479067e2c0819e8ffb3acc2018e9a8bbb13f40ca85dc8fdb13cc36047eb8ce20cd23f4c2f7060627322c0c5810606202a2c7c6710b1d1f9e81d8e8c8fcb0de41be8f708fc7074c0ba47dfa1a2413a095c12b02a11f663b086bc8faf072489947c583b61ebe33990c88f1304b42dc456b861247bc0b48e2b232615aa39bc2570186099a39acf3103a607344d2470788ae0f9422a46378c36060431b46f18c32060c24384608c6f1f1431b45b798fa1c6c88c443583122d520cfc7071041054e473898681ef24fc14e88b68153067c05489df052226fa054c0a9033e244449389190ee2249407b84350ae62474252866112260c9c3eb87d90ae215bc2b18655070a0c2427491930e6a245c0a9891f0302186c89344358152246407b8573123a129449286610ac6245444c85e121d21c7c8e18916835f022c122419f833e06bc5218291145106be054892b033f06bc459819f01ee0f8c21a85b7115a1bc22dbc5730ac607a4457886b01a20c9c7e485b68de303dc0cf88b3035e0e141f184350ae215bc274878901ee15cc39b80cf064e0e142b185b706120acc37845b7894a19840e485b68f1303dc2b98b808e6f19840e485630caa2b6c57683230302186c25280d11b762b3c18482b320660bac5788153134d16de5ad8ef1166110d60e48303052248943dc87230e3e21cc43887130f5e1d8433083850ac616dc25284352386177c387caff08922bf221ac5710ade13a43d7876115c211245718979086a0acc56645b78cc215cc5848adf089246ac58582a712f10f8e5c78291160d06be45981c901ee15cc2b8856f0152158c32a83850fbe19840d787eb128625b43f6832701b2129427489630302186c6dd895506121e220d7c0a901ee22cc1c287df0cc207240cf85710ade195418192250f721c8c38f87610f5e1c3c25281af0e6e16dc27483e306120acc8198979117e26321f1c1c906061ee438f8713244a19840548563105e0f8c4a947df815226223c4d19302a605a40d889710bbe1e321f1d1c3235625642ef82a707c6256a39bc1e90fbe1f9c4cc8fc90fc516de0e487e10fd2060430d89990b6e1f920d7c4a50cc207242b181af01b2250c3f087df12820c0c91287b91fe6186c4a3871f0f121c4c2ef91ab23ea2522387c57312f51bc681988bf08a5067e378819f10061bc40cf892101ee15cc4598655171207444bb832106060a445178ae5161a060430d84a50f721c9c38f81b102b22b542dbc3092291067e07b88b30de215cc2c1866b1e62067c4c885b7052227844cf89d7101220141e2911c8b6f26743fe88011376270424690ed078a12d20cfcf31116619ac24f890d01ee1bc42b985710ade160c2b18929033e1cdc067870f05e20bf43ff8fc911e607dc4349083147e1dec8e186eb0e82177c13e923b148e09341ad903304ce050c2af85b68fff28d43ff87f88e1f03dc2c18f310e6e15cc2b8856f121a158c32a870f061247bc7e488f3049607dc03a917702a6464c434883109d2157c8518a6490d3033c33587f90ef61bac13e824d04ce15441838b5a8e1f0c9c335849f0e1e28fc51a8a450c3617848558e4e8e1f1fe43bd87ff13322d741e2870e8fff221444090ed16511cde513886910da1cdc56d419f893e15cc2b8856f0ac619545ca8b65149e2be406883c51c9e0c8c0c081970ef62e8437587410d1a))) (q (q (ReplayFast.packedGroup 6 0x1a460a8cc1087213641b183f110b2062400a8131011611440ee84ac869f0df41bc8031070602346918c3707b20fec1a78d2d0826106466084391a62320c28d8513198e00c41ec84a1093e328c01e822303de1b5c3bb87950f561cec248850909ae13bc2de85610b0614b239dc4d709de17142ff856115ca11521a7c3fb194604a63a587510f4a1d6c36b85a109de1cec6418b3b18bd023680890a1239a0d4460d805b16c900c61ec84cd0252140c0188cb706f20e0c6a48c4d1982011c0348d5f226e0fec213874b1922023c3ad803d0436307a018c58707060de427584cd0ede00c45a98b63069e2d940468b25882a34fa046c3fb00d232f420a8c6d007238940468b250ee607f25b2c41518812d8e1a99137002230ec2158c4096a7309c6538cc1195d2c9621c8d5c806313ac0188353164a2d4a3b7c38306f213ac025910916a61dbc592ce2516c11dbe884841507f6012c7128c411aba34fc03481fd0ede2c925b0c3fb0b421d2c3ad87510dae1e943aa873b084e323a39dc03d0e752d4e712841519621d5465747538dae42921c5c4a509420e2a094c12907b107f6250849f03f91d2e25084a30b420f5a094c37d06f2348c1c18c37025231942668cbd087234b42d08cef0e961d6c36b86f719451d2e25084a307be0f5c08d812107f645fc641473b8e7607ba094c4cd197a10e469685a1094a1284251849f025234c41ff83d70ea61d2c90780ef19de16341e841298086133465e84391a5a344c0348de3182a135426984cf0942127424f8b53241e038c0868b550eae33bc91a85730b1a00b4094818919062fec203844917dd2d5608684ac96a7010c82983ad014e11b40e2810d018d2ce60808cee8eab128425185a107fe2ce43aa83d69677086c0f84b398942127c31783ff09212cd6053802c965f01142d084a109464294366875107ae0f7c1fd811b02a12ca691a810d11352c96021808b094a127c07783d10b1633ea584c0a1014e1d5a1c4c4a5094214d41c44685846a321a1c5c09b07150f661ec837d1a710f661ec838318a50f665928c95008e2c246b39011099a13ac65d83790b0e00f46a68069197a10e46b183d90d0a02321ecc3d90e9b0fec1a9408d894a127c369874d03e60f4410d80ef01190f6625084a302420f62592c37d1a722c943ef4b278606351a592c37d084e34e2591c679203d0d662138358855b169c156405d89fe0172590d04d226a10da58fc3290be2197258ec5db0caa0b7c0fb82869637157487a4077815a01da589c07316252c662f78614962b3ff410c4b138a360dba588c4fd23a12c360748216961717cc32e85b3088d2c26281901081cb0a842ad80e520352bde20d90e09177198430d9119117618d22d4c5ab0b5219723c8c5a3024a1e442ac83da95e70a5c0eb83c121b92bc606c90b894ff431433c913d14fd2b8e2f685eb09d12b8619a81ab0e461ac456f4a3d83ae0bd48948c988d672594359829d05222dbc56e87818cea427a359c9d912ca075c51e878116da19dc2268b6b15c21acc17a8b2b0be218542e685d316e6199c5718aed8d3e1c941994ae380fe075c57983cd15da2dba359c15b00fe075c56f86b30d621a7c3918aed0fd62dba51ec9d912ca2a4c17f807d147a2db433b844d16d6056c56f85290d662dbc34f8aec947b25944ec82ff095e1b1c5718b7316d612242258b688f032764339896515e22dac1e591a500fe1dfc3c086b10d3e1dac56e8a3d16560bd464c4af18ce625942188ae102b6323417a8af116552bce450889f02121dac0648ce315b92bc62f88673095e11441e591a500fe17543c08af10d3e192c3b5914515b92ba60eb8ae895e3076c33986150bb617bc2f88b6b165612dc4ec815f05ea1dfc813870900ea020c16f912d15252bbe18f902504f52ba6866810895c3075c178815b15c22ba45b8867700fe2b7c35986b10d3e1c8c5768b6f053a1faa576c5990ae615d45b38add07821daa574cae105e20d7c856829d16ce2dbc573c57315cb19e42cc4ae182b60bc45704ae382b62b865b6867319192b7e0e8916695b70c0c827476f8e961dba56cc0b100151116222807106e129fe07087c892470a5453f893b05222a7a487c923121d27a64f4823504563afa56ac36b173224d628b865c852b0a5414e829312650a5653b829512692b4e09182870afe2e62567d1bf005a42540338286959b07a41444aa583ae0cca53ec1d70ce22b4c1994107a19a041a536c4dd23c901b626c806c94cb265c7bc8f95081e3a3a205c40b1eed293e046806300d20ee24f4c9e91da1293624185bf13a928967bc8f8f080a3a3a3efc04d06a51bbe336856583b61f7a1d3c565074e052e3a386ee828b19d42cc4005829600140a2422183c2088402a8cd29437286c5128293143d291e74b83771d4125061a18940948b3b641bc8ed4921b2444486496795020a4c55045478a8e259a40ec66b1039253e0e8894e8cd319a49244a3f8bea464a51ec5f1239d28ee17e8c5a946b15b487e4a3389f2322a517c5fb1c5528ae28d8e008177025c05d46ff82b21bfa509cf6106ee3d8a506c0691c15281e3e787be93ff145475247cf8f9e0bb4021920093d721ac55349e984463c624eec2ff0602281a4ebc299052629e24a0c51309d10c164a0830513ae2e32182c301060a277a4ebc2ff13f5274e00a801d011d) (ReplayFast.packedGroup 6 0x23624f808d07221912046c1fd011a066c21c8620811b07f41c8808d037a0ebc0e0864f087611da046c39303fa0e4403d8031093e1a2404685ab11aa0d14018849f09d2175c5e2408d872201ec24f8bc503fa12741f08477037606fc046865d087e0ee20fec1fd072300c41c88421082201ec2518bc288230e440188421089a01ec5e483b193e200c42dd8643034606b431c879717050e4603d91b5072211244be8391089a112403d80310b76190c0d181ad0c7227c45c18bc900fe0ec21c8d1b500f600c42dd8643034606b431c84a307222f0c5c289f300fe113c5e983b186063f5a1c8c0310b76190c0d181ad0c72128c4c68971123e113c3cb8992871312842518b9d0606282a138c2f704e10dfe0188505099a1dd465e838882532e145ea922513e501ee03d81fd025201ec25189f2825301ec01883fb16be114c1bf80310eea01d42dd81a3035a05040ba86af0eba04a423e837d082104a60d681a30eea01d40a081750d5e1aec25191b5170a1acc5ea848f212101ee094807b20ca1d2203dc12901c6070c0db83fb0062190c31f849d0352068c0d68639072216a41d8844d097a2d7c23e8ce10b22110c03d879b0f2a24ac1e68a5a88870fec0188b5f075a0e221d8c391025207041d883fb00622d7c1c443b18c9e110c3a541c181c6070c0e0849d0cba0ec41a183650062127c46a85530a02164461143b1888e11bc1d943918caa04a40e083b1088e00c42d683470aee15ec1fd86fb071104a6291868907f600c424e849f02521d5c46a8b5f06fa30542d483910b2234d43b9c58717bd04a61fd81290a461dcc21c83ab0936066a3bac37d070630da3b9c031076a1dcc1dc45238a4604a43ba901d0eae0ed42b98439033611f43bb479b8a4e27e23bbc1a30c721e6c4fe89d913be26fc4fc915f0526444c867477587f600c4291812916be190c3ba83b9087e1e6c4fe89a113be123c13887e906521dda3cdc0310b76190c31f81a9034606b431c879514861e5e18183831fad1e562dd81411a8e0c0c5c7876f891e453443d46cb82822c9a291c1290d9600c41fd8b5f089a12743b7847d097a46d40dc85230b521764280859117ca0f344c3476f82521b2c01883fb16be1dd41dc843f08721dbc3bbc49d0cba11ac1be8d308eeb00c41fd877396be148a3b7c031182e305420282cd18151b2e01883fb16be11341da8439033611f403dc9fb14ba2fa403d8b708253128409487570ae6013422686cb17b51bee2829013002e13a2365c4a10a4e2f62094c03107f62d7c09446898af60d941dc41298252148e1d5838986fa0de46914129877210fc24e837d182a19742a48625006204a42e68389071712845ed43898c7206b40d184a10c8600c42d685af0b7612741c485230b520eac0a1838b1a8e27d21c5c38b0606149617e8b368a4716b42d7859d0942128c02b8c171822302c09283df05961d6c60987030d950e2625080310b5e137c1fd8457071227d21c5c2f12066274417b89e4871312840a0838905e20c0c17e9033166d0e2601885bb0c8612840d181ad0c7218143d986b502f62b7c03a892d20a625da094d01d0eae15cc1fd859d0942127c1c58bfb1202240c2268bff06fa149429181290d120e24693468989a20d421c4c5350d120e22094c03107060df43b98031071612845ff85ad0b5e16741be852b0df62b0468480a902510e2e01885ad0b5e16742c3837d0b1a0e0c3b986fb1a1204a6094838a8df713448f4438b8942128c6938d2d18ca04941ef86fb071504a625084a30ede1a046938d2d19be04941ef86fb02511dce69a91d718991dbe1318d0087230d142808390831306240164755837607044d5847a8e9706f41d6847a8e931d2425284a1079a2ee407189808e9312845ec473ba39a044a322c4a117ad188e0e084468c430ecc1da8651228d066e23984750ca2453a03dc1410352068c0d686390c6e01ec0cd45c786062e8a1bfc4a314a901ee35e86b102ea0dfc03d80831a4e0e2439f8ca30dae1f922dec97d079a2f1a2a9c6210c4613a229dc5730ead0fc65ac8be487b312942518bb6869f038c1dc41fd8946127c5e7413181560e72046c6550756111a026c4a1093e2f5a018c04d006214ec1ec808d06fa1284251813118ca07f4693834f0e921d441f88d2d0b421d2c1ef83fb080e046c8e08c8287e310e41f8434f86fa161c252849f07a20e0c0778c3700d2226a0fec389000e1e5c1234131809a00c429d83d9011a0df4651837d070630dc0fe8c8308462cbc0988d2c83fb0df41c18c3703fa01a42c384a5093e1e8436a874f24160f420fec37d0b0e129424f804519061e8436a874f16720f42026c34f006316f404683d909de013401884151aba2d8465840318b7a013401883570706311a026c38300620f640fe83fb081a0d5c809804d184107f61ec84ef011a161c31781fd0ee61dd43cd87a90aa613242e345bd8a760f64046837d094634c43aa862f1a5a10e45ea453b8a760f64046837d00620de41c18d231a8630ec3aa8b2506ad14ee1be803106f20e0c6918c3b083e0d5a248c04b014e031a1f8c4a1094611945e643918a8213a21a7c0310c8904a625284a1013e14ec1c8408d80620f641be83790706023469a8d23186e0d3c65181311a5a04a42038c8318be01140a8821b0b4213bc25084a302360f7c8ea875a8263)) (q (ReplayFast.packedGroup 6 0x16621b9c37301c601a484384ab011e46348bc8047022a06e425d86110c26182c35b844b06e2135c28987570cba0e74322846f085d1ade25d861106e601a48c68711011e011c8438a2b08a210e4474837300d24634388860b0b0224341858a2b10c112ee1b98069231a1c442c0890d011e011c51587750d6e112c25d46b792e628ac034807506b60dc43d8851702b61f3c4b686b70bd2399c1e48b20897728ac034808f008e1dd41b9918d0e2216044868451097628bc4304775a1860df43ba48e9a186244c4c8486180ea25cc4b68a1b10c2056481083c905ea12c454c437380d228ac1ad837306c6113403a890d11d2262c4b981d5125a1f3c4b6815913820bd47338a77152e41348b08a34925b25cc17889c102b20c2c4b6491f8ae62712430ca1b123e2a7c24282f10f9e399a421c86110860a4c426491f95062b2c1498aa2920714f429f865c9203056417e918a91e72a541488a7891ab160c3bc829d126d226e84084e90a86406a411ca69172e2fc42428bf6902314f42a190ca9003174c28347d3a2ae15143e947e585320a5c4c2477992d61de454a46b78bd2056c35b90ee8fa7156c14147bd89e613c42768ef88f6b16346ee47b3a2ae156a3d8cabf14f60a4c54d45ef904626121b9c5170bde0dca3d4c26b0a6e303400482528f3719d403d4797886a125a3cac10118891dd611982291d8516b626f85ac8ebb1ef43ba875c8ef30a6c5c54777852e0a2c4a24775851a0a2c4ba475d929a0a5c57a46fd868607a428d86fd200d1d2611982291d811cf62ba80a88e03192432a85988dfb28fc27446fb82b61adc8d746e181c20a1a2aac55506a51b2e071853a8d67149c91946898bf63d4a2d6c2590f99107620e85ac82df0e7431c816e8c8b1524235839c8c7301dc85d83988c471684588461d8eb60f6a2d6c5ad0c0b11941fb458f85ea0a4c2c743678ae60d9c1dc45e78026010c87345e385ea44aa2e8c42d0001172e2d882b88b8f13442b045ab8e26123430d81812232470c8de8ef7194a178c2f387d28b23168409091f28a830c940ac869881af27dc06b89ee8a73015c6128227193514ae3338183090e2872292c5f50a470acc17744c18c760c6a25fc2130b31117e230845f0c3a0e3224ec8ad115200b2156c811101a00b20bcc17903a644a2092c1250559110e27981f0887715041ce4417882e2a54575828f1715105e4eb88f2872b138c1ca4411899a0dc21f0c1eb15990f6619586790aea197217bc32902c2408c14ac5f105d5058e7f9859280030a540fd8d0719da058c1ec80011a66015c32d864d06520cac2c9858915ae0b4c68a82c700150a560b180010df9058e6508ced04be318c0b1832b185634940008d330a6a162407e416399da015c10e8ca081fb13e46a58a328003015c0fb8001048609946318ced04c20f6465086f70da21bd40e181b9061e045402b8229065603f40808d2881fb058c151400187c233b402b822904c20f6466e80fd1a4a1be437086df0e7a1b3465080010ef103f662580b119da015c114850f182a070c0dc8329065630bc66e83d914ea29cc65087b100721de436686cf0dbe19fc1298539022a29dc499829501fa14b454182f70cda263a1f0c26518c50f6602b826b19b90ec62b69130875f294c5e5848d178907960f280990cf90e4e6ab83931a8a12ac1c18c4887270de46ab439189fa1c0448a43898242101c2d083dc86ff140c90142718096031a0fec09903fa130425f8d8b04a507f60f981bf0d9a131436f8252837f3ef40f941a9945603b458941a3891a073c857419b80fe05d20c5c5d10b9613a203dcff30b3101360e790c6806301ec0188449033500c60c5804d006216ec32184a5034606b431c8a5113de2ed45c086cb177d066e02683d8831701ec02684a5094611345db418983160622094c043166901ee252849f1776013624f81a9006201ec32486470c9604a4026860d09462f3c22b88d511ae105c0cd808d07260d942eb84e8835301ec33c8677094606a422481be835301ec33c8677006216ec31f81a9034618e40fe83b10a4e2f9c5c58a5b244a27e20fecbe913f62f243b78a5c837f2f4c2938bd0809b07f40268271037e11241c441bf809a0bc40fe85ff025200c425085d906fe06fc1c5c2c3206509c624f84a103fa01342e38a0e809b013425084a3179a09c403d867903fa17fc0948031071611242ec438b806216ec32184a1034606b431c85050eea01d47eb8a1084e307f42ff8129006216ec32184a1034606b431c84490c0a17643da85050e520e2c13889e48717068c31c858d066907f60fe807b0062128424f860d17f907f603d8677071506fe0df830305ee27420dfc52513c904a6094807b006206fc3068456825301ec01881bf0c9219dc33c8b5f0252070652d852714b904a62688031025216bc27284df038240cc2b582f103fa0e445e489fb24262e321c8c0310b76190c0d186390c0a1ed4394839113f2071c4ef4391806216ec32181a3035a18e4138cfd700ea1dd20fecbe90a562aca0e0c0310b76068c31c880103822f2c4fe8be9169205041819210838300c42dd863f0352068c31c81c103fa2f243b789fa83fb190c13883b083832cfc5a39225139904a62518bc317a604a452a41bf8b9e00c20cdc3b30e961d5a046c623077101ee24f839100f600c404684211789) (ReplayFast.packedGroup 6 0xd068708592866f3fa42d38fa8865b15cc0a2422d8eba248a029cab914462a642428aba804f1de43f287ce80430984862401980a60d0c1a0802700320c3c4014019868600841a08019011e30220eac56d1de506ee339856480a7253442a82f100a6092a08ec6750c29014e1dd82f1004e127417a80210032023c1218337023a014c83988970cea061e86282612091014e0e980270042136c1a183470432050c2f8890b00a618543258675045a23ec478887903aa242208ec3370032008404783bb093a0bd408e907314fe225a08ec341068604747ff8734823b0eec1788027093a0064010808f0486136c10c85f10cee18542dd8341068646dc0a285950e6a11f43288551065a21cc013844d11ca228430d81d3068a0d1c31887bb023a05fc0c3818108f620ea08ec0270be20d141a3871306360c74153826d052a45240dd847b02390cde17880190042023c1dd849d05ea108419b907311150cde013844f066e19dc253849d0ce2160c00c8021011e090c0fb80570682136c1a1821909c217c432e86150c2e16ec27282930e6913960e9886710fa21d441384d383021dba210c58300320084047849d05ea0d041a18421112a41cc43b8734884312740e9842120e60f243d7829310ce21f433887af05261624183882688430bd433881d3077621fc2698421113a20ac2c4830680a7009c1a183470b76175422884310286014c44a889d193a223a269c343068a0efc1e4924b11d9128658c845088430bd40e987af11290eee24e84210776008400c808b06820d0c3f088be88430eec010801901160d0c42288ad05ea0bfc40988490fba0f041ae807f1bc10eee01080190116426a19bc343068a492a180c5f105d90ab633290a6804f009c450405386860d1c451814310fd009e013883480571294397402789ca134c02985d911c600ac1a08019068e009c24c88e511a6232c0a88a4c804f009c30d88e4804f0c041a18345068e108419b85db0c9e195423d8473037a11f401383bb18e60ab4471805311ca232c46288db0cc216fc25288f323d910861a283470c8e12e423943378646238c0298343068a0d1c210915b08f611f43288027045a239446588c50cc216fc25288bb0c6a09343d390cb10e615b4250878f02860cda156c2650b2d009e0c0805311c600ac01080270032239446587f10cc216fc0e5876f05591286471805311ca232c46786610b7e128c89c442186860d1c0dd844700a6114a1d1c66d0606257219bc5e111150c060298456845b0d0c1a2897083ff0934153831883ab15b490b419f8602121208ec4a3094223e2029c8e500a6047446b418586063c3208ec44900560084013801911c60ab446792270939014e4a688e500a6127440f848480a700ac010802700320ab447181d511ca1994257849f06860d141a380530d5a1ac43af877f1b36429c23e88d5107a456c2398621105a06ec32788372386111c1d191af1071014e472842106860d1c02981430c31014e0cf81d50cca0d041a3811d085e11f4853877f00a62404445411d82760472029c70903aa014c08ec17702b220aa029c1d50cca127c1fd8341068e04ec019842f08fa429c3bd878700a604740a486a3066e20b43ea882b030a1a0c8c8405380660fec41688d51056470c51d8541232209d4285811f00a608b40ff81490d521b7230cc4af08a9108647285bb084222b44208835068a0d1c242848d0ff60c0c30b861908e62062420c345068e210424687fb0c2e1864239890490930d0c1a3885d0286212246ac343068e177c2f088d48e5f15b4397489191221df23fdc1a3215e07543fd490b8ce6199c485487790ee0a4c484497181c60eea4b6c35d1469188e01c862292cf2d3c552494d805600840138019055924ce27f8fc6925b17c417447398e7209ea48fc1e109f214d48ce9036922713fc61c41fd807207f247fc66520bd23ce2b4856710e621144624855a1122152474c6b713d112760158021004e006424e48d59056050c41c483d907a121c24688fe907b20f423f883a908b15fc1a1834501da0eea3f0c845052e0a2c3f048458fba0a4442248818ae60eca3c9c0ed0f25218626684d902c512ae4408aac86e7260c14b8b888353123c52c416f86e605bc25581a9217a1bf6130859489570dcc0b79093012105be1b9832b095601a41a18091011e46348bc89c701c2011c3d88b130a3627fc80390bb0e22218437e830b04c20b2433d85070cba154c0b787568dfb0dcc04880e115a601a43d8900702d22c4c85d808f008e40cc12c86fd04c237623e7c8d5155d1ec68ab8c4f050d1dde185829486e70dcc048428d8eee2bac146896a8eeb23cc49b46b390c20bb21b9c7b106e61f3c51586b3123e16643248775152a2206510848515651dd61788a068d671ec41b987cf0eea25cc4408d650d6522ce21c842e90c3145c2fd8cbc8f6301a44e3918d06e628ac03a835b06861f3c430836306de1ec426684d9145e1efc45988e912e61dd44b690db0a4e2a7a474c67900f522ce3df8ac5153a26cc86d8a8a90c31c445628a9d13660c0c0e986fb157a1ec474f8a2f02b22a2a3e7c069231a0dcc51586b70f620d8c38884548f630c442fd88b28eeb259c564474985162b4462c89be8a9712340e790b084bb152c12e46b784721d2225dc069230511be11482331c2d0dce1b98675123e))))) (q (q (q (ReplayFast.packedGroup 6 0xbd45a6489d8f360dba44dc89b07020ddc6c4489b9b0e0dec74a489788023f322fcc5f90bea13a244ac6770979224e2cb82ce911f1c1c09c488b9dd20ddc7754889824e0b3a443ca2f08a902be310875f015d21fe459845490fb059c1f7436986d211523e7c6750b2e1f3c30a487b9626302243cc0ab054121de24b849b0aa6443243ac1f700ae071432c883690e736ac1c18f0a8c8f193c323861490e310e484b486f930e25f42df898890d308fc8714867808e4492430c309199521761708cca90b7165c3f748579dae3b7476d82af1c3121567c58ed91f1238d45198849832a212436a48518372070c08a484d8aa611ca424c0370d521a5468843bd877a079a3e1c4fd190d186682386188f8318bc1c8439f899214bc1ee8459073d1a4e08080390d2600e418f47ad9dda3d9c10e8f248d2331140f28690845f08941178ec4877b29bc486828b05320ef458746a3877e298223cc55308f10abe0908195006e0abc35181488d4b026c352473b822a31cc09c875e8e070bd41818b468c3f1cd44e288e68b4b1a04281873a82c3058409c44b38792445a230c3cb03750c766cd905115b50c6e1a78a4e83cf079c1e483bf12720d3c55a41e7958624ec1de834f156d027630f81cf09661dec3b387ad067a060c230877d0d761c4c3bf8709064619ac3e087c3063a0c6c2d2809b027e04f40f391db0fa21d6c04e870323220492422c233108901be037806b03891ff601b8195205d10263fe88491d6e102474c484987fa0ffc74e47fd8ffa3aea423c5eb0d8d068e30d81a2908b3b8411b8dcc8ef30c243bc454987360e642a484769087195428b81af06dd0e4e27c81f080e30e4c038479b87261e6a1a1c393068521061c989028b970e4c2e5483f87262ca217bc39305ed20f61c98b0a90770e4c91a45a9872616a241cc39315a920de1c98b14906b0e4c58f42a987260aa22d8c3930b6104d61c98134905b0e4c842482b872639aa093c393024d19761c9865c838b0e4c0e2482785e208f46358920871b13241c6481fa28240c240cd047207107d68fd81f48d4b429401c91fa86ab16841aa44a784b213a21c9c4a70d4a0e4a157c0070ea20aba409c2d302491fee26b90e28ff300e4588468789fa1a1a3fbc2f5168512a6559847f1555129e25384a90bdb17ac5f18bd7090e29622f5c5eb14be11fc52b45eb890212345ee45d38bda17ac32a87c70b6917361a98351002240f22b6c0d10ada0a4413c438b85920e2a2cbc5d30b9a13a22c8c145230a1a120b8c1710b21007e2cb801f10a10cbe0ac832e8ed3121c3b44179828205e23fac5d5059d01c60388c4281d703ac0164769830642d43b48f0c8fe728ac80e8b128fe304841ee47ef8caa192c30a47e583c2334a3cdc51312691ba636c8c0d0cfa09a4374401980321e6a3f0c01911351f7600c88608fb700648ae45ad803216b20c5c019031504a600c81288aa700642a941638032058a0c4c019031101ee00c807a8fab006456747cf80322b8a3e6c01921fd1f1e00c8b1a8f5f0064434456b803215aa3bcc01911f91dbe00c8a2c8edb0064672475f803246b23aec01919c51cbe00c91968dff006484046dd803243ca342c0191fe51a0e00c87cc8cb300648064631803226da0b3c01902cd188600c886e805b006401644e9803213a216ec7230e3e1c2438982dc8b6731cc057446782b6409a1fcc5b308ce0fe230cc62f0aad176613f82668b2f07a448b821b138d159601e85398b462c42127c11f0b46093a28ac1ed03d20c2c496432f83a60cba183c1cf060d142e0e788fe89cb0a7453e44e18cce2a920afc15f10850176020805c89b7034457944c1846e24a2258cb330a710d9e0758366886713cc34243e1884a2d7a1ecc4a707b100c60188cf6879f0c946dd43c5910e486205cc03701710f0e2b68432860f199418343bb839212c20f3c1e70dfd0c56457834e8627072443d42fd98de307216cc3031d3d0b5e0e487f88537145432c422185fa32620ecc2f51ad506be0718756803f007c0f48017035d057e014828b051e22e2044c035044100a64388029011245cc1e1815f078a0a6c3fb408990e202248b987ee81130764044884d03d203bc1dd824483b300a40ec887105ae0a743d742d7853623620afc15f03d207ac80588ee805300a4438815f11d60a6c4838567094a07a40f59173237e0a043fa83c30caa03248b48893114a22d419281ed03d207ac14e867103ae3d6479f8f1d06260c5416b82d920f10a6e0f481eb2015022643881e903d6402c438815f22e6022414d83c30fee0f14477429b83d2262a044c87122e6086c01481e903d6005c48387f505360f0c044905a878700a4438815f079e0f0c3fa43cf805221c40af83cf078e23aa1e1c3c30fe5057e076857f07c100a643881e9004a1f4c43891bf03d207ac14081b70c9612f44389173237e07a48ab81eb20160a04064865522d213040de865108fa230c419889f0fde236444484a50302072c01488cd089a149c46f4029913e0c8c46484e7005210c40af88590d3211ec3b687c711a113062b1801f03d2005c224808b122e091442d88570fb64274423449d87961bba16ec4c105b9108600c80e3065205a42fd81b5095a20fc051811487530d743a0875f0752190469d43bb802e007c04543478afe15121a2c43902450d0e303860d0cb9) (q (ReplayFast.packedGroup 6 0x1a1410783690a3916462af802103da15742fc82bb0b220b0c08e459182260aec23c899b04c2431401092010d660c14401447980420c2423c42d9971229645b6880917c106d690087010369076e432881d03b627dc16c8b8883b734dc0ed447b88aa1c1c0a144798b2a09942ca802102ba3f2410587c7240228fa223d1ef0f990f9623d841b08f10086010859483b7442c4ef40218042076c00c815d0b220f940618243049607dc665810d0216015c38080af08a90f960ed8019049617940ed8087010a076c00c8243199616440ed8701240231d400c815d08aa111c1f2900f0ebe00b41c782610b6517962c8845680df01bc12145918032076c0ae85910fb917065c487f713ed167617a8b4a8b23076c00c815d0abe164212dc25b04cd04ce09981c4897f1ebc167439791462aca18fc9f713b227f42db89a085e70c7c3ce9038844b277c17989cc843f015c10f82251935087610e805683b712fc0ed8019072d12fe0ed87bf097e401c73684cd239a23ac00c888b0466284a25fc1db097d0e5e4138396897f0064474839688df0df47b043978f7e23aa0edc1db0b290be617c89ec865b22844dc41db8aa219d400c909f097e166442d88e91049061e11982fc803316541328018804b27dc3398b888033165400c91b702261c4453f89a5004a2b9418780a90c3d009600c91b70226269438887c90abe0b2406f8a7f05e2160c07783110bfe1134572808f138e0d8c342802f0b3a187c60782fd09fa2c4481b86d30da21e7c37a85c1004a08cc1524025804a484c4d7828b137d0096510828b1451006600c830f003200941cb4019862219d40c3811322f20c4433a802503b6157c4cd85e50622112c1fd91c5138e184433a85ff004a33144288599065a006441c859d05fa187c60787f908de2ab22f2c67522f2076c30885e483b7076c2c945e5858e0bc44cd8b8909361794339cbe314b2484c5e245e59366270c501828b14c916be5ab882f1809122e33385e50f710e5e5a189f7171220bc5f041d59e12244c7e24025804a059e1328594804b044c0128594815f021c3108167026a111a012c26103aa122c17882c705920aec79884af08aa01d43808cc510a231cc900888f015e00941cb82a121e2154c4544397804a33142ae86cb18ea15cc1ce84390b3211dc32f847d214e03043bf8807110622ec45e40af8aba15442578455010e021405783870b5e0e5c807844708ee0d6c44e847d0cbe03048539231171e1dec48087410c7a186c1d28b5c8b5f31d447f84390b721f1a255c4510181122e18781d4891327543c48fcb08111146257845087632cc45758b8507622e020eac1d5062111461d784890916297a0edc56f21cd075687c832d03b619d484f8075095e0bc491881d508960f9a0eac4af03aa1fd433291011b1e250a1f3cb8f13be290c5c186651e65076e17881db0cea12bc84f84bf122e12aa0edc32d05e245e433a84af213e165466285990a8a076c1328c7321e2154a0edd1790b2a15142af89c70d0a331433981db095e11441f390a70d8e1dfc358874911d50f9e23e83e70bd501be84f859900de3362260c2a7235505960fb805703d219d425f8595198a1c0447e882b0c2a16bc0b2406f83ee015c0338a7100dd0ad615a888e844f13047688d9d044e3b021cccad910a10876675821d193d02ae0558398845f1eb411788e28847104c211816086671684090833292530564814433398321e82172c15b02f60ea435642cd8cce16ec2f28332852b0b3416182e505291ace51586b2924711542fd8804924300e40fa491f808a274c0a8485b8ade15c442d490d80ae20aa485c4d720a5093e127903692130cf448f490786f63692088c1dd022123160c48474855f100415746098c122312482c3290cb200b40e2813305dd04c60c4813085f32a8c17c8b3c9207375c11b8eee83ab2e5459e8ba103aa2be2480c66521651fd63fa89e691ff0d9463a48fd8cea1c0400c85010c2923ee093815091f32e0c3e28bc4901319b44044827904e466a479cdc906f63e022fbc5f70a3923c65598a95156226bc5548661224523be0ad82d891db15d449748eb89562a52029cbcb00a62e0c5298bc9033e2f12472cab1135e2a1c8c38aac91c73b6478e821f1ecd221644288df87060df46e948d38d86234a46dc3831b41235e6fa83790706379a0b8c03302e12356188854f1149234e8bc86591149145618585150fbb19d43ee91b10b2618542b7859691a3141480848cf955a1f1454a431d935e2ab4558831d1529233600083811859215e42b8e6290cb27ec5f0910117d100fe01f8e6290bf472434587e913bd1a2e3458cd49097043446648259096219442f83071049233608581270c4109fe13f824091970aec16381388ef317ec3bc414d829a00b22acc55923b5153e327854e918b21042cb48c3861e047245dc6b112011fd64e589e3137a07544f042e582d20b943fa84509173426430a85f10431153e2a785f8916b200c44e8d1906fa0002459cccb2066048a457c1b90386043a24cc41f093122b618585970c2901c6226807106d9229617682bb05dd146626c8858842f09a4014832b0cba0a1c2fc8519042d228e51085b71525228617a8a908f13102420789d48943128422b4703859a1e222a9c5eb018101360c0804c87d7154c1f5468b8e061a2a44fcb97140a) (ReplayFast.packedGroup 6 0x11c8eb86c30e05098e24488b108121a9c206889682bf15945c1408f865a0be201bc037000605bc0178051813a200a01bc037042e20044e38091005e17c4037920104c6099a001c003008e1b0c0178217011e019418084bb23ae1fbc02889d3138e02443af80370c4a23a4077815f0f920d3c10f81e7148a3dfc7c58e351e3a13e401c87ed0a221a941d381be84c70c0451f820d0ff6179a106c2590419000e01b82171002099c00189c7012200bc900873504c6401c474896284c70c0451f8b130d66048c1b284a6800700bc01b8f611c5e00ec7b684f7012203bc4e982631da20fec81b86a50daa3d9434a8003123e3a0c3e6840f032a3dbc20e8f6a84bb17c40da4217860a01d4312821704ba1dd4435820e84bb189412e424f849e2b2212ec86b155d085e4e989c7012200bc90082170976011c3af87c912461efc0af4217805e0c147b0837d1ecd057e7b383791ec501be8bc86c3088d00be01b8625042e01bc0af860b0c2600bc02386c5012245e44e9875f05e21f2412e841711d61d742bf900521850976428825d04cd00be01783fb0c4a01bc04882f100ea105c07087c911d61d7414c83e6805f1894037815f012200bc4e9875f0f9205bc142c2f1050900be10b806f006e0aec017861102de17fc29c456585322f1a29ccc0f05fa14e42b28c971f35097632e86e104b917964fc89df053226ba2b2c4f9196640da28cc039007a3822037c0370576085c2ff82f10c4a0b24163806f0a32113c89b451991d614a43ae450184461592037c7bd0e6a274c034808f005e01bc1fd87e7198210e428c406f80de325c1a68ee1187e3b3a1b4c68314b50a2e1458a4a849f2a3456191871369085e8bc8625042e0aec178803700ea0c4487384d710d21a243a44217858e0aec16480370c4a024418885010022011c127816f0592141c18880e108f248043e4826704b219ec2fc88a50bb20da410b450193a645e423c87d50caa234a127c2d10122038423c87c908aa115c21885fb07f6234c01787350872093c64b8ee11d9e1e4476d43e787ce2e22127c9251efa3b4c7ab824f1d09087e4d88a8905ea2a5a01bc0370122189410f85010f59087e312872f012200dc10f82610f9d0fe624689a287eb34dc5458ac7125226ca0d0ca9b153e26b454b81a115090a160c388ea843f1cbc1858037012218943c44037812203bc1428261043e00dc280872f0c4a181c30688410ac100de01b80450d860a1404780690122098448f842707f603bc47485e51226269a01bc99b050a0984167872f012203bc01b83fb0fce29941fa844d093500de3ed8e311e72026401b428585921f848f382850e5e02444e980ef058e09842f287db0fce299430988510e6a33043cd843907f11a8e53186a314d51f861fd872f012203bc2ff82bb058e09843ed899b00dd1f6e64b8e191dc23b2c731803b103e3112142c72f0616024413082848e071fbc3708416825704ac38147cf8fde432c20b47cd9ec23a0c2028f6882bf11e40af45659ce63c842b28f16843f31746758c9b19ae087c3f6460f95fa2f1c5c18b3f051a27c2304c60f0c1117967188ed31e7217943f647b98ede0ee23d6c4170f3b20442b0478984c20a143c441f58072026c0fa4419883228323c4cd2b082d0a2e50d828b14611dd63ba87778a4e2e323bac299156226bc51088f1156611249128aa68ed32f442248bc6851f286c1478a268ebb296c5c58bdf090a2f9a3a4c86b11e11cbe31286fd90d61b2a01bce311d0a3b4c01b81f48bcb3c6c1118ed289d319b42f28abe850b471c03391c501c20a12106c20d09d11b2e55785271561171e26f85c68d072f9c5c5876917b1189600c80908bd71be480b8cbe82e3101c0b845e58606448a2d9c4790fc10a360e9828c8b5b29b443e458fa37e1f6a2b7c4cf0b5915ae2fd856a8a4711e43ae451d88f21a0a10ec21f0439073e0e7904088f345cc00f43f788ca106c267839d004613441fb439783ee2432177c4a322a50ade0e5896680570c9c015428d8ad2163a112c01b107d06d68f7872e831b0a5c0dd4167971a2e3c2df8b8282cb0a343ba406f9efa3d5c76985651d09018e1cb8aac804346344e9818d1059006687c859504ca00840ee867900c6059400c806e82cb00843e480dd0b2a157c33c81b503da01ec15b862080c700842ca8ae50ade157c2b887010cf2018c4e388ad00321f3a031c02103ba2b943e48063123a1654900855f0e0219e44e3807b02ca148c00c416580420774572891d0b2a48042d28573198a1c0433c82ed0f7e22d204ec96320960892010c021013a17c40b28167018a030c185851c82cf0274010816702ca285c3bb4167804202742f8816508f236e48c68021013a17c433a816508f2166490088ed05dd02760b3809c84633e246f982311e1116465c7848d1485147617591ef0cb10da6194845521b220f4312409d813a044a158c02d0ebe16ca04ec47905620594010859524021c044cd82eb05de0bc45158c7508aa115c86c843107f6083c1b4923113be2e3404e8b8886d3154c580828b0e690ac637e90c4813b34dc2f58b5b170e027452142639ec2325c768404d809a2d6a107c30511d505962ca820f056200842ae859104c6431406181ed018a19642af85f908f2059417642b180420c2c107c591004207b42af855d0bf20ac415986dd0f8e))) (q (q (ReplayFast.packedGroup 6 0x33044ac8651058e09943888c73232a115a31ec30f01510e6616485f9094e01a48fc836f0732099438843998bf201a48fc836f00060c3c31e8439087e115c33d82c7085e06bc24b846b07321972312c763087a189431444a78bf2000c18785f900d247e41b88003047e0dbc8ab8cc10116011403a8551059219a422482f106121a0c3f384a68d07243c21e8629105203dc33085e102b216fc4a78fd68cd3115c1fd821b0612191461186579eea244c76c464588d210f431488291846461a29cc539068d18f68fc8cbc8c4b253c37d46198a2632f2307c30f0005183600f9207025117e687b85f88a2314445c4428d946e290c4d08a5b051a28a2303c06d1995122622a900f091118167318c971d0917ee252918e8bf30984604806d11ce08b41308c0900da12f22fbc527171512f628c824481ef03dc40d406da17601b2074cad301d203b41b6406d80da2c4c2668ee28113047c04441b7836e12f22f3c7b31855132e42284cb1b59179641b82448b9701b451545c99f12395c07c8df28b8708ec1198d9e8b5f1dc48744565853a2e0a2a7c1dd129500be25c802e8a73156c815440b944a1004205451d9da608dc6e0451990c228aa28bc5af14291446580829317bd01b685d8b130a3a01b4140450ba0d63b6411b8dc48a033b7411b8dc881d719a4332866f180d039e07380ea89ef0ee4073843a89d30d942fb44c3a45a2f9a253cbc712fa0f34307449386720cfc7e141bf8a1e06fa244d13b08e911b62938a5a88132ee45ec83c713010fd6510848f15650fbe49b83cb155906a622881a917c5089e2ab90470725058e00c801f02c6089c33c83ee82c7058c2af8249110a089c33c8019003e1c0403d91a10f7d05c630184ef02e1058e1248019003e1f748d88227110a19e400c801f0f7e0fd417482b302c50fd63df8a2f08a5089e11386750032007c1f7c85b0b310f9e5c78b4905ea27f2156c66511220ab21dec01902c90dd621c8b98844f090411388870f7d089e2ca8249044e254446f8455145e09944a9837501f223921bac249044e0dae00c893686372ab45598a21060e2a4a180c9ef146a26fa0b1d02d02c50bb627c8d4b206d0a2e4ec89f3139a1d144d0428580220dc2127c4f90c3207ca117cd6f00b6371a10fcb13043d073e87681ce843f28bc1b583ef0a2e0bb210ec57f01da0a220f3c1272381061e2e484c30b85053e0e987ea829b053c0a6417f8b9624c415c40ab976e2efc4f7835f1701023e7cf83771f310086010837080df173c2eb86fe80cb25ac1e38b8080a306240554021a0ea1e6a001c09100420cac00c84170006463403480910086008432d831b0652006467a8051043a33ac73383bf043d01460108c9b000646340348cf1012233d402b865b0652043400c80ef062201440d0822303cd01461ba80008043014448f842700de129c02880030122463448f8065008601a400c86c300ea00842258301089e1024117809d049d01be1638051800601bc028918d00ca010c36189d3011e0c0485091b909a24112047c08f00060244086806f00a2463441682f10006024408681a1231a01a40bf801900861b0c05880750812262c18583f5143e2a742858aa2811f000c048810d00de01440d0918d00d21a04032801901de010c3618187060223a48eb87ef03ce3d9c6c18f8b1f1a3e24317808e830f000c048810d00de01440c381a18cee360c25e41878006463403480510d0201bc02186c3148a360c8eb90a1221213441fd8415030e3a2c7c68f8b13163e247c38199807a1f020c3c003012246340348a450bfe006402186c313a61074280830b05710146001918d00de019403480430d860144037809100060684178810d231a20b433b84bd08fa113c0bf8069003202c403a84a7030e1794553819914410686001806f231a019403480430d860684028c30100a1093e20483e68343000c8c68069050a129a037c0910032000c8c68069021a010c36189d322f201d42888021221211b435b824f1b06112425e86490c9601bc18d87d50f7e0a2c0d0424f8006010c361809100321a048c6806500d203bc4e9917900ea248c40287bf0caa3a2418d87d5077a093a236c0030042360c27b402180064634034846d09d212240018091021a010c361917900de28bc3248453097a124c01044e98006463403480430d86115451784898f7e200a236c0030122043424483110086271c27485190006463403280430d860c444e3846d11a6097c16486550a0e235228cc265000514460488003003246340328069021a03bc02186c313a6129c8508d832372134427b88e90a2212f4324806f2089144640289230caa1efc0f38f6689ef0244001810d0086271c188848909d312f432488d2894f000c8c680690e6911b60488003021a4634416917908da0082244c003231a01a4048810d22f20c4486c802085cf0ca409782e688cf00f448441338caa153a097c12f0265093e4c5824e88cb195c326861487fb3a141fe8e8c888f319c26f8604883b2abc1e48aac8813105c8b889ba87e711941f943e78bca2ab454a846715510d8e1b18cbd0af606ba1d3c2331dd90cb619485f110810be68ab90e6851f010428c428b851626d42748ac885170a4c54089a914f6489c54142178c7a445201bc28b051e0a6450d402f8c8a1972001c02f0c4a085c0488003006e) (ReplayFast.packedGroup 6 0xfac3e341ad88aa007c0d68c29065e220429d81bd085d06b62c081db07ca06ac0d281ad096e34dc3c389df0a822cc220cc41922c5059619581648bdf255c48d882f130d1796514892b0522290a2e4c06922c5171e6de82371d9d16ae6fc805b1aed154e2a989ae8b4b398c11b8d808aa701fc49b454580321b2a2a1c019082d147e09c80190df90fc61f88b8c82730b1c09c45178d8e20c2269c1dd01c6045a263ca5b07922962208c411202112ae00c85a5011d04e615d8138886b140c04743ed8706147a1b4cdf706f63f6204fc09f06d10f16187887f098d0b661bd8e4c83d32d345fa882f140904e612281390a3207a416c849b083e302216cc2450272146460482450272146408980c314e20c3c21a82d9078a403c18a43c585e2006406b8a6f082a12ac33942d9848a29c40898265018604e421a83c50a3202c418782f105b20d3c8b5831485b3006453783ed108e17b416c43c58a3207dc187830905e20064054834f01ae29bc1e283ed082a009425584d31492145c2c592131bd90f1600c8a6f01ae17b41e244358a320a0c28c81490bda0c3c17880a9069e009420a83ec83d3091428c81e9240a29c4881830903ba150c08b84cd0ebe232c4b48c088273044c12f80c304ca09140f4920514e2440c187830905e209a483382050b56432c85d802d0af215144658139086a17b41ac85531f2a3a3c76e8f430eb23e122a9d067003229bc06b85ed03ee21c41e2c55309a62f842c583c48b870a4c58344638b9a112423145b38c5e24522d5c6510b1b097c865442f887221dc217456f803226ea2a1ca710bc914fe06e90e68a7b133c3dc451d8b86147229ccf790b123f3a289ca5b052628a20a4c1491be513b60f48073005913a62468a3889a737fc1bd8fda898746146b4876e857b0af468f423d847a240a24bc7431209124e2f68f8888a3023c133428982460a2410e8b98887b13cc27784ed1e25104e101915687db152423a43c7878e32121f4c771133d0f965c4895f13050f1e8e985ee874f368c76c42398392134a11ac23504720e9a11aced9046a3d9a09cc49b02721e5a1d9c48d13110e661cb821884a7277c4fc829d123504160e88104804b114401240fb8b92094c07d423d847a08d46d4437784521ea219ec0bd0c190976185825c865f15ec27440eb895e03aa177c30900050ae600f801911b10ac633285aa852b0c2c14a41e383c61ba2157c1e910e90aae19282ee85170bd41974253820604046bb41f9840628ba0e0cf091fda395c3118fe4836f0ecc1da864b036d064e5f383c7178101960328b8a82fb2584521414986f63f520a3c757076a15ec1b840b793122e3c14e8be6813f0ac420683ff1d55022605b860f061607e40478503028e184c3059011002a0dfc2b085c70a86210415c805719ae30b46798c7b193633a419e809f0111051e05b830b061e007c0478503045a15848fc85c70ade2c342d94139804604e41f4839c816f02dc37e40e59b020dec74340b7816e039404740b7816e0c240478503202200448fe40b7811e02dc10180e4816f023c05b80e59336091205bc08f0d0202dc11f808f0a0609a410d837707f607e47fc8261217615840be80e50a5e107c20a8149028e1b7c36681ef10ad052673d8f3d1c523d041578f42828f094c37c80991c6502de103823f011e086c155868104d20ddc1fd81f9011e140c1788ff904c20aec2e3856121760dfc2d9852f019201b420f8449073207041f286e70dbe1aa434a86cd03de0fb40a380b71c3e0de470e40b78132065405b8149101601fc08f8dce828f00140a38193023e0a2a1f6ce690f2a38121f2c2530df2026472583791ca107066b683e5032a07021f2ce7f070635fa1ccc3e507321b7c36681ef1e120de477f43e59ea20e0c6db439984a61be404c8e528557081c11f808f0a060cac1bb83fb003e308c15d85c70ac20dfc33d85b30a7e21040de85fd07ca10c424b84150556491c293907e85573fb47f28fa71be60aac7844377a1c2023a1b4c2b11fca101c75643599fbe3c247a88fed0eb23ab207dcdc901f638e217ecf8f1d1e101c7ca42b19d623fa42008fec851f0a74521428d840a1db2141cdc506f63dfa0fcc359011f17e400182c9011d07c600a8fb683ab13cc27884ef1df5023e130808f061217e4307823f04360e640be84eb03aa09a469585130e6a070417e8c0f03e21b3414183fb122607e47dd83791f810a0e4378167053a2f1c5a289f909862f920eac0a90e69023e1ca82c7061217e4307823f04360e642a882f10506021c3708085069e099413082bb06ee0fec04783d308260a3c3e4863106d21cd42c682fd12260754523828d032a3922147cc732402223c807838f0561023e178860f010e0ddc1fd8c73240202141ca823f04361cec09c81dd0c420ac422a8095240610c427582fd181e26ec14781f10926291c04786cd0b46047c3a883db0fca3f4c02f8f2c86ef48041ca845708a607743e4873b0ebe0f4c1f683690e6a303c0b38293160a2bf42df8b0685070c242fc860f047e086c1cc807505e20984141873505fa191434188290c5210f427981f1089220bc36886250dea0ddc29383791e4e30d47a54513a2ae14e2253cbc913e22e0c4178b3e83f31b7c36c86f91e9207e478a40e781ce0ee21ccc3990a7a06cc1cc84a70bf2000c18789c50a26)) (q (ReplayFast.packedGroup 6 0x88c0058c7b007a07bc36a86a90d9a1d4400085a1080e0e443f8902f08b2121c24c8cfc801740640004009801233a4161800919d2002c63d813719f2340c277860309ee1eac36b84331935002e178805703ee0b1412181de80130004004842d00ae0b4c11582f103ee0ca468184650c06090c547400980ae0b4c15382f10012002c167400998f6015c11582f10011002e8eb8000801307dc1948249053e30b2000c057000207dc1ec800911990006004800119360b1c164837d01cd002600581db07a20cac02f8c2b049a000402b80ef04c205bc2c4800918ae040c66840098b120cac615805704520004278833900760bcc654805d1242339c3668009001a14bc0f1416f98e232d40fa8d4e80bf017c17883de80bf017c1f58cda80bf015c11481f704d60fac12183dd18c2327c0b781fd00be345a1f5c1db08a10f7e02b81f707b20f7602b81f7065609240b188af0459002e058800a87a30cac1e341df88ca077a005c0490015037606e800302ba1882041c05503c90206040808312350ea626980c6873f0a5c4b24385806a39a40198da486d70e1483443698c66133466043618b4232e21abc3f70836404c0098015088d0cb600c879c85630124425428983a60ea2076c0ed051109562fa8254825b139c096422580920892155c55f0869083624f82b0825b136409641eb83d6083212ec1810cc60c9c18387d10b1609b42db425b8b2e086412e80c304b506ce8fc81b3065a0862151c30f10b5080600c8c2883e307240e581cd123104a61f6836881ff03fc1bc88da81ff241c77e40fd87c2023a07cc0e10a4500d601a803d1b19001e29a827b15de001c1e6903481eb03d4338866717cd03d65c58663171d02fe75880bf06fa3a7205fceb1017e38543408ebd01ea3aa42c383611b26011c07c913705720de475180691b0610544628ebb1d6e116c5ec40f5817e38541b08d93008e324c85084cd099e135482c83791d4601a46f1812902622d540f840bf86c2364c7388047017e086c11186c31cf102fe75880bf1d5239c427986931d2502fe1b08d93008e266c75e84fb1ce212c4758858706c2364c7388039008e28cc1bc80fd0d9a1b543688ea3099214dc29985310db21d4434a874f0f3201a4740855703d602b4316802d023602fc1ab84cd197a33042188eb707be120c1ed40bf899213141fd84151d6e0e7c1ed83dd074210c4243847f08ba0f4409180bf01ea03fc73c80090556080211dc21b000503e62ca8e9301f2174411d8d9281f303e470a85d11b261a041f540f98ba20a8c12280f885470a8c07cc5d11b263a4c07c836a854717446c98e93003239c41bd833b1d461b4437a80f90545179e1f189888ba3174474e899b0b2917461be8eb089f7389475d44b184663a4a1f5c3811d390b6616c8d728763107c027c019009e076e32681da857b2e041e083b083f7261c48d896b06be25fa0edc65b0b3105460ed8598825b17cc1f540e799123b946ad409d96a20bd45cd40498162406427d80b1203207ec000809d009212c449986cd0232244c02b83fb025a054416382bd0236039c04588131ac1039e02080570806039c68744b18436000c258409d8bf202741658c310702174204ec3290bce02722fcc0030bcf0b2c88d80568a97109c89b45418cf2427a254c4a9155914ee09c824a89ef168439944bb860626821c9d15717010e3e27b838e86ef00cc128c2370721022e7d485f90a823e74773808b1e46088c7d483831ba212ec12182511f560e4c7d483831ba212ec045824304a23eac7af8f230d9a1b4436f86d90f320ddc1238f470bce3e8a081c4f910320172080c045124d022e2a5808b1f420dec6e8804700ce482c29d408b8a9601cc29d80ef1ebe3ea408081031c7e3744025808a8a9715047ce453b8a7637440018fa90a9617e61bc8fa08a9714ec6e8823f1ebe152c7d5858900ce3b9c11984f30a360dc481986f31995152e29d8dd10a82266c7ce454186fa3ea2151c24b054609a428c42a38546160c04442ed8b0e0bb229dc3831f5112de09190330c0d094625b801904a112f611f8002896f3ea41bc837d1f42219c7ce446b946603f436784c523c1115630d854a887708b4141442f92fa0f2c5e2428586a20d4c2668284883317dc5c6428985121e4a1ecc24300050f1610d8003104d0d5619f8354876f0a741e6832e875b0b7c0fb9156831b0bfc0c643a985320bfc19a40218cee20d419483b7236a0d3c2358020834307744bb81a111090e166a0896c86cf056c3d1432f83a201fc336830315c22ba215ac0d120de0ea434d42a98006044a150c003022d09464cd808e83bf0ca43df41ad95a20bd44df40e785a60942046cf7d12263b82027c265011e1c042ae830f003e06b412282a108aa21ec2b981df058e0d9c02781310552039c383808c85530c3c22a8245097a146c220876d056a1f1a150c701198a0f6425e8c0883bf220480e84bc835b023c380855d061e086c00f8d1d047e06b4154845708aa10641c282a1087615cc197900f0f8e02340ef85cf08820eb40e288c707890e16047870108320fec662801f0cae30a419788810a761f1c660874b0b9e48da154c701198a19e432e81db8ae6187a0d6c23f1a3a01d40478701198a0e14187830905e2007c39e85990cbe19e4154845508320aec1648261201606b4150843b065e) (ReplayFast.packedGroup 6 0x8c0018019001e0174015857f137641aa02ec2a9004500ae2c6800e804f008c013844f0002000c007854f03ba038451089af154e079c8848141113611340744027804626bc0078a2103922acc00c8aad091a00ac2bf80270e162a9c63e81410efa1aec8478a9280572acc0078a21155a123400c8aaf0cc6432c1268a9300c6162c4ca4027801e11e42be857903161fbc17888ea8047009c00ec781001f008c00e800f0b862f9a011cb8f003b003c00e80230a2203545c580f713bd008e007805d07e202cc2fb401d801e03545c58aeb0ad20f1c4ef83950aa201741f88661023e290c0e480e70a2209945ad87110302186c5c084a501b20f3c5988309003a008c06e824a8047003c3e483c6803b0c2400a8023003a06d43bc85db170a056c01540e782da290a06ac00f00ba0fc4059851101aa0a4c4fc83030eb903564df9229145102ce0078513001e01741f880b3052626fc91292270e1d02ce4fc9225244e1da2043c5510b29003e00c85e50032054c09b83e50cd6039c4b591a50efe1ac41e589df00fe127c0e88aeb019e0c9c0078b8502b6469c0ba400f81ce050c0078b87170200640a9813707ca19ac02e896b234a1dec38989df079601fc8c38b310b060ae408f816921b2179c2c88365061228fc3e38086801f0064073896b026e0f9457580cf02a6277c03f8f0f016a02cc33591a50ef61d9c1e583271156229c06a83fb03064884240819702aa055c007873f0eb6117c2f383db071a435a0a1c01902a604dc1f2866b01ce01744b591a50ef61d9c3a089df079601fc8c38b3115d60dac51a8b8506b6050c86c85e707a61bc45c340e78032047c02e80a901ce2b941f240e78032054c07385e7060612142f2415380ba054a06ac0d513be035400c80e7937e0a4448d40d581aa0064073805d171a0f8c330816717062d6c2f2861b0471039e1f1805d0522039c57e92251451035602e8019130e25f44b58303026e260c06a8988826f047c02e80a915c903de5c78a4303920f242c8904d0e36021e5218b5b1042017e8ff911880bb03dc08f805f078e290c5c5830f00ba092c1218087026e19dc5c785111afa05942a8816d860e2d6a0b2c59113be2e3c0fb8075148603bc0b2844b170a056c12e8b5a82cb290c0e4904d0efa1aec3bd86eb0b2215a44558b8306a6126c1dd8539035606940aa8157069609f434887d6826f047c02f83c701ee0c3c1258087010a01d412189df1486072445488b901ea2e3c0d985bb0baa096c5c18397041605042478617166205640ba86af0f4e18d202fc001023e03dc454830f003219d42e9805f054625ac2c9824310820f8c2dd8597068617542a8820b0c2e2e0c2f281cb091e0ab45c48ae7089a0af207bc05d05220a4c07b8a5b0207006449540f780ba0a4414980f713f2006448d40f78002017414880f7039a047c14982b9061e040c64286750ba6017c1518593048621042dd859706861544105861712ae0bd4245410380ba03dc0e6811f052600640818f0d0e461c9c38f87090e2604dc5a2815916de0c9c0c0911904d609b416f8643036104de18785f1026e2dba081c05d0526047c00c80f7039a0c3c17a8b450be2040c288844f178e05042478b6f211e1ae409bc713030244648d5861b04da0a9c8a4903309462f42081c293039a0c9c24f848d1e521dec3be87130d76040c0b68b6f0302482488c4103891a07348478b6e81ef01741498291131200645f3405d823e2bac08183c7160619c44df830f145203dc5808d7d096634dc3bd877d0e261aec58381d3091a04dc09f814115fa2b742ea805d034646ac27a91f681ef28a44df81d302062c0c583844f15fa050424781370d7a1ae435887130e821d9c07b89bf0282056c3f183d500ea134c57d8add077e159c1ae91190bd60e9209bd08f15b9047e1de8416820700a408f81030546000401485d305e2047433a85b50b521f1c0d6820b1f91047e00c8945078205142b98afa820700644a281d71a6e0f9457389bf15f601fc06882e501ef113457f40e79182261a05cc21b0006245a03ec6ed0d99017e2e988c280bb46f431b87bb02761c4c26082ce80af0a7463f4005832a1aac34b86d70172001403e87c28093168420386da80770244473400d88661b4c3cf8603081a18bc0c3400b8da61e7c27b400983e2253c1f440018002070c0dc800b0076002408a86810092003410d865b0ca6015c2b787571612410c85040578016000420a8425083e0fec6558d591aaa356c64481991aa100ee000864d0372333a004c0090656196c006864d0b3218a4194882902b2000402b81f7038611a4121824505e201d443383b901ee400c880400d8012059419585430011002e00480010656002c006822d00064424457400d8002015c0fb91370489002e000865b0c9a0d02004c0571936088c0068d030002475c00585ff001233ac02b81f706520914188400b80ae143c64d84f3001631ec0048ceb001a340c15f8ce9007a07bc367867f0a5a1b3436c811f000214140fb81c30372475c8dc8611185a09142908c5d00aa1b8c4318aa1127a0794640400d9936002c63d803d0002015c27e850f044607bc369879f001a33e409b8ce90b4600ec2e2840d19fa2bdc67f890906ae33ca01dc5ff0002003467c8057001233ac0fb8329062209141b48cf106f233d2006c0571936)))) (q (q (ReplayFast.packedGroup 6 0x83404a81dd13ed017600c89f905a217843f4802b0e3e071a015c713001e446412690bb219627bc2b1921a804f0b44004809300ba290c0e48b8f001200645c580f50046003c13485ff061e01b40ee8b89004e20c40154093801e02dc12c802300120bd400c80f503a60cc439187090d62024c0ac8479061e032c37081f7040e0b6c2cb82a7059e04ec58b40cb803215fc2a38242816f003c01180090126432c69580b71ad20cb42ec40b785ea002400c80f503a60cc43918709001e34ac0fb82db054e008c10290cb0af215f432880e102b22c740498479018a030c1878d69112603e40a6812a812b0c3c06c409385ea074c004801901ea003c198871f0e26024c8ab8d2b0dc209342b180950bc202dc0658a4124362942065c0192232149c5b740b78032149c5f3409594ba2fa488c8b7081270bd40048159003203d40e983310e461c2439087a70e4e1afc38f81f703b20b7c52e8be90c82000447082d1001e0064011826916e20604106831317c22f240ee809500da08fc09c405d80321062004c093001203d405b80e900ba008c007830f04a6032c4ab898712d606140ec871f03ee455c07b40cb8012008c02e8253061e024c065810501e62e2a082c02300ba0c3c14e877681ef255c4b28987130a25ec2f085fa8127002402e83090045007618481f88013007400785750b06008c2cc865f0c9219e4087811f0126217c08280f700122e22049c3090125002600490a7027e04dc4c48b8f13fa0f2c6b2413f9342290c18180c0826f1e1c394805f16b606144ec405f8efa1aec3bd871300be448208fc8dd11c22dc45f48a5d039e2f82087c023001e15d42cc8679003a1544839885f020a043c06080f717c1043e5218b5b171e0c1c5c440f7804616bc06085ef0e461ac407b410590be00240119247004e43a42f787230e4e1ac43c191a901ef27dc1108b4281cf07344ef40b38046003c18682030be2166c04980c900b901b6007805d01c201b412f8114812b173c2eb80f880df095c23c8621129609fc06280b280db0004011805d001e018c07080ef043611e4865828100da081403780e7024e1b7408782671336267431083fb012a222c48989211c8101be007805d219601b4031847900de2d7c40140e78002192c167881502fe1b7413340d9800203841408205219615e42be84791ad2165c19682670e6e031436e87af1111018e000800f00ba0384011847900c60774064885f01b2432c140857d0af208142cb8d69089e0cb41338737018a079c25f40d98002018c007802300ba077406480e108f2095c12c80d90c42049c0978243001e217c011847901bb081c44940d9801e097c4a540c981c211e48a182030191018e007805d01c2008c23c80632286080c2cd80c985ce095c310905c80c7018c02e800f0d16170406482f5168a2cac51b8e7707922cfc06c90cb049a037206cc5d50fdd03262e08b8b106219bc6cb877b0efa1aec3d3800f166222ac52185c104d22d6c06490cb0ac608341f340c9849a039a031c9f713f20f2402e800f0192018c69540c993ee27e41e489a100ba008c007820310be018c86585791ad246042b085d913b202c44104063849a0c7a02ec023001e41cc074805d12ca06044c2896b0ce2094c07b800912ae0bd4198872305ba1ac4153806302ee094c09d8141059e175406c406392d617bc011405d84a601745c5806301960bd40644063804641cc007405d8046003c83980e9053a2d6c0c0825301960324031868b0d7e02dc18983cd01b2113c02e40cb96620a745a2406381d2060419182530e32032400782f51716018c07a80b70c3644648d5824d05aa42ec3c685671701032607480c917162d1406587271e1a2f9a065c6b5019503ce4178be48197326412940c984a60a74598807f04a60564192829d115603a4011821b0192367461980f30e1a047c06540f3804609040fb825302b20a748d19191170a2e34810844d1711032e0e886b5036205cc06580cd027e04f43f240c984a6056419288ab01d20744011821b001e03240b9813f027a2d6c0c08105049a095c4b780f302861c5c38c8709026e06c20a1d119171d03ce07980cb019a1f9470d4137801e129432183ad170104160c081d1001e42ec0328b81094a0344346869b0f760414058819504ce154407a91bd016d03261298159064a03a40e8800f0d5a1ac43828713026e0564192800f16b60604031868f0192434c143863b21f5018e00784a50c7e018c5c041378afe2e0425280d10d1e047e0c08b5a81ef008c007815902b6255c0fc897e81d3296c147892a81cf2d6c5218b890b6e2e3a06ecb2b146e2d0c2db8b4881b32f1c2b2897c81ab0f341df897a81670a342c740639fee42ea02ecb89171e2d6c5218027030216dc22a90b720d9008e02e80230bfe1bf202ec0b300ba008c00c80d500c62e3c45588a700320dcc2c181cf1485035600c8373052e26240cf892a8167017401185ff041d018e1cf8b5a80bb1504007402b896a1df43d386bb0ef61c4c5ad861b030211542db91ab22423bdc83e831318d21b948e540278b222e22011c0231562009c4c382971719009e0118ab100322f9414c8b8c804700ac0008023004e02e4001800f01c200640ee84d3089e153c58981e7221201744fc829913bd017600c889b00ba14a452d405d803205040af402b804e) (q (ReplayFast.packedGroup 6 0x441a884cd06e210e43ef913722123fe42aa83e102de05d4003816c82eb08dc119822e800f155489b835300220d442668371087210fc2e6801309d61f7c8848ff907420e0c6ba80071bd60eac0b9c02f093505be1c18da682db0e0c2c38df9049e37f20b3c3e11fde3fac0b383fb082a109c7f381371d5d059e1a883530aaa1334008842b1fcd05966fd8d911c0604dc6ff414f8f4a1eac36f86d7206e3c0c37c8ecc80cb00240108065081214ac0c98988824b04941df8a191762301c1af8bf8824b28045ca8bed06be2faa081c5590249024e7708c971ef901fe0ad81d100fe024a010c021148612ec010814f14b2290c00486ef08c2040c263414f829e19e400c892b0042290c4d08009065e0f048328a50829f11b4010c0210012290c3e2814f004212bc263414f8042290c00c892b00120f2c3e2414b80121f12010ca5d14b200840048019125626840e8807f089a29540ad809315ce2942049c3c10569008652e8a5914b60084521867113420a2439186b105fe074c1b381648043297452c89a114b6290c0048a21012600841868a37089a053c52a402182ca059c1538a5b148626844198009029e28dc49681f7040628a40108a5110162bc40a5896c829f056c0e982f50bd209bc0a741679342296c521816705ea28dc2268a55089e294c8398a2902da074c419802114a2202c47a83c282cf296c0b689a11486074c004814f0e461c9c358874702ce28dc2268a5502b605ec03a816f23660684514896d14a105be4d08a5b1486074c004814f0e461ac40ad817b00ea068440541679342290c0048167029d05b64d08a4300120bc4186814f146e059e391870922aa0592049ca5d1442296c49589a100fe0f3452181d30ce2002451e8a3714be024c514876b0d3e1c948674093861a290c0048203125a0a9c52084e109ca1c7c5288713012608720b2c44d14a9057e7bb89131db505561e08bb4826f00f40aa40339d223e44019813682b3388c7098e611ff2055472d413788fa04dc7488f9702aa3b7a0abcf051d4e05563e186d50d521b343a883910712121c81741538f861b4c3cf86cd0ea213f409085a107220f6c91384f682a324ac1d98982829b00644b541479e9e3d342038e7c8287006400f8684806300c48e1413f80621e2a083c0310d3100fe083803f1da5041e020803d1d0903861218ccd0495037620583fd1449036633a800902a1034e0ca8e8c819709ec3a9873e813b21243d04031801200c203cc07f00ba1a740ba406f981215544bc406d83ae041a014c02900bf0064015c529178d00a65538afd20e60064014806d0056227c411402b97062bf4014806d0b0241cc015806f00be01e417a84e9013901e61fc8a0880bf2e0c33890a721161dec3be86bb0f4e017c40b8a09139e268c4ed820d0b0a46f202fc77d0f4e0bd404e8a39165a017c8de406f8b3a280a015c58120e603bc0e387230e4e1c7c35886bf0e260ebc06088f71406299c5f98b751696423c88c80d3005600cc09e80790d2101b683984a701c2077418780d904b201bc065811f00da0374370405f8aa2017a09bc2fd026e3a341ff80be8277215474541399b7e0dec7b1413785fa10042068f928003000447d4135800214ea038c00100e104be0008138825700040f341278002147a017c001005d047e000812e815f0004057410f80021822082c001113903e6000879a81ef000442040f380022d52074c0011075039e00084ac819300043e540b7800216c2059c001026901b6000812680c700040e2405d83a2443a010c44d0be2113c33b81dd0412038c010814705ee46d432885770af635a41f9859704aa1dba015c1d30bc5009e10089ba80470ac4001401d89e606fa007c1c70e562f7a004c027001e02cc51b8b311692002400e8f0c8013002400c82f100c50076013800f01661c9c59586bf0f06009c00780b31692002400c8b45166228dc015818106262cfc259844f1685003e01580270012006407a800f003a0174191806d039206040118b3116922d1c8bd8b410c36061425185df0e4e1c7c0d891c30e264562011c02b00120064013801d00ba01b40e480f50046003c20982030dc2158c05b87130e2a1c7c0738b8d06620bc42cd80c881cf0c8c0738b8f17022e1430d84a50bbe1e3a073c30321d102de004800f0046080c37086551a56093402e8019004e00ac00e806d03020c5c153830905d101b607a8023001e296c5218a5f146e297452a81d308260c0c87484a30bbe29448c7871e80bb007401580090046003c02e82031a561b845ad8b7116d623bc03a830904fd01760138b2a803b009c02e8023001e0074595405d816e00ac02e80270012006407a8023001e01b452181d3066228dc38f82030d121c4c0ff8d2a8127093418c406d816e00ac02e8027001201b404940b7804e008c007801d1691024e0138023001e0074598406d8302008c0078f0d0e4e1c7c3c186bf0e260c4c88c824d1a56080c5a38b3f05ae11245a1405d8046003c17881f90d1500ae0138009003203d4011800f134227e44ef89cd13fa0c842098203016627bc69589fb094a159c12689d90c36446438987150e3e1e3c78685df05e207e44f940278012009c4d080e713fa203c4ef801913f203d4011800f04d2276402e89fb061e018c0e387270e3e1c8435f871300561e9c88c8641049a) (ReplayFast.packedGroup 6 0x105421384752142133410c8269217a308c2f68358803b012c712801c8067113c884401d8026007c02588d10162001424880bd04ca0b1c88483fb082a231410d8595002f06dc004801700ca3e2200bc97901fe04a409b80e4802744240098449214213ac266841507f61a046c19019003e012c46880b1000a097c24880bd118a165400b80b9042a03b4032850a802f031c050859504be005c13480ed11320d641c2814f11ae25e42d98128802f16541da88990875004e88484150d02360c00f804b000a124405e88c50b2a308c28584a902910036309867a800f3ab47da8fe51be605c47f640058026001485084cd1bc613543408d830096001c0348867021a344c07381890bda0032003c0050d02001c43980170466256a00bc3e1000e0014340801310e616546c18167184604d420e401388c6001485084cd221211241b8801b02ea012c1d440058026001c002841f139215548708dfb07063f9a002d01900260f84002850321c2266c80880110066005c2d5801d006a47e41b88449089619ea01ac3fb070603ec7fc8ead1fda3c2411887b702a6053200ec0050a064044008803520ca313c2cc4017800a140c80880111336001c00e8035002e048c1b680b9048a2b9c18d4017800a140c8088011003a00d400b90e107c2112401c84d900f500e61b787c70ae602dc09685ec806b47e42b08371087e03da00ec0050a0640440088017003a266c870801307c200d41bf91f9109a0dc422485ec806b140c80880190cf205441d38009070608ba00ec3e1203200d405f8033000a140c808899b1ff2438401c8261108a048419f801d00b607bc36680091e8a020c790401d908a35ec71d8e2d1c4e0154135801c80730fec0918b13086200e412582612176181c42e82d10206022a01ac033000a140c87083fb006a04dc10d80b9007309842e54035a03200d40048e06806b001401983e10a06404402d901900120e0c7454033802600cc1f080051336140c80885ab07063f92019c033002605b2019c013203200240698020800b40640098007006a001472d80591d690016003800502ea21cc2aa842707f6001c1f08035000a05d40098123127e05940048032800b155421383fb006a004c00383e1086200e403b80051af208dc0ac400587c2001c01a855507f6109c218803900ee00146c880731c0500162aa83fb04e6002474885a10242001430e40779c4639bc7898073824216841ed875b0d561ff201cc5550862109c1fd8035000e0f848e6804700d2000c26a80730072388c02c8e6e80e7398405f8059832a008201cc21b026e1684709803900b21b343a883db07ae046c22d802d02ae02b413340598dee3a4201ac013000e0f8472f8f111fea3fc42aa85a107f6109c75c8121006a10c41ed875b0dae0cec3e1823b1bfd00d6090833f1e2200e40f0812302ea3cd44a38dff00aa1f0c366875103ca19f41c48f550136116403b8fe2802710e420a8284801b001c1f08ff51e2244dc2a5836902ea0fec75c8ff108620cca003c00d0a96272489b886700d2473426a800702ea133c266836f0882112422580130006086c1fd80090aa204ea009c00300d2011c0798131031240740d780a909250036003800d0aaa0d44266835300220dc421c8f0707c2001c00691090aaa17341d08351099a0d4c0088371087210fc00987df1caa032c7ee83ab02e6395404f80871fc90036006800700123b62006c059083e109c20a83fb000e0f8401a8eab1fd237c47f2862f067600343698fb30f3e1a1c15d8fa4806b00d485084cf09d602c41ad8073012e02fc6fb8121046e32b47dc81f30d9a1d4415d833705f61fc47f0845920a5025e1ad80b1214213ac03980350c5e025c1288d8c812f142c09b4073806a37cc7f68ead046e07cc2d081210f0a1b3436991dd03921d443cf838907b613dc0c191af0fb2067202cc41f084e10541fd80070aa20f841ad8ff900e60cfc0888f091be63fb472b8ead1aa610f419d823703c20ddc2d081210d9a1e143db81c10c56189c3a8818f032205ac30083db086e10c43b287610246041c09f8f2f01e2025c02c80bb04ea036a088c1111c3e35cc72c8e0f046e04da088c0091f1a3b6404ec62f001217747454073883e10540038fe507c20fec20a8427000e01cc043ceab1e0e02747f440739c4239747088d750c5e003419d8e430da61e7c34382bb1c79001e0888007010e308a003c11100e6001c20f84270226000c10d802100120064418894902de422c3b9416f8b0e2f7c2468226822301cc003844908c605bc071811102eb47342668cbc82df001c224812310ce0914003855102fe113c37e4073800e012c85084cd00e611242318cbd0822134c05e4073800e15442ca816f2142133426a84cf0096107c213841507c2009c6118073026a060465e81750a6a112c2bf80a91dba3a3c01e82ec80e7308c001841d14e2251c11e80731456401c4ff906102c21db20c0cc23004e378c09a8069197a05d40798131089615fc0548f8482ff2c8c23141778892113c5e88b8b13f20d7c5f2416f8aa2161c0bb816f17cd05d66f1817482ef161c00490a1099a378c26a804b000e15441f0862f0b2a0e0c6e68069197a344c2248c2320fe0624079417580d232f46898449184603cc09881ae82df00644c483c107962f045918be282db002471b400786a6))) (q (q (ReplayFast.packedGroup 6 0x1fbc00a8005094219d40318051004d018e00488f9093606a411e824b119d00562278353002a0d4426883e10cee18542f89019208901461a78c228037006c0894043801200d4281801d06a100b6001800105e20574021802d01860ac2021c2f102ba0434042810b023e1b72016c0c304be000c00082f102ba010c042802d0486014425b80630cb20bac00982650c920bc40ae813305e240cc086810b05ee141c68d847a80c7000c00082f1048612dc0318043010a086426690110019018e001800105e20574121810d0216014480e8b1304be406c32a864b015e0bc4167809523e1014602180a7067a042c042810d00aa057412182b104be12dc02883472035014603184d709be0abc29e805080c700b41cd8131069e058414d40018006010c00080a7067a042c042810d00d208fc3e9805500c60b1c0374063814e02cc36e84dd09c613541ce839b202211c40318445069e18f439a4055821a07b402a406f80020cf40018069047e12ac10d825f001200d427980771cf63cdc7a08c8706fa0de4366807300de3cea03bc0771e3e161c29b8ce680ef13cc287807b190e01dc3668f5b1eba0d541be808b23723d5a03dc37d00263a1203bc50f014e078464386cd0ea201dc7c8833f0b4e1b24297839d08b21cc41fd8405226e3dea03bcc870d9a143c0f0853706fa004c7bb833f187901be3a8806e80e70fec89b82c9028d01be8ed8731086211644858cbc80d3002401a801308dd00060098001001b002439a40018006004c907810d00d208fc042810b00860d8c421800102d203a424b40018006483c009810d00d200040d78a6d1a2602140858363021a006407784f30436010c06184ab0dba16b415880b30192110c36886cf0dea1e6433f806f001a00d47b982471ef50036164850904361ed4152852d0bfe41d4082800d0972112413181e880df0df402040018006483c0428013021a01a411f810b0f6200041be80350c1e02a2000c10d00d2010c08680850216030c3d784ab047e1ec44218363003210e400082c9138a15dc32885070b72250445b860f01523dd2000c44d089202a400082c90fce129a034c0851006090c1b18b13035e40742108cd880cf2e2c1e6896a80cb024c30280651dbe325c7bd406580ca325c3d08f7300fa38c2032ce191dae3b4c39c8c7880c30384001404981aa2ef41e08984808f28ac10983b8808b02447068067048501060048034807b13e4235400b80161f0a01ac035007a0014473403d850600d60208e8b04763b6401e803500c200d47ba804500823a2c1fd840f1f1a184422980411d1600d47ba84051f0e10e439a4035808e1d340238fd1047601047458ed923ae3e343e186d30f3e1b343a884f31f0e00d4024841f1f11011603291d71f1a3b6427e80411d163d9c02384330c061b4c3cf84f71fa23e1a020ced9008a000c0348f8d0a963dd4020821b02023e1c201806080d30b2c46880659eea3b6427f8041069208d402d806500060f640ae80670e6a458c28d83451626378c07780e31f0e0e840348e350f921b0479f82611f16244c57783fb08063e0c22b8f8d0a9a165a034c225056101961a488e680b708d402d8e8a80c33dd40328e8b070201a47c6806100b501a60328e8b0592016a032c8e70e6a17240328f8d059610a4162802907b209a4459873480cb0b1c39a8ed91ece07bc1ec86d3068a1e7c1b08f8680c3371425e80b91eea103c32b405b91ce016c76c8f7500c210147c38cc10e6901864898f7480b71cd428d83d880b3104c57540558c42042c08f404b8102154a01cc01d226e00141f0835300de0d448708129002a134442c85951846113401c85bd0b7e21bc1e68be4807321bc1e68be6803b002400e80190066009c224844f03f60f040554033803a107c20a8005002e007400288810ae60e3c2ca401d806600746114033803a004c20a841f000a009c925834f0ca20e1c00484250066112c3f782f101ea00842c088310eba0cd41e487230e4e2f8c4fb8bcf0d621c7486f90d700ea2f5c03084768067195400980052402201200ec009083e0014224844f003a46d4325834f02ee04941df89ef177e2e049138bb6803b113c224800902ee0f340fd40178b2a33142398477037a41dc43c40138026007489b80050096272420a90a1099e135400b924b11a2152c4cd8003043602144628039004e11240198019101602c40048177133204941df817d0a562ee201cc0391fca3f547ef8feb1e123fb475685a10a1a119a01cc3fb001200d67c38f8d1db204dc745401d8026012c6644017867a414c0018039010a0622009c6810b2a0074884801b0922012c06380a31b06105423a842707f6004c46880b1000a209c00b401d9b060072012c0090639007600d8013009623440029109082a0074012864f0c8e12442444025892211ca00ec04b11a2004c00d90190d02092c4139109082a12a42ca8c23000d006e00d801304960064413841d000a0024141401b8026209c02588d1026a00cc2a24013803a360c01a804b11a2004c09782f1000a29c401c841511d6009400d403988ee11d432880a7069e152201ac013000a012c468812f003a125418a85ed0032052400d870a803b00cc009804b11a2049a00dc0090a01004e0098d83003a0014138801b05c60c34491401ba212028405380a50146006c122804b11a2) (ReplayFast.packedGroup 6 0x1a428b400b8006009c16482c706220094000801b00160fec004803e8017000c01382c70592002c01e801b04be00740208019002a010c5328037217629bc35180d7074645b2021c027003a000c1788052807b002c0008a7101860314001802705760c44012801d093602e4009800d084613b201bc027004a002c058801d00060bc400c8911006e03ac060804c804f000c012830b003a02e48038047004d005600e8014804b001c00ec03d236a19240ee88950002134c833811701be0074224836d001200040368112803b00049028003003a0b2403988a50a3200040898003025e00240098025132e23ca01ec009001600046c188e6803b0b1c001400780be0102001c01d000e000a00ec03d008200644188001008600bc1818457003a237a021c041003245b201ec03d0002092a01ec3c50002134c00c8899008100b600080608047000490740118246090a007cc230069002e00081128007002447380018016001400180450002004411f800f0106156a005c00b0006010400e807680170f640008003043600b4020800908de1cd41a2800b04c20df47698f7d1c623dec30185870079002e25b82c10fce0234302815f0c060df40058ed28003000c0618055005a00040ae8023059d0006009800905e200040218040805b0104004804f237200b41788001008500b6027800323720104004802d0085013e164804123ae002400c802f009e01ec1ec8b130e2220c418182f500e245b414a8b4280f70104004846e809f475c006404386fa3b4a00fc5950086003400f8003009e048c2af855d0ad601ea027c01f00060014121401f809e007a03dc00504860984303400b89fa002a023d171008d009e013804080ef44dc125407180d2422a007c02f001200640078071006a0aa46f78831004e11bc18180e30eae130c8b64071801e0024388800d043e0774006803518e611bc038885e801f0034007871103ba41c40898d130f92135c03d400f801200d401380e3203a1d5c2b180350226006417885811062003c38f86eb0e461ac4017807502f60a2c22881ab049a09e41778ad080df149c2948ab080db004c45f406b813244fc634402d810a0574016404f800a092a00bc7e700510046133800580d601b4002899b009d0016008806d00d633141848245000a19e42a08398802301ac155806d00224044027400580da01ac00b8005009d005e035806d009e43841d88415003a005c2f68148807f00fc0ea82d1099602e428e82e1069a171c39681191a0a1692036c06d003e03f2036c01f09560222035c043011d017e1f78019083900ae308812e805300a44be802b178e0f34020402980562f1c0148025061e149c5e4402980562f1c02083bf176a038c5c1802f03a600a42b4805f03ba009400490cf0e3e1bac8818243022a134c1a981f70186003413b8055049a12da02fc02b178e2f141e48076805700644be802b085e0f045738bb4805700644be8b83005e00241978bc90cea074401288c900560bc417a8b3f17960a8c28a85f1106a154408e8617059900ae00c897d170600bc004832f179201bc0048bc5037601b43634025954e0094015801900d62f144be802f031a2e0a012c025154e00bc03e805f12f901f60048529178e01be0378bb500fe11345e1402593d600240128bc9003225f4017832f170500964f5801912fa0554012906513d501ae00c842e804b27ac5e48009003219e44be8bc51706020424e401f80fa007c001806b000a058a00fc5950abe1c046628019003e009404385730ae2050c03e8311021e0dd44464025804a01f62ca8043001900962ca8019003e01ac012807d0f8d009603580b90616331400c802501f1021e0a28310804b19e41f7802480fb378c292406b8b2a157c51590070b96048c3f9854104ae07ac0b48639056628fc03e85cf10d9011e108806b008d020e056854d05f102064ee8aa6805b042c08686dd016600b202ac055000501f6268812c80f7042c29f4077801223e2039c12f062101a6034801907924902036c06900320f243ff4069879612bc0a84063842e2552028cc7f225e0c4a017c009005e27dc4ef9181211500be028802f001227e448d83cd006900be4ef806313e227f4406800903ba01a4071871109a60a8405880c302564424010852b0c421cd44fa80b301921104860875501ba1864017406980a227e400489ef077e00d2031c05113f2113c29389fa80a3006448d805113ee0f2c0a589de80a3006448d89df03ae002403189fb00a226bc182859f0e4e1a8426d89ef1646010c034405180a22b9c4f7405193be018c4fd866d0cf2006448d81d700120e840688073008600cc178859f0e3e1bac1e0806d0162277c00c904904ce093402840738032246c4ef806313f619b4039835b0782075c00488bf00ea2bb483740738032246c1e080d10742277c03189fb0cda075c004807300ea41bc574869b10be1d04839830080e7002445f8b130489018e031859480df018c59140698032024400488e680c7010c06c4051923626fc2b689ee806700cc00dc01b008b002401a801d226d00ce1f08005000e0114004824b0066012c09c86031b9900ce1258827156100560d483ae800f001c89b801500660102003c3e1002a004c80c80050086014420a841f006625e416c812911ae03fc04e8006806700cc013405187c2)) (q (ReplayFast.packedGroup 4 0x172005c03314f2008c017800b007600a41db8b04807700ec5808021089e2bf4017802900160a740eb8b0700ae05040288723034a1ac40cd4033843600a42948a78805b0024163802d058e00cc473403d8012007401a403b895e000201bc011001900960048025006900c6037801f803e2aba015c01f01e900a600f8b02803b007c00e4027819a0422001c02f00062e2c01185291529000e00180010012009c5c2807f006d008e0138b850002000c004802315ce2e0403f802e80472e2c3bb8003171e009c5c28001001200bc03f8b8115ce2e2c01580f500462cc42f4802915d6033c2b4805d0d3600c45ad4029800600240138b85005e01fc5c08029024645c2014c0030012009c5c2802f00fe0e4a011c0030012009c5c2802f00fe2e0402c8003000200240138b85005e01fc5c08ae70056056c0678023089e00a40a080208073113c014403795ce2e02013c027003e2e2a013c777089a0006004801f0001009601388e68047074403c400f8012008c007824504be01b41848606801f0024009802480030004007402b8002019a013c00100710096000803a803b0004024401b8002012a00cc0011a3900560008936801700044a2400392d6000600a8019003a2f7c000852717c1000600180010056002a00ac01d00060bc402080190012) (ReplayFast.packedGroup 3 0x25005a000c000823b000e08fc0028019239a133c00982f90079000e000823b000e08fc03a8009006a00741d09157001e00141788267059230ac0158003005e00840bc806480030114000823b001608ec00380010012016c006846f002210e442f84490716005a005c44d006e001e559801f002a0f34019800700420054004801f000600bc0e990cf0e4e415c05a8853109e1c7c38986a1001609a4338801b0046009c0d382b7027a01ac8be4007806200a40034033800600bc0e980310012007c003806300530fd401c400b803e00bc00480150016033c00181d3219e1c9c3508023879a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26650 : (runProg 6 (evenMask 217) (s26650,get4 s26650 0) p26650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h52 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26650 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4063 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z941,(R (R Z5035 u76 76) u126 126),Z941,Z941⟩,⟨Z2143,Z5869,Z2143,Z2143⟩,⟨(R u52 Z3073 52),Z6880,(R u52 Z3073 52),(R u52 Z3073 52)⟩⟩,⟨⟨(R u36 Z160 36),(R Z4425 u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1176 u88 88),Z5220,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2352,Z6130,Z2352,Z2352⟩,⟨Z3321,Z7081,Z3321,Z3321⟩⟩,⟨⟨Z369,Z4697,Z369,Z369⟩,⟨Z1412,(R (R Z5477 u38 38) u102 102),Z1412,Z1412⟩,⟨(R u113 Z2572 113),(R Z6395 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3560,(R Z7263 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4871 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u52 (R u36 Z1834 36) 52),(R (R (R Z5717 u38 38) u96 96) u102 102),(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2855,(R Z6734 u88 88),Z2855,Z2855⟩,⟨Z3761,(R Z7535 u88 88),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4116 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z973,(R (R (R Z5064 u38 38) u78 78) u102 102),Z973,Z973⟩,⟨(R u108 Z2174 108),Z5959,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3162 127),(R Z6911 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4480 u38 38) u93 93) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1204 u22 22),(R Z5266 u96 96),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6194 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,(R Z7138 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u1 Z415 1),(R Z4747 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5505 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u52 (R u36 Z2653 36) 52),Z6534,(R u52 (R u36 Z2653 36) 52),(R u52 (R u36 Z2653 36) 52)⟩,⟨Z3615,(R Z7319 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R (R Z4912 u38 38) u76 76) u78 78) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,(R (R Z5742 u96 96) u126 126),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z6755 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3830,Z7604,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4184 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R (R Z5129 u38 38) u78 78) u93 93) u102 102),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u108 Z2224 108),Z6007,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3241 63),Z6972,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4550 u96 96) u126 126),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z5304,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u49 Z2510 49),Z6242,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,(R Z7176 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z472,(R Z4801 u93 93),Z472,Z472⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5619 u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),Z6586,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3680,(R Z7405 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u79 Z751 79),(R Z4958 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2037 36),(R (R (R Z5795 u38 38) u102 102) u126 126),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2987 u26 26),(R Z6796 u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3876,(R Z7741 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z113,Z4242,Z113,Z113⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z5168 u78 78),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2318,Z6054,Z2318,Z2318⟩,⟨(R u63 Z3265 63),Z7036,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4615 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1369,(R Z5447 u93 93),Z1369,Z1369⟩,⟨(R u113 Z2535 113),Z6314,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3519,(R (R Z7214 u82 82) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z550 79),Z4836,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u36 Z1774 36),(R (R Z5660 u93 93) u96 96),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R (R Z2800 u102 102) u126 126),Z6670,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3719,(R Z7502 u88 88),Z3719,Z3719⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5004 u76 76) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2110,(R (R Z5812 u38 38) u102 102),Z2110,Z2110⟩,⟨(R u63 Z3025 63),(R Z6849 u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3992,(R Z7802 u104 104),Z3992,Z3992⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4079 u76 76) u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z951,(R (R Z5041 u76 76) u126 126),Z951,Z951⟩,⟨Z2153,Z5879,Z2153,Z2153⟩,⟨Z3101,Z6891,Z3101,Z3101⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4434 u38 38) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1181,Z5239,Z1181,Z1181⟩,⟨Z2360,(R Z6142 u104 104),Z2360,Z2360⟩,⟨Z3326,(R Z7087 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z378,Z4712,Z378,Z378⟩,⟨(R u90 Z1422 90),Z5481,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2594,Z6411,Z2594,Z2594⟩,⟨Z3575,(R (R Z7274 u82 82) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4875 u38 38) u102 102) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u38 38),(R (R (R Z5721 u38 38) u96 96) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u52 Z2872 52),Z6739,(R u52 Z2872 52),(R u52 Z2872 52)⟩,⟨Z3765,(R (R Z7548 u88 88) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4138 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u52 Z977 52),(R (R (R Z5093 u38 38) u78 78) u102 102),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R u108 Z2178 108),Z5966,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3183,(R Z6932 u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4518 u38 38) u96 96) u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1248,(R (R Z5279 u38 38) u102 102),Z1248,Z1248⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6202 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3418,Z7151,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4757 u78 78) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5587 u93 93) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u52 (R u36 Z2666 36) 52),(R Z6542 u104 104),(R u52 (R u36 Z2666 36) 52),(R u52 (R u36 Z2666 36) 52)⟩,⟨Z3619,Z7356,Z3619,Z3619⟩⟩,⟨⟨(R u15 Z734 15),(R Z4922 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2002,(R Z5747 u96 96),Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z6760 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3848,(R Z7617 u104 104),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4204,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z5144 u78 78) u96 96),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R u108 Z2269 108),Z6016,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3249 127),(R Z6994 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z300,(R (R Z4594 u38 38) u102 102),Z300,Z300⟩,⟨(R u94 (R u90 Z1327 90) 94),Z5310,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u49 Z2518 49),Z6258,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R Z7186 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z484 u26 26),Z4807,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1712,(R (R (R Z5624 u38 38) u102 102) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6595,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3689,Z7444,Z3689,Z3689⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4965 u76 76) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z2047 36),(R (R Z5800 u38 38) u102 102),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2991 u26 26),(R Z6802 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3881,(R Z7753 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4325 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1129,(R Z5175 u78 78),Z1129,Z1129⟩,⟨Z2328,Z6070,Z2328,Z2328⟩,⟨(R u63 Z3269 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4628,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z5452 u93 93),Z1389,Z1389⟩,⟨(R u113 Z2540 113),(R Z6350 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3525,(R Z7228 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z557 79),(R Z4846 u93 93),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1811,(R (R (R Z5673 u38 38) u93 93) u102 102),Z1811,Z1811⟩,⟨(R u63 Z2815 63),Z6713,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3735,(R Z7506 u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5009 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2116,(R (R (R Z5816 u38 38) u102 102) u126 126),Z2116,Z2116⟩,⟨(R u63 Z3037 63),Z6855,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R Z4004 u93 93),(R Z7822 u104 104),(R Z4004 u93 93),(R Z4004 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4088 u38 38) u76 76) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z964,(R Z5048 u76 76),Z964,Z964⟩,⟨(R Z2162 u44 44),Z5903,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u108 Z3113 108),Z6895,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4448,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1190,(R Z5246 u126 126),Z1190,Z1190⟩,⟨(R Z2369 u38 38),Z6163,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3372,(R Z7093 u88 88),Z3372,Z3372⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4733 u76 76) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5487 u126 126),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2610 49),Z6442,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3585,(R Z7288 u82 82),Z3585,Z3585⟩⟩,⟨⟨Z682,Z4891,Z682,Z682⟩,⟨Z1897,(R Z5728 u96 96),Z1897,Z1897⟩,⟨(R (R Z2906 u104 104) u116 116),Z6746,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3774,(R Z7555 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4148 u78 78) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,(R Z5099 u78 78),Z982,Z982⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨Z3198,(R Z6949 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z247,(R Z4524 u96 96),Z247,Z247⟩,⟨(R u90 Z1264 90),(R (R Z5283 u38 38) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2476 u44 44),(R Z6219 u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3434,(R Z7157 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z447 65),(R Z4765 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1629 u30 30),(R (R (R Z5599 u38 38) u96 96) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2701 49),Z6555,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3639,(R Z7382 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z741 15),(R Z4929 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2022,(R (R Z5751 u96 96) u126 126),Z2022,Z2022⟩,⟨(R u113 Z2953 113),Z6767,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3861,(R Z7653 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4218 u38 38) u102 102),Z88,Z88⟩,⟨(R Z1045 u22 22),(R (R (R Z5157 u38 38) u78 78) u102 102),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6026,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u127 Z3254 127),(R Z7009 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4602 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,(R (R Z5434 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u113 Z2527 113),Z6278,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3491,(R (R Z7203 u82 82) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4812 u126 126),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5637 u126 126),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2753,(R Z6630 u104 104),Z2753,Z2753⟩,⟨Z3697,(R Z7470 u104 104),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z763 15),(R Z4986 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2054 u38 38),(R (R Z5804 u38 38) u102 102),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3005,Z6817,Z3005,Z3005⟩,⟨Z3885,Z7765,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4334 u38 38) u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1136,(R (R Z5192 u78 78) u126 126),Z1136,Z1136⟩,⟨Z2339,Z6094,Z2339,Z2339⟩,⟨(R u63 Z3273 63),(R Z7052 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z354,Z4640,Z354,Z354⟩,⟨Z1394,(R Z5458 u96 96),Z1394,Z1394⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z6366 u88 88),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3545,(R Z7248 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z579,(R Z4853 u96 96),Z579,Z579⟩,⟨(R Z1815 u100 100),(R (R (R Z5678 u38 38) u93 93) u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2837 127),Z6719,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3745,(R Z7522 u88 88),Z3745,Z3745⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5022 u38 38) u76 76) u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2130,Z5847,Z2130,Z2130⟩,⟨(R u127 Z3051 127),(R Z6863 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨(R (R Z4016 u38 38) u102 102),Z7838,(R (R Z4016 u38 38) u102 102),(R (R Z4016 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4104 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5055 u76 76) u126 126),Z969,Z969⟩,⟨(R u108 Z2166 108),Z5954,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3127 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4462,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1200,(R Z5261 u96 96),Z1200,Z1200⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),(R Z6174 u82 82),(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨Z3382,Z7131,Z3382,Z3382⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4740 u76 76) u96 96),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R Z1469 u30 30),Z5496,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2635 113),(R Z6466 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3595,(R Z7308 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z693,Z4901,Z693,Z693⟩,⟨(R Z1919 u102 102),(R Z5736 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R Z6750 u82 82) u88 88),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3813,(R Z7590 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4168 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u52 Z988 52),(R Z5120 u78 78),(R u52 Z988 52),(R u52 Z988 52)⟩,⟨(R u108 Z2217 108),Z5994,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3235 63),(R Z6955 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4542 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1287 u93 93),Z5294,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u108 Z2492 108),(R Z6230 u82 82),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3451,Z7168,Z3451,Z3451⟩⟩,⟨⟨Z455,Z4780,Z455,Z455⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5605 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2713 49),Z6567,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3661,(R Z7401 u88 88),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4936 u76 76) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2028 u104 104),(R (R Z5791 u38 38) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,Z6791,Z2961,Z2961⟩,⟨Z3868,(R Z7672 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4224,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1053 86),(R (R (R Z5161 u38 38) u78 78) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2295,Z6038,Z2295,Z2295⟩,⟨(R u127 Z3260 127),(R Z7021 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4610 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1356,(R Z5442 u126 126),Z1356,Z1356⟩,⟨(R u113 Z2531 113),Z6298,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3498,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z518 15),Z4831,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1763 u102 102),(R Z5651 u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6646 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3704,(R (R Z7494 u88 88) u104 104),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R (R Z4993 u38 38) u76 76) u93 93) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2105,(R (R Z5808 u38 38) u102 102),Z2105,Z2105⟩,⟨(R Z3012 u126 126),Z6828,(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨(R Z3976 u76 76),(R Z7781 u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4360,(R u36 Z150 36),(R u36 Z150 36)⟩,⟨Z1153,(R (R Z5213 u38 38) u102 102),Z1153,Z1153⟩,⟨Z2345,Z6110,Z2345,Z2345⟩,⟨(R u127 Z3298 127),Z7067,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z365,Z4676,Z365,Z365⟩,⟨Z1402,(R (R Z5463 u96 96) u126 126),Z1402,Z1402⟩,⟨(R u49 Z2548 49),(R Z6378 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,(R Z7255 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4858 u96 96) u126 126),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u52 (R u36 Z1824 36) 52),(R Z5700 u93 93),(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u127 Z2847 127),Z6729,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,(R Z7527 u88 88),Z3756,Z3756⟩⟩,⟨⟨Z936,(R (R (R Z5026 u38 38) u76 76) u102 102),Z936,Z936⟩,⟨Z2135,(R Z5861 u126 126),Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6870,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4072 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z948,(R Z5038 u76 76),Z948,Z948⟩,⟨Z2144,(R Z5870 u126 126),Z2144,Z2144⟩,⟨(R u52 Z3086 52),Z6883,(R u52 Z3086 52),(R u52 Z3086 52)⟩⟩,⟨⟨(R u36 Z161 36),(R Z4426 u96 96),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨(R Z1177 u88 88),(R Z5221 u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2354,Z6131,Z2354,Z2354⟩,⟨Z3323,(R Z7083 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z372,Z4699,Z372,Z372⟩,⟨Z1413,(R (R Z5478 u38 38) u102 102),Z1413,Z1413⟩,⟨(R u113 Z2573 113),(R Z6398 u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3561,(R (R Z7265 u82 82) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4872 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u52 (R u36 Z1837 36) 52),(R (R (R Z5718 u38 38) u96 96) u102 102),(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨Z2859,Z6735,Z2859,Z2859⟩,⟨Z3762,(R (R Z7539 u88 88) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4118 u76 76) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u52 Z974 52),(R Z5066 u78 78),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R u108 Z2175 108),(R Z5961 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3164 127),(R Z6915 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4492 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1205 u22 22),(R (R Z5267 u96 96) u126 126),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6195 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,Z7144,Z3412,Z3412⟩⟩,⟨⟨(R u1 Z424 1),(R Z4748 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5506,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u52 (R u36 Z2655 36) 52),Z6535,(R u52 (R u36 Z2655 36) 52),(R u52 (R u36 Z2655 36) 52)⟩,⟨Z3616,Z7331,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4914 u76 76) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1983,(R Z5743 u96 96),Z1983,Z1983⟩,⟨(R u49 Z2921 49),(R Z6756 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3832,Z7611,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4194,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R (R Z5139 u38 38) u78 78) u96 96) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2229,Z6013,Z2229,Z2229⟩,⟨(R u63 Z3242 63),Z6976,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4590 u38 38) u102 102),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z5307,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u49 Z2511 49),Z6246,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z7178 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R Z480 u26 26),(R Z4802 u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5621 u38 38) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),Z6587,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3683,(R Z7407 u88 88),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z754 79),(R Z4962 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2038,(R (R Z5796 u38 38) u102 102),Z2038,Z2038⟩,⟨(R Z2988 u26 26),(R Z6797 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3878,(R Z7748 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4247,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1112 86),(R Z5169 u78 78),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2319,Z6062,Z2319,Z2319⟩,⟨(R u63 Z3266 63),(R (R Z7039 u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4616 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1375,(R Z5448 u93 93),Z1375,Z1375⟩,⟨(R u113 Z2536 113),Z6318,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3521,(R (R Z7220 u82 82) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4838 u93 93) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1785,(R (R Z5661 u93 93) u96 96),Z1785,Z1785⟩,⟨Z2806,Z6671,Z2806,Z2806⟩,⟨Z3721,(R Z7503 u88 88),Z3721,Z3721⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5006 u76 76) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2112,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2112,Z2112⟩,⟨(R u63 Z3031 63),Z6850,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3998,Z7813,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4080 u76 76) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z952,(R Z5042 u76 76),Z952,Z952⟩,⟨Z2154,Z5883,Z2154,Z2154⟩,⟨(R u108 Z3107 108),Z6892,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4436 u38 38) u102 102),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1187,Z5243,Z1187,Z1187⟩,⟨Z2361,Z6146,Z2361,Z2361⟩,⟨Z3327,(R (R Z7088 u88 88) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z380,(R Z4720 u126 126),Z380,Z380⟩,⟨(R u90 Z1424 90),Z5482,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u52 (R u49 Z2595 49) 52),Z6414,(R u52 (R u49 Z2595 49) 52),(R u52 (R u49 Z2595 49) 52)⟩,⟨Z3577,(R (R Z7276 u82 82) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z659 79),Z4879,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1893 u38 38),(R (R (R Z5722 u38 38) u96 96) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2875,Z6740,Z2875,Z2875⟩,⟨Z3769,(R (R Z7550 u88 88) u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4140 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u52 Z979 52),(R Z5094 u78 78),(R u52 Z979 52),(R u52 Z979 52)⟩,⟨Z2179,Z5970,Z2179,Z2179⟩,⟨Z3188,Z6937,Z3188,Z3188⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4519 u38 38) u96 96) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1256 u26 26),(R (R Z5280 u38 38) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6206 u82 82) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3420,(R Z7152 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4759 u38 38) u78 78) u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5589 u38 38) u93 93) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u52 (R u36 Z2667 36) 52),Z6546,(R u52 (R u36 Z2667 36) 52),(R u52 (R u36 Z2667 36) 52)⟩,⟨Z3620,Z7361,Z3620,Z3620⟩⟩,⟨⟨(R u15 Z735 15),(R Z4924 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2015,(R Z5748 u96 96),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z6762 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3849,Z7632,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4206 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R Z5145 u78 78) u96 96),(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R u108 Z2271 108),Z6022,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3250 127),Z7001,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4596 u38 38) u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1330 90),(R Z5311 u126 126),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2524 49),Z6262,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3467,(R (R Z7188 u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z485 u26 26),Z4809,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u36 Z1727 36),Z5634,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2744 113),Z6598,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3690,(R Z7446 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4980 u76 76) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z2048 36),(R (R (R Z5801 u38 38) u102 102) u126 126),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2994,(R Z6804 u88 88),Z2994,Z2994⟩,⟨Z3882,Z7755,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4326 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1130,(R Z5187 u78 78),Z1130,Z1130⟩,⟨Z2329,Z6078,Z2329,Z2329⟩,⟨(R u63 Z3270 63),(R Z7047 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4634,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1390,Z1390⟩,⟨Z2541,(R Z6354 u88 88),Z2541,Z2541⟩,⟨Z3536,(R Z7229 u82 82),Z3536,Z3536⟩⟩,⟨⟨Z567,(R (R (R Z4850 u38 38) u96 96) u102 102),Z567,Z567⟩,⟨(R Z1812 u100 100),(R (R (R Z5674 u38 38) u93 93) u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2824 63),(R Z6714 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3739,(R Z7508 u88 88),Z3739,Z3739⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5010 u76 76) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2121,(R Z5827 u126 126),Z2121,Z2121⟩,⟨(R u127 Z3045 127),Z6857,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R Z4006 u96 96),(R Z7828 u104 104),(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z965,(R Z5051 u76 76),Z965,Z965⟩,⟨(R u108 Z2163 108),Z5907,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3116 108),Z6899,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4454,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1191,(R (R (R Z5249 u38 38) u93 93) u102 102),Z1191,Z1191⟩,⟨Z2375,Z6166,Z2375,Z2375⟩,⟨Z3375,(R Z7094 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4736 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1464,Z5491,Z1464,Z1464⟩,⟨(R u113 Z2632 113),Z6446,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3589,(R Z7292 u82 82),Z3589,Z3589⟩⟩,⟨⟨Z684,Z4892,Z684,Z684⟩,⟨Z1911,(R Z5729 u96 96),Z1911,Z1911⟩,⟨(R (R Z2907 u88 88) u116 116),Z6747,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3794,(R Z7556 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4154 u38 38) u78 78) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z983 52),(R Z5100 u78 78),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z2211 u44 44),Z5983,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3199 u30 30),(R Z6951 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z249,(R Z4526 u96 96),Z249,Z249⟩,⟨(R u90 Z1265 90),(R (R (R Z5284 u38 38) u102 102) u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2477 u44 44),(R Z6225 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3436,Z7159,Z3436,Z3436⟩⟩,⟨⟨(R u65 Z449 65),Z4769,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1630 u30 30),(R Z5601 u96 96),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2705 49),Z6562,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3641,Z7387,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z742 79),(R Z4933 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2024 u104 104),(R (R Z5752 u96 96) u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),Z6775,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3863,(R Z7667 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4219 u38 38) u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5158 u38 38) u78 78) u102 102),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6027,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u127 Z3256 127),Z7012,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4604 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1343,Z5436,Z1343,Z1343⟩,⟨(R u113 Z2528 113),Z6286,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3493,(R (R Z7205 u82 82) u88 88),Z3493,Z3493⟩⟩,⟨⟨Z512,(R Z4826 u93 93),Z512,Z512⟩,⟨(R (R Z1760 u100 100) u102 102),Z5640,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2774 u38 38),(R Z6637 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3699,(R Z7473 u104 104),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z764 15),(R Z4988 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2083,(R (R Z5805 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u90 Z3006 90),Z6819,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3886,(R Z7776 u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4336 u38 38) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1141,Z5209,Z1141,Z1141⟩,⟨Z2342,Z6098,Z2342,Z2342⟩,⟨(R u63 Z3274 63),(R Z7054 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z356,(R Z4646 u126 126),Z356,Z356⟩,⟨Z1399,(R Z5460 u96 96),Z1399,Z1399⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z6370 u88 88),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3546,(R (R Z7250 u82 82) u104 104),Z3546,Z3546⟩⟩,⟨⟨Z586,(R Z4855 u96 96),Z586,Z586⟩,⟨Z1817,(R (R (R (R Z5679 u38 38) u93 93) u102 102) u126 126),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6724 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3746,(R Z7523 u88 88),Z3746,Z3746⟩⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5023 u38 38) u76 76) u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2131,(R Z5849 u126 126),Z2131,Z2131⟩,⟨(R u127 Z3056 127),(R Z6865 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4018,Z7839,Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4106 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R Z5058 u78 78),Z970,Z970⟩,⟨Z2167,Z5955,Z2167,Z2167⟩,⟨(R u63 Z3128 63),(R Z6905 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4464,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1201,(R Z5262 u96 96),Z1201,Z1201⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R Z6178 u82 82) u88 88),(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3392,Z7133,Z3392,Z3392⟩⟩,⟨⟨Z406,(R (R (R Z4742 u38 38) u76 76) u102 102),Z406,Z406⟩,⟨(R Z1470 u30 30),Z5501,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2636 113),Z6470,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3596,(R Z7310 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R Z694 u30 30),(R Z4902 u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1920 u102 102),(R (R Z5737 u96 96) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),(R Z6751 u82 82),(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩,⟨Z3814,Z7595,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4172 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u52 Z989 52),(R Z5124 u78 78),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u108 Z2218 108),Z5995,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3237 63),(R Z6958 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4544 u96 96),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z5297 u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u108 Z2493 108),(R Z6231 u82 82),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3452,Z7169,Z3452,Z3452⟩⟩,⟨⟨Z459,Z4781,Z459,Z459⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6570,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R Z7402 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4954 u76 76) u93 93),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2029,(R (R Z5792 u38 38) u102 102),Z2029,Z2029⟩,⟨Z2965,Z6792,Z2965,Z2965⟩,⟨Z3873,Z7733,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4230,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u86 Z1059 86),(R (R (R Z5162 u38 38) u78 78) u102 102),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2300,Z6042,Z2300,Z2300⟩,⟨(R u127 Z3261 127),Z7025,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z323,(R (R Z4612 u38 38) u102 102),Z323,Z323⟩,⟨Z1362,(R (R Z5443 u93 93) u96 96),Z1362,Z1362⟩,⟨(R u113 Z2532 113),Z6302,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3500,(R (R Z7209 u82 82) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z519 15),Z4832,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1765,(R (R (R (R Z5654 u38 38) u93 93) u96 96) u102 102),Z1765,Z1765⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6650 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3706,(R Z7495 u88 88),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4995 u76 76) u93 93),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2107,(R (R Z5809 u38 38) u102 102),Z2107,Z2107⟩,⟨Z3018,Z6839,Z3018,Z3018⟩,⟨Z3982,Z7792,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4362,(R u36 Z156 36),(R u36 Z156 36)⟩,⟨Z1154,Z5216,Z1154,Z1154⟩,⟨Z2347,(R Z6114 u88 88),Z2347,Z2347⟩,⟨(R (R Z3316 u96 96) u126 126),(R Z7068 u88 88),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z366,Z4684,Z366,Z366⟩,⟨Z1403,(R (R Z5473 u38 38) u102 102),Z1403,Z1403⟩,⟨(R u49 Z2549 49),(R Z6379 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3555,(R Z7256 u82 82),Z3555,Z3555⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4868 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u52 (R u36 Z1828 36) 52),(R Z5702 u93 93),(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u127 Z2849 127),Z6730,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,(R Z7529 u88 88),Z3758,Z3758⟩⟩,⟨⟨Z938,(R (R (R Z5027 u38 38) u76 76) u102 102),Z938,Z938⟩,⟨Z2136,Z5863,Z2136,Z2136⟩,⟨(R u127 Z3063 127),Z6872,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4077 u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,(R Z5039 u76 76),Z949,Z949⟩,⟨Z2145,(R Z5871 u126 126),Z2145,Z2145⟩,⟨(R Z3094 u44 44),(R Z6884 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z173,(R Z4427 u96 96),Z173,Z173⟩,⟨(R Z1179 u88 88),(R Z5236 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2355,Z6134,Z2355,Z2355⟩,⟨Z3324,(R Z7085 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z375,Z4704,Z375,Z375⟩,⟨Z1414,(R (R Z5479 u38 38) u102 102),Z1414,Z1414⟩,⟨(R u113 Z2575 113),Z6402,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3572,(R Z7270 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4873 u38 38) u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R u36 Z1840 36) u44 44),(R (R (R Z5719 u38 38) u96 96) u102 102),(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2863,Z6736,Z2863,Z2863⟩,⟨Z3763,(R Z7542 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4122 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z975,(R Z5070 u78 78),Z975,Z975⟩,⟨(R u108 Z2176 108),(R Z5962 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3175 u93 93) u126 126),(R Z6916 u82 82),(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4498 u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1208 u22 22),(R (R Z5277 u38 38) u102 102),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6198 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3415,(R Z7145 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z426 1),(R Z4749 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5507 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u52 (R u36 Z2661 36) 52),Z6538,(R u52 (R u36 Z2661 36) 52),(R u52 (R u36 Z2661 36) 52)⟩,⟨Z3617,(R Z7336 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4917 u76 76) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1998,(R Z5745 u96 96),Z1998,Z1998⟩,⟨(R u49 Z2929 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3842,(R Z7612 u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4196,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R Z5140 u78 78) u96 96),(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2230,Z6014,Z2230,Z2230⟩,⟨(R u63 Z3247 63),Z6981,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4592 u38 38) u102 102),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u90 Z1324 90),Z5308,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2514 49),Z6254,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3463,(R (R Z7181 u82 82) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4804 u38 38) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5622 u38 38) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6588,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3684,(R Z7410 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z757 79),(R Z4963 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2039,(R (R Z5798 u38 38) u102 102),Z2039,Z2039⟩,⟨(R Z2989 u26 26),(R (R Z6799 u88 88) u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3879,(R Z7750 u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4250 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z5170 u78 78),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2326,Z6063,Z2326,Z2326⟩,⟨(R u63 Z3267 63),(R Z7043 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4620 u38 38) u102 102) u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1381,(R Z5450 u93 93),Z1381,Z1381⟩,⟨(R u113 Z2537 113),Z6342,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3522,(R Z7225 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4840 u38 38) u93 93) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1808,(R (R (R Z5662 u93 93) u96 96) u126 126),Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z6710,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3724,(R Z7504 u88 88),Z3724,Z3724⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5007 u76 76) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2113,(R (R Z5814 u38 38) u102 102),Z2113,Z2113⟩,⟨(R u63 Z3035 63),Z6852,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z4000,(R Z7819 u104 104),Z4000,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4086 u38 38) u76 76) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z961,(R Z5044 u76 76),Z961,Z961⟩,⟨Z2155,(R Z5887 u82 82),Z2155,Z2155⟩,⟨(R u108 Z3109 108),Z6893,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R Z190 u100 100),Z4438,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1188,Z5244,Z1188,Z1188⟩,⟨Z2364,Z6154,Z2364,Z2364⟩,⟨Z3342,(R Z7089 u88 88),Z3342,Z3342⟩⟩,⟨⟨Z390,Z4722,Z390,Z390⟩,⟨Z1429,Z5484,Z1429,Z1429⟩,⟨(R u52 (R u49 Z2597 49) 52),Z6418,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3578,(R (R Z7277 u82 82) u104 104),Z3578,Z3578⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4883,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R Z1894 u38 38),(R (R (R Z5723 u38 38) u96 96) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u52 Z2878 52),(R Z6741 u104 104),(R u52 Z2878 52),(R u52 Z2878 52)⟩,⟨Z3771,(R (R Z7551 u88 88) u104 104),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4144 u78 78) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u52 Z980 52),(R Z5095 u78 78),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2182,(R Z5974 u88 88),Z2182,Z2182⟩,⟨Z3191,Z6945,Z3191,Z3191⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4520 u38 38) u96 96) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1259 u26 26),(R (R Z5281 u38 38) u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3432,(R Z7154 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u65 Z441 65),(R Z4763 u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1624,(R Z5591 u93 93),Z1624,Z1624⟩,⟨(R u52 Z2669 52),Z6547,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3632,(R Z7377 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4926 u76 76) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2016,(R (R Z5749 u96 96) u126 126),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z6763 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3854,Z7643,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4210 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5146 u78 78) u96 96),Z1023,Z1023⟩,⟨(R u108 Z2274 108),Z6023,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3252 127),(R Z7002 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4598 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5431 u93 93),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u113 Z2525 113),(R Z6266 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3488,(R (R Z7195 u82 82) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z495 90),Z4810,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1737 u38 38),Z5635,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2745 113),Z6599,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3692,Z7447,Z3692,Z3692⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4982 u38 38) u76 76) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z2049 36),(R (R Z5802 u38 38) u102 102),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u90 Z2995 90),(R Z6805 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3883,Z7758,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4327 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1132,(R Z5188 u78 78),Z1132,Z1132⟩,⟨Z2330,Z6079,Z2330,Z2330⟩,⟨(R u63 Z3271 63),(R Z7049 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4636,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,(R Z5456 u96 96),Z1392,Z1392⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z6362 u88 88),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3540,(R (R Z7231 u82 82) u104 104),Z3540,Z3540⟩⟩,⟨⟨Z568,(R Z4851 u96 96),Z568,Z568⟩,⟨(R Z1813 u100 100),(R (R (R Z5676 u38 38) u93 93) u102 102),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2826 63),Z6716,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3741,(R Z7510 u88 88),Z3741,Z3741⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5011 u76 76) u96 96) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2122,(R Z5837 u126 126),Z2122,Z2122⟩,⟨(R u127 Z3049 127),Z6859,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨(R Z4008 u96 96),(R Z7829 u104 104),(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4094 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z966,(R (R Z5053 u76 76) u126 126),Z966,Z966⟩,⟨(R u108 Z2164 108),Z5915,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3119 u116 116),Z6900,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z194,Z4456,Z194,Z194⟩,⟨Z1192,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1192,Z1192⟩,⟨(R (R Z2396 u78 78) u102 102),Z6167,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3378,Z7128,Z3378,Z3378⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4738 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1465,Z5492,Z1465,Z1465⟩,⟨(R u113 Z2633 113),Z6454,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3591,Z7297,Z3591,Z3591⟩⟩,⟨⟨Z689,Z4898,Z689,Z689⟩,⟨Z1912,(R (R Z5731 u96 96) u126 126),Z1912,Z1912⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6748 u82 82),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3800,(R Z7563 u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4156 u38 38) u78 78) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z985 52),(R (R Z5116 u78 78) u96 96),(R u52 Z985 52),(R u52 Z985 52)⟩,⟨(R Z2212 u44 44),Z5990,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3200 u30 30),(R (R Z6952 u88 88) u104 104),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z258,(R Z4538 u96 96),Z258,Z258⟩,⟨(R u90 Z1271 90),Z5288,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2478,(R Z6226 u82 82),Z2478,Z2478⟩,⟨Z3437,Z7161,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z450 65),(R Z4773 u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1631,(R Z5602 u96 96),Z1631,Z1631⟩,⟨(R u49 Z2706 49),Z6563,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3654,Z7393,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z743 79),(R Z4934 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2025 u104 104),(R (R Z5789 u38 38) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),Z6777,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3864,(R Z7669 u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4220 u38 38) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),(R (R (R Z5159 u38 38) u78 78) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6030,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨(R u127 Z3257 127),(R Z7016 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4606 u38 38) u102 102),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1345,Z5439,Z1345,Z1345⟩,⟨(R u113 Z2529 113),Z6290,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3495,(R (R Z7206 u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z513 15),(R Z4827 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5647,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6638 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3701,Z7484,Z3701,Z3701⟩⟩,⟨⟨(R u15 Z765 15),(R Z4989 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2084,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2084,Z2084⟩,⟨(R u90 Z3007 90),(R Z6822 u104 104),(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨(R Z3902 u78 78),(R Z7778 u104 104),(R Z3902 u78 78),(R Z3902 u78 78)⟩⟩⟩,⟨⟨⟨Z141,Z4344,Z141,Z141⟩,⟨Z1148,(R Z5210 u93 93),Z1148,Z1148⟩,⟨Z2343,(R Z6102 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3295 127),Z7058,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z357,(R Z4648 u126 126),Z357,Z357⟩,⟨Z1400,(R Z5461 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2546 49),(R (R Z6374 u88 88) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3547,(R Z7251 u82 82),Z3547,Z3547⟩⟩,⟨⟨(R Z587 u44 44),(R Z4856 u96 96),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u36 Z1819 36),(R Z5689 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2841 127),Z6725,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3747,(R (R Z7524 u88 88) u104 104),Z3747,Z3747⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5024 u38 38) u76 76) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2133,Z5850,Z2133,Z2133⟩,⟨(R u127 Z3057 127),(R Z6867 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4034,Z7851,Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4110 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z971,(R Z5060 u78 78),Z971,Z971⟩,⟨Z2168,Z5957,Z2168,Z2168⟩,⟨(R u63 Z3138 63),(R Z6908 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4468 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1202,(R Z5264 u96 96),Z1202,Z1202⟩,⟨Z2401,(R Z6182 u82 82),Z2401,Z2401⟩,⟨Z3394,Z7136,Z3394,Z3394⟩⟩,⟨⟨(R u1 Z411 1),(R Z4743 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1471 u30 30),Z5503,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2645 u116 116),Z6486,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3613,(R (R Z7313 u88 88) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4906 u76 76) u78 78),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1922 u102 102),(R Z5738 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,(R Z6752 u82 82),Z2912,Z2912⟩,⟨Z3817,Z7596,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4176 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u52 Z990 52),(R Z5125 u78 78),(R u52 Z990 52),(R u52 Z990 52)⟩,⟨(R u108 Z2219 108),Z5998,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3238 63),Z6965,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4546 u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u90 Z1317 90),Z5299,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2504 u104 104),Z6234,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3454,Z7172,Z3454,Z3454⟩⟩,⟨⟨Z460,Z4782,Z460,Z460⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5607 u96 96) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z6578,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3668,(R Z7403 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4955 u76 76) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z2035 36),(R (R Z5793 u38 38) u102 102),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2966,(R Z6793 u88 88),Z2966,Z2966⟩,⟨Z3874,(R Z7734 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4232,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1075 u93 93),(R (R (R Z5163 u38 38) u78 78) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2302,(R Z6046 u88 88),Z2302,Z2302⟩,⟨(R u127 Z3263 127),Z7026,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4613 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R (R (R Z5445 u38 38) u93 93) u102 102),Z1364,Z1364⟩,⟨(R u113 Z2533 113),Z6310,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,(R (R Z7211 u82 82) u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z530 15),Z4834,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u36 Z1770 36),(R (R Z5655 u93 93) u96 96),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u86 Z2783 86),Z6659,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3708,(R Z7499 u88 88),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4999 u76 76) u93 93),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2108,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2108,Z2108⟩,⟨(R u63 Z3023 63),(R Z6841 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3984,(R Z7797 u104 104),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z158,(R Z4368 u126 126),Z158,Z158⟩,⟨Z1155,Z5218,Z1155,Z1155⟩,⟨Z2348,Z6118,Z2348,Z2348⟩,⟨Z3317,Z7072,Z3317,Z3317⟩⟩,⟨⟨Z367,(R Z4692 u126 126),Z367,Z367⟩,⟨Z1404,(R (R Z5474 u38 38) u102 102),Z1404,Z1404⟩,⟨(R u49 Z2550 49),(R Z6386 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3557,(R (R Z7258 u82 82) u104 104),Z3557,Z3557⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4869 u38 38) u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u52 (R u36 Z1830 36) 52),(R Z5703 u93 93),(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u127 Z2850 127),(R Z6731 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3759,(R Z7530 u88 88),Z3759,Z3759⟩⟩,⟨⟨Z939,(R (R (R (R Z5028 u38 38) u76 76) u102 102) u126 126),Z939,Z939⟩,⟨Z2141,Z5864,Z2141,Z2141⟩,⟨Z3068,Z6873,Z3068,Z3068⟩,(R Z4061 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4078 u76 76) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,(R Z5040 u76 76),Z950,Z950⟩,⟨Z2146,(R Z5872 u126 126),Z2146,Z2146⟩,⟨(R u108 Z3100 108),(R Z6887 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z179,(R Z4428 u96 96),Z179,Z179⟩,⟨(R Z1180 u88 88),(R (R Z5238 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2358,Z6138,Z2358,Z2358⟩,⟨Z3325,(R Z7086 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z377,Z4710,Z377,Z377⟩,⟨(R Z1416 u26 26),(R (R (R Z5480 u38 38) u102 102) u126 126),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6410,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3574,(R (R Z7272 u82 82) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4874 u38 38) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1871,(R (R (R Z5720 u38 38) u96 96) u102 102),Z1871,Z1871⟩,⟨(R u52 Z2871 52),Z6738,(R u52 Z2871 52),(R u52 Z2871 52)⟩,⟨Z3764,(R (R Z7546 u88 88) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4132 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R (R Z5091 u78 78) u96 96),Z976,Z976⟩,⟨(R u108 Z2177 108),(R Z5963 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3182,Z6931,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4517 u38 38) u96 96) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5278 u38 38) u102 102),Z1235,Z1235⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6199 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3417,Z7150,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4750 u76 76) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5508 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u36 Z2664 36) 52),Z6539,(R u52 (R u36 Z2664 36) 52),(R u52 (R u36 Z2664 36) 52)⟩,⟨Z3618,(R Z7355 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4918 u76 76) u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2001,(R (R Z5746 u96 96) u126 126),Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z6758 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3847,(R Z7614 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4202,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z5142 u78 78) u96 96),(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2241,Z6015,Z2241,Z2241⟩,⟨(R u127 Z3248 127),Z6992,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4593 u38 38) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5309 u126 126),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u49 Z2515 49),Z6255,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3464,(R Z7184 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z483 u26 26),Z4806,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5623 u38 38) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6594,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,Z7422,Z3686,Z3686⟩⟩,⟨⟨Z758,(R Z4964 u76 76),Z758,Z758⟩,⟨Z2040,(R (R Z5799 u38 38) u102 102),Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R Z6800 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3880,(R Z7752 u104 104),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4324 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z5174 u78 78),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2327,Z6066,Z2327,Z2327⟩,⟨(R u63 Z3268 63),(R Z7044 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4626,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R Z5451 u93 93),Z1388,Z1388⟩,⟨(R u113 Z2538 113),Z6346,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3524,(R Z7226 u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z556 79),(R Z4845 u93 93),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1809,(R (R (R Z5672 u38 38) u93 93) u102 102),Z1809,Z1809⟩,⟨(R u63 Z2814 63),Z6711,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3733,(R (R Z7505 u88 88) u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5008 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2115,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2115,Z2115⟩,⟨(R u63 Z3036 63),Z6854,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z4002 u93 93),(R Z7821 u104 104),(R Z4002 u93 93),(R Z4002 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4087 u38 38) u76 76) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z963,(R Z5047 u76 76),Z963,Z963⟩,⟨Z2156,Z5891,Z2156,Z2156⟩,⟨Z3110,(R Z6894 u104 104),Z3110,Z3110⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4444,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1189,Z5245,Z1189,Z1189⟩,⟨Z2367,Z6155,Z2367,Z2367⟩,⟨Z3345,(R Z7091 u88 88),Z3345,Z3345⟩⟩,⟨⟨(R Z400 u88 88),(R Z4730 u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1435 90),Z5485,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u52 (R u49 Z2598 49) 52),Z6426,(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3579,(R Z7279 u82 82),Z3579,Z3579⟩⟩,⟨⟨Z676,Z4886,Z676,Z676⟩,⟨(R Z1896 u38 38),(R (R (R (R Z5724 u38 38) u96 96) u102 102) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2883,Z6744,Z2883,Z2883⟩,⟨Z3773,(R Z7553 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4146 u78 78) u96 96),Z35,Z35⟩,⟨Z981,(R Z5098 u78 78),Z981,Z981⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨Z3194,(R Z6947 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z244,(R Z4522 u96 96),Z244,Z244⟩,⟨(R Z1260 u26 26),(R (R Z5282 u38 38) u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2454,(R Z6211 u82 82),Z2454,Z2454⟩,⟨Z3433,(R Z7156 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z446 65),(R Z4764 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1627 u30 30),(R Z5595 u93 93),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2700,Z6554,Z2700,Z2700⟩,⟨Z3637,(R Z7379 u104 104),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4928 u38 38) u76 76) u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z2019,(R Z5750 u96 96),Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R Z6765 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3860,(R Z7645 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4217 u38 38) u102 102),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1037,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1037,Z1037⟩,⟨(R u108 Z2280 108),Z6025,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u127 Z3253 127),Z7008,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4600 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5432 u96 96),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u113 Z2526 113),Z6270,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3489,(R (R Z7202 u82 82) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z505 90),Z4811,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1758,Z5636,Z1758,Z1758⟩,⟨Z2750,Z6622,Z2750,Z2750⟩,⟨Z3694,Z7452,Z3694,Z3694⟩⟩,⟨⟨(R u15 Z762 15),(R Z4984 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2050,(R (R Z5803 u38 38) u102 102),Z2050,Z2050⟩,⟨(R u90 Z3001 90),(R Z6811 u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3884,Z7764,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4328 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1135,(R Z5190 u78 78),Z1135,Z1135⟩,⟨Z2338,Z6086,Z2338,Z2338⟩,⟨(R u63 Z3272 63),(R Z7051 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z353,Z4638,Z353,Z353⟩,⟨Z1393,(R Z5457 u96 96),Z1393,Z1393⟩,⟨(R u52 (R u49 Z2543 49) 52),(R Z6363 u88 88),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3542,(R Z7234 u82 82),Z3542,Z3542⟩⟩,⟨⟨Z576,(R Z4852 u96 96),Z576,Z576⟩,⟨(R Z1814 u100 100),(R (R (R Z5677 u38 38) u93 93) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2834 127),(R Z6717 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3743,(R Z7511 u88 88),Z3743,Z3743⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R (R (R Z5021 u38 38) u76 76) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2125,Z5844,Z2125,Z2125⟩,⟨(R u127 Z3050 127),Z6862,(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨(R (R Z4014 u38 38) u102 102),(R Z7832 u104 104),(R (R Z4014 u38 38) u102 102),(R (R Z4014 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4095 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,(R Z5054 u76 76),Z967,Z967⟩,⟨(R u108 Z2165 108),Z5931,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3124,(R Z6901 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z195 1),Z4460,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1199,(R Z5260 u96 96),Z1199,Z1199⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),(R Z6170 u82 82),(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨Z3380,(R Z7130 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4739 u76 76) u93 93),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R Z1468 u30 30),(R Z5493 u126 126),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2634 113),Z6458,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3593,(R Z7307 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R Z692 u30 30),(R Z4900 u126 126),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R Z1918 u102 102),(R Z5735 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6749 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3810,(R Z7566 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4160 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z986 52),(R (R (R Z5118 u38 38) u78 78) u102 102),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z2214 u44 44),Z5991,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3201 u30 30),(R Z6953 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4540 u96 96),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1277,Z5289,Z1277,Z1277⟩,⟨(R Z2479 u44 44),(R Z6227 u82 82),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3439,Z7162,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4775 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1659,(R Z5603 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2707 49),Z6566,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3656,(R Z7398 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u79 Z744 79),(R Z4935 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z2027 u104 104),(R (R Z5790 u38 38) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),Z6789,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3866,(R Z7671 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4222,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1052 86),(R (R (R Z5160 u38 38) u78 78) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6034 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u127 Z3259 127),(R Z7018 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4608 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1355,Z5440,Z1355,Z1355⟩,⟨(R u113 Z2530 113),(R Z6294 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3496,(R (R Z7207 u82 82) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4829 u38 38) u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1762 u100 100),(R Z5649 u126 126),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6640 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3703,(R Z7491 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4991 u76 76) u93 93) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2104,(R (R Z5807 u38 38) u102 102),Z2104,Z2104⟩,⟨(R u90 Z3011 90),Z6825,(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨(R Z3974 u76 76),(R Z7780 u104 104),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨Z146,Z4356,Z146,Z146⟩,⟨Z1151,(R Z5211 u96 96),Z1151,Z1151⟩,⟨Z2344,Z6106,Z2344,Z2344⟩,⟨(R u127 Z3296 127),Z7062,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z359,Z4659,Z359,Z359⟩,⟨Z1401,(R Z5462 u96 96),Z1401,Z1401⟩,⟨(R u49 Z2547 49),(R (R Z6375 u88 88) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3550,(R Z7253 u82 82),Z3550,Z3550⟩⟩,⟨⟨(R Z588 u44 44),(R Z4857 u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5699 u93 93),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u127 Z2846 127),Z6727,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3749,(R Z7525 u88 88),Z3749,Z3749⟩⟩,⟨⟨Z917,(R (R (R Z5025 u38 38) u76 76) u102 102),Z917,Z917⟩,⟨Z2134,(R Z5851 u126 126),Z2134,Z2134⟩,⟨(R u127 Z3061 127),(R Z6868 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4114 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z972,(R (R Z5062 u78 78) u96 96),Z972,Z972⟩,⟨(R u108 Z2173 108),Z5958,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3140 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4478 u38 38) u93 93) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1203 u22 22),(R Z5265 u96 96),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6186 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,Z7137,Z3395,Z3395⟩⟩,⟨⟨(R u1 Z414 1),(R Z4745 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1553,Z5504,Z1553,Z1553⟩,⟨(R u52 Z2652 52),Z6490,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3614,(R Z7318 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4910 u76 76) u78 78) u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z5740 u96 96),Z1923,Z1923⟩,⟨(R u49 Z2917 49),(R Z6754 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3823,(R Z7598 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4182 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1004,(R (R (R Z5127 u78 78) u93 93) u96 96),Z1004,Z1004⟩,⟨(R u108 Z2223 108),Z6006,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3239 63),Z6970,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4548 u96 96),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u90 Z1318 90),Z5300,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2509 49),(R Z6238 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R (R Z7174 u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z470,Z4800,Z470,Z470⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5618 u38 38) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),Z6579,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3670,(R (R Z7404 u88 88) u104 104),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4957 u38 38) u76 76) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z2036 36),(R (R Z5794 u38 38) u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2977,(R Z6794 u88 88),Z2977,Z2977⟩,⟨Z3875,Z7740,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4238,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R (R (R Z5164 u38 38) u78 78) u102 102) u126 126),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2317,Z6050,Z2317,Z2317⟩,⟨Z3264,Z7032,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4614 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R Z5446 u93 93),Z1366,Z1366⟩,⟨(R u113 Z2534 113),Z6311,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R (R Z7213 u82 82) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z531 15),Z4835,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1773 36),(R (R Z5656 u93 93) u96 96),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u86 Z2792 86),Z6667,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3716,(R Z7500 u88 88),Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2109,(R (R Z5811 u38 38) u102 102),Z2109,Z2109⟩,⟨(R u63 Z3024 63),Z6848,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3990,(R Z7799 u104 104),Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4424 u93 93),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1168,Z5219,Z1168,Z1168⟩,⟨Z2351,Z6122,Z2351,Z2351⟩,⟨Z3320,(R Z7075 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z368,Z4696,Z368,Z368⟩,⟨Z1411,(R (R Z5475 u38 38) u102 102),Z1411,Z1411⟩,⟨(R u49 Z2551 49),(R Z6394 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,(R Z7261 u82 82),Z3559,Z3559⟩⟩,⟨⟨Z618,(R (R Z4870 u38 38) u102 102),Z618,Z618⟩,⟨(R u36 Z1831 36),(R Z5705 u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2852 127),Z6733,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3760,(R (R Z7532 u88 88) u104 104),Z3760,Z3760⟩⟩,⟨⟨Z940,(R Z5033 u76 76),Z940,Z940⟩,⟨Z2142,Z5866,Z2142,Z2142⟩,⟨Z3071,Z6879,Z3071,Z3071⟩,(R Z4062 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26650 ok26650)
