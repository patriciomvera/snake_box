import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31812 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260743) (lf 1062958370958917644) (lf 57349)) (node (lf 819750800901554310) (lf 79170474704912) (lf 108858631045180) (lf 819750800901554310)) (node (lf 6107521035) (lf 98961684070444) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 1062939679261450276) (lf 7584210991) (lf 7584210991))) (node (node (lf 79174032212100) (lf 3416479) (lf 8117450179329202356244) (lf 79174032212100)) (node (lf 92484965266054652776169490) (lf 1116988373152940056) (lf 1098997064119681112) (lf 92484965266054652776169490)) (node (lf 8929206034056095482002) (lf 98961684168756) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 120953259155548) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840614172431630340) (lf 4496654376) (lf 990882084149493796) (lf 83418980840614172431630340)) (node (lf 7010591510958326464662) (lf 1116978477548273692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139035) (lf 1117024657037197376) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852565098911132447113276) (lf 7231925392399170682888) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 87971467575444) (lf 13422460963) (lf 8707691958588081111082) (lf 87971467575444)) (node (lf 33538661785629) (lf 810743593928343592) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315693605) (lf 860278797419986952) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 90163980304396) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3490135) (lf 120953259130892) (lf 1204363)) (node (lf 32438747504683) (lf 1135017066924834832) (lf 8707755023276515573828) (lf 32438747504683)) (node (lf 5033730061) (lf 1116994970222805036) (lf 5033730061) (lf 5033730061)) (node (lf 7584194665) (lf 882810541734133802) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624500363) (lf 89619861864464) (lf 972858890352525332) (lf 13624500363)) (node (lf 31339638579221) (lf 5637668888) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045637) (lf 109963377115190) (lf 64327672045637) (lf 64327672045637)) (node (lf 66527500640313) (lf 945830694041518088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12282159239) (lf 13086752812) (lf 909817291662245924) (lf 12282159239)) (node (lf 35737953542185) (lf 837755298235498524) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605853) (lf 1080983770759037018) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007711) (lf 1062924286098374664) (lf 1007711) (lf 1007711))) (node (node (lf 1319055) (lf 1117005968225271886) (lf 8707755008982864412714) (lf 1319055)) (node (lf 11806492703664705601592) (lf 102258876825640) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 93464864047116) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 945847186716147724) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3309923) (lf 7231871355800711905300) (lf 4630814725)) (node (lf 33538124898317) (lf 85766202163224) (lf 9002983993249698086980) (lf 33538124898317)) (node (lf 5302214727) (lf 113255335444524) (lf 5302214727) (lf 5302214727)) (node (lf 16577880275) (lf 891820484734795844) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 107214597963800) (lf 8707610890496253411364) (lf 11745222795)) (node (lf 64325524299797) (lf 1135020364117164056) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804250415255) (lf 1135009369000771642) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 8117233999950018412552) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252200188107194376) (lf 927848737299611694) (lf 8707628905994274553894) (lf 84628054252200188107194376)) (node (lf 1531963) (lf 1117002669220626460) (lf 1531963) (lf 1531963)) (node (lf 17181671640) (lf 9150566958536455831630) (lf 17181671640) (lf 17181671640)) (node (lf 8658067569) (lf 9002920909869565952008) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813393) (lf 1080983770423492698) (lf 945857082320977976) (lf 10805813393)) (node (lf 109964384813188) (lf 117661166649384) (lf 109964384813188) (lf 109964384813188)) (node (lf 7449976939) (lf 120959097602060) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 97860561813516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 3195253) (lf 7969822183543728963604) (lf 13355786375)) (node (lf 11745452175) (lf 136347495235608) (lf 8707854105766852788298) (lf 11745452175)) (node (lf 925713) (lf 1135026961187029036) (lf 925713) (lf 925713)) (node (lf 136905641320629) (lf 990900776048754758) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 89620667170844) (lf 8707664933691781955620) (lf 10134659219)) (node (lf 1098977826827436180) (lf 109961632088092) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885015) (lf 113255335444544) (lf 16711885015) (lf 16711885015)) (node (lf 16846250203) (lf 6789149491433807593480) (lf 16846250203) (lf 16846250203))) (node (node (lf 8043618171440365453450) (lf 1116999922454822970) (lf 7748515307749944885286) (lf 8043618171440365453450)) (node (lf 35738222026805) (lf 9298140883638609985564) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892547) (lf 9150666042126304673878) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 801722100888010764) (lf 3285391) (lf 3285391))) (node (node (lf 88255274378863047984037892) (lf 702640709660016656) (lf 7969903268128231079992) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 1135024762163740712) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930605) (lf 972858889748545556) (lf 68727060930605) (lf 68727060930605)) (node (lf 3277117) (lf 111055640952844) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3490125) (lf 990902974870536204) (lf 155655)) (node (lf 8486322024707295297670) (lf 9150395787665754980368) (lf 111057654333500) (lf 8486322024707295297670)) (node (lf 120410416439435) (lf 1135006070465789996) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 860288695038050342) (lf 16175194343) (lf 16175194343))) (node (node (lf 109960827576454) (lf 3359103) (lf 7748524305053594992660) (lf 109960827576454)) (node (lf 100617462112403) (lf 927840484519739416) (lf 100617462112403) (lf 100617462112403)) (node (lf 51132995625029) (lf 981894682009878580) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 134148204068959) (lf 16577880279) (lf 16577880279))) (node (node (lf 810733704834072708) (lf 13086752808) (lf 7453367401470543560740) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 810733699129049116) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407790235) (lf 963883583377424462) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 828737102253850632) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 270363) (lf 119860190535770) (lf 909820588183748650) (lf 270363)) (node (lf 95507501207548606221221916) (lf 819754091852234792) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16443613413) (lf 891787499385962504) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 945846087204503564) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597587) (lf 3277145) (lf 1099008059235991564) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 9150512881256066826256) (lf 8117477227315245695044) (lf 90068884478223274941366282)) (node (lf 761925) (lf 117653516058668) (lf 761925) (lf 761925)) (node (lf 140753663541484) (lf 1062947375842844722) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1946296333) (lf 927831143100301328) (lf 9003001981259928535060) (lf 1946296333)) (node (lf 64325524299827) (lf 136347495432216) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762089264516544363790356) (lf 109963377279030) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 113643491687329514818043960) (lf 1062924286097981448) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13745439023113) (lf 10939433004) (lf 945846088681275428) (lf 13745439023113)) (node (lf 66524279119913) (lf 9297996768450533867548) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369885) (lf 1135039060915486832) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 7969876220142187741192) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 117658683621460) (lf 828760191998033970) (lf 1564827)) (node (lf 565315) (lf 1116994970222805032) (lf 565315) (lf 565315)) (node (lf 15503777959) (lf 12818284556) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 828755793682972684) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3260777) (lf 765693304540315668) (lf 11074183301)) (node (lf 59927477723173) (lf 1116978477548142616) (lf 1062957271447568452) (lf 59927477723173)) (node (lf 131405532717255) (lf 1135020364117164076) (lf 131405532717255) (lf 131405532717255)) (node (lf 16309182643) (lf 945863680263340100) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 113262784528408) (lf 7231889378995314442276) (lf 13892968591)) (node (lf 134702591025331) (lf 138546787287064) (lf 134702591025331) (lf 134702591025331)) (node (lf 972895731106496662) (lf 8043744288718243676218) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056315) (lf 6125057697579801018376) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 1135002774548742190) (lf 7305739406784581795878) (lf 6107144219)) (node (lf 94905178124558541550665770) (lf 8043708243428550230044) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17181638816) (lf 9298276019115222040654) (lf 17181638816) (lf 17181638816)) (node (lf 8657969217) (lf 9002956938666584981512) (lf 8657969217) (lf 8657969217))) (node (node (lf 303139) (lf 1135043458626453624) (lf 1098979471933276216) (lf 303139)) (node (lf 1630279) (lf 138551887888424) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 129755190755340) (lf 16040960235) (lf 16040960235)) (node (lf 3162419) (lf 101159096745996) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 9002839851673342902292) (lf 13355901063)) (node (lf 131403384971431) (lf 100059182366744) (lf 9003074068540780544074) (lf 131403384971431)) (node (lf 63227757764691) (lf 6715425586424339398702) (lf 63227757764691) (lf 63227757764691)) (node (lf 136905641205941) (lf 972888576562495562) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013723795) (lf 927848736091652124) (lf 7305739405685070168100) (lf 12013723795)) (node (lf 30239992635415) (lf 1134992876326158364) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1117005965339246656) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 8707610875103090622472) (lf 2072701) (lf 2072701))) (node (node (lf 33537319477269) (lf 113260637044800) (lf 891803992664358950) (lf 33537319477269)) (node (lf 33539064504365) (lf 98959536521256) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925283) (lf 12818571276) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 891794094777597964) (lf 3350935) (lf 3350935))) (node (node (lf 125356406513826) (lf 7600761199080276983824) (lf 9002956965054864048184) (lf 125356406513826)) (node (lf 119310502125765) (lf 810743593928343596) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091627) (lf 1098959680724262932) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440961) (lf 6979813388) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 972892974139195404) (lf 1138821)) (node (lf 31338833174537) (lf 109960826978320) (lf 118754235842620) (lf 31338833174537)) (node (lf 1053955576127045770) (lf 963870381587218476) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943791) (lf 891817740720455718) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033271307) (lf 3506559) (lf 909808495569223700) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 981884780365135896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 1080962874132299828) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 747672307484426248) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 138549404860456) (lf 882795693897973796) (lf 810733704834072708)) (node (lf 31339772813337) (lf 9150395794262824747036) (lf 31339772813337) (lf 31339772813337)) (node (lf 1126020867820175514) (lf 117661166649428) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104664527069) (lf 7969822176946659196936) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 221199) (lf 138551888470140) (lf 1062942977796046890) (lf 221199)) (node (lf 532543) (lf 927840484519739432) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 1098983321566609416) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 1062939679260966924) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 7231862348601457147924) (lf 1409359877)) (node (lf 837765199679471754) (lf 8043744265628499492880) (lf 7969939303522319876164) (lf 837765199679471754)) (node (lf 761869) (lf 138546787123244) (lf 761869) (lf 761869)) (node (lf 7852679219) (lf 105015709335608) (lf 7852679219) (lf 7852679219))) (node (node (lf 80999653353768227677749252) (lf 1080971122617221136) (lf 6272640672762163413028) (lf 80999653353768227677749252)) (node (lf 33538930286629) (lf 117661166649368) (lf 33538930286629) (lf 33538930286629)) (node (lf 47834326425623) (lf 1117002670965456950) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905775554745) (lf 6272559592575707807752) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 48929945329673) (lf 119859854393388) (lf 8707836070477622345764) (lf 48929945329673)) (node (lf 66524816023577) (lf 1080949679992602652) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980353181) (lf 1080977167783460942) (lf 16980353181) (lf 16980353181)) (node (lf 2056439) (lf 9002893888271801679880) (lf 2056439) (lf 2056439))) (node (node (lf 855771900466610318) (lf 136352529055828) (lf 97863514685490) (lf 855771900466610318)) (node (lf 1614019) (lf 5637668904) (lf 1614019) (lf 1614019)) (node (lf 66527500738601) (lf 107758515421196) (lf 66527500738601) (lf 66527500738601)) (node (lf 3211559) (lf 909820588183601164) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3244397) (lf 801722101559345172) (lf 1006706695)) (node (lf 1433647) (lf 102258474024984) (lf 1062958370959196230) (lf 1433647)) (node (lf 130855776895174) (lf 136347495596076) (lf 130855776895174) (lf 130855776895174)) (node (lf 68727597867061) (lf 107759119622212) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9731956873) (lf 136352529055768) (lf 7969759141945038684196) (lf 9731956873)) (node (lf 101716973625493) (lf 1135024762163740696) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 9298276008120105762874) (lf 1777753) (lf 1777753)) (node (lf 8389615675) (lf 7305649318299359805448) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361547) (lf 107214598209590) (lf 8707691956389057855526) (lf 10537361547)) (node (lf 138001260109995) (lf 963856087936303132) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 1135024762163740756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 990866691792273416) (lf 17249018097) (lf 17249018097))) (node (node (lf 1351843) (lf 819734300642705424) (lf 7969876246530466807864) (lf 1351843)) (node (lf 12027736550504384708614) (lf 1135020364117164072) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943819) (lf 738671709124853780) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 945857082320945164) (lf 3424567) (lf 3424567)))) (node (node (node (lf 22541666164743) (lf 3424633) (lf 945837291111677972) (lf 22541666164743)) (node (lf 1425552) (lf 113254932512792) (lf 8707854110164899299410) (lf 1425552)) (node (lf 102158438020455122562727954) (lf 6863008549512073887796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863540) (lf 972892974609006674) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14161436819) (lf 963877533110681628) (lf 828752498369429540) (lf 14161436819)) (node (lf 135802102669491) (lf 837755296490553372) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961290) (lf 136347495596096) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926889492541) (lf 765686707470549000) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51131384569869) (lf 117660831105088) (lf 972868785957175334) (lf 51131384569869)) (node (lf 68723570860077) (lf 13422133288) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 12818571324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 990873288056143884) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 810727101253877776) (lf 1062950674377801784) (lf 1368103)) (node (lf 118760746303684) (lf 109962840096812) (lf 118760746303684) (lf 118760746303684)) (node (lf 131957302051044) (lf 882810541331480612) (lf 131957302051044) (lf 131957302051044)) (node (lf 3547567) (lf 909834881834975244) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3342675) (lf 990910671452045324) (lf 1138823)) (node (lf 57728185999397) (lf 109960827142160) (lf 1062970465587003452) (lf 57728185999397)) (node (lf 893003) (lf 109963645501484) (lf 893003) (lf 893003)) (node (lf 8855513644349823500462) (lf 1062954526560845862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 89619861667856) (lf 8117513229723985657876) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 102260219002904) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076821) (lf 9150548929844295155764) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621122665) (lf 74770817318920) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 98960543219756) (lf 891802893152731172) (lf 5838675991)) (node (lf 66524816023607) (lf 7896026204447548293148) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 138551887888468) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 9002839845076273135624) (lf 1056891) (lf 1056891))) (node (node (lf 778255) (lf 963883583041880142) (lf 7969876238833885413418) (lf 778255)) (node (lf 1564859) (lf 837769590141796392) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 105014366601228) (lf 7986815079) (lf 7986815079)) (node (lf 3359007) (lf 91263491948556) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 8707601874500905631764) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 85764591550488) (lf 9002956971651933814852) (lf 8633913991695749628042)) (node (lf 7315431437) (lf 119860189937708) (lf 7315431437) (lf 7315431437)) (node (lf 16577896691) (lf 120952655151164) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956875) (lf 107212852920344) (lf 7305658340891777351716) (lf 9731956875)) (node (lf 64325255864357) (lf 113255335444504) (lf 64325255864357) (lf 64325255864357)) (node (lf 135804250415315) (lf 102260219052090) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641107641) (lf 7305577260705321746440) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 84628054144109948558278664) (lf 837765199141748782) (lf 1098968476817358884) (lf 84628054144109948558278664)) (node (lf 136351858475188) (lf 109961632448540) (lf 136351858475188) (lf 136351858475188)) (node (lf 778319) (lf 8855401038958056620110) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 9002902895471056437256) (lf 1958079) (lf 1958079))) (node (node (lf 4362346525) (lf 1080981571400237142) (lf 1098976173398753330) (lf 4362346525)) (node (lf 1613893) (lf 136347495432232) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004648) (lf 115461539381260) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3244331) (lf 93465468026892) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 7231952420594004721684) (lf 4765048839)) (node (lf 11142112669538808283150) (lf 5637472280) (lf 8707809069770579001418) (lf 11142112669538808283150)) (node (lf 1071970524325265550) (lf 1117010363385823276) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 112434676557187077582389300) (lf 1098986074036666436) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3422724115) (lf 878297595318222876) (lf 9002776810074652622884) (lf 3422724115)) (node (lf 828761849185206420) (lf 85764860084252) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526426865689) (lf 119860189937728) (lf 66526426865689) (lf 66526426865689)) (node (lf 16980599003) (lf 738665112659066888) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698111123) (lf 107214866481210) (lf 91266444918822) (lf 14698111123)) (node (lf 1126004372998078634) (lf 8043744272225569259548) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876163) (lf 1135043453861691476) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1098953083654569992) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 79170474541072) (lf 9002893914660080746552) (lf 1351717)) (node (lf 127008023060679) (lf 136347495596072) (lf 127008023060679) (lf 127008023060679)) (node (lf 15772246187) (lf 882786897200971796) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 1062950674377408524) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740061028098951421958) (lf 3187075) (lf 1098959680723976212) (lf 9740061028098951421958)) (node (lf 1466419) (lf 131948911886360) (lf 990910672257384536) (lf 1466419)) (node (lf 1089990970954113218) (lf 900822192135553076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 990910671653404760) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 1116999920441557020) (lf 891802890870947876) (lf 46731190542357)) (node (lf 100617327796375) (lf 85767544471580) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439179) (lf 1117010363385823296) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 765686710423339016) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663780156267462668) (lf 138549404860480) (lf 828755793951522858) (lf 85837127663780156267462668)) (node (lf 68723839311925) (lf 119852807585832) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047258181) (lf 74773166129160) (lf 7047258181) (lf 7047258181)) (node (lf 3178773) (lf 747687700647411724) (lf 3178773) (lf 3178773))) (node (node (lf 88859811084653856798556166) (lf 1116971880478474256) (lf 990899676335603772) (lf 88859811084653856798556166)) (node (lf 118760746287240) (lf 819754091852234796) (lf 118760746287240) (lf 118760746287240)) (node (lf 1957999) (lf 945846088077295652) (lf 1957999) (lf 1957999)) (node (lf 3293509) (lf 107759119400972) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 1098987168514752524) (lf 90117)) (node (lf 1035927981531652258) (lf 1080943082922672144) (lf 1062958370958917692) (lf 1035927981531652258)) (node (lf 58829174300683) (lf 963869282075574316) (lf 58829174300683) (lf 58829174300683)) (node (lf 7449731119) (lf 1098968476817285156) (lf 7449731119) (lf 7449731119))) (node (node (lf 900799099506311300) (lf 3441021) (lf 882786897804951572) (lf 900799099506311300)) (node (lf 92487031301390908245950482) (lf 819754091852234776) (lf 9003074076237361938520) (lf 92487031301390908245950482)) (node (lf 48933972369477) (lf 1116991671687970868) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 1062970465587028060) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 95668450738216) (lf 90166933291044) (lf 83418980840616371454885892)) (node (lf 9076653869361651925158) (lf 1134992876326191132) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 1135039055815114816) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 7748434226463977652232) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120957017759898) (lf 13423108180) (lf 9002839863767970807850) (lf 120957017759898)) (node (lf 68723570810925) (lf 837765192095219752) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852564549) (lf 74773166522376) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 882795691481792524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335435) (lf 3539287) (lf 1062970465587003404) (lf 1335435)) (node (lf 58827026571307) (lf 927820693713305616) (lf 9002902928456405270596) (lf 58827026571307)) (node (lf 7315628107) (lf 1135009369000722476) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242088) (lf 882798991828877354) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 909820593553129611) (lf 107212047908880) (lf 8707836061681529323540) (lf 909820593553129611)) (node (lf 64325255864371) (lf 117653516058648) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 981884780365217846) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943320) (lf 972852292208394248) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 13423108140) (lf 8707773020082839044132) (lf 14429642887)) (node (lf 35737953542169) (lf 7896044218846057807900) (lf 35737953542169) (lf 35737953542169)) (node (lf 8389369941) (lf 1117012567778066522) (lf 8389369941) (lf 8389369941)) (node (lf 974943) (lf 1098953083654209544) (lf 974943) (lf 974943))) (node (node (lf 1564833) (lf 1117005970372755534) (lf 909820590197129258) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 109963645501480) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 105015306240012) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 91266444738572) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 7748380189865518874644) (lf 10000343173)) (node (lf 59927477723179) (lf 109961631989784) (lf 990899677141106756) (lf 59927477723179)) (node (lf 7449731143) (lf 963883575726948396) (lf 7449731143) (lf 7449731143)) (node (lf 16577880243) (lf 909834889686761540) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 13086752792) (lf 9002758795676143108132) (lf 13892706443)) (node (lf 64324987297813) (lf 117653516222488) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 1135017069743407162) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521802424) (lf 666607518621007880) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269787) (lf 107214061338670) (lf 801731997163995174) (lf 1269787)) (node (lf 33539064487979) (lf 1135017067730141212) (lf 33539064487979) (lf 33539064487979)) (node (lf 14765719712) (lf 9298140911126400680014) (lf 14765719712) (lf 14765719712)) (node (lf 8658067521) (lf 7969939270536971042824) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319069) (lf 1117012567442522202) (lf 972878680487854136) (lf 1319069)) (node (lf 1026930679425286276) (lf 119860189937704) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 120952655151116) (lf 7315742795) (lf 7315742795)) (node (lf 3408175) (lf 882803388063301644) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208351879) (lf 3228021) (lf 8117396136133673811988) (lf 11208351879)) (node (lf 16040452267) (lf 138546786926616) (lf 9003002010946742485066) (lf 16040452267)) (node (lf 184725470298128) (lf 1117024657037197356) (lf 184725470298128) (lf 184725470298128)) (node (lf 139104664576181) (lf 108858631249990) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403094675) (lf 107212853215260) (lf 9002812838871671652388) (lf 10403094675)) (node (lf 1098979476296204436) (lf 85767544438812) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 136903762043081) (lf 963883575726948416) (lf 136903762043081) (lf 136903762043081)) (node (lf 16846250171) (lf 747672308961034248) (lf 16846250171) (lf 16846250171))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 882796793409601574) (lf 1286173)) (node (lf 35738222026797) (lf 9298239962830412316700) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 9298239994716249522262) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 828743699054886924) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 6641530507245635469328) (lf 8117477220718175928376) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 1117012562409111592) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194605) (lf 990873288258060308) (lf 7584194605) (lf 7584194605)) (node (lf 3350935) (lf 115454224334860) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 111057654333452) (lf 155659)) (node (lf 31338833174565) (lf 819734301314039824) (lf 115455700910140) (lf 31338833174565)) (node (lf 129207314768011) (lf 837769590141796396) (lf 129207314768011) (lf 129207314768011)) (node (lf 16175194319) (lf 105014501015590) (lf 16175194319) (lf 16175194319))) (node (node (lf 109960827576452) (lf 3383707) (lf 8707754996888236507156) (lf 109960827576452)) (node (lf 133602945179827) (lf 1116991671687872536) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327672045651) (lf 1117002670831239220) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 1099008059235991647) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 13423370280) (lf 7748515306650433257508) (lf 85771907383428)) (node (lf 1515577) (lf 900818891990007836) (lf 1515577) (lf 1515577)) (node (lf 1126020867820241098) (lf 981897981886939214) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224719085) (lf 7231952413996934955016) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 270359) (lf 119860190797914) (lf 972870983906459690) (lf 270359)) (node (lf 95509714830349899919687724) (lf 837768490630152232) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15906676933) (lf 972852292678778888) (lf 15906676933) (lf 15906676933)) (node (lf 3277083) (lf 972867685371379724) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 6272631656766815633428) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 9298086833846011674640) (lf 909834883848290372) (lf 90068884532266470469812234)) (node (lf 892997) (lf 119852807749676) (lf 892997) (lf 892997)) (node (lf 1990771) (lf 105015708975160) (lf 1990771) (lf 1990771))) (node (node (lf 3020038157) (lf 89619862028304) (lf 1062930883168501780) (lf 3020038157)) (node (lf 29140480991253) (lf 138546787123224) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 963880283634581558) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955258445145505848) (lf 1098953083653816328) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 31337759301653) (lf 13086916652) (lf 8707809048879858073636) (lf 31337759301653)) (node (lf 66524279119897) (lf 109961632284700) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980353243) (lf 1135043458961997944) (lf 16980353243) (lf 16980353243)) (node (lf 2105591) (lf 8117450172732132589576) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 117660831105108) (lf 7231952437086679138354) (lf 1237135)) (node (lf 581699) (lf 1135009369000722472) (lf 581699) (lf 581699)) (node (lf 1108016365720617126) (lf 6375833612) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3309861) (lf 93462515236876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 7231889370199221420052) (lf 13221666949)) (node (lf 59926403915789) (lf 2953117720) (lf 1098986069003403332) (lf 59926403915789)) (node (lf 113813078204559) (lf 117653516222508) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 972885278027612228) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 13086916632) (lf 7305676355290286866468) (lf 1187857)) (node (lf 99517816152213) (lf 981902372551442456) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108004270019068054) (lf 9150548933142830039098) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8389615731) (lf 6272631650169745866760) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 109964250480692) (lf 7453313359374526644262) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 8855364982673246896156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843877) (lf 981902372551442516) (lf 843877) (lf 843877)) (node (lf 17249050873) (lf 8117540244724680163336) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 702640708586242064) (lf 7305793459875714990136) (lf 319523)) (node (lf 12027736550504854511682) (lf 113255335444520) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846266603) (lf 129749620613132) (lf 16846266603) (lf 16846266603)) (node (lf 3227955) (lf 882806686598234124) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 882786895388966932) (lf 13356032135)) (node (lf 131403384971407) (lf 102258474057752) (lf 8707836095766389784658) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 6862999539014284247086) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104664461493) (lf 111057654505546) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161207443) (lf 89620667334684) (lf 7453313358275015016484) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 783712100156801052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 1135020364117164096) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 9002758780282980319240) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537050976269) (lf 113262784528448) (lf 8707755006783841157158) (lf 33537050976269)) (node (lf 33539064504349) (lf 100059182366760) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990851) (lf 105013293342740) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 909808493555515404) (lf 3178761) (lf 3178761))) (node (node (lf 125355399856260) (lf 702640712344371216) (lf 972878681561825336) (lf 125355399856260)) (node (lf 110514274869385) (lf 819750793317302316) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091621) (lf 860278799299035172) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 129749620326412) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3195219) (lf 115455700910092) (lf 1204357)) (node (lf 57728185999399) (lf 963849490866372624) (lf 1062968266563715132) (lf 57728185999399)) (node (lf 1053962173196812426) (lf 1080963973643681836) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911055) (lf 945860936248999974) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885804043) (lf 3539327) (lf 8707773011286746021908) (lf 2885804043)) (node (lf 8929061901273753084066) (lf 1116992771199516696) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 1116991671688134708) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 765686706262343688) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966516703364) (lf 95668450738220) (lf 8707745998485074772004) (lf 98966516703364)) (node (lf 66524279136309) (lf 9297969746852769595420) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126020317460381850) (lf 119860189937748) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975724) (lf 8117396129536604045320) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 778267) (lf 113260637093966) (lf 7305793452179133595690) (lf 778267)) (node (lf 516155) (lf 98961684070440) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 1098953083654496264) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 1098968476816801804) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 7453223277486374420500) (lf 2483101701)) (node (lf 1053944579064422562) (lf 8855401004873196158992) (lf 8117513256112264724548) (lf 1053944579064422562)) (node (lf 892941) (lf 113263120072748) (lf 892941) (lf 892941)) (node (lf 7986896947) (lf 107764957872188) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301723147) (lf 1116982327450206224) (lf 6789149506826970382372) (lf 5301723147)) (node (lf 33538930286613) (lf 119860189937688) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511432038939215151126) (lf 8043708257722201391158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775325369) (lf 6789068426640514777096) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48932092846101) (lf 136350381572140) (lf 990882084955062308) (lf 48932092846101)) (node (lf 66524279021593) (lf 1116978477548437532) (lf 66524279021593) (lf 66524279021593)) (node (lf 138553297944732) (lf 1117005965339295822) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056431) (lf 7969885227341442498568) (lf 2056431) (lf 2056431))) (node (node (lf 1318945) (lf 138551552344148) (lf 1062947375842558002) (lf 1318945)) (node (lf 1630403) (lf 117653516058664) (lf 1630403) (lf 1630403)) (node (lf 66528037642281) (lf 108858027065356) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309863) (lf 945849385739436044) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3211631) (lf 8707664924895688933396) (lf 2617319431)) (node (lf 25841409253391) (lf 4295295000) (lf 1098987168515031110) (lf 25841409253391)) (node (lf 113813011087502) (lf 138546787287084) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528306045013) (lf 1062957271447273535) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10805715081) (lf 89620666974236) (lf 8117333094534983532580) (lf 10805715081)) (node (lf 134702591025317) (lf 1117012562409111576) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526426882133) (lf 113263120072768) (lf 66526426882133) (lf 66526426882133)) (node (lf 8255135803) (lf 7453223270889304653832) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550643867) (lf 1116999922186387510) (lf 882796790993616934) (lf 12550643867)) (node (lf 138001260109979) (lf 981870486714220572) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1117012562409111636) (lf 1892581) (lf 1892581)) (node (lf 2105593) (lf 8707854069482969071624) (lf 2105593) (lf 2105593))) (node (node (lf 1368227) (lf 79169132363792) (lf 8117450199120411656248) (lf 1368227)) (node (lf 118211393167559) (lf 117653516222504) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040943787) (lf 860278798225293332) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 972878680487821324) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3449251) (lf 990873288056471572) (lf 22541666230281)) (node (lf 1966254) (lf 5637505048) (lf 9003002015344788996178) (lf 1966254)) (node (lf 102158438020456222074355730) (lf 819754092523339828) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1117027414004498612) (lf 115455701016658) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7748434236364146507923) (lf 981891931620196380) (lf 8707691955289546227748) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 85766202294300) (lf 101717107859607) (lf 101717107859607)) (node (lf 104575551798932480008470554) (lf 138546787287104) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366109) (lf 7231889363602151653384) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127537679366701088780) (lf 119859854393408) (lf 1062940778773151782) (lf 85837127537679366701088780)) (node (lf 68723570860061) (lf 113254932512808) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 107764958093380) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 81370839941132) (lf 3293453) (lf 3293453))) (node (node (lf 30239724216359) (lf 79169132494864) (lf 1098979471933636664) (lf 30239724216359)) (node (lf 972888033719779464) (lf 95663149137964) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 138554573168874) (lf 882795693293994020) (lf 138554573168874) (lf 138554573168874)) (node (lf 3178821) (lf 945863679390810124) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 118754235842572) (lf 1204359)) (node (lf 57727112224777) (lf 963880281084444688) (lf 129749620686908) (lf 57727112224777)) (node (lf 614413) (lf 102260219002924) (lf 614413) (lf 614413)) (node (lf 1974385) (lf 1098983323579875366) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 107212047712272) (lf 945837292588253204) (lf 13624270987)) (node (lf 1482805) (lf 1116994970222805016) (lf 1482805) (lf 1482805)) (node (lf 64327403610181) (lf 9150566944242804670516) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077785) (lf 882780298318807048) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838921751) (lf 100066497314860) (lf 8707755005684329529380) (lf 5838921751)) (node (lf 31339772715033) (lf 9150404801462079504412) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 981902379933450326) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056887) (lf 882780298319200264) (lf 1056887) (lf 1056887))) (node (node (lf 86441664369572614215221262) (lf 981897979403911246) (lf 8117450191423830261802) (lf 86441664369572614215221262)) (node (lf 1564855) (lf 100059853537320) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 90166329114636) (lf 7047274567) (lf 7047274567)) (node (lf 3408159) (lf 882796790993436684) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 9002749779680795328532) (lf 4630618117)) (node (lf 33538124898341) (lf 85764859985944) (lf 8117540277710028996676) (lf 33538124898341)) (node (lf 7315628045) (lf 131954818023468) (lf 7315628045) (lf 7315628045)) (node (lf 16846332147) (lf 12818645052) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956871) (lf 13086556184) (lf 7748380198661611896868) (lf 9731956871)) (node (lf 64325255864341) (lf 963883575726948376) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 963872580610555962) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956054201) (lf 7453151213295266594824) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 84628054252200188107210772) (lf 95668450885678) (lf 9003074047650059616292) (lf 84628054252200188107210772)) (node (lf 136351858475188) (lf 963880281889751068) (lf 136351858475188) (lf 136351858475188)) (node (lf 17248788697) (lf 9150548944137946316878) (lf 17248788697) (lf 17248788697)) (node (lf 1153058960071049406) (lf 7748542312855034740744) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 2214797329) (lf 1117010368419266646) (lf 882806686598266936) (lf 2214797329)) (node (lf 11953940565910645915652) (lf 138546787123240) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044840) (lf 115455096930316) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260715) (lf 1062942977795899404) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 7305739396888977145876) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 117653515862040) (lf 9002956974950468698186) (lf 11142328850567594852366)) (node (lf 925775) (lf 1135024762163740716) (lf 925775) (lf 925775)) (node (lf 112434528969722038816768052) (lf 1098986069003329604) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 810737553593761820) (lf 6789203550022498926628) (lf 5570207763)) (node (lf 1098979476296319140) (lf 810733698323644444) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248486510676) (lf 131954818023488) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16980598971) (lf 8707601867903835865096) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627467) (lf 109964250529850) (lf 1062940778772791334) (lf 12550627467)) (node (lf 1126004372998078618) (lf 8855401011470265925660) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1876131) (lf 8855419057754612645974) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 9003074032256896827400) (lf 3195139) (lf 3195139))) (node (node (lf 29140078370853) (lf 963849490866044944) (lf 7748524324844804292664) (lf 29140078370853)) (node (lf 118210990497927) (lf 138546787287080) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 891794096455729172) (lf 1941613) (lf 1941613)) (node (lf 3506491) (lf 1098979471933243404) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740061028098951421956) (lf 3219847) (lf 7453367392674450538516) (lf 9740061028098951421956)) (node (lf 32439284441139) (lf 136347495268376) (lf 8707854113463434182744) (lf 32439284441139)) (node (lf 981902380672499858) (lf 9297996781644673400884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 118754235899992) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 1134996726765027356) (lf 909817289648865316) (lf 46732801155093)) (node (lf 135801968418983) (lf 963856087935975452) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 1135024762163740736) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 8707628889501600137224) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736230924) (lf 138551552344128) (lf 7231952432688632627242) (lf 85837127663781805736230924)) (node (lf 35738221912093) (lf 131948911886376) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258149) (lf 860268901815189512) (lf 7047258149) (lf 7047258149)) (node (lf 3195157) (lf 765702099425329164) (lf 3195157) (lf 3195157))) (node (node (lf 88859811120682653817520134) (lf 810727101253910544) (lf 107759119401020) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 837768490630152236) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 990882084351082532) (lf 7584211051) (lf 7584211051)) (node (lf 3342661) (lf 1062957271447273484) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 945866977925742604) (lf 155653)) (node (lf 1035923583015338118) (lf 810727102059282448) (lf 945866977925742652) (lf 1035923583015338118)) (node (lf 99740291233317385788735498) (lf 1080962874132037676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 860280998456541222) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 900799099506311300) (lf 3506557) (lf 8707745989688981749780) (lf 900799099506311300)) (node (lf 92487031319405306755432466) (lf 98960341893144) (lf 1098999263142936668) (lf 92487031319405306755432466)) (node (lf 64327403610195) (lf 1135006070465888308) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 1098999263142862940) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 102265520603176) (lf 1062939679261163556) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 6715425576528734748700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1135043453861691456) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 8707664918298619166728) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 120956816408724) (lf 13423370324) (lf 882798990016872490) (lf 120956816408724)) (node (lf 68723570810909) (lf 95661806960680) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 882810539452432392) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 891802890870751244) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3178841) (lf 129749620686860) (lf 1597579)) (node (lf 58827831894059) (lf 7896134284241535614992) (lf 7748542345840383574084) (lf 58827831894059)) (node (lf 6241738765) (lf 13422297132) (lf 6241738765) (lf 6241738765)) (node (lf 16175194349) (lf 882810542271004722) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946263563) (lf 109962102702096) (lf 9002983966861419020308) (lf 1946263563)) (node (lf 33538661834789) (lf 119852807749656) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327672045589) (lf 1116992771199598646) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950943288) (lf 990866690986311688) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14429905047) (lf 13423370284) (lf 9002920925262728740900) (lf 14429905047)) (node (lf 66524816023605) (lf 8855274910680699322396) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241820701) (lf 1135026966287581274) (lf 6241820701) (lf 6241820701)) (node (lf 909407) (lf 7453367386077380771848) (lf 909407) (lf 909407))) (node (node (lf 1269911) (lf 1135020366734786638) (lf 1062942977796407338) (lf 1269911)) (node (lf 11806492703664705601568) (lf 102260219002920) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 97862910623756) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1062940778772611084) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074084997) (lf 3178857) (lf 8707610881700160389140) (lf 11074084997)) (node (lf 59926403964941) (lf 927827290380009496) (lf 8707854102468317904964) (lf 59926403964941)) (node (lf 5302181903) (lf 1080977167783411756) (lf 5302181903) (lf 5302181903)) (node (lf 16846315731) (lf 909834883244310596) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 13423370264) (lf 6789167521225479897124) (lf 11745222791)) (node (lf 101716973740197) (lf 119852807913496) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1116994970223018042) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 8707529810309797806088) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1946378251) (lf 1080971124630487086) (lf 828753594928267302) (lf 1946378251)) (node (lf 33539064487963) (lf 927827290783072284) (lf 33539064487963) (lf 33539064487963)) (node (lf 140752254075040) (lf 9150666037728258162766) (lf 140752254075040) (lf 140752254075040)) (node (lf 8658034801) (lf 8117513223126915891208) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319057) (lf 1135026965952036954) (lf 101162049568824) (lf 1319057)) (node (lf 1026930679425286276) (lf 131954818023464) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742763) (lf 12818645004) (lf 7315742763) (lf 7315742763)) (node (lf 3440943) (lf 97863514603532) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 828743702276407316) (lf 13355835527)) (node (lf 11745419407) (lf 95660598984728) (lf 1062960569982451786) (lf 11745419407)) (node (lf 1728595) (lf 1135039055815114796) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 1062958370959122502) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 109964250284060) (lf 828752495416639524) (lf 12013707411)) (node (lf 1499191) (lf 963856087935942684) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 981897974504865856) (lf 16711885001) (lf 16711885001)) (node (lf 16846119099) (lf 7969741112153366380552) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 1135014320964337722) (lf 8707745999584586399782) (lf 15944730714125)) (node (lf 35738222026781) (lf 9298275991627431346204) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 9298276023513268551766) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 81367887151116) (lf 3318163) (lf 3318163))) (node (node (lf 88255274414894044026257412) (lf 702640711002193936) (lf 8707773031077955321912) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 1117024657037197352) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389500973) (lf 81370840555540) (lf 8389500973) (lf 8389500973)) (node (lf 3375425) (lf 118753161871372) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 1062960569982205964) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 9150404794865009737744) (lf 1062964968028782652) (lf 22542605918217)) (node (lf 1053962173398212802) (lf 100059853537324) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194287) (lf 882810541465698342) (lf 16175194287) (lf 16175194287))) (node (node (lf 1138699) (lf 3408255) (lf 9002902902068126203924) (lf 1138699)) (node (lf 102816485367955) (lf 100059853537304) (lf 102816485367955) (lf 102816485367955)) (node (lf 51132995624981) (lf 1135017069340753972) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 666607512983797768) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966516703378) (lf 113260637044776) (lf 7969876235535350530084) (lf 98966516703378)) (node (lf 35737953558581) (lf 810733700471226396) (lf 35737953558581) (lf 35737953558581)) (node (lf 990912328639266970) (lf 1117005970708299854) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304224719069) (lf 7305739390291907379208) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 131954818703472) (lf 990885382684377130) (lf 778273)) (node (lf 95509714816837451367415836) (lf 98960341893160) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15906676901) (lf 74773770788872) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 990882084149297164) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3342681) (lf 6789140490831622602772) (lf 1089541)) (node (lf 102816082649227) (lf 963849490866536464) (lf 8707773037675025088580) (lf 102816082649227)) (node (lf 565261) (lf 131948912050220) (lf 565261) (lf 565261)) (node (lf 7986913395) (lf 882810542673657912) (lf 7986913395) (lf 7986913395))) (node (node (lf 3020005381) (lf 107212048072720) (lf 1098959680724336660) (lf 3020005381)) (node (lf 64324987412517) (lf 113263120072728) (lf 64324987412517) (lf 64324987412517)) (node (lf 1761367) (lf 981894682144096310) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 6051198663690790535176) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 18143619751945) (lf 117658683621420) (lf 9002956954059747770404) (lf 18143619751945)) (node (lf 35737953443865) (lf 85767544635420) (lf 35737953443865) (lf 35737953443865)) (node (lf 14832853149) (lf 963883575726997582) (lf 14832853149) (lf 14832853149)) (node (lf 2105583) (lf 882780300735184904) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 119859854393428) (lf 7453313365971596410930) (lf 1564823)) (node (lf 614467) (lf 13422297128) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 107756703440908) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326245) (lf 882798990016725004) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 8707628896098669903892) (lf 13221798021)) (node (lf 59927477723149) (lf 98959536488472) (lf 9003074065242245660740) (lf 59927477723149)) (node (lf 131405532717199) (lf 119852807913516) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 990899676537126980) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 117658683621400) (lf 7453250307880231714852) (lf 1140957193)) (node (lf 134702322573477) (lf 1080981565829988376) (lf 134702322573477) (lf 134702322573477)) (node (lf 1108004270018969750) (lf 9150566947541339553850) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8389615723) (lf 6789140484234552836104) (lf 8389615723) (lf 8389615723))) (node (node (lf 85232590957988797898440714) (lf 107214598045750) (lf 7969822193439333613606) (lf 85232590957988797898440714)) (node (lf 94905178124558541550600218) (lf 9150512887853136592924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 1080981565829988436) (lf 876647) (lf 876647)) (node (lf 17249050865) (lf 972852293282758664) (lf 17249050865) (lf 17249050865))) (node (node (lf 352291) (lf 79167521751056) (lf 7453367412465659838520) (lf 352291)) (node (lf 12027664488512300269574) (lf 963883575726948392) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726091) (lf 134153237331980) (lf 15906726091) (lf 15906726091)) (node (lf 3309875) (lf 891813885987192844) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1122313) (lf 3375481) (lf 891794094777925652) (lf 1122313)) (node (lf 8781505959233624260750) (lf 4295327768) (lf 9002984000946279481426) (lf 8781505959233624260750)) (node (lf 102157552558725185994768402) (lf 810743594733699118) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 1062960569982378058) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 107212853379100) (lf 7969822192339821985828) (lf 12013756563)) (node (lf 101717107957927) (lf 810733698323677212) (lf 101717107957927) (lf 101717107957927)) (node (lf 50033349713947) (lf 117653516222528) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 6567806576947399835656) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 51129237020685) (lf 13086916672) (lf 909818391173873702) (lf 51129237020685)) (node (lf 68723570860085) (lf 102258474057768) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990819) (lf 105015306608690) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 945837291111350284) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682161262724) (lf 7895909104260166680592) (lf 8707836081472738623544) (lf 1026919682161262724)) (node (lf 119310502125705) (lf 837765192095219756) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135039063399416036) (lf 860288694903832612) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506497) (lf 134148203708428) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 1062964968028782604) (lf 1335429)) (node (lf 57727112241161) (lf 1116971880478670864) (lf 1098997064119550012) (lf 57727112241161)) (node (lf 614469) (lf 1116992771199516716) (lf 614469) (lf 614469)) (node (lf 16040911023) (lf 972882534013272102) (lf 16040911023) (lf 16040911023))) (node (node (lf 2885902347) (lf 89619861536784) (lf 9002920916466635718676) (lf 2885902347)) (node (lf 8929043885775664726162) (lf 102258876825624) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076869) (lf 1135006070466052148) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 801715503818178568) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 107214061027372) (lf 9002893903664964468772) (lf 1237015)) (node (lf 35737953558569) (lf 6863008536317934354460) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 131954818023508) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 828737105206640648) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 778263) (lf 113262784577614) (lf 7453367404769078444074) (lf 778263)) (node (lf 516151) (lf 963869282075574312) (lf 516151) (lf 516151)) (node (lf 1099008066820014244) (lf 105013292728332) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490077) (lf 765703198936973324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 7748371182666264117268) (lf 4630585349)) (node (lf 1053937981793255562) (lf 9150548910053085855760) (lf 945863680867319876) (lf 1053937981793255562)) (node (lf 7315628101) (lf 13422460972) (lf 7315628101) (lf 7315628101)) (node (lf 8255332403) (lf 107758515421244) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301723143) (lf 1116999919636250640) (lf 747687702123823140) (lf 5301723143)) (node (lf 64325524332597) (lf 131954818023448) (lf 64325524332597) (lf 64325524332597)) (node (lf 103367511432038939215052822) (lf 9150512902146787754038) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283609) (lf 666607515668217864) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 48932092846089) (lf 136352529055788) (lf 9003001990056021557284) (lf 48932092846089)) (node (lf 136901614297269) (lf 1134992876326354972) (lf 136901614297269) (lf 136901614297269)) (node (lf 778331) (lf 1135020364117213262) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 891787499989942280) (lf 2023663) (lf 2023663))) (node (node (lf 2214830105) (lf 981902377450422358) (lf 1098976173398392882) (lf 2214830105)) (node (lf 1663171) (lf 119852807749672) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 111063492804620) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 972870983906312204) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 9002812830075578630164) (lf 4764803079)) (node (lf 61026049810471) (lf 13422100504) (lf 8117513259410799607882) (lf 61026049810471)) (node (lf 130855776895118) (lf 981902372551442476) (lf 130855776895118) (lf 130855776895118)) (node (lf 66528305913909) (lf 1062957277017636932) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 87970662170760) (lf 89620667007004) (lf 765702103586127908) (lf 87970662170760)) (node (lf 134702591025301) (lf 1117024657037197336) (lf 134702591025301) (lf 134702591025301)) (node (lf 48934106603545) (lf 13422460992) (lf 48934106603545) (lf 48934106603545)) (node (lf 16980599027) (lf 7969732104954111623176) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698127515) (lf 1135007172595253302) (lf 909818389160493094) (lf 14698127515)) (node (lf 138001260044443) (lf 1080949679992766492) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 1135026961187029076) (lf 1925349) (lf 1925349)) (node (lf 2105585) (lf 9003001974662858768392) (lf 2105585) (lf 2105585))) (node (node (lf 1400995) (lf 109960826650640) (lf 882806689014251576) (lf 1400995)) (node (lf 127007486189767) (lf 119852807913512) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250187) (lf 81370236289044) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 990893079265738764) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 81370840268820) (lf 9740061023700435124228)) (node (lf 16107552912) (lf 117653515894808) (lf 1098993765584797778) (lf 16107552912)) (node (lf 133605361377491) (lf 9150404814656219037748) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 1062964968028889170) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1220629) (lf 1080971123422527516) (lf 9002839860469435924516) (lf 1220629)) (node (lf 135802102669479) (lf 109961632120860) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 981902372551442496) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 7453250292487068925960) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 85837127663781805736280084) (lf 131954482479168) (lf 1098969576328986662) (lf 85837127663781805736280084)) (node (lf 35738221977645) (lf 5637505064) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315726437) (lf 115461539487826) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 1062930883167813644) (lf 3457297) (lf 3457297))) (node (node (lf 30239724199943) (lf 109960826781712) (lf 9003074058645175894072) (lf 30239724199943)) (node (lf 110514207752328) (lf 963865983540641836) (lf 110514207752328) (lf 110514207752328)) (node (lf 138554371817700) (lf 891802892548751396) (lf 138554371817700) (lf 138554371817700)) (node (lf 3195205) (lf 972885277557686284) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1062968266563715084) (lf 1335431)) (node (lf 57728185999369) (lf 981894679593959440) (lf 134148204068924) (lf 57728185999369)) (node (lf 6241738821) (lf 963872580610506796) (lf 6241738821) (lf 6241738821)) (node (lf 62129856946281) (lf 860288695306485802) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476885643) (lf 89619861700624) (lf 8707809040083765051412) (lf 11476885643)) (node (lf 33538930286643) (lf 13422297112) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972254741) (lf 9150666023434607001652) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077753) (lf 891787497707765768) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 102265520603180) (lf 7748542328248197529636) (lf 12282159251)) (node (lf 66524279136297) (lf 837755296893321244) (lf 66524279136297) (lf 66524279136297)) (node (lf 8389369947) (lf 1117010368754810966) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 990866690986704904) (lf 1056863) (lf 1056863))) (node (node (lf 1319067) (lf 981897981551394894) (lf 882798992432857130) (lf 1319067)) (node (lf 1564847) (lf 109963377033256) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 105014500835340) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 891803990382395404) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 6789149498030877360148) (lf 2483200005)) (node (lf 24741897609229) (lf 810733698323546136) (lf 972885278631592004) (lf 24741897609229)) (node (lf 12249124504285399777292) (lf 136352864600108) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16443662547) (lf 129755190755388) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745239183) (lf 10939105304) (lf 7969741127546529169444) (lf 11745239183)) (node (lf 33538661720085) (lf 981897974504865816) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804250415303) (lf 1080966172667019322) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315284696) (lf 7748299118475156291592) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 84628054252196339615170568) (lf 107214061174830) (lf 765703200144965670) (lf 84628054252196339615170568)) (node (lf 16644513974) (lf 981894680399265820) (lf 16644513974) (lf 16644513974)) (node (lf 14832836769) (lf 9298122896727891165262) (lf 14832836769) (lf 14832836769)) (node (lf 2105473) (lf 909801898499457032) (lf 2105473) (lf 2105473))) (node (node (lf 4362346521) (lf 1135024764781297750) (lf 891813885987225656) (lf 4362346521)) (node (lf 125907571875973) (lf 113263120072744) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860028456) (lf 118760074313740) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3391789) (lf 1098971775351734284) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 7453313349478921994260) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 119852807553048) (lf 8117540281008563880010) (lf 11142328850567594819598)) (node (lf 647185) (lf 1080983764853276716) (lf 647185) (lf 647185)) (node (lf 112434676543674628493180980) (lf 909835982755938374) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3422773267) (lf 878301993364799516) (lf 801730897652367396) (lf 3422773267)) (node (lf 1098979476296319124) (lf 837755296490520604) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549287205854937112) (lf 136352864600128) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 16846315739) (lf 9002749773083725561864) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111115) (lf 927848738104918074) (lf 1098969576328626214) (lf 14698111115)) (node (lf 1126004372998013082) (lf 9150548916650155622428) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925351) (lf 9150566962934502342742) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 738671705165299724) (lf 3219847) (lf 3219847))) (node (node (lf 88253503491431971867082756) (lf 1116971880478343184) (lf 7969885253729721565240) (lf 88253503491431971867082756)) (node (lf 127008023109831) (lf 981902372551442472) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792478765) (lf 909808494965243924) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178813) (lf 107756703416332) (lf 3178813) (lf 3178813)))) (node (node (node (lf 110510650499207) (lf 3375485) (lf 7748515297854340235284) (lf 110510650499207)) (node (lf 32439284424723) (lf 138546786959384) (lf 9003002018643323879512) (lf 32439284424723)) (node (lf 1089988771729391762) (lf 109963242897460) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 1062968266563772504) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 1135014318951071772) (lf 945846087204700196) (lf 46732801187861)) (node (lf 135801968418967) (lf 981870486713892892) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 1080983764853276736) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 9002776794681489833992) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230805) (lf 113263120769102) (lf 7969822195638356869162) (lf 121506572230805)) (node (lf 68723839311917) (lf 136347495268392) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 666607518017028104) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 801730896981164044) (lf 3277077) (lf 3277077))) (node (node (lf 100617059360903) (lf 79169132527632) (lf 1062957271447273532) (lf 100617059360903)) (node (lf 6107553867) (lf 98960341893164) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 105014367158308) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 1098986069003108364) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90119) (lf 3162443) (lf 972888576092618764) (lf 90119)) (node (lf 1035927981061849222) (lf 810727103401459728) (lf 990902974870536252) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 1116991671687872556) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 860285396503117862) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960357789828) (lf 3539325) (lf 9002893894868871446548) (lf 109960357789828)) (node (lf 102816619602099) (lf 109963242799128) (lf 1099008059235991656) (lf 102816619602099)) (node (lf 48933972369429) (lf 109963243061300) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 129749620686943) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 10939269160) (lf 1098968476816998436) (lf 99516339626117)) (node (lf 9076653869361651826838) (lf 6862999529118679597084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 113263120121934) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245789) (lf 9002812823478508863496) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 120957017759892) (lf 117661167542358) (lf 891806189405831210) (lf 120957017759892)) (node (lf 68723570745373) (lf 109962840096808) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 882780300131205128) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 909817289648668684) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3211609) (lf 134148204068876) (lf 1335443)) (node (lf 90068884532267570048622626) (lf 8043708236831480463376) (lf 7969903274725300846660) (lf 90068884532267570048622626)) (node (lf 7315480589) (lf 5637668908) (lf 7315480589) (lf 7315480589)) (node (lf 17248952557) (lf 882803389875388466) (lf 17248952557) (lf 17248952557))) (node (node (lf 24740957921293) (lf 109964250185744) (lf 990873288862040084) (lf 24740957921293)) (node (lf 33538661834773) (lf 131948912050200) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 1135007169977516086) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445950812216) (lf 74773770108936) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 963870385950048390) (lf 113260637044780) (lf 8117513238520078680100) (lf 963870385950048390)) (node (lf 31339638497305) (lf 9150422815860589019164) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718556701) (lf 1117024662405972080) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 7748515291257270468616) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269903) (lf 1135020368882270286) (lf 1098971775352242218) (lf 1269903)) (node (lf 11806492703664705568800) (lf 981886979388424232) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 105015708942348) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 801734195516096524) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221568645) (lf 3211625) (lf 9002758786880050085908) (lf 13221568645)) (node (lf 33538124849165) (lf 963856087935844376) (lf 9003002007648207601732) (lf 33538124849165)) (node (lf 100949364644899552838074382) (lf 1117005965339246636) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846315699) (lf 945863686705791044) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 113260637044760) (lf 765702100633337892) (lf 13892706439)) (node (lf 101716973740181) (lf 136347495596056) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068102) (lf 1135009369000935482) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1153058410180837560) (lf 9002677715489687502856) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 3959660571) (lf 1116999921649516590) (lf 7231952430489609371686) (lf 3959660571)) (node (lf 67624059232307) (lf 7896134290838605381660) (lf 67624059232307) (lf 67624059232307)) (node (lf 17181671584) (lf 9298239990318203011150) (lf 17181671584) (lf 17181671584)) (node (lf 8658034753) (lf 945830695518486536) (lf 8658034753) (lf 8658034753))) (node (node (lf 1335331) (lf 1117024662070427760) (lf 1062950674377441336) (lf 1335331)) (node (lf 125357547602052) (lf 136352864600104) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 6980100108) (lf 7181262891) (lf 7181262891)) (node (lf 3522863) (lf 1062947375842476044) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 8707691946493453205524) (lf 11208417415)) (node (lf 16040452263) (lf 98959536521240) (lf 1098989367538286666) (lf 16040452263)) (node (lf 50033618231379) (lf 1135043453861691436) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 1098987168514957382) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 7231952429390097743908) (lf 14161191059)) (node (lf 31339772796967) (lf 1116978477548240924) (lf 31339772796967) (lf 31339772796967)) (node (lf 136354006221000) (lf 1080977167783411776) (lf 136354006221000) (lf 136354006221000)) (node (lf 9298289549712696230074) (lf 747672311913824264) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 18143888187405) (lf 13423370304) (lf 9002893904764476096550) (lf 18143888187405)) (node (lf 68723839311931) (lf 95660598984744) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 9298276037806919712880) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 882786895388639244) (lf 3326211) (lf 3326211))) (node (node (lf 98967120789636) (lf 900805697044971536) (lf 945857083797553208) (lf 98967120789636)) (node (lf 8486466157489704943750) (lf 1135043453861691432) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630956) (lf 1062930883168428052) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3408193) (lf 120952453562380) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1098989367538040844) (lf 1106053)) (node (lf 57727112241189) (lf 900822189719633936) (lf 1098993765584617532) (lf 57727112241189)) (node (lf 981897982089117834) (lf 109963377033260) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040943823) (lf 882796792805621798) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 3441023) (lf 7748542319452104507412) (lf 2885787659)) (node (lf 133603213615283) (lf 109963377033240) (lf 133603213615283) (lf 133603213615283)) (node (lf 64327135158341) (lf 981883680853753908) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 738665108095467528) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 136352529055784) (lf 8117450188125295378468) (lf 98966046916740)) (node (lf 31339772813353) (lf 7896017197248293535772) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126020867820241050) (lf 1135020369217814606) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224653533) (lf 7453313342881852227592) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 221207) (lf 136352865214584) (lf 93465468174378) (lf 221207)) (node (lf 1564735) (lf 109963242799144) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 1062924286098661384) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 90166933094412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3359067) (lf 738671706776043540) (lf 872488965)) (node (lf 129204361715851) (lf 981863889644453904) (lf 9002920942854914785348) (lf 129204361715851)) (node (lf 893021) (lf 136347495432236) (lf 893021) (lf 893021)) (node (lf 7852679251) (lf 882806688410271800) (lf 7852679251) (lf 7852679251))) (node (node (lf 3020136461) (lf 963859940119330832) (lf 9003074038853966594068) (lf 3020136461)) (node (lf 64324987412501) (lf 13422460952) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587207) (lf 1080973873946427446) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 6124985639985762959368) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 31337759285257) (lf 119857706909740) (lf 972867686445547556) (lf 31337759285257)) (node (lf 66524816023593) (lf 963856087936139292) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053766813) (lf 981897974504915022) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105535) (lf 8707745983091911983112) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 131954482479188) (lf 9002839868166017318962) (lf 1564815)) (node (lf 680003) (lf 113254932676648) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 107764957872140) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162407) (lf 891806189405683724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 882795696851320965) (lf 3178861) (lf 6789203541226405904404) (lf 882795696851320965)) (node (lf 11068532865973856010252) (lf 100059182333976) (lf 7748542346939895201862) (lf 11068532865973856010252)) (node (lf 131405532684431) (lf 131948912214060) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 107764958167108) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035172900632860393480) (lf 117660831105048) (lf 7748398213060121411620) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 1117010363385823256) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108003719927611542) (lf 9298239979323086733370) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389615707) (lf 738665109706276872) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361555) (lf 109964250497078) (lf 828753597881057318) (lf 10537361555)) (node (lf 102816351084699) (lf 9298086840443081441308) (lf 102816351084699) (lf 102816351084699)) (node (lf 942183) (lf 1117010363385823316) (lf 942183) (lf 942183)) (node (lf 2105597) (lf 9002983960264349253640) (lf 2105597) (lf 2105597))) (node (node (lf 417827) (lf 810727101253746704) (lf 7748515317645549535288) (lf 417827)) (node (lf 12027736546106338197510) (lf 1117005965339246632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726059) (lf 134148203995148) (lf 15906726059) (lf 15906726059)) (node (lf 3326259) (lf 909828284765110284) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13745036271623) (lf 3408249) (lf 909808493555843092) (lf 13745036271623)) (node (lf 16174669969) (lf 13422133272) (lf 990907373722501202) (lf 16174669969)) (node (lf 102158438002440724053245970) (lf 1135002771931004974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9298276040563618513076) (lf 1098989367538212938) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14161240211) (lf 963859940924637212) (lf 8117396144929766834212) (lf 14161240211)) (node (lf 101717107957911) (lf 819740897712635932) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626072694811) (lf 131948912214080) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889558077) (lf 6789167505832317108232) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 51131384569877) (lf 117658683621440) (lf 9002956955159259398182) (lf 51131384569877)) (node (lf 33539064438813) (lf 4295327784) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 105015709261880) (lf 1597603) (lf 1597603)) (node (lf 3293449) (lf 972858889278226444) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682161262724) (lf 79167790317584) (lf 990893080071340088) (lf 1026919682161262724)) (node (lf 119310502109321) (lf 95661806960684) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135039063399416036) (lf 105014366797860) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3522881) (lf 891820483057057804) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3293523) (lf 1098993765584617484) (lf 1597573)) (node (lf 31338833158153) (lf 927851484065415184) (lf 120953259130940) (lf 31338833158153)) (node (lf 761931) (lf 102258876825644) (lf 761931) (lf 761931)) (node (lf 16040714415) (lf 105014501376038) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 878287698908119056) (lf 7969939277134040809492) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 109963645501464) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327672078421) (lf 8043744285419708792884) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393833) (lf 828737101985054728) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 98966985670700) (lf 8117459195324550135844) (lf 3691192343)) (node (lf 35737953558553) (lf 819740898383806492) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869909) (lf 136352864600148) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606910172) (lf 8707691939896383438856) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 516111) (lf 963883580894396494) (lf 7748515309948968140842) (lf 516111)) (node (lf 516143) (lf 1135006070465789992) (lf 516143) (lf 516143)) (node (lf 7449944167) (lf 81370235961356) (lf 7449944167) (lf 7449944167)) (node (lf 3522845) (lf 828753594659684364) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 738671709728833556) (lf 1409392645)) (node (lf 1053944578863022218) (lf 9298122862643030704144) (lf 8707809066472044118084) (lf 1053944578863022218)) (node (lf 6241689613) (lf 117661166649388) (lf 6241689613) (lf 6241689613)) (node (lf 7718199347) (lf 118753631862844) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301985295) (lf 89620666875928) (lf 7231871364596804927524) (lf 5301985295)) (node (lf 31339638464533) (lf 136352864600088) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 109963645550650) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956283577) (lf 7231790284410349322248) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 84626873552489231146975240) (lf 138549404860460) (lf 1062939679261524004) (lf 84626873552489231146975240)) (node (lf 12416630964) (lf 927851484870721564) (lf 12416630964) (lf 12416630964)) (node (lf 778327) (lf 8043744299713359953998) (lf 778327) (lf 778327)) (node (lf 2023615) (lf 8707754990291166740488) (lf 2023615) (lf 2023615))) (node (node (lf 2214830097) (lf 981902379597906006) (lf 8707746006181656166450) (lf 2214830097)) (node (lf 1728707) (lf 131948912050216) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040680) (lf 111057050353676) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162411) (lf 990885382684229644) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2617368583) (lf 3375473) (lf 828743699323617300) (lf 2617368583)) (node (lf 61026049777679) (lf 113254932480024) (lf 945866979402203210) (lf 61026049777679)) (node (lf 130855776862350) (lf 1080981565829988396) (lf 130855776862350) (lf 130855776862350)) (node (lf 68727329169461) (lf 1062957271447494724) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 783715955829489692) (lf 8707628904894762926116) (lf 1204243)) (node (lf 134702322458773) (lf 1135043453861691416) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882073) (lf 117661166649408) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599019) (lf 8117306057544056471560) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627475) (lf 102265520652346) (lf 945847186716327974) (lf 12550627475)) (node (lf 855786745484361882) (lf 1134992876326518812) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990885) (lf 1135039055815114836) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1062924286098735112) (lf 3162371) (lf 3162371))) (node (node (lf 1466531) (lf 927820693310210064) (lf 8707746009480191049784) (lf 1466531)) (node (lf 113812943986823) (lf 131948912214056) (lf 113812943986823) (lf 113812943986823)) (node (lf 16846250155) (lf 882810540257738772) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 101162049536012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098481635332) (lf 3539321) (lf 1062930883168141332) (lf 9740061028098481635332)) (node (lf 1966224) (lf 119852807585816) (lf 9003074072938827055186) (lf 1966224)) (node (lf 120410953375891) (lf 837768491032854580) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135043461982748852) (lf 1098993765584724050) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29139004497941) (lf 1116982328255512604) (lf 882795691481989156) (lf 29139004497941)) (node (lf 135802102669463) (lf 927827290380140572) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 1080981565829988416) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 8117333079141820743688) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 85837127663781805736280076) (lf 136352529055808) (lf 801734196187250730) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 117653515894824) (lf 35738221977629) (lf 35738221977629)) (node (lf 7852597349) (lf 129755190755423) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 1098959680723648524) (lf 3490065) (lf 3490065))) (node (node (lf 56628540203047) (lf 79170474672144) (lf 909834881834975292) (lf 56628540203047)) (node (lf 118760746303624) (lf 1116988373152940076) (lf 118760746303624) (lf 118760746303624)) (node (lf 138554573168868) (lf 909817291058266148) (lf 138554573168868) (lf 138554573168868)) (node (lf 3260741) (lf 990899676335603724) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1098997064119549964) (lf 1597575)) (node (lf 1400875) (lf 1117002668415320080) (lf 1099008059235991612) (lf 1400875)) (node (lf 7315480645) (lf 1080966172666970156) (lf 7315480645) (lf 7315480645)) (node (lf 70926084186217) (lf 105014769451050) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624369291) (lf 837759150552727568) (lf 9002956945263654748180) (lf 13624369291)) (node (lf 31339638579237) (lf 113254932676632) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327403610133) (lf 9298276004821570879540) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305946681) (lf 909801896485683208) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14429642899) (lf 10939269164) (lf 7969903257133114802212) (lf 14429642899)) (node (lf 66524279136281) (lf 900822190524940316) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 1135024767264325718) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 74773770502152) (lf 1007735) (lf 1007735))) (node (node (lf 1319063) (lf 1080977173353726030) (lf 8707746001783609655338) (lf 1319063)) (node (lf 11806208975238779568160) (lf 1116992771199516712) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6912794663) (lf 105014769303564) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 909818389160312844) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3260771) (lf 747678906030800916) (lf 4630683653)) (node (lf 59926403964965) (lf 819740897712504856) (lf 8707836088069808390212) (lf 59926403964965)) (node (lf 1695823) (lf 138551887888428) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 129749620613180) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 13086588952) (lf 747687705076613156) (lf 13892722831)) (node (lf 64325524299813) (lf 1117005965339246616) (lf 64325524299813) (lf 64325524299813)) (node (lf 119311441649815) (lf 1116994970222854202) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410315284664) (lf 7969660047360073564168) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84628054252200188107210760) (lf 109964250431534) (lf 765703203097755686) (lf 84628054252200188107210760)) (node (lf 16644513972) (lf 1080973872201596956) (lf 16644513972) (lf 16644513972)) (node (lf 17248788641) (lf 8855419053356566134862) (lf 17248788641) (lf 17248788641)) (node (lf 8658067577) (lf 8707773004689676255240) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346513) (lf 1135024766928781398) (lf 909828284765143096) (lf 4362346513)) (node (lf 125357748953282) (lf 13422460968) (lf 125357748953282) (lf 125357748953282)) (node (lf 1925227) (lf 118753631862796) (lf 1925227) (lf 1925227)) (node (lf 3457325) (lf 828760191729549324) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208302727) (lf 3178869) (lf 7748461254658811691028) (lf 11208302727)) (node (lf 11745452199) (lf 131948911853592) (lf 8707836091368343273546) (lf 11745452199)) (node (lf 7583948817) (lf 1117012562409111596) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028083) (lf 945864779774967878) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570453523) (lf 837759151358033948) (lf 801730900605157412) (lf 5570453523)) (node (lf 9002839869819446395028) (lf 85766202261532) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 138551887888448) (lf 14564384969) (lf 14564384969)) (node (lf 16846315707) (lf 6272640657369000624136) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698373275) (lf 107214866645050) (lf 7453367402570055188518) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 9298122869240100470812) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 9298140915524447191126) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 765693303332175884) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414894044227608610) (lf 702640709391581200) (lf 9002902921859335503928) (lf 88255274414894044227608610)) (node (lf 8486466157489772093634) (lf 1117010363385823272) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389533805) (lf 945837291984273428) (lf 8389533805) (lf 8389533805)) (node (lf 3244349) (lf 108856349261836) (lf 3244349) (lf 3244349)))) (node (node (node (lf 110510650499205) (lf 3391869) (lf 7969876226739257507860) (lf 110510650499205)) (node (lf 63225878470707) (lf 95661806960664) (lf 1062968266563846232) (lf 63225878470707)) (node (lf 1089990970752647314) (lf 927840484519837748) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 1098997064119607384) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 10939105320) (lf 972867685371576356) (lf 83417800140907063963435012)) (node (lf 135801968320663) (lf 1080949679992438812) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733373595) (lf 1117012562409111616) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 801715504489578504) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121506840682645) (lf 113263121031246) (lf 828755796904312874) (lf 121506840682645)) (node (lf 68723839311901) (lf 138546786959400) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 738665112055087112) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 828752495148040204) (lf 3293461) (lf 3293461))) (node (node (lf 127005875364007) (lf 109960826814480) (lf 1098986069003108412) (lf 127005875364007)) (node (lf 7181295691) (lf 109963242799148) (lf 7181295691) (lf 7181295691)) (node (lf 7584211023) (lf 1062939679261188132) (lf 7584211023) (lf 7584211023)) (node (lf 3211591) (lf 108858631045132) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p31812 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121424f849b20f9425e84b8493091e41fa84bd097094e48c2547d161151e295418b8b9c951f0cb45475161953a328418d8bac88fb0edc23e5043a71e410c2539160a71f124c2479040a71b06e41b2814702e948ce2499232a717129c2499234a713057405c81b08f2f1fc43cb538782961b4c23384f4a70b1b6c1ac43c5808e0f129c1c6090c0e15c2438c87310e12426484938314a60c64527538386620c7c5cd490986660c741978a8c91774e0c45d833112114e0e199832f11854dfe9bf8ceea7033c7c753816b1d854dfe67b846719f94df69be937f02de05c4746537f9d8205ac752537d9d6a3a640b68f1ca6f7017c9bcc04301014dde2c99326a6eb1f243f95373a10e49042439238a4e742a4923849124e52e7e1d4803f02024ca41dd447d8c9211f2549cb9f152530866108b33164e0d8c580516f8d1a0f642665167a08e45bc2489166a41f41e4907849123fd11f6078847ca6e32f1c55b8073143d4dbe5548a9b06c629ea487c90f12ee0cb4468536d9fc63d942488fdc89e7052423384f2a6af0ed42ec857098434d5c617836518414dae2b0801f040d0d6e1cc835aa6d30114652c05f01012e7e652832d062e2e7a652cbb9063632929b3cee31d5e05ac7484a939526298418a8aa8a6cb039c23f5363802e007c0405361a6b24d6a9afc04302164d7600d8080a6b7017c10353598b4e168c39d4283839e0a0a9abc36f06f632fa9aacc5908ce317a9a9c3b701ce11f29a8c6db06b54bce3a692f2a69f0edc23e4a8f951e0c5454e534d8b1a07aa9a5c59b00aa16e403b934990961dbe41b876ea68f010c0435345860e4d0e0908086a683400c220900ea447488c220922e86bb0e641ae533f87321b6c1ae533d82a6060a99dc5d9014208da99cc5790b714cde30a86110ae110d60e6808f0455108e3aa8548883b10d420e8ff7083e408a20ec435084610747fd53358af20eea211c423086b403480484351fe14cce218842d083648a263ac31326664cd4639833118e94cd618b831f19054cce1898a8b15060c6454253318e621ca4362532f884a108492247f9906e1fe20f6c593009a07b2996c0db007a0b0c24992b326574ab4080477f906e1dfa994c7fb0f031f8c3c05327809a07aa7aacf451eaa123c7955325a64a12942468f48a64b3d142498f54a64715742af86e6a64315542ab86e6a52f16a494b531f817e115298ec74307454c360e882d726194c6e12f8efca5c315f401992e0845316042e281cd011e4b2c11493198f6e1e8a98bc7c90ef14c56980874b0e754c4e098849f02014c46136809b0192104204bc09704511f2643c87c8a61f0744168930d809207b2985c0bf01a94c261d9806501920f9a102c1d300d6099c102530782aa054420753058fca1f0644587c0a607068c0d780d48f1f22043c753018dae1b542b852ff83a6081294bc1d3252d4bf636c852f0e2d4bee0a484f6a527032494952f98b9a17c297bc6d302960d2a97ac3990dc64bce303873aa5e30e64372873a8787012c1e152ef8c9203c414a41878c7215c43418672830b06140ce8186a5db0abc25380d902054bae2bd81e2a5d3167c02c83d0a5cf08340f092e580ea4b8e3d2876d90f61db2970c1c925bf0afc12481e4a5bb058c27492db8dd214ca96cc1c90f461fcc42281e3077619542dc46c78db61cea361c6c70e561b0a968d2cf25a2474296bc81d11161e0a96ac21b00e94b4e10d81e0a5a33f4c2c5843323d94ae62ac855725714b3e2168fd2a59b10b48e846f38de6129432e52cb839200e412581e4a593072415f823b03c921464358850a58f156c2aa8234a58b0afc961c6f50cb94b062cd92bf8c4216da95ec1b101a602023b0c76110ca197295dc691024a0c1295cc4f908fd4ade00c801101094ad624980db02054ace2c282c303c94ac6348812509954abe08192ad8f521df642a877ca557066c41888810f354aa608c867b027e1aac089c787107221d2086c6d90a1d022e089801302190226045800f01111d961da8764a54f038408447658bb20284208475d8aee1db43b7875d0eca2184425865b0a9e16e2071c6e306b1038607180e103611ebe95387aea527185c22a43c187620f023dac1d7059e4a4a3b4c7690f69200e41b8802900f21e440347fd87620f1a3acc7590ff94a9e43c8844a5430ec495047b790f21eda40ac76110294a962cd83ce908f1d7442347ff8eba1ffa0f3c1d105a2079a951c3b107891ec643d87b0a543163c1e3529f83a2079a0f5c1d103d54a7694e8f8e8f9721e43d747b98f9621ac3dc41ef83a207ba94ec5931ff11dd642d87748bef047c091802a8be717dc2aa85f2a537048408e802aa5331b640aa850ea52f01ac1034197832e0644368834d0dfe4a563ea888b10f90e961c883a48cef029c06746718cee155c3384313a52a4a5c195831315194a5e94a8ca506222aa294ac325061a0c8c549529381ca18fc14a528f82a20554209528da51a479421c91cca51b109c21091d6a1c705f40bf81b0a1bb06840d3818283c307240f0429d853a4a3486e9107053e46d214ed28f056a0a7415890e2a5231cbc394815306b5437615182b921b94a36946928fa51e0aa415f90daa51f43d415291aea51b43948d482ad23914a2e031806703614a26944928b005e00cc7ae528ba5123ab401c8e8ca51300c401b803d1d1d) (ReplayFast.packedGroup 6 0x3e47b280af180d50866418b1127e228246498b1101522a2c04580f91ec9507e0578feaa83b010c08753bba7764fa2a0dc1550a5a060aa0cc15f06b532663a78c98a82f15542b28672a82b16440f45413a53e07a400892c687af0f5c22b417381f205caa08c7e309ed503e1d2940d82ee502e3ca87eca8134f7c1dd47eb8e9e1faaa03c6430d25053e0a781510055501631e9352a80706c417c826ca8031a2439d53ff8dbe0d6c9fec6430e75096e301825aa7f716e49fcc8470f494fde371835ca7eb1b642958716a7e7051c1b28176a7870dfc9e153f186f6301a9f7c7550a8d4fb62e78232a7d71d0c9f4c3a527cf1bfc9f2c8550fcd4f8e110834ca7c3069c08653df8f5a1fea9eec6d307fa13da9edc3a327b34e1c09f53d7a5360c1a9eac6e50a254f4e07c813aa7a31e443c2813a8f371e3c3cd53cf8dfe221e3cb8886a79b052c369834ca797052c27b53c987aa15c29e3c05f25fd4f162c583bea7871d0c1d253c18b1a07a29dfc5a907c94ef60d380d4a77706f454553b98fc622129dbc0f902e94ed61e984570e6a13323c4c1390f1220d29d9c1b925f71d241d24c99838a4bec64c8a8aa76314b42a3539b8c1a18a23bbc7770fd91fae298939a8f7f0e9412787bf0fd521763f7885ca74707142a34c99836a07142a4854709a2137c2958c931932326c07c81190292119c0ba87910f1a207c41784b30e3e13d29cdc1c30a8d4e1e3c387eca6e7119c27a53618c0609729a2c8150fed4cd6429875ea65f1b3c27a532d87fa13c298ec1c30a911e763fc879ca62702640508454a623016c02e81b0a5f714542a352f383362102976c60b08ad4bae2c193a2a5cf182c31452d987a61332964c045253d4b160788649052d4ace42a8702a553160c96c52a587364d12549c1d326c1243e1da9310921300cc97348bb89ae4aa2449c1d32735224684b937289e714d4279488f80624c4a379c57d0de522362c292c48cef06dc33b488b8a6a4e1a444c427265d220601a933490ff1b5c979487b9176243a1e3c3b5078d21e64848a9290e70e4498e486b83924cb2114c24b0451025e2e3809690cb14d497d485b87564a9241cc03d256520de2c292c89067072497547f1807e4bb2140c1cf050107760e481dc874f0e441d3425b872e096a113c1cd044d08ae0e6822a880b0eb420243cb87560f2a1e8c3ab07a10bae1ca82ea83f7072c0fd41f9839607e212ec39704b909661cb825886930e4c1a441e38392078a0efc1c903bd07960e481e4850b073c14243a387220e8a1d0c39107410e7e1c8839e88df0ebc23743cd87560f321e7c3ab079d11ae1d7846a88e70ebc239446d875e11b227bc53509ed13c629a84f08f331fc43cc47ef8fe21fba3e9c7f10fa51f1e3f887c68f131fc43c4419b9072066a3cac8390f29202641c8808901720e440547e3907220ca3bbc8390eed1e1e41c8786801b1f8c00647ad8fc61eb23b8c7e30ee11f3e3f187ce8ec720dc3b1482b906e20aa407c837101d1dce41b8772902f20dc40b47bf90b61efa40dc8731035207e439881e90ab220443f4831910220c23ebc8810fad1ef644087bc907b222c41e476791161d9a417c88b105d2076445881c8fab222c3ea414d90aa0532429c85510c920a642a88288fc321543f047df90d61f7a302c87b0c09209e43d88268f4321e43d0475790f21d5a408c87910211c9e449872690872234393484191221c9a41fc88f0e4d20f644487268c0b214c3024551907e154241dc83d0aa11e8641d85508f3f210c2a8479d908215420cdc79f03351e663d0819a8f171e740cd47678f32066a0a6c78b029900363b3800c8ec71d8c006475f8ebe00323adc75b00191d5e3ab800ca5bf07242be92dea72f012c3fe434b87260d2a1a6c393069913d629a84f4896714dc25944b58a6e12d2223c539088d11c61d7847084c30754130539187624e5a9c2c39927090f161d883c4a6b7074c9ad535783aa4d5a9a8c39926a14d961db9364a60f0ed498352cb8b024b2a97bc39325ed4ba61d592e887870ec41e140e38732038a94cc52f2531079e02481e684db0e7413641e983a207a2118c1d5046108d60ea82348467075411943bf87620efa207c3b5081d10361da840c86070e6c181430787360c1a184c39b061111e61db847886bf0e641af435987320d621abc39906ad081e0e982068407074c101420983a6082211bc1d5046d0a460eb8290852b075c14a4481876e120223dc3b708f508060e9820087cb0ecc1f2430187360c02182c39b06090a660eb82988527075c149429783ae0a5a11cc1d504710f9e1d983e687c70ecc1f143df87660f7a1f0c3b307c110461da841088270ed4209447f876e11fa947c3b5251d4dae1d99390a677075499d456f8ade4daa986c591261907b60e881eca5df075c97752bb87364aea9d7c04b25414eb606c8283262e040a3c2c8730f0908162d482048f371e6c0cd53ab807e0eea9d4c10326520eea410c83910411f4643987d0a74f054c0c053a586fa301a9d1c65b27430eec9cfc7f910cd459e06c8b9ea087410c8b3426184c2026411a539d8efe219a9cdc063018a4bfa9ccc5a70d7d4e5e2c583c6a72b17a42f58570a7270574086539180d616a41f3538f83ae1b6c36a8298818b0314060802a87770ea41dd5231802e15640f551618ac2007c97f5097a12e)) (q (ReplayFast.packedGroup 6 0x16daa60c63d269d52fe31e8570a97b023c0488e212942390aa5dc21d006a1fec3fa8771108e01dc18f9338a9730c7c1988c0ca96f15742fa54a38ede528aa5ad4b50af615e46f854b59c9e161c6fe54b385c652b416d54b18b1219b42b285eca95f154c2ae85f0a95b0e641cd80e5053152ae08c94452953044c09d54a78b121c4433654a589f211e2a3fd47f1711459e2539166a947015403b545b807a04bc10b945a86730e6c19c548ba812078a42dc39907363964a458e2488bf216c03a845f0b6d52861cc839d293f17640508238a93b4fe42db54978b8a1e829fdc39b10f1386e00787fc9c3338349ce888e9c1b15dc1578e0c900320544004e178af64fec4194e15a5c60782709c539016e066a708c7ff0eb527464e8831913a53836318949a9c0f205c3d54deb8ffa003c1004dd38ec61eaa6cec39d04e12bbe0308086826704cc706842d1b3904ce0998dd300964e445774d81a81207923e3c59b079504cea4e81331c36129c70687c70b162bbe70c84331b391f1ea4e81331c36129c70687c70f56385c3b7849f1c2a2bbc6f5803d28de36746c0821b077e0fa47088055019a01d2634c06107c904ce7038c69053604cc5778deb007a1f1c3d5877f292e03fa099d49d0266385424e81311c1a36042c78e09808e1ff2099c13307361ae419e4133a93a03d45778c691c1204bc0998d811c2a51cc70684911c26381416c549d9c0e1f1c634829b15de37ac01e87ab0efe525c0814cc786ca0dfc66347c795de37ac01e87c70af6385a3e3caef1bd631a414d87c703c9526e34d849f0cb552661b98c169c1718a413947c78f8e382aa4bce0b02d63672a4ac63d0cd9381e06d80d91c26381c702c39907361ee60788649053100162e685ec8007000c002822b0f720a123e3caef1bd6092411d8e048e4f1f1c3935493846608c42aa801103d552466178c0d063a2dba577cd9d292238246348399034606a41cd8e0b292a524c16b8dd3030205ac5778af115e60c641b38c210cce2c0aa49ce0b1c363674a4a94911c121cbc39b8e170d7e1a74a498a7aa92b09341208e04a9270e6c60acc2f062e3052a48cc6905a60b141688e0b1c36381c6e98d9d29224ddc706549182d618c406c8c6905361fc43bc87c9050a10e41a18e059c323814a47c399073a4fb2a46c101273a196aa45c63f052552261a185c50869521e1cd833b8d720ceaa42c69b141152062cd805507a151ee2c783c4a55b00f408092ad03c551e631b80df08dd51de02180e7021d51ce2c7946f87de0f12634d4731c0e51bc634547590a61ea2a39d4731bd60e6ca3b8c6987360e74a3a8c69073231c4a398deb17f2088470282330b9e38641258d9ca8e750541488e0703da3834a4294750736386ca3c8dd3290200fc253947b18e618c414187cd0f921dfc42f81010cb60cc4a39429187320e6c14982910aae004c0f7547ba8de0abc70354799c360e641cd93cf28f6381c1518e09067351e419c54859c2e15ec2bc8deb03da3832a3ac39b066e51d2a41c6310cb552061cc839b01ae03641488e06a8eb51d4704947fa8fe0c5418d8a84a8ff293418b8b8ca8fb0e6c19b547b9c360e6c70b947914120ce434e8e08a8f31cbc1cd8737066e1afaa3ad46f1c0e0e6ca3a8deb28ef0a7ca395475a8de381c1cd94751c360a8ca395475a8de381c1cd930d1ba60a84a39c3371c1151c6022859103dd51be1cc839b05260a449e785570c7e004c6e981ef1c360b0c6f5546d87360e74a35c05f0401514626b9450a8d30de4439546787261b4441e53dfa7be0782a32c46707fa145c92a53fd8c8e4ff20dbc6d10dfd05de05481b702ed518e3aa93a2a8c30714211545f8eae1de4080545d834a144a9e4c4072791516e03b92e303c51dde3a986c08cef02e405d802a828b19dc3bb83a6814b02940a28176a8b3051c368834aa8af1a3c184454583861512a2ac1c50a91514e33f811b05d5514608c867b0965513e2948c06a89b161c1dd4c0786e6301aa25d29b00560a241825449863e045c33e82eaa3eb47d48f8869f250d47d634d86a123e9511e09284cea88b19ec3535261883a2224914843924c1510e07780eb036151062f185df18cd50fe070943d8086042aa1dc1bd06f21d0c19183a2a8731d0c367851d27d150de1cc815303610f5e063860b07ad50d60a9835ca867185c0648456a8630a6c9e7829ca85f0d34a16c7d70fcd50ae2e78234a7971b4c9e554298a62070c99e5427834e09841ae466f8b1219baa12c05303f5508e36786fea7a34f440bd54218086020a9e7c0e505214eee09284cc8f871bec42a87c28fa71f4c39353a5876e0ed428650dd82b206c2666c7290e5a14440d38454993f1b443678ccc993b221c0bb4c07828e1b449e7817690cb1b3c43293b90dfd2a2e44386fc89eb052427a479b82321e6a504ca8b180e326c5044183830a43740c18c9f01a9326e0e193ee941332742308c9b1411327e021807d029d326e54581c1180e4e8c397818521ba0384a0e80d4980f2a2c60393a51935301e5458c0719371fac64f4c838c160f4c22b4c079516320c3a18c070bca14542968c9b0d9e4eea9ffd3d9074d4e969d28c82a7e30e649ff4c9980864c440154c8ba6220202588c04707812a2e545942119062c4464593f11931324e3c287e9074d2a2e64f8b1119060dfc545808b1926) (ReplayFast.packedGroup 6 0x11c444792b50cba196c25684e902c605b4374869509ce104c299927b084e497202bc5550ae6154c2198056832f166c02a83ce80af18bc06d83af1c0237fc87082af1b9a0a0c1428d9d10ce1974a4d865b0e7e1b4434a86971b7a20643c092b5020205ac0b3816502da04a437f8883110a1f440cd819700ae1a741754d9d8c5e036c401881708de11c425684e907ca104c88d91230b3636726e6c62f01b61f343e4877f102e217c447865b0d2a36f26d1c5531b462efc10e8215086643cc70390c09b8b0b04961816b10ce1dfc95a44358b8a091421a4dbd8c5e036c2378471095a13a420984e72262109c88f48698c5e036c6de8dc510d2086c0f187a30f561ea4408877f10a611bc238888f256a197432d84ad09d2058c37485210d2a14cc273901890d337147c888691b9a087410a8f7f1ef2381e176820690d321a49618f809b9b3e443178dc501b61e043b4888f256a04047c58163025e3dfc6e682991f024b0c0b7885f1f1a204423884e90a6614ec36d87129b9b0b941768f791b931674a124dc585860b047c04dbd9b7a0abc1618f7c9b7b18bc06d83af177e085410d8f791efa3e4410392ff039e0b9412f82831ef61f243e785c510be1e7c2d6865a9b7336e46de8eaa9b83166c2dc4dbd9b463e4a6dcc43322763d6c6d1c21b177d367e3d8875a9b330a6c15b829505da3c62200c2ed05290f2e2ef8d14801b155c2aa8553005a004c008800f10d60f2c00692872272409c2008c6f857a4872200c0db005a4b2c3d5877f020605ac90e400d81b615cc016862f001a49fc897901b0392092c1618c6f107211c43d587a909d21dfc42992b50cba1bcc0b186e90a6649e2006c5550ae6154c0168011001e100489b8f57204a0724161800d130320643c087ad256a02bc41c400d8c5e036c0168011001e11bc23884ad09d20f94209925124ca0154048800c880318bc06d85550ae6154c219929d1d4e0b0c4c0800d18de11c427484130802402a637c2c318db072440c88110f5a217c41c85e50cb9260606d80551ffe0f94256846f10321e043d6810100e2078a006c2c3039218bc06d83af0eae003442f881913012c1631780db0392092c16188390f461ea44088853130311bc32d84ad0d2a139a435d0ab08663dca1e5c4d108ca0f2c1f284ad25622c144c08f5710d64a1a582d0271d4e21ae098886a9303036c58281311eb2260476c4b0581b621ac89c8b0518d74cac9654b0585360aac14a91b890d7036c317846f10321e04080829b055e0b0c14a90de87970f2c7ff911924a2494c79a824b026221aa4c0c62f0392092c2378e0710710f2e25784d108ca26046888aaf02623d5c7ac8ed91d4e109c12583cb0f5620e21e5c4af098e132439a81ab07961044557909102623cf21e5c817100610fc22c83cd0796104c004854f09d211ca3efc66b0e251bc634894468ddb0f7c1f3806107f118d602081e48c67161415f81e5071a1f7c3d3438f807200cc74d427f81be0a94142827f03c90e2e27c93648677214c174c2850fe20dcc32e42818746535c353427f8f921e8a12ac13304a7083c72742278372503a0fbc0df0c6e11c204ac0951b5103762c48674812b36647028133034606a46d78da31b2a06040208587054a036406e81e50f461eac3d487a70f4a1eb43e4877f0fc22144423822705b20b840fb82850a9e18ac04a8dc904a61a546e2820f2671094e2c494a70cda3704374816f071902563e487b71ad2025420f94c483ef03641a194c503ee040c24884a3093a36e46e08dbd0c7a1ae4a53841f1b9107de1a194c51b3e03641d4839b073a05bc1b983651b82107c6e48711194e31bc13f813303960e641ce81f6844f03641d48133160a0b9c6d3822704aa0d0c1298d9e84ab04cc1cc8c6a84a704cc0e58399073a09fc1b28c6d03ef07dc0fa879f0eae16fc0468238844f0e6c58687f1093a373419d8dbc81bb08ec1248d9f291e372204ac7e106160364099838f068617141c582850502089c11586f10dda18cc17481f304aa094c04a88412996066c0da80dc87170364099838f06861714113822b050a0e2c1c682810bce095412980950c6618d43a4816905d24bca1c4c00b050905362e685f481bb0d0c3f08389037a1d0c1d387ed0fca066c41e80dd012a1b3c0a654cb85360e64a6580fea9b30d9c5fe54d78fde21da635c39d18d607cc5c554d5850a1f3c3cf47dd8f921f7258acb1503e62b72a69c74729a31a9c43b87ef074d2fb65f681f316d952d61bf8c2280af072c0498057001931c62aa85650cd92c161cc839b18e231cc1b28b049c0b3814a5a8d9899730dcc65c54cf8eae1de2a5ac293296a3732149c399073618fc1668292a96b5334a5a8da705230b1414854cd87320e6c16593cea96b068c0d48da903020c2c32683990e5e1cdc6e286bf0d3a3082702c1d9296a3812a65c37f17414b0e249862f258538167028dc4844b07dc11287a0a993155c2b285f49c0b381409983990736083c6d7804129921ed4a5693cf0c560a6c16388330f52214c6dc8dcd1b4e123c34e865aa99336546d794c9008204cc10788330f561fe47028db909220eeaa64c39907360a6c16182930c7e373222fc59b00aa117a0efc7ad03bd367602a8d9ca98f01d49a485b69b3b11041e740038686000a099c13328da4c0c6ce54c59b3e52846da54c38b36))) (q (q (ReplayFast.packedGroup 6 0xcea6dcc0452699368e16181e29b3b17342064d9980c20f826c8c74f0a6215126bdc6e502be0d72637c7430d9e4fa2635c06b277d2c163a886c48d8f1d34363488da62e0a1241bd443269d18ce0ce93bc8bbb01640fc43bd847a3bea0b2c247077901be023804b00de059476345c78ea21af41ffc7350c5105960b284331d890596026804700963ab400383bf005a00440b284851d7e0fa475c8ec30b360ffc7588eb5048e161415f81e50f4a211c2e78237285617d42f8834104be1ba430d863326ce083c2db43ff8096011c2428ebf07d23ae4761859b0c5e01347568585039200b41d783ff0f421e8c41b8eb487ff011c025802d009a3ab42428ebf1d860fa475c859b09163b046bd80070022003c2df85c71d76104420984fd087e50cc1ff8eb5106e1e8c3ac83cf00b23abc9ac92fe87ff1c3c31385ec82cb18bc0038165009a011c0258ead1d6216140168eb5057e20dc3d488530cba1ba42fa85cd08363aea0b2c5cf0c5e0134023804b1d5a1614003802d1d6a0afc12381e50f52214c32e86e90be901be023804d005a0044037816507fe177420d8ed290d7139421146f38d36136a2eec4930c5e036c2e6841309d211c440c87811d9e13de160816b256913ae36c850a87ff124c31780db000e011c01681c9058616141ff84f7256a1de43be877f10221ea443384711072197411e86e90bea173c2e68ef709d63bd227bc3ff008e012c9be446f8b9e17d21ffc585058607242498007008e012c016801107fe20e411e846f09ee4e0495a45ad8b9e17c227bc62f000e011c3bf88670cba1ba42fa85cf1df111be0e483ff107208f412382c30b0a078c249862f075e083c23792b50ef21dfc433865d0cb61ba42d685f50b7e1e82237d3671de2117e12f942a87ff161416184930c5e036c1ff416580de036c00383bf008e013401680130022003c1d784651dba07247ac857b08be121c9928f4f07d23ce42cd816508de1e8c3d2884709ee177437985b70c3617c2379cefd041e3bac98d942a8bbb3ce427b8d91011e1d5c02c8eeb08363d042088413286613f497f853b26b113de2e6841b1e81117e0238f59009a3b74016845e88df15ec0f281e105560adc1078f071e323bac1768d990abe081a22fc57b01b6059479183bd857a05ac95781e482db17342084165848e3c8a037c047009a00b4008800f00de059476c8edb0aee2c120b2c4930c5e036c161858502ca3d5c96587a30f561ea4408877f10a611c495a86f30cba13a40b192db1ea105962c282c3092618bc06d816502da3d4c1de83ff8f461eac3d488110efe214c23892b525ba19721dec2c3039220e4419823d041e3bec774825f045308d42ae92fe82db0b0c0e484930c5e036c0b692b50ef21df440887a908e220e427484eb047a3cfc77d81678bb2104a0b2c5850586124c31780db075e4b2c63585dd0f561ea423784710efe214c08c92b529361bcc32e865b02ce0594375869d027e1e0c417842709ed01be02384331eb5015e2ba92c1001b4fe40f04007808e0134025802d0022003c1dc858f0b160ef400680570926001c7ad84331d55001e0078011005a015c2498229000e40a424985731f26086c2aa806f03c21e94423855307fe153c95f43ff843601bc0f087a30eb21eac3b787a5108e117c80183e5095a204406d847309d2104c20c900e80df09247f64007801e004401680570926001c219913a800f003c008802d00ae124c1148573043610cc1ff81e10f561dbc3b980cd00f601d4003806e87ff091c90f406f81f201bc05842298aaa154c9439139204e3d64637800f07fe4b2c3d188110f96072406d802d00220ebc114917500a61d5c0478091234e499c20984e90d2e09440fc854f0b3e11cc92984ad07c91a5e00882348453003c11443ff841a45d4114d2ff04a2097c11491a680af21ac02b8ec508663a3202bc5550ae6154c02b841b086642bc81c90930c5e086c1ff841308221e8c3d584e9087e1d64408876f032e422c1f284ad08e60334004807485d71f4c17543ff8436367202bc5550ae6154c7ba8f5d1eee086c242888d09163dbc3d187ab0f4a3dc43ac876f108e015c22f8f6880af36541f183e5097e10647b5841309fe112c29e81b0801b15542a9802d0022003c00680570d2e0ffc7ba8f5d1eee18bc44687a30eb220446d184191ed5368e209841109d210fc2358197095a0f947b4488da5be3d921ffc5550ae6154c1d78433215e40e431781c904362234845805507fe1dac3d18075015607821ffc59b0eb21e840cb83ff087e1044849488d843618bc1f284ad1b3a106c3d19093102222342094d9d83c2091c83b488d89d211aa34bcec51d5a3b1c746862f0d2e4b2c3d48853111a3ad234bc2bf1d69015e2aa85730aa600b40098011001e36e402b86971db63a3c582cdc51d9d1a5e31780db075e072416186971d5217742378471095a13a41f284131d3a3a7c2cd85c309d6154475288530efa197495a89818dd2058c29945dd8586072440c881510221eb442f88331072197432d85ad0bba154234bc2c30392260434b862f01b611c4274841310d3106c79f4697858618bc06d8b0525961e8c3d587a910221dfc4298471256a1974a4d86f309d2058c37485331e95015e31780db0aae15542b9855310d2368c02b82c30436078c3d187ab0f5220443bf885308de) (ReplayFast.packedGroup 6 0xa3ca0c436186c22bb41b28bfa86c30ddc1b08af082430c14181812125fd526e1ac949b06b5562e0ad8234ab0b5614184554b8a4e552aac4c5670c31561e2729454ab0b06941af558381f2550aac0c5c90bdd55fe0a9828706b555f60e981d706055406a80813aaaf71ccc3968712aaf3519c368837310fa1bf2418c831108555de2e485f09e6b00cc9728f34a5bf184c96f557595fe0dfc63255738e7e193c3535569824a55a4378509da13a120c84255718e7255be070810a9ed30c8c7b44385870a2bcaab6cc3d14de136461a526987fa49a27b4c1bd1ed155ae07d86552a8555a63248308aacf0b4c3894f6981ee0ddc7b4540da81a0e8aab2c28b0605048e26584c702460f8a60ac3b70766131a49ad4b9182922fe0eb83b70c9215c245ec8bd117e15c2499c933126a15c2ab1c28b060955866118a6714e603f451d46ad8bee1332354c6ad0e361aa2aafc15508fd4afe05792beaabb0d9c368955b8c9e1bf2328c6550ca22f6a08fc4cd023e131aaacc0990469555e9a78512aaab0694267554b8dfa221e4438174a5671cfc1be81bd2566552aaa9c11927b5554632b8a08aa9f195c857554d8da20d22aa5c37d066221caaa4c3311719551eaa38331064a299aaa3ca6d06562ff2aa0c0af070e03e4aa0554581f205e2aa1d4a90d4d55062f2852902f2221c381553f81522bd2a9ec4df084554ee14392baaa7304941845537823612caa97c72d0e6a54ba611d53718462bb2a9bc0f701f2300286fc0552902437c03a47d3872a19fc3e99452aa6b151c0ce850eaa67349ca98c4d91a2954be27286bcaa5b137c9dd411f823e11faa95c28726a154a614393512a4f0694184552595b20d945b655238a22142c0ac934eaa434e1c98d551f8cf612d2a8ec52b0a21546e2cd8e16a9d30154a7494c2aa33038409355178cfa0c7c355551581da06c2959d2b30fcd4a369468fd91f96107c7e7551382be055c23f551180663cd402a92e4822704fc08986a6aa1f010401c8ffaaa1b0494183550b89c21b12a84c03300723aa22eec59f0bb9541e0cf84ccaa0b067c2a4550390621f9a3efd44308fd062e1f7859482f305e40c4817a82831ccc39687de827b05040c5813caa03063c0ba54ff8e8e4f6a553c333154d4f6e0de93daa58b4b1418454e5a9ca444c2168f90a9df01ac97f406780ce53ba3d7c59d1e721ebc2db54fd837a0e8ca6b86aaa9f701a425f83e4a9f3420c85390aca9ef08d4a7ac01129e7006404352f38cfa045c97954f180be017418454ef85e6081aa76c7d128a553ae18c8a68a9d34d2403a53d1836a4f42a73d4430901308e07d8af8982f2c0c1b28c2290b321c442c436d86da0de41b08c2286db305c1b68c30a9cb10ac2198f82a99f533c0815175806a014c79c917500e9538e0e08180a9c300fc253863125d5537e1288f38a9bb01841f154db8f920a12a65c63101b20a12a62cbbb070e2b7a957c0d9255d52de5bf8ad906fe2dbaa55d2ff003208d2a4dc09d04694aa61d492a8a5971d0c965427f8c6e09fa0a2c1bf0289525e26b94aa80af00e402b52c385824b0a0b2c03902c937162be8dc4a8b70adca2d4a93a8da2a4a487c39d121d4ce60769338a37315ec8dc527f807a49faa45c57927551b1e1cc86c6a8fb0b54a3e44f7806e13da960c5752581384e1cb8e12a913090ca4453dd82964f72279c51b09e50ce616883389e6b00cc79a4dc9842a37221c7c041071d51661b99458a90f0b54a4353b183864ec29e1c1b92785506e0e1941a91030ea44404839839220e2a38c0bf25d95126a24947112c60d9447d547186ce0dfc46f544992ae25e41b988e0a88f005400b93829d7f124c75f54118b060eeaa07c4f90825060e0e08182a7f301841f69346a7771a449dd53f38c7e0b2433953e98a5a326a9dfc1c30a854ef603483e0a73b16841f1538180ca06c2223c0b70c06111a9b3c1c1017606c2853c4a1094e429a986c59d03f138c6099820f041638c219cd30d06714ce60d4932ba7fa0a5a992c0bf03614c6e0de813a919f074c1d985a92601233646688cf0ae14c5e98b931b190203dc550531b81fa03e4542531794822c2407d8b2ca5bf183c2b852dd8c7e19b296dc09f09fe104a969c74b0d794b2e28e86cf284650e4442818928214afe0dc93f29d7f00f41618ebea55f18c414144018c7e100294ec03d255e078a02bc24b00ad49fe15b81e28887110c4204097839220e498c8096a4f7164493c480390061eaa93cc04503d549761699470a4a70fbc0238ec2a373086c0f14b9f807e0eec3f987c901b20a0ca248b9ea34f51d40f14101807a04028bac7cb0ed5447e020948aa1bf1dc44025093908a16d2845c4851a9d40660e68575292d3da609d938707453d4e01080110215242602989089e9f091c15f883e9e9711041e74f398b3a014c10a81f89e6b15ec9694f198c6e0b9c1414ef78b9e08da77ac04926993bae2c6930e9dbb010c761c05f010d3b062e785ee907f15ec01c81e48c6b161c31a46a38d4621c441f43cf80b2167c1e74ebf8c5e3ab495a478b903e1e2a45dc33311751d863b087f69d77154ca5b4eb98b164e5a05ac55f052902ce05980b50ead3ac69f286fa9d5f0404756d39d0cb9096e05b825a9c0f4f9437e4dff87e2021a6e6c853109136f61768336867718c406c83bb0fe61fec3fb87c90f02)) (q (ReplayFast.packedGroup 6 0x15497256178e661cb439a833d0e26585616483089d233a9c1098e90aa0303e4a80561396de292c1988b7c859b1ccc39682cd0e2558468798fd9047a4602ae7c24b2b9d583e7a68ee5041e3b52ab3c7330e5a559a955c7330e5a4aaaaecc245049a431aaebc24528114aae2e9959b2556481a765cecb2bb1573e10695d69d9709141258ecaa7a31064219842b1fe1401e2198419200d417e06a80bd04e53d5e33387129dd310cc9e84edb9db645cc89b820d1ead3b6e82f8edb041e3ba282fc21b20bd217642e95ce976f2eb45b8837b15c1297e5f28bb70662297a30cc6192aed5836ac98c2cac1743241208f829837309c57c836518355826123823b1f29462e7f290ff047a462ab03c34304fd436611d8e92a19f4364864848f219d43ee87b842121f558169c9816cac0712842448f48ac0319ac2f855ff9f1e08347d155fda29e09ca76fcedf1d1e57ee1208eca9dbf574411e8edeaba33a441078ea6a8133e3c10a8f78a06f410c1069036a29f02f489cc1c501a942fe1d983b107e918d631a858700825022859c5832271417e8608215226d3b9e82c9069091e417a770c2e31db3574416d4ecd85c60bb41704ec9a1663b8476c8ec904263b32770cee10432082c7734ee19dc23c52859d0b3043a084410b90bea167453c859821521e1453e10d820d229d57e62bf8579226d57de2bd85810b0e49222d1c5a325fd57d63998712abe7168c13392fe9dc3083c77055f18b3a57be1078e16a3d300d49755175842a45d28e7d1cf094e12448f451cfa3b2124c8e74f038c5e18c47814ebdabde3adc75e848f1d8d57beaf784a709223d22af7cf3109263c9aa75c49122593be610694ea9dbf3be41078edeabdb18bc32e55ebabd63c7c767820f1dc557aeaf59103042a42d2af5c20d0436456281bd043042a44e49c59036abcf579caf4d10b2062124c88a55e7882a40cc2539124ab7b042c17052618e7255c417082e32b7a0cf414382ef24c1579678890ed041a4532af1c60b07664e7400e95e0abbf19acaef55e18e661cb438981412bbf198c9c14cd186ca3342aeec66725a5576e3969454978b2f1422d8bbca27f44fc10a821b216144fe86a820d227d5766749823f1d1d575e11f8f94aa6354c486b55d5847a46921decea9077a3b6aa98c241220953ae02992e484d309a4ad552e580664b940f15277a4ee48fc9268485246d49dea758483093649daa75d283091e49aa506d365141a0b62a4bc62f26ff00fc25392eaa5570b2438946498c9228328f2c58103c545b6220916c9ddf3bbc11f8ecca323349ca988ab499fb19ac2ca4b1f963e2cac612836f196d2bc6399872d0e2605045784ce78e661cb438b4af18cc64b7a575c39115ee2bc457e8a3b15d614e405b814b27ba06f49554b1f963e0dec1b28c18963f2bd41b18b1e99a3051c1134935926a53ac53d4c1d9fb2106c8f24a3f83723084668837b06ca1d1c1988c1b183a03e4a4b4889947e222265ecfeb232208f48824b31985a2cc46738cfd197a4dfc1fe836f24095716674845b1a0156d639c95b3a88611eaac9d5c515fe0d8c5924a3f866228fa68ed5b32b6a345c26a8d1c91831ccc39695928fbf1ce43ef443b918210ea84cd099091e4202accc7330e6a5662acbc749074d230646083312b2d574e198836329fd04e60de8138aba30394085485990b2188aae7c7490c4557360989056ab971cb439a95c98cce1afa97dc7490c46217497d55c586f60d9460f5595844245e2ac5c015004e075cae2526182c206c2903d3852b164d428fcc19f03560352668c37b06ca29aa5b2d57105c52c9e53780f918692c6e58d8429082e47da58dd207082a47e24a9c3b307620fca443c51d2b8d1bfe44386fe91132c6c18b8a488877254c4684437886e0d9c1bf8b26886f2d941b28cd084731ce42e982392b2a02640d8441d883a4984444843b086e48b2ae3c74306ce4f749dc81b683f701640fd53b78a4e4eda0bdc0f702f53556294851f0a4a3552436c83d10d9571608582d8aa0f215437c4a0d81e211fa505d5070a91274650689d106620c7c5054a0d942a277418b8a0cab8706742a34e159c2a01daae0c4e728c128fe5208319147d2306acb83191181254e4bb831712a556fe1ae8296ab7b1ce4a8ac0e92a29565604e9594ab771d1c1d1558987665622adcc5a107cd56261da95892b6f02fc22954fd8e8e53f2adac4d909ae3442ad9caaf1562134c55b55958ba608e28d7c5a107bd18662a98618854f0a9c8d74d039a062cc41b98cbca353472482b82af235132ae08c811719551ab660a86ac82f70ddcaca940b02f518662aa8618ab131584ac455b18ba21042ad7c96711ca0ddc4a555ad80ca0f8aad5c5d3046956a604e81b0ab4f15b423f55a5850e4d440d28304ab4702bc9e855a18a62518aacec3312b391d9e3b38782ab3f4a540db559d89b221caacdc5d304654f4607c852527a152a6a5486aaaad71364ab5486d90da55caaccc6630c95565e461831f1299185639a81250c2a1bc41d9933703a6075c18446158c22185439a83b7117e4cdc0e98308ab2b06e41bb83a2aaf31cfc32795788ecf05243b355938a621c5a418c53927ba1b4c4185501836a54041d1559198820ff4626487381f206f41bf852710e654063f487ed0f0a1e54a80558f86462822ac6c19f09951f763ee838ca833) (q (ReplayFast.packedGroup 6 0x1e603d800100f1577e2c187f10c623ab2aedc75309ca1502ae5c5a50e75194632895caabb3162c95155d78b264a8a93ac489094249d2ae5ca0917b2195c5f355a583a609b2ac4c5532545019603283e0ab0f06fc1d247278a720e5c301872704b955ee31e8478aad3193c6184fb19f62492aab3d56317fe30941bc8c3eaac7558c63e837d1919558e1ba838319bd248e4918925005554762a9855d0bdd543686a8243220553be11b826ca9b30f7c1f2806508a92fee5fd94d91811535602583c0a8770de43a18e07287550662ea840ca807172c2f753438e661ca431452c5824a4eec95888c125894b0e3a985489ba7374c0ee52ab86ce2b72946cadf17760dcc5d04b6386ce2d8a75fc5851d7d49862be92c29b8b00dc6e251d78b0e57e28dcc6d92a39339e345956299631a44ab44ca18dca5062506c033237124ce3a9958692431a44a8648c18b5253ba45fc1cf29a917de1ce9402812f025caed43c78c2e182c13940978e5a28349d1852b078e248446080d301a2025cae58b110e6a53d4ac988bd24c2139c45f804503d648c404385570bee0184b0d48bfab96139c39a82d919fa3284ad2828f10f224cc30386090c1a578cad588be9943139c39c8161036204945cec879147d2d962df8236863b2e745b2831d065e32825b2ccb1062a3372490ca0d012e36e439680d101a61fac9d1926110f71c441714615865a0cbc56343c78e5a0504a2a42cd886610647e741418c2a283404b95cb00fa1cd41f795f3028221e443d957d06060a2c1668cfd078e4e0c13941418c2a283403f8921028207aa51fca3f085610cc7e54a3fa3ae10b47ec49219242198c30a8a0d07de33f404b8a3f12652baead69610947f4a3430583b52b62008caef493384e64a3430b83b52bae56c2490d57b0c2b18942e49601141a36e403f8097038a1fac13980bd16c90f1e39a887910f655f4181828b266d025e04b8a0d078e183487e87352bb219ac3318667288e185245ec0130036021a30ad61526860cf21e3c09728c20f1c6738515012e18349559567141a43f43058607061601b439a84d107de33f4aec864d0cc6199c16486152c2a481c08a95a10a56103445e95890c1a182c4908a3f15d522f63048607197a22f449989219242247caf04cbdab5a32f2aecd57b078f189404bc72d28aa57d41e38a0d0cce025c30a84e6ab1356b4aec46158cce198c335833d024a185487e9616878f283403f95e72b120facadb95f50cd60f1aac4c0972ace1cb467e95f528aa579c30986172b12183c33185710046025c5068ce707da56dcb05c52b0825579e39695e728a957d639680972be94326b05824b048a4322b05cfad047e3e0a4e0c9b91382119c4d755e7941a0fbc04b8ce70a5656d6a7f93d1a7a25762ad6d5b52b5953fe2e8840c926753fc49955d5a26e575481255d9abb2106c216922cabb33fec20a900cabaf008c99b55b5849a090c1248f7aab5b56b47c0823f1f5556b612595d8ab27005400e8086aae3083c7d8555580c24e7204bc0972bb554964489097093a120c84f5387a2064c967f4823d231d025e39680970e224e8a04bca0d1b7228343ef809704e5433eacb938702711f7e0239390812f025c5068617017a1ccc39687150b920714298852b04ce098c2f885730aae1f7c93086e905362f1486796232bae41c41bd8cd4a19f56b48675261808655c245fc7330e6a4e141ae88bf2aa9482e2c583c4a2af04fc9c3839ea1fb017c2d150cfac4e57f48ab90cd885a3e02838d071219a433c1208f89091e3e4a866c24704763ecc2478fbc96633f8c2478fec8c33124c7f94097941a36e450683ef00fe0fb40e2872d09ca137c3f585470a561c4403e95f30e6a0cf4a9480970e72186405f84532ae2498404f82e105de4c9204bc5c9141a1ba414d82510c2e02f420695b52ae236e413192610be202342b98097166243f460d907124164cd4120842121994cd620a8f86a1633de412090b0a417091c11d9609041e3ee2838d0712c1543f6b1395fd0752455c87e90c7205e42d487c95ed01b6073401f80592669455e02083bb0fee214caf6920b041e455a598d0432b5a58a481a8c211f6216ccac98b309f6349d424890ac812f025c5e5845b17ad025e04b95252c56579c11d8247082a3ec2b15d0712bd15496a928b6ea0e308ec1238fac812f483c9b69071241e57a48c291f7012e41aa6c0c0411b0140d624784a7206a083c84d5629a08657a4820d041041e4e2c92554eba06a53ac81d5035891e129c81a55adac4e410cad69071891e129c83855adab5a57a2b13d21d22ba083c88355fda2a643dcad6c20f23f541068189041041e420a7abcf9b1f06083c7fc4097847a025a506ca0d28c257f2506d5fd0c4a183430586090c0e1cd4b138f572b960714a31852b01aa47e420680bb2b5a168c18384e710f2133c9469377077e155c5065627abfa189430581c52a7a035405d95b907ea0ec40a095e1002a1ff27abd5fd0c4a1ccc39696271eae0cf2b13d5fd0c1a18948fc961703a64584af05617866a585a9c9d52302da00849a79392ac4b0b141845623966e116c59f530b838a4c2ab10c0f92c3f0ff4233908eac2b585419e485d90ba565a5cecbad178e0c645ce561d975a2f1c1988a54ac371f7c2675619850e4e12aebcc3308b630eaae7cecb2b9e575c89f52e58af6) (ReplayFast.packedGroup 6 0xdfc9f54dab9bc6127c73c4d89892e12946f04d878b9a15c2409c77100160fdc1df4771801611b43b887fd26ee4f1475c946f005a0fa44018d870926129440948039b2e35e46d98d9b1006396a409d3c507d2002c3fe801128de3ae49bb881308d9361e29b8d7d1ba2376c10d80cd21bd204e6c38dab08361f1c40287ad1b76378c6ef96591bb91dc6005846d1b121ff4008802d0096011c02693c507d2204c2358d870f8e20143b887ad1b5636ec6cb8d7d019a015496a4dbb9cb620e46bc82471b0536ae6cd8df91bf6106cb2c8df69b0f39846d98e5f0836596472e48139032204c3d687ff0f8e361c6ed8e5b1be9362600587fd08da012c023804d1b1210c46cd8d791cb61e8c9e2875907d21f1c6d94d898862365a6c3c3bf07d2362240bc463001611b429b93971bce1bcc73e869b093e136c412882d0eb21eb43e38e650ffa4ddc1df83eb005a38046c7821b058620ca379d377077e51bc70086f31b9603346c7446388c610b42318dcb08da15dc005842d08521054406cdb71ad2370c2e685f10bea1d3437487091b56361c40688171b43189439d48178c5619043218dbb1b4a123c154846b0cba205c4334d878e9a35a4304873b0b4a361c22b809b2c15361e295840c901b0ed49ab85711b42008c0e881d7281e366c6d28dbb008208ecb0344639cae36c46b9800b0a6a14dc231880d0eb220443e38e410766399c6f981d1083610c47228e4d0b9a17c42fa86250c4e1c2439d85a5284215c2231c00b08c603346c38db91cce37ca231c53908c6186c20d85f10b9a3912733cd73001611b429a85371cce1e8c408841b0862391472685cd0be218943139647284318ac9fe96371c4e392406f84729ccf399c23652b98be6424e3a794549e9f182c98f44f7808a2bba1c5c74f0a81002e005846d09ee0e2a73bc60b1c5f1d443144e038ea220ae34286bc901f0184b2947738036042a379c53707de0fa46c78e650066086c86f45938a6e1bca27bc80f0c421dcc40786210b16372c2c98e01105639943e388050f5a13da415c58b101e18846e585931c0214dc1f583e91b1e39f4066821b0d3610c420d8e831cda13dc3d5876f105601e426d8131090a379c73a80e72571203e2c585930ae6380c40784331b36360415f8daa901f14e47008dcb09ee1e8c3d58759101e1f1c2318e65019a0fac6c74e038ee61554219842f0832370c6db83c10022001ca078dba8ee7162c6e5843108363a0c7368773078137663aa86289b0336046bc8033043647943d187a50eb2211c3e385bd1b661a6c1f48dbe9b030fac1f78db31b7e166c3e3869b0eb2424a3b9c58b0aaa0044003940f1ce913de7a78e3e8717002c6e3858b08663a1a005c46d1b0239dc0058e57016310cc6d8400b8aae16347288df31b62106c7228e351e9e1e8c3d587590efe20ac3e3838b1c82392c7018e4909ee376400580cb019a361c03083ed2841002e2c68df31ca238d47a787a310221eac3bf87a910a6203c3b98247057e00e42b9853908c6186c00586e90be5002e29a85370c5e11cc27b86590016037c6ec869d0162389c7178163058e022ab23c61b0836391429c85350f461eac3ac880f10561f1c231838b1c8203340558e4b1b0e0fb4a9f93e918714d163108e509d17011403083ed010d3a2629d8628871714dc34d84db093e12146ec838b1c9139fe00880809cef360472684311b61200e40187c69ccf3d3c71a4d819b02399a737c42b1d05399e21684291b85396e1618a0c9b0310b46c04e0389f212dc23c4d819b02366c2c6842b1b953606236842d082a36dc2b980411b26155c6dd8dab09f20afc9b281671b2e368411d84a71b0137a603083f09b27123c6c94dcf885a371a6c9c3bb268a11ae29a85370c5e11aa26ec8bd021511b623696471cb511b62369655077d11b6b2b8d931d1259246f48e6f1cee11b473f83e92c9e399c40280550ee24ddc7018dcf04360334a5d446d8a6e04c424384dd08da3a1640888249cdf59546e78433083610c47458e6f1d0a1734a0780110ff959662e6940eacaf011c3fe96558b163a2c2198dceaca70fac04347c78a7214dc3e3527f843249fab28c045010d11b629a853701b611b2b27c53707de0fa46c994811ccd59361989542ac971d542a056499b9e591c72d84331d723a2ab23c42d1b9d0a0e31b8282a97700bc03a54258b3a014c3f994bb0f965092989c60b262650aa2f3c6f50afa179ab22c39b0d0e1cea45dc1bb00e622ea0b3c0a102cd590e035963cac831a1435f563f8eaa182c2a381a108ad54fe055953eac7b16a41f15319a6320792b1dc68d099958e6570807314852a5e5d18073152d55463279550ac6f1914320873aa217122c8855127891e449a94ec2c325394a5694a834cac6b18ec31c873aac671b3c28c86f8ac630df41d2562f820a041c062562d837e0d8c1d2562b86b603cc37286df08f14d8605b9360a5af03e426a813b25ae12cab14c1750f1e1f9c1cf561b8d061a042b856178ea24e54340865f0d7d585633d84d70d554b661e992d92c2306ac22b5601823219ec3a383a70fd21e1440f88712636514424986a6aa3f046426b951e89df180c1cb85350fd21fb43f2881f1c2620f427784b2abf3008c20955f59b4e10b471652d38cbe4b4aaf3c39b067a21e47188decabc7009c9a755e18e9a18a203dc6850999))))) (q (q (q (ReplayFast.packedGroup 6 0x362629c85371a5a02c450d80010012002c29b8d890eaa1d3c6a68d5108c2177c516931f000a3a1a6c4c53719da064c0c6871d0a82515498e85150a5628b45a88d5101522b0c1bf83312819286e34a80b1000211b429b872d0a82515429581ed0c16286c416c6950c9e20b46c0c4611ac532ce73d849f1bc9289e3fe804b1b1236ac27c84db89b6127c2498e7089b737842428dde88ef136c3fe415982b200aa205c47708ea13e42b8840b0056012c6c48daa9337266c24d8497090a393427c8e489337392c24784a11ce213e473c48139b0239ea091c4750d12048a406d2df08a2115c20381ab2c7615c23c9c73308921dd6a2e84ca8333069c225851282e7132426381ab0e6a115a058c0010a6a14dc0b980b10332357a067d2c30d0a5632058c1730002033c23687750996131c0cf92c301611dde9f383a2816314d405883d310251dd6000872b0a824c740b98532898b05dc254d40b0745118eafc857082e70004067800908da1fac3a7854128aa152428a819f02e64ac46cd84cb0d0a118c1e9880c88c714e429a8ce51a5e2d2455e8cb31a8203e418b84d908c505ce0d0819d0a7214d40c9818d0e3a14dc69b8cf51a962d645188acb08c202a46ad81730c161e3c22a87e702ce4cfc62a962d1991033e00085350a6e033c2548d5f0fd61d3c6a5847b16b251540738a31159603e40548d968953000429b8535019e066623681350ea635743278d4a826b14dc29a8cf5263a2d641bf81350f1e1f9c9e141358a6a14dc5658193031a4edc6a540cf80021314004846d0a7214d40c9818d1b360f4c2618ce51a5e033c0588d4325861d4c3bb81c30a822af41858b490a2a03e41bf9628819f14d429c84c508da002c00480011b26366c1e98d2f133633942618465076e064c0c681990e3a1fac3a7930116921504a2a85490a2a289c0d1873b157a02a4a7f80f902e620a43c887930f1e206c3ba87e70952033c09a83a69b3714e429a8d9b033e06840e184cd00f61cd422b8d2f19ca350455e8b4908d703e426c846a9b374b0c2a4872b0e5a1d3c26696110161364e2af8d930a921cac23c83d9023d364e29c85350a6e067c0d0916f1a6e0f5430984569b1b0dfc68dc0a9044d131629a846d0002364c2628d8b1b1a4c7400485371a36380c406c5351a26348c59e8ab309b203e44064d8b9b163482262d455038a1cb439787530e9e150ca2180b10a6611ec23f931f08ae1594262928f036136363a98d8c9b270004236853503424b0c2a48d8d8e9e204a058c5390a6a02c46974d8b88c228726c0c49b1ca135fe0d584ce9afb057c9ea4861877e2182686c829083239120f6c5390a6e07b2509c74f1425000600080091b8e106c7354a1b945a11846a640b18a7214d40584a138a56570c8dc486190523942424c4191cad20a621684151b6d1b86686864f1a1d1b7636e86e10ae12006305845480030004400480d88c60ccc1988bac9003002474084311b8d1dc629b84e70ea6151c9d181c314362cec05485251b85195636c87148ca714dc29c84e51a1111ae19884638e4606340ca871d29510f3605f8456828358dc23c40018012002c2368829028213e400041ed9a5a34ec3278d3c800307b429c85371cc639cc23183ef1ca2160c2478d9308d600041e644639ce607b473185390a6e0fd46c6877100aa11ac1e6c801079907b61f483ed1b1a394473980350b06364a0a0c82903da11b429c85350a6e34dc23184e51aba193c32a8d5f192e194c6ad8461146202fc0a084570ebb0fb4985465383da14dc29a846d1052118c2728d5d0c9e357c32985391a6e14541fd80090016186c305884907d21d74728842d1019212629b85350a7234dc29d92ed0136104c2ea85cd0e2520a60f685350a6e346c0f684f900160efc414482d946e193c51a4829801211b429b8e731ca2123c68848278a6a14dc68d4825813e104a40bc7350892133a409cd131a4a193c69141ed8012373c0f64803802a009c0854771a72e39cc2498de483db002400584df077e3942058cd410c9e350a004c009085607b4058475d8a6a14dc7448d5a8b2712dc27c940f0aca11e22a7c25f118107b62a781ed00160fa41df454f801207b4236842b001610cc6d8939728de4ddc40144db808e0fda0f6c46d001210ac3ae81ed0a6e392c724869b090a20b426d41ed8eba0024005846d03da39c49cb8de1092611ac408885f24c238da0f6c00b08da07b424f8485272e377a0f6c46d0d36002431085770016164c4128829104e2044424886108d616d42a793970cb6377c14d82c303da37e23aec009085610cc6d88009086610bc310841908da15dc0058dc31b6e13e49bb83bf0c92366c6d282ad1b01118e29a85371a9501de69b84df1a15002623685770016118c40b877110261ff49bb8eb9005a011c6cd8dbf1b2e35e4161821b0d36127c098875d00ee0024956481388c6284c9bb88129427002c704481388c6205c75c8812905b3a14235481388c6205c3b888130862002c23687fd278a004420d8a131b7603340558d8b1afa35fc2c988390f5a20b26ddc5371b760f4c9858a2c9b7714e4511816d126639a434d8d329427106c0088dbb019a284c0b68e69093e3772509cdab07a614d429b930b142628c429b852d0a5627b451b87210326063438e853706fe276c07c86fe9b77362c24f8d7c9b67) (ReplayFast.packedGroup 6 0x34a43e380f92a865504402833303bd200e224860b00021934391818d032a1c7431e86f10f2607b459f8ab5195e03e418f95428f27395c2168dca80f7115468680b10c16560403d47258a4e2a2c9db46ff8a2200040d6800909be4ec4268864d0e4606340ca871d0a56151c9d1819d021a12dcb1f872508c22cfc55a86ff19b51c964f389d514221bfe07c964c8a2306b400484df09c2144429585472746067408684b72c7e1b866938461143d1546214842f1cad144600481ad2762000426f84e10c9a1c745a08ab71a56550461e43138b1219b4b1a8d751ae6124418944db8e7613f4262ce6f1c9906b62058009000214d40d684c508aa114c307860b07660f4c270851109b6348a288c58f254600542b844db89c2134429a8d2109b62aca262c00909be002426880010a6a11b426284b708ae182c69084e11566348c26dc50309b5131600081ad081611b400484d10a6a13844c48d231566071c26284490a06136c3148d208a070cc466c44db8a6a348c000864d0e461c840c681950e3a550c35380f910de2cf442a81c30fd6151c692851503da1be2262c5350012000455984e11a4613443268723031a065438e84570de2182c40b8cad033e0c7c35388750f0e04fc6c5806d01a9102e30983dd08ad06b600481ad09be1c740ca818d0a6a1c8c2058000862718f431f862b0a6a14dc1cd81331aea35b46b580df08e6521c40c8d6f0f9e0c4c78c440b8c7e1594268864d09c22acc691840b2a8603d407c8b3d03864a3c0c041ad800218f431f800909a2193439187210a6a06340ca871d08aa114c30583d3035a348427086211566348c20586a72ad621bc64488552b32349429186f888170c2c18f92bb195906b62ab88608013000400481ad0e6a102c31e95050995102e39a8c15023e0f4c22484c501624b7a0d6c009000214d422a8457035a0f4c1ee846d0816176c31494551b15131629a898888db163c1df440b876a00041e585890b9a118a1e5ce571cfa12742418de726ca39d20e3c3b50b12361a004c0010012115422b83d307960efc0e3800b035a150427c80cf294d06b6b1a863d0359071e004845508ae0f4c1e580010856071a0d6c639035a132a0e3c45508ae0f4c1df83dd076a35ccb1a846b26ae074c0e381d103ae388c7078df31c4e17142c0840b1c92130c281873a881714d429b83af0c6e037c23988150aa2167472843cb8002163c2c4862900160f2c7258e510c42150427c8ab5019e54ca1e5c0010b1e1624215800b9cae39f424184951cea13e474140098016002405884f90a8107b6215934480130004005863d0e6a30543078613001215c2058c0010b12163c414407b9cda105472b400b8e6a1e4c0b940098c161cd400a87fd0a821524295819f2b02133422493d0800311b40058009000201ec50d881280f701ec00083cb0a92068c0d0819f016251540f6800b081611d645688ab0dfe11ac39a92df08ea132a235c6dd0e76115434484070ae1102e03d8001079615240d080b10a8214ac28a931d03da1184205846b07b6355c6418d1888d733546418cee88172ce46418b5487b7064c38e8d8c80f702c400083cb0a8214ac28a931d28aa14e40c9871d00f6338469a8b451b1a288a03dc001079615240cf80b10a8214ac28a931d28aa07b4004846d0a720f6c9dd807b1092102c6758d49169e11ac560440b8a72064c0c6871d0c9e33a45a68abf196a0dfc18b84c487b7102c236800b000202c41e5854107b615240d1819f033a14ac0f6853907661444370916f0e4a1b7428984750986136a392c9a10c9e2692288c0011c0607b226dd3830e75102e00083cb01621504295945503da11b429c882b1092118451443db89f2266c9cb84da879707b405880010012002c23685390e561ca43aa8c15079620b439293bf0a8606740cf81c50a22143c8b784cd07b621744cd840b100632ca42ecd3108c2288a392c0b107961d3c3aa80090e4a14e40c6852d10ba338469a8d31168a177c512485d87961d3c3aa875308da14e4514885d0bbe178c624485d8a7211b43a9874f07961d545148009144e33ac6a48bd10e4a0634197885c944f14e423687530e9e0f2c0588755145214b40048a269453351c3278d44944f1c9429c818d0c9e177c6748b4d144b0dfc97d48499456193c514482d80020f2c004846d0a7220b44098d06905b00041e58009001611b429c92a3009632cc68343cb800207b41e5880d8e5a1cac96c46ff8abe158c1ee880c8797002c3aa80b10e9e20b4002846d001200040f6872d0dfe3a1c1e58d18905b002c00481ed0e5a11441e988608dff289c22883d3077e204a0f6c0b10002002c23685390a6e20b40f6872d0ea61d543a78d3b1aca358423085df146a071498f854309f2001473a908b1cf907b600080b108da1c8429c8193031a1c7429b854128aa4c7428a852b109234b40f68ce31a7a28945a38abb08c20dfc07c8d391a121bfc2ed952f0c51212605880010a8214ac28a931d28aa064c38e8537109228b45a88d511b1a33b2424c0010a92068405885410a560024005846d1436266c22a860f0c1617b4414c8291092391250dd397196520b60588001001611b429c853714363624327882d0a82152429581a11a7a289c22a482d88da36243278a1b0162000400585390a6e1d543a78d3d105a4c7c513ca271335)) (q (ReplayFast.packedGroup 6 0x14d438e85371a9614ac6a881131a9a177c23086f91a2228b4441893328aa21c45618d4f09a21a9c1998bd2822705cc09a8009000214dc0bb8113145905de000860b0a6e00240b985351a964ec45a881350a5626a40548d1102ee35a4b1a41778c16077c33684e510d60684973844b08aa0f540e3417382ee15240cf81a1276a4c740b981350a2a002429a8b391a26335429583db1a3105ce09a80090a6a05dc2a49455033e06840d18a2f08ea02c427c8a1907a605ca0bbc0090a6a137c68984e109be134409a85150012000432687230e421c749d8852b16722abc68b8d1902ee0ccc5df41778d4e21bc42a86fd070e30d209ac0090a824e8c09a84df1432151c0d081350816150426f81a3033a002400085351a264e94236898308c201ec68a85890c1611aa09ac0090a6a14dc6a593a3001204d429b8a2c826b151c0ce93a50012068c0d080010a6e11844d48d4d1a22182cb1f81df2c6a4f2422a4009800214d429b800902ee04d43f5831316b214ac9d18b2f13da291c230833116b6182c0ef8472862700240bb81350626000432684770e661bcc2a3819d0e4a4e94287863d269e009c3b892de8e4b1c8c29a818d032a1c7429b87cf2b062b2a379c477026a1fac00480010a6a14dc2958711136e26d457886f3192d11de09a8177001214d429b84770e4a14ac3e3472588ee00240bb81350d2a00042a08547033a06840d1845508ae58d427383b507aa0fa439287cf0db2101c28795e30ae11f3e29a85370f8f33d41988aca8e4b00042c4807a88ef04d400084730b124fd409a80010b22163c2c48cfd02ee00243918535031a065438e8537192e55ac5654473826a002400085350a6e11cc67a897112de14ac5098511080e151c31c85710342169422b44738e4605dc38e80010c9a002409a83130d4e21dc3f7818d074d0c4e29a853709a213642a0852b159504d629b8135001214d46af93b116be05dc000864d0e4606340ca871d15a2136407c9543066233ea09ac00102ee1a543e3866d0c7218f431d862b25ba19c414d80090c9a1c8c39085350e3a14dc09a93b10626148c23b860b2b022d6c2ef84610df239d471489ed1106037ca2a887108e6134452386a710320c7c3e7828288ef4ec4391871d0a6e1cec978839b03462c8c5978b190a92557418c84d1110621c4ab94313800205dc34a87c70cda18e431e863b0c564b74338829b0a6a14dc189873b1aea35b406f847310321f3c14283731ae10c4e09a800102ee1a543e3866d0c7a18ec00483130a9206742898449089611da189c1350c161f1cac0800102ee1a54336863d0ce2002432687210326063438e8537062656743928373194232ea189c0010c9a14dc566817b0bbe0c4a09ac00102ee1a543e3866d0aca002429a8537100611b43fe81350022011c1f4841326161144518860b08c2356a401c009000205dc34a87c70cda18e431d88030c161cec6b9842d1ad1200e29a85370002356ca5888028f8f002400085350a6e163c2c492e70f8e4ec46af8d5b1007177c3c947c7800216249738177001214dc3e38b5f16b6177c74385b315c91f1e40187c700021624973858f02ee002429b88131ac607b43c94813800216242c786950ce219343908193031a1c7429b80b109f213fc27e817b2b3a03e439286a506e60b3c1ad8cba82f71c840c9818d0e3a14dc5518acd06fe177c0bd954a900705dc00485350a6e357c67a959d15951f1e00087718b12163c03d46ff8ffa4f42379c0fd01161a966f384331b2d13160af86e506b506be3f783a482f739d42488e5682ef0024000864d0e4214d40c9818d0e3a14dc0d784c50a92150498e94550342068c28a855102ee04d45658cf516b228c46af8667192e02a4191817a82ef145400480010c9a1c840c9871d0a6e14ac37f86a5148e2a8c4ed837f151605da352c009000219343908193031a1c7429b86a511de2cbc4f6846128762d6c587860b25da198437946ff800214dc4de8a3708c2358c30592ed2c6a1bce22a83d5038e18a2352c64d0e4a0dfc1c38c288aa335745678cf916ba14ac2268d64898b14d429b84e51aba2b3c9d88b5d0a4a03e4262852b0a8e378c0ce94050219131629b8b5d159e193438e8d652a8231620d7c009035e4ec42628476822702fc08945118db214ac39d84db8346151a262c0010c9a1c840c9818d0e3a14dc59d8ab1098a347c2958770898b1c941bf8cd688ef4ec4000864d0e42064c0c6871d0a6e15042958cd716762ac468f844d86fe1c920d7c009104d044e305862908aa1624388814c801314d400481a1035e044c2a484df09c2348a225c47707e1077e2c48628822700240d0854909a2137c0d780bf000219343918535031a065438e8ab3143a140c0898073178506be00481af0342000422696350a924ec426f84e10a8e14ac26894a70cda15cc2c8862901620004338829b08da112c3c981ed03be349a227c3a729ae1a92226c00903561cd422784cd09c21cd400481ab089e133c000863d089a069c8dc80b10cd90c4e000858f0de63a1a0d6c19f030101ee2a884c4801306b400484d100024ec426f84e108da144437f807b0f8e115c25b84bd0626154426d8d73085635da3e3c0010ce20a6c236860b089252c4401866d0ae616443c981df80021934391818d032a1c7421581ed1c8239446f98b3f156a) (ReplayFast.packedGroup 6 0x48e00580010a6e1c740c681930a721c843268009016211b41e5866d0aca17d40bb40b189be0c4a005c001024602c400584550b1e150c2a0819d0ea65254140400b81620f6c00485390a6e002c0f68b4680170004091858f01621ff40088009001615240ef872b0e52159431e84110ee9002e09180010b1e02c43fe8047002a00442368515275e0f6c22a83b10012193439085390326063438e819d033e068c0e2853f22de002c0b986dd02da144c31e94a70ae21a142e4873a801729144eb8a9f15820dfc054800a81630004091858f001214e429a80b10ffa4ebc023844d0e2205cc55e444d824600042c7871d031a064c29a85390e42002429b8d370ffa011c9d7846d19ca19346a1844d258654f455e94b102e5048e00480010c9a1c8429c85350326063438e8537024634dc6728d0b0162113c6a1844d258654f400094b11052002420685cd02ed113e000871102ed113655e81c31692113469740b18a72002429a8ce500021934390818d0e3a4efc2a08abd16921d4c3aa874f1a8234fc0588d428247048c1e5c0010b1205da091c3db0012000429c85370246157c0ef819f07962d1c8b78b368797115400480010c9a1c8429c8193031a1c740f6916f1a0e343c669844d155907b622a80090002193439085390326063438e8537089d048e1ed84550012000439085390326063438e853703da048c67183cb168d0f6e29693be879734f4696864d07b5048e00086390c7a115400480cf0996048c0cf953d296205da0f6c4550012000432687210a72064c0c6871d03be070c0f689a511ce231c4b4844d132507b629b871d031a064c29c8721000200240f683b708aa1b741e5857088ab1d3c2958540879714dc38e818d032614e43908001001207b40ef81a30c9a19b43a9854109f20f2c41485c90e761a14227cd2d19c634f41edc44d15750f2e3a981c3038a068c00485390a6e2d1c4f4868508c21cec3038b4a83db077c0e1819d0c9a07b433680cf062734b46718d3d157611345a342818a1e1ca42a041ed8a5604320efc5490a864b0c386866c82ef05dc3c9415982ba05620bbc433085636c20b9c6a502e610cc6bc81311b7d05ce73e81311b1d04d671c8e3509463752005cc9d0df900260bb8135001200043a987550e9e002c29d8ccd080e044c03d858f0cd902c6198837f06263ac4add400b82e605dc004874f0eaa1d4c09a80010a6e19b4a58858f016201ec29681df1aa2358c0f6800a83bf0004a58807b09f219343908193031a1c7429b81df0016177c2158b5b19ee3924725837f090e552a0efc0012962077a0b9c17700121d3c3aa8753026a0004406866d08da52c40b98d171a4e34ac2ef800b016105ce000813500121d3c3a981770cda1d54a58880d08da0a0403d800129621934390818d0e3a145429680b102e6346466a8b3906fe1152140c001026a00243a7875302ee19b44068755000252c423680b100f613e4958817319520c6466a4177850205dc29a83db0f9e137c1e543db80120a040bb85350a6e1f1c40683cb8a062aca140c1770a6e00243aa85350796356c67a831300020a042c48e870b662f721e5c0090eaa14d41e58d2109be20321e5c1770002193439185350e3a0f2c26884df0d4e21dc3f78cd9031a1c741d343cb801205dc09a80010a6a203466c82810b1e162418983cb1a250c4e000864d0e46063438e8621089d0a06004874f02ee1a5409a866d000105de00481770a6a14dc3a98d5c82ef002429a875302ee20346914199838a150a0bbc0090ea614d426f8d22826b0024396872b0002193429a863f0c7a05dc3a9874f03321344140813507a6348c0cc80010c9a002431f81770ea61d3c26882810a6a0c4c18592bb07b60cc418c8a9087b72a9418f8ca2862700243a7875300020664326863f02ee1344140872b0e5a18f409a83d30a6a0c4c66c42818e4614d40c6871d0a6e357c67a8d5d08d61f3c140419980121d4c0bb819907b511ae29a853706fe0d9c5ac92911991115637e93e52b750f6e29b85351aba33d456587cf0a6e14d41ed84d91a950f6e00083138c9a1c8c0c6871d29a10666004874f0eaa1d4c0bb80010c7a1cb4395813507a6132c958819f0a861454000864d0e461c8429a871d1a26348c6908d25195a2acc18f84d90d4e39ec43786212a0d05de00487290e5a000431e817b02ee143c0ce81a708ae155c3aa874f0a86001403d819587d211b20bbc0090a7605da0bdc451033211520bbc1770012000438685150c7a155c2b2872d03261c7429b87550a5a17b40bd845108ae02fc0ca831319ee2d6c6c68a328627000429b84610bbe0c4c51641959b0228da0bdc00900021c343aa875302ee18f43968729033211542b285570bda14b4000863d0c9a1c8429a8193031a065438e853703be1544189817b159a33dc5ad8d6309b20dfc1988ee882f715942ab85ed000218f4326862107b605ec26c842b1c9505ee29b8ad102f6291a1edc63d275e379473d84871ce50c4e0058e7d1cea4ebc2438de683bf14dc6a88d4d19da2d442ef837f1c7d05de00480010e1a145431e85570e5a1ca43958721031a04d41e9819908aa11b429d87530eaa14b400281731a2a2ce468c8cd503da36ca0b9c00108da002c21581ed2322392a09acd7f08ad044e2c485ec801305cc09a85150012000432687230e42))) (q (q (ReplayFast.packedGroup 6 0x4ecc0a3942e8e1b084410a86aa8df3086caff424f815e179412746f387fe1afa118c2310ddb0264ad446a78d0e1b12352c4fb08f119668e78ee68a231444814842b1ff9194e32486f08bdb0fbc588413d827a06f4649457f8d22139a0f6c11f03da10c42178ffa83db07b4922428381be0a0a2a8c4151f3d150e20d92088a7f106c21691088a2310b4219924c8a0710b4219924889eb1a7480144cd8b9a104a263c1bd2c01120e08b81bd219d0f6ea8c81b08797077421684151b690ce62b4855b0be90a7e1408fcb082a3f3a140c42d0836473213ecf9104763eea08fc42b0795039e0e193bf0a920f6c395872f04fa0a0414f817d01ce04940e187eb25861524a30827d0e560a041ed811f067a17cc5ce429f87b6070c2a4872b04fa0a04397829f067111de49a94908673305426584cd00c20ce407795a7029d039e26580e70ada4d92073cc15099606c4073867688eb15fc2bc8583250d0d262bc90b2823f2c443fe83eb0aae047a140d4610fd617cc14042938906126c80b428185260d2414083eb089f113c91f842d2039113e219842b1fe90a060e1946125861fac227828088d70cbc553445595aa0cb4680428183860f6c2a4872f06920a4c1f5845508d602fcad9816725860ecc03e827d0fd611d40e99297029e06c41798a3f098e48dc92486a108ee49dc14093550ce20b5c0fc44c7885a409480a84830d4211de5638bd9065a33c223ac3db08aa059c0e185490e5a518406882ce88d71bb42ae840c88ab0a4c1a483eb27a10d26149827d03861524397872d0e521cac39e93bf28c20f6c96187eb079a01f428a83f108960ec42c785550ab6053c2068349200e407420d925e8693034422781b106920c2c19f833d2afe1154235847509a6136456844759aa2135c564446b88d611dc26b8475154111de6a6845b1a5911d654c8ac5110e2ae2235c4d309b2193c56592691575115622795c508aa11ac23a8367036e4f941d044759aca135456b434984e6113c60e91f510f2571494d80a3043e097c116830304f21154235834917ce11ce1968ad68693327c1a4446b9996135454d434986ce567c1a444559a6635646a995c71989113e22a844f08d6312c26b8a7288d7178c2f28d5688ab510463185e51acd113e26984d915a2179453a433981a206c218cc5690ab617b2173c5670ab217b2149c27d0386152439683db0526059c17394f3081d0b9ea3080bf08ae31ac167c26d04e50a4ea3087eb0be62c449e8429183aa569213ec1c30a921cb4a3083db0fd6003c008801300fe011c0218291017a17cc149827d2866103c9e84293838615243958293099a0a7e0d281808527070c2a4872d07b60a4c949963d29ba09b42ae93a7046d0a4e20981670aca09b423f92b1252d0a46a30827284fb0f841f2931f0aba104a13dc39d0eaa183439d42558d0e0c12129c289060108960a7818083f343248cf9113047a3fea0facd9f03f107761488df107360b9c14981dd1b5e52f401c82551bae07d4712885b0586094c5fc41f582660e6c155822503ea2fe212ac2911be236bc01c94bd05260774173813307320e6c9e78e25044a07d45fc82ad053e3964a3e8e2c83eb072c13e827b03e607d448c8dd2844b0e6c1ce8be904f62faa0eec1dd1c4a38cc22782e683bb0a6c17382911be204cc0e5839907360e743dc8e051c8e00e41d782551bae0b1ca5682cf1c5a38cc31585651cb2082c119858503ba38843d187a910a60ce418c822517dd0c661b383190cb10ce614d839b181a0d9c32c94b914d109561cd829b04a62dac14882551be1094e1488df10266094c1cd83990f72391c1d782911be204cc7028039297a036c0e5839d03ba1e8c3ab81f516cd0b9e173813307320e741498bec85cf0e6c1cc8c0b052738cc1488df1049208ec72a948f1c410a461488e2502660a4c71682e707320e6c22a8b99173611cc5b542938522389419c8dd71c6611ac0d181a91b5e06040b58293089f0d0c710948f089e3952149c13307320e6c58a429185260a44716446b8e721cbc1ce846b1b0a36e4705446b82660e641ce847508d62e0a23ac133073a393c10a8b8516ce11ce1b18e3288d7085472744558266084c727429382660e641cd87b91c0a0a4ca668e47297a39646eb83af01b6124c01b82bb08d636146dc8e5508aa38ca235c1cb00a604bca2f445587320e6c3dc8293299a391c72c8dc51bad113e1cc933b1c86109c6d7444d8b3a16da1e5c42d0852408a189c0e128390a0614090a3247e12449354281a13a1274243923683db10cc7fb41df9b7203520c9c1cd011e1d5a0c6c04d2bad05de00c8e7e82e716148d395ec82771c447f3413581b6124c091c62f08e102c60e1842280f72304064964280ef146c27a400b8d0a131a004c7670275000629c8001001214d4005853700ed0006a0d81230016002400080b10e9e1b645098547076a0674287863d02ee063403d8589272605b42e684df0972008c2b881730a2204d430496230a4a378c0b58dc2831b18f42c787fd08da004c26f934e82ef3d4c0b687168163048c0bb800b0012000432687210a72064c0c6871d0a6e02c4236807b0b1252c433687550c7618f4a9a41778016002427086528247002c00480010c9a1c8429c8193031a1c7429b852d0a5602c409184e11a11048e295852d024505ce00485391a0d) (ReplayFast.packedGroup 6 0x2aea03bc3650da60ec41db87950fc64e3403b80f50926483a09dc3b1076a4f4456089ad12622b1c4ce83b107660ed43f588f306de149405793d102764d041d883b71fba123c7f148f9ac1242c2468c4672a6d22d633d867d12a11e6e1d983b5076e423c22090888a7326ac56389a313620ed41db88b528c21e6c4c784df137614e455989c307fa119c21690048a7326ac45a94611362263c26f89bb11a22b1c4d18029002e0ed41db88f9021603e429c84eb2c3e270a29cc9ab131e234447c81b5116a518c1da83b7139214cc6be896106e6051c29c479b938e270c275893c8a7326ac56389a304de251c05b839728c214e44d884df11a226ec3cd93b6938f26ac45a9461158e268c4d883b1076a0edc1fe9225131e119c4e348b593562b1c4d1845d1169271e26f89ba9357271c1d983b5135656dc22d89a2935726ac4e34aad8bb64faa4d5c461116925ee1da83b728c91e762bc948b0b361e724bbc3270666282249ec5590ace0ec41da893c92eb16ccb0a48dd87660edc33d867d11b9232e1bf87228993132446588c509aa2612465c8cb12ea13444bb43f387620ecca3083f2899313244d584d10ad615642b38561119a13644dd898712ef24cc47848cb89ae134c46549759362135446843f3a6c60fca264c4d1182a1cac1d983b72a0a13224b9d0f5230608f47ed49718d9e1d0c37e496da85a51624b3c24b21fd25664db8ff485ab0b54087495385ae007c1d88017076637fa471c68706051c960a983568b3f0ec41d983f089630a1c18183010e621c9216bc9590b3e254c258856f12ce238c48591710422083416b912e91c7242c10d821d042a453447190bc92cf254c4858ee51e9a083c1098ed511c63c42258c9531216259c2588f4d043248c476a44b187663ccc4a983b70de2261c7a184b10b3e3c4419a88a3118a263c0de874727fd259e4a983b3076e1bc44c3859f2462259c4b68335114623144c781bd2c0226124b6c95312ce242c1d983b523c24774af2916108b225ae220897e92cf242c10b821d225d238e2ac930f05a6238c4c242d785ae26124acc95307623ca448583b1247a086c918910c8b3f254c2cf895912ce167c4b5890b12da2b148b090bd042a44ba4b6c94b06f256bc6c8899092d7167c87f49679daa25664a9894b1216076c492459f8ab2005c0f741fb8b3e07ea471c3b1076e425c92084cfa14a1244936412b8ad615642b3856107660edc08a812b099e2332461c3b3076a56da451caad114625ec014801707660ed41db874f09d625cc4b3945509be25b4adb87eb1186042c4b8896b2c42238a4a6c4d12a4924f62fa93d0914724f4561897507660ed4451493d927a238c4b68ab312e6070c374856b0ab20ed41db8ac712d60ff44b3953d10d625c44bb866d08ce193c92d48a3ab6e1184451493d959a228c49e89771266259a49ec6e915720b9c563896b159625b41db83b51afa2564562893d0c0614e4294894d2af12b363748ab905ce2b1c22e896a9597058c374845d08b6228c4ba8ac98a66518a563c3b3076a2a42275c52b09d52b0e561896a958b2ab422c896b04de2b0e22d8974958315642b385f0957b0bd4103495b876a0edc4ad8d7d13151be637c9408957715642b385f115730ec41da93d0836f17840db48f1a6c6254a46ec8dd0de223c255ace9921b23a3a45dc5b3117513ae1da83b709d525361d983b70cfa19ec4a686f112e12ace2968aa695631a142708c14955b0ec41d9936307ea259a22cc61707660ed4064845891cb068413648b987660ed43058458883b107464d88e528c6225c3aa88b90a8206ec47184d109ca137c47c88f106625802553c15527492a662918517138910764768c9b0fd60b9c1d883b508392a46305845092a3254437889aa9517138c7014a4786660cbc5554a458b1217c251bc6d908fd28d638787090e7528ce143833e946316943488c68945f0d9c0db4a2d8b4a1a146344a2b89f61b9a514c60b2aa9289e0e292c286230c8c1888b9a93130ecc1ec94bf131128962e485cb0e75288e1958b8c93af161c4eb44f1aa0613c250fc2d5067d286e6818a1b164a0dfc6674a1b86ca2d8a078c86f01e24ac24f6c753263927a639a872d0d89276eafb91d7222615d488849d780824f7c1dd49d593aa41ac24d907893ab127424f91fe892f421c24b9080937b26f4851849b215d26f624e84a7250526de1499011091e407a4dac5a50d0a0f9a4d4c4331f35140e28190250a0610ac7fc49a5a74219724c4c68509950b5e16b89a513120b4c8f5849d20c9269624d84a721412626856849d25010b5e16882d71311266e96e82d8817f02fc05c8410931347ac24d91f2930710b47eb4543885a3dfa1c4c5431fd108ae1a18389045525be2c3911e82271c4408949359266020248cc60b2b71001e1e08007077d239e5b889ff00e629ba437c6912a712186a9f89fe90bb175427e84128bb302842ec823490b758dc23f484989fa5062416c4e902cd20a6a5187aa904f1d640cb481789f211fa40ac81505560af48da4815a0f20a9482a465185361942409c3652765200e2aa85650ce91f3e10d95108f8f31ec642836318111e4e9fe82988eeb02bc11347718c5e036ca46476784ca4bfa39ec3eb28f51cbe1ca81170f311c960d2835a8e471d0c0a48521044d1c86345830706120a2c19f471d86ca)) (q (ReplayFast.packedGroup 6 0x75c0ea86e506bd007e3198180802f167c492889b00ee139445c9231113600a403b801f076215841db890b12961d4c4c28175002e232410a821b118625fc01286b9066a081c85b90bb091e430a012d231031e0ecc1da90e9088243aa00bc0291296242c00b801f010e1564012861b2462063c03b825d1d9215bc8b0826704be1a1cb2288b50a72500a12ec029129622e400b801f010e226c012818f00ee13241d883b70d720cd475e88a3129e03d42414175913601dc4c28017003e021c0c783b1076e05d478a8f471e5a1ae42478f5882eb22e400b801f010e23240e280250c36417a041c0bd01a900a603b84c9003e005c01482d7144e23c40414029804a01dc01484e508c2229a014c3b3076a56dc14d80770052005c55884e5130e23144bf8985021e097407d81751315097614d80250c3615ac0148559002e13ac08788c5130a264433a82e701f6177caa74071a06e3af2012c41d004a01dc27283f2804b107403883d1004a063c03b83b3129e229ca38826f12fe24fc05b860303e609743e287d128a62ac44c3441d931a01c43cb88b080e3032c9b190bf004a253c00b801f019602141e88071004a158410387990992005c00f80cb010a0b5c03b86b91146132400b801f019602140c7807700520ec41db81bf156223144c38985195604fc33f8ebd0f06042c40e8ab311a2262a1e8c90b08862102038c06d217e107400f80250ac2081c1d9898d121623144a7826f00e224fc0f983d122d2086c91890b887a300944a7898d04de24fc0f983b328e225fc1da845922da15e41e8445987620ed4220915e87a307cc0c780770d2a166c2da884526c21d643e294ed07a1107646488c483df1d4435e417588ce1e6a012c07702ea0cd41d983b70de2167c45c898d1296156400b81ef11460ecc20e947104de11640128567046a45840de818f0052007c00b83b5076e242c4c38923127e25fc89f811906ea076c110839f12b61fb43f28e130f824d8410a912909da448222cc1bd031e1324014801f004a005c4c389230232116220ec8a3037a063c264841d0fd21e14464813f0232261a464c8a700e6242a20ec8a3037a063c1cf946906ee56bc4c88531083922e6462859f80ee13942cf445986ea455a0bac077113605d4272898c82eb232403b88b902ea458422c9363119922e69b181ab11722336420890b118a233403988a6919b063c1d983b51e1a25ac78748c9913601dc2728017003e021c918826f22c23b2448548b59dde3c5a44dc4c912a5222e33f88d08f3348c4764418f8f32063c462884187620ecc9b183f490631c442fa4799831e01dc49988c48f2f24cc03b45398e9657221dececb0779063e0c788a3065a226c221c0771266242a0c7c07711460cb426480cb26c60b5c272890a82eb1a1c18340098a6a03e4004413b88ce12cc0c7932e80ef01dc29c856b005215641d8801707660ed41db879715762b1c3cc866d027635f4559896512ba193c911841508861244085909482771e5c55d856b0ab21e64336813b10821d5429c83b50a664c744188175085a403c1da83b7091e40120bac3b1076a0edc912922f0c9e27142338175132120c63cc8797157615ac2ac866d158e14e42b383b1082a1064418864f0bea4932420c3b1076a4ccc4458840915b10b446447998f321e5c2b583b1076a0edc45688b5085a4f4480294a71193123c80748b587620ed49e883b5076222b41db92250fd61e643cb856b0052005ca53922f0926042c83d48ad8fd61e643cb856b00520ec400b83b5076e105420d93d11fe6529c7fe849302163d9a3ccc79907620ed444bd3332012222e20a8ff690830ec41da83b7245249542479262906b092413f4831938a0ff44d3479995761e5c28a85250839110e1da83b7082a496a09dc13b0a46110c47e4797925614e445187470f2e26cc1db83b500ee257c6be89ad0eea50a447647758292147c1bd87748f2f0ed41d886e927a215642b385f480ef01dc49e450b83124a52221c515154e2a6221dc50b074706740d7c7290a8d05d626f89be827714a429289b280ef13ac03b412b837a565a03bc13b0e9e0ecc1da87eb00ee151c9d181a108a605d409588ad08ba2652095c8a306ca147c29c84c90ad615642b38561074604ac466897b119104ae3a383312a0101de42088f30a2a1fac09d86d30a6a0e4c29c83b3076a0edc0958459158a1d1c03b88f5133e0e8c1fe93dd137227043f1867b0886493a03bc12b08b2210428a87eb027615ac1d883b504de4f44a53807702eb23a422e889680ef14e4562874703720d9403b87ed074904ae47985150fd604ec095894511b22b1c4a093dd106a1e5c45192bf122904ae47985150fd604ec1c98539025623d446e8ac711d2180c4a388308257210447985150276052c29a874f072614e4451874703720d9445a8ac7074606bc4cc93dd0c0602dc41a88310f321e5c3f7867902ea04acadd41af8e8e222c0d788348747228c1b281b90a721d1c0a583b3076e1bc421d83a30fda1e543f1817527ba03e446448b591460d943a3814b07260ecc1da88b528aa56dc4cf8603106219ec4c684df137122d64518d1b1161210647985150fd604ec3698535072614e44d788ed116a2b1c4ca93dd106a1f8c3cb89311286180c42089478e8e228a498cac5257e24aa45ac53907660edc45a48f38c36) (q (ReplayFast.packedGroup 6 0x20aa46dc55f0c824f1c18448b58c5e22d246ac58311a92366026939091af008411b455b8ab6220246ac2af22cd0c8e191832706422a72191ca5506462eb2084c0430211000e1a18002895f12bc97448d3855e577a468c03d2bdd2336136827091930044010810e918f15942ab85f0918b2ab431448c387321d3c36d8462917f0f041df800f0aa60f8a442c52b274515b6718856c910704cc71d820f1bdd0ce647c8338827722143f18883103e04ea45cc67f2a6d22de3138da08cd319a433085708ee30aec0978770916b161c020848f134922ce6bd829891630b0c82746c18d0a1b02457c4d72aa522ae034938091532304949964288e3036c23845bd8e82177ca1145bb8e6a1cb435f45a181f60c8c26a81192a420e7a2a5c5bd0a9616ea231c5a12b95005e00b84628dbb005c36e4159802e0562112c0170449053e00b814e914f005cb0b48a5802e586a451c0172c5d228600b93d6913f005c96f4183802e060a33bc0170ced227600b944a9137005c99b4899802e3262449c0171125225600b93949123005c9c1486b802e4c520c3c017030d210600b93008fa7005c94d402b802e00aa2b8c0170ae11e6e7af82c31f79120632284fb09011e66213843922bd1e5e08c84d70df91c8e4f48e2e8e074194107902c8e03036431888be8dff450411e8fa48dfb06f48ab46a590de0cf22b6c1331bfa084c6f6456b9f2e083c7eb456983521cea0dbc371036d0b5602182d48ac704ccb1a455b84225092285c6450d490d262c38348899f15ec93f4253823a094a067c4e1019d132634092d2818b005c1288023018910d61ca92f285230104954427f866253f20bac21b1e69044629b87d2804f086c972402588663f0a00ec01d0fd6009200ec175022209fc470802703a2074c00e95eb11a5009e0ba81d711b60754012938511be044401382910046088446a429183ae07440ea91770a16431a13fc11102ea07440e988d3052257aa00ec27f02ea0094185874f003a005445b8087037a24cca2a84df11d623dc268960111dd04460eb81d5004a4e140ba856b11c1009e0138015022105d600b80250ada009c2ad85690ac6005426484350dfa05d4a3189290ffa14ac231892f08fe3d3c9e884cf124d1bf60eb81d5004a4e142b5891e886b009421a81d703aa4e1437f80af0dfa074438046ff804608841b78798899f1c441fe91f7115a481221ac1d703aa00949c28023120e241447f856b044210d2264c4cf03ae0754012938500462274264889e899f032c38184cf0dfe23fc26480228dff0a4437f44cf8e06075c0ea8025270a074448e80a71f02075c0ea8025270a133a264c22109911c0e381836506de247a381c1d703aa00949c286fd8ad6255a267c4cf1209142e1559048899307541b78435815e3eaa012c025086a1c0a221c6d10e8628bc28593ea886b10d401281d703aa0df41c384430e4a238221ac02503ae07544bc843506c60dec4b1872511f510d6012802303a20754488843503e625543cb89630442132221ac02503a2074c0ea8339a16a44f411e8f9884ff0744ac54025804a09fc1fd802304a20ce4139892f1e9e0ff44934339804609441384025923e09fc0128937123a0ce43a18367082e106c20c8cd1243214b446a427f84fe009448f893711aa24741b381d703a6008c47f843503e6246c437892d04a209cc00b856d004e156c2b485630eaa4ec4494847f08c624bc2339204886b005c01182510ada156c2b481d30ac6455413993e908c509fe49b802502c65124011825103ae074448f891d0e864f0c36887ed0fca1f9c3ca87d510aa51640ba827128c614549c686fd01ea0abc32682e1122d05d6011825104e5009649b81d703aa0d5c0a988d5004a0dfc48f40038c6e000c13f4025804605d401281f311fd05d63cb891a804b074c0e890b503ae450c0ea913d06ae054c1ac86c9004a0d0448f88ff125e235418a852103721c8c0ba8c6f00720ab42c2931908691e660e881d303aa44f4264c4c9218d1e5e0eb81d303aa0d641ab87312a4d1c0e0e881d5067232f2380c4cf1f011bfe0e881d32bd51ad68a891f10b3f083c879456fa29a083c8f5456b8ad623541b2891c8ad70d8c1bd88de8ac306fcacb448390de139a221c91f12f20dc44ab4291803a005404040238886120c0e981d50522008c306826d034215822b3c23d234515863aa854909a2159c4548969121a06fc4be953d10d6265c46389930ac226822b3c7550a92134422e88a111322294a9e886b115e225445588b3037a158619696008ab31be4ae88e8e89db1d4c2a34023890615a42ad85f10046104400a86fe852315a42418023082209bc05e82910e5a15a42ad85f1038a515406a85ed27a1120e06486170521110e24188d70886244c0e880af1f02133c481448389061fac19c44cf83a6133c7cc84eb841e3fa2267c1d303aa08f489e84c9841e463a241c1d50886244c0e88cbc8887244c49d836306fa24e4221894888b31d042f086fa836f1d040db402582be0092221c1d703aa4e1220ec61104d90fce0f786c30d0e0cda1e8c7030e321c021dbc4b718d50ed610a821b21790ece12f827287631abc35a873a85cf16742bd820f0b710b5e39a872d0d79097634185aa831f425c448894d099d0216023808482eb1d0c70383a080ef085482140299e063c1c31b8f48804b) (ReplayFast.packedGroup 6 0x3f024e5cfbd1f4e3d7c7d5803f13961fc2587cfa904863f22578d3c7008a4b240e8830b10f2048495282cb050e01f411289cf08563f72553caa71fd12b562a9855f0cd92b4610d94e8959b09247ef477180621dc2565c333065a2cca563c7d306792b16199832d19b92b0e122842d2309273e4e589cf163a0dc459a4ac184863eb255ec879067a2baa55dcf910836448a36bd2130dae44c2434c8691d510b361668c1c95732eb437e8a5493730e641a789b8956702740154ab18d2204945584a37a926079c02484b103d6154c51b4ab1860e0b144374aada43e47f483b88d523652a9e12682431f712a6654c824d0482460254cd1c7048a45e251bc55529550d561cd81250d2206c41aa873a945f2934529832514c10cae5cb8a6306562f9a50ecec90ada4d641014a07824a1a441438308939f0d8c1be8b2893970dec1c3836f1981271e4e38cdf06e232da4e4c74d0e25271e1be836319852716b1a93fd05c1270e1ba838107062cd24e0c5e90bd621044d2497980965762355c7450d550d7e1af86df12f126fe24c90a8930f0e6439d92f5130d26ee45286bc935f1d344d7873a84134e6435f8687041126e60d880e981d21c5a4d9ca250dcd049e00c8126936322ac1f349af88c60f943448894935b58dc9a749ab91560f924d3d28b040102d605a83e2934b1a2c39d49a3866a19a435f49a180c6081a4cfd0f521b60abc816499d933a0fd216bc2d713d219a419b499d87f2138cadc49998e9659124cbc2f3038a06c24cad359040d264e39d93590d16081a4c8c2f50e75263e4438a1c931b128c477498b91de129c93949878dbe15c24c2d4010d1a15c249bc9371a0925fe1ec85aa92fb04eca11497b8c1a0944011839d0bd621aa4bcc6e30ae1124624884a7202d25ae7b38f77091e3db24b4cfd30d363f5a24ec4a7094a48ea24cc49d093e1264923468b8d1e1a2c2b84965897a4daa4b1c5d50e75258635886b70e75257e25384a524892576349873a92b7173c2b841278042049a260c4c10e75255e35986bb0e75255625e869292a74d9c4864951812e560249fc46311291a7e49f8951243a1a7c90849518d3a1a8490a494f8d3a47fa4a6cead0205252e01a857929d125262fa86d50ae1251e45286be928b02bc05589e69287041433b4941a37610548df493fa392471434d91c2927b289451a85f492770fd425f83f892731d949e8492992521cc429c479d894e18c43ce4937994e0c7c55549318b4e2af2497c41b231124164828fe8925b21ac2f7492b9e1257348e142fb83e204cc9fe82fb144a15c2494c6670e961c4a493c207029e1f4c0d849258e621ca435f490d924a2434595492586fa0dec5a1492392460df41bd8b56924733cc1c38b2c923f53141bd837d15d1247609381b090631624418491b81b64a7248bd1c90586415a48ad29707e921ae452886a92271c2cb1a491186e20df45d0490d870e337a485c0530b3a531a220cfe108823f7a483c2bb220d241634e8fec92070adc4b748ff960a1b0c2c488a491f73e3c34e8f9291f3053c0d8484d909a23e44e780fd139523e607c80fb13c521364ec8a0701ee27aa41fc83f1f2215d47c7483f8af61604812480381d2049a39ec585007a368a2dfc5bf10751c5e9fe82948d5b1ab438b9001047a468238bc23f04963eba283c5070ad11c1e12486d7848e4072356cf8522360914865469982b615860ab802a81e7047407941bb80e606ec19693d90ac119d61ec83f08b73508c9dc932e85db0314136428384be1762114c1a7260e4a3c30784568133497490f8099058a46cc31882d120ee036414d804526ee07ac90d91fd0ae64dfc01f84a70fe2235434c83bb036a1fcc3fb87c910a60a1432e82290852301a04cc06d0132486a114d37701d710b48fe40999e4208a4882820f22b60cdc02f8e3d003a0bcc04c907700864de406880d31005026617691b305ca3fac8828099055620fc3d187c9255e0a0c90f80eb241908a69648f208133017c71e88f905e632f412f82290022026404e92bc895f034c0d840eb81d651dc83b40eb867e486c92e86950d6e1ae4358921301d612bc2c786ad093a47f2257d1050af600f431e8e3d003a19d4383873b113643f48ad820f0dae12748fe873d24060b9c2dc84ae8daf2e4c52c82ab01ee46cc57192fd0c9103ae35c92130d621adc90c84990d5a18f407586748d5b1ae4909869524ba441490d857b007a154c2c791fd07761fd442382e722b6017c10382ed278e46cc15588fa81d718f400e86650e2e28dc36c86d70026008445e80eb2af6262435645b9807a0b94422884d0f961eb40fd8833099e456c15591c705da46ca257c59b220a385c2dc829b05560adc42291b3238e1d6497788f9241a12bc8ad48f991f20a6c19b48f991f2484c02f820111f647f402380811d8623f6499833c91f7441424e863504be32f247cd25311ef47f42168fea91eb160c9d548f3855e4aba3f8c4a70fe24ca4a0848f180864a9a477c8ef11e2427c250907c91e31224245908691df426485448ed81924bb2475c4d927a523a64748c3b0bbe30fa474c5e30bca34a2401c1b1029e4a9a06ec58901ba200c31c863b116e17ba078c691024a4b14078802b0cee056c0d848e18e7e556a254c1b906ca12a49c648dfac6e539a46ec8ab07c5196e2bb865b1b9a16e2415c75309c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47ec90e91b129c241d20c9cf231e363ad4a708efe81e33d3c1f340df8af6242a06bc3e928c101a6b12833c80b345145a191ba80370164034875125ce18a406b80690ea218a4304860725ce1a5400d83ff04de0164460861b019647e406f80f126ee164435f8193133a4e720c9d3770c6647e439c800f26ce4a7c162809706ae272a078cedb2baa0ef42a5884b0ede03c402986ff218103c6a5d807500663e4206fc60703aa56ac00c95b9273a138c4ce82311515035e304860704de23040698061145256e403f83ed1516007439c866901e20b5a034c3ff04de016446080d701be0cf419f82c500d20c2206fc0df01ae006c1ff826f00b223041658879060e01a68fc80690392594206fc0d726ee09bc02c85d908321a5c3b58f4f07c61ab41f340d7803609f406f833f05360cf400d80d723f2064a06bc0590392035a0c9c26f00b223041ff811f0736032c0c9823301a6070443f89cf220a486c8ad8f210af63be206fc3ff04de016446080df12420c1c03489191bb1037e1378abd10f21764166401b87fe01640fc863701be4ddc8fc93030c6616d434a875125ce18a439986070c12164435f86bd03ce20fc1f3800f00364d9c0f5929f0aae0a6c04b822306ba4d3c4e787b4907f079c39986950c664c0c8fc937709c612dc1f1800f26ce4a7c14d809706ba273c11187b59fba3f8c7f694971ec916460e885910cd207a22dac63723f207e41ff826f00b223043ce85b487ff1cac1ff479d860e0c24162833e8b6b16d406fc1f900b209bc2ec8f4f0d2e1dac06f83e68ed7003c00c92c703d51a5e2a9855d0d2e07aa06fc1f926ee18dc06f86ad89be0fe206fc26f0bb23d3c31b930300b2071406f463783f2016402281c915dd16d619e887915322c3a20cd2790aa6016403080d304de17647a794dd2a7a0f9a0fcc1f92b5908c62c7898883f307e41378dd90c0e07320fccdd900b228a40e4c3ed28c1064e118811f860e28cc18440df8c66035446e855d04c1035e02c826f0bb23d3ca6e855d29ed01663aa86290c0e09bc30d80590392035c0e68b19039a18cc39c80cb0b6a4ddc06f811f1f4a3fec4a58ea8823f4ddc08f81930af2467c12091fc832700bc9bb890b085a459208fcefb04823c8206fd025234a090490d40d780b207243aa862904de186c06580d724a2400479b911b0d5a00bc2bd95ab121600642d1916a81af01640e487550c5209bc30d80cb01ae168c00c95ab077a2cd4aea40d787563b6c08f81f9077a01545978f912182435c01794bb1216437c3b58577095a1f2c0c9913b1b92035ca6082e52256037c06d90e10f6a40e20fcc11f0bb221a45978aba823f57542ec811e839301643aa86290c0e09bc30d80cb03924ddc20c86ad2b5600642d186370aea07e47c28f9d16763a720fcc57504963b440fc90b88c6f3ffc12591188833186c13787550c52181c02c81c926ee10642d180192b5656b220cc3ab0c3609bc3aa86290c0e01640e49377019610642ec83bd169a573c592859b16524b045958f79251221147bd87590f964064a408dc90c5612b417293531f1218bc31b8f930f6a3df220cc433107e090c20c8f8715a23a7a121c419201507261fa81c90c661ce412185b58b4611a60e2928a848707340658223154e15d423481e70b6a1e741218e99121610ac0188f668f3b3a4c5a18fac8b6b3e541218f9888d347e439a8307151e2c3a111c24d158507e6017890a839b556489c41c9969e56b202cc1cd00b24ddc0e481f91f223eec11d8fea83f34ddc5918cbc839309bc3aa86292b560164a7a812187de518208fcb37204901660e68059200210b49104059839a09bc3aa862901a61824399873500b249ec9648097169e2c5418586bf024101661d581cd04de1d5431490fd0c0e51c430d89db16a257540fc859b0f3a1a542da884510961d643e587f9085a10547c88fa51f7640340e4950f289a016410792e9023e4c34206822309f21e8423490148f3b2d440e695d503f2276c13787550c5243f430d842d1f223e9410794c3108a1f2c0fd82e5157907360e68acd039a09bc3ce41cd8eaa18a4a389461039a24cca7a85ed2b624f420e6d46104de1d543148607039a4ddc1f794f72b5907365a3826f0eaa18a406986090e661cd45aa81d124f64b2493c80450aae2d6457881e7058a0d644508b4908660732578c43315e22c3a5acd46301a2034c31486070e721ccc13785d92b56566ca7b8021013a54f40d8934f024e35f4abf853296ab56b45a8c26f169f17649e84b4daa1a2d2e11f824b1f7107360e68fdc96932a9c122918e968f1d54314947128c222142f695b4968b15ec5684b43806a242a59fc2f30679252e10a894a967b24340a989c695a300cc5684b3b8066242a59acb2f16692cde20d9264964b08fc2c0824b1f72086c592490b842a242a59ad5311f212cbe2bd950915a12cae1258245005e4354594c57529d12c9611f803329d23ee213eccbd04fa2c8e120824721ad1c1e7c587071fc92b369bb8b23159a3e12591d3770496093487c4b19a00246841209202962b011496481d10596079c162835911ee22864e789c700fa0892165ca991fb104869e380452592074418588790242228414382cb003208944e5c9cf11ed1e769e885d90f3a3ebc1218fde8f3b09141269186839b0eac4e581cd0b8a090c7f68f650f3a) (ReplayFast.packedGroup 6 0x1fc03e81c9073602b406880d3003a17342ec80e90bea06c42c5811d28c20fb4a388313139e0a5c14e8a090982199e435822282bb05740ad86e684630e6c3e9802b036203b418441c9812a006c19b81c9241653d4a30823110f2199c4a5829f0c4e05b4266892f28e21b64231494b8036482c75d829f125f0344069816d099a51c463494fb097a06c428488b68463025419b801b0c4e007411885e90bd6251c41894628463006c0e494f52416025419b801d1d765324118891d951e0a7a118c62702da071ca388a2d0d7d07261378095066e02b406880d30036189c312801d00fa01fca3083ef07da51c449988790cce247414f816d1b3a072436c8230923b24742ec829e923b088c48e8313053d24764e7886b885a3f220e4c5cd10d502560e480950736006c2f485eb003a1a2c31288b3946a518a100d18b04023ed411d8f8a8403090412390d083bb08f44974095803602b4100866712661f7c45e81dd085a50f404a46678036523c43c833d1b4e38ac1208e1c8403006c0e485eb0bd202b406986270c4a0804a7a88bd0cce0cf4a31943d10f51c9e8e18fd3048245f2333c01d0cce26ec452894712ae1b1c36c938f02c2226417042018036072414a85eb0bd202b4313862504de007403e807f04021c9c19e94630e223b6443d486b82da03a409381b08e4f199c4dd83ed04b90a562f585e90c4e189400e886b1082225419e873b0c8618e416d41c9815a0344069801b052a50fc0e4455183d6154227ec20f26490c4e2ec8d7b1b39072600d80ad052a3aec3138625003a072446e8313003600743138ebb015a0a540e488dd0c4a0c0400d80ad052a072427e88bd29ea034406982e105de0bc414381b1116e058428094628393006c13784fd29ea50ac45e920b29923aec39381c900363aec27e94c929ea22f4137942b0e4e482c056801d123a0b8c16c8669053222cc2e5853312ee0d7248ec01b015a0a5475d8625003a247433485cb12c1247600d84fd299253d445e826f285602b417088b315911c9e00e81c7099a22cc17044fd803602b414a8ebb01a2034c3138625003a01f403f84fd11ba0c4c75d94c9052a007431388dd0c4a1c9c18082e08acf083c2b38fe88e4f189c17782f1050e06c451288b702b21b9a27ec01b015a0a54313862512660cf4189c2e3060316243b542958732523c4e78def1b5208f470f40e982b22092056c7eb01d202b414a80d3117a252ca7a833f0036482c1378ebb278e189c31281a502a64ce40aa8301099a13f2074c0ad01a2034c00e807d00fe0894189801b003a034c03e807f044a3ae40568295067e532433780d10c4e189443c80e914120a7c00d826f0b9a17642fa869712e61a6c96883ed283a51c41e5c02102d903a6a18829d073203a4a1b40ad80360a5406880d3003a02b490594f5117a0f2c021808700c20174a38943702da13f41cd897d113113f619e897e8797006c05694f5117a532475d829501a6538c9d38155079613347a794dd2b8211fc37843cb867a0a6416c40ad803a09bc00d8ebb278e532414a80d101a6189c03e807f030608940a78105294e00ac1e5839b036202b425882db27da0bf40518a25116e13f437340ad81a601f400e807f044a006ca6486250c4e034414a8183029e3ae4a5383cb073606c409282e50a2a0a6c1378ebb278e01b42ed861b06160bdc45b893d0d9215cca3084d107da506ca388d9d015a14fc2a887b506fa2ee45d98b85175e1cfc33d80b70e4d15461de82470aa23d5a29fcf99085a454a056c0ad03d61ed41be8bb917662ec45da873f0cf6193c09d963283d707ac1dec53f077a3e0a0f5c20f048e3fe40f1c415201502b61c481eb088243ec05681e30f461e943e5884703f611349004389abfa0ef4107838887970cf4a59953d07b50a563f589330036532406986270c4a22f41e5829507361a1cb228a25123a054c4a5d41d030124761cd932b0dce53c40aa934703010a561e5826f00363aec49994f5285622f490594c901a2034c313801d066e0a5448e8589038e17d4071897e923b22f435f89252c821cdc5168359109608a44bf43cb80363aec313801d123a09bc00d8ebb126653d4a15920b2992189400e894b038e19a47a785cb29ba50d41e5896112ff271c54789409297006c49994f5117a482ca6480d31296010c043806107964c444bec17d28c525de59e8b1a8797006ca38816d0795252e17093a705310c4e1cd8312923b0e6c46ec687144a268a443cf1323de086c87743dd87ba51c243fc1170df921a651286688dff18cc98186fe8acf106c2b344178862105c2148ff090974c4448e483f8df23a7a407c7b5101e2ee45d98bb517621cfc4be480f901e06f452e8a57110e2942407c8c518de1b445d347b597ce298c5dd8bdb17c20cc42634797a62650ac00c83e68ed758d43364739838a18cc37fd30b13611ab628a8a55175a2f1c5e492b30c9e2efa34bd17f1fae08f4878468d807e3d7220cc97708320c841948aa8883310645044637808e203a2dac68d12fd16468a390e7041e47522b5c213043242da260c4192a9228ba20cc333065e2a121dec53f26690b2e214842d1fa908ce2b58f7e846313049c44223a2f63f2c11e90e683f3295455c8119178107ae52b8baf179e1e5c5e641c9867a21e414f41938326072410a9153207e450ca70915c8393)) (q (ReplayFast.packedGroup 6 0x161e027801b0b1a36e41a985e92606189c31281d1114a04821a9c0f10036013c6dc91f90c660d4c00d804f04de4d3400785871d764bfa321c69f0cdd161e00d804f1b7203c498186270b1a07a49a6802d0c4a186c06585870c8651842738ab110f245148e28f090ace1dac8e4466f978e337455b832d1255199e5628a9d065e2ada321c58701e25184273801b009e16340f48ab10679161e00d804f1b724ddc07893030c664d34008826f2856189c2c681e903a23aec2fa88dd0b9617341ae897f0036013c6dc93030c4a255ca3045678aee242a078c04f26ee006c6dc83f52606189c312858d01e2169409040f1926603c4027801b1b724c0c313858d03d24d34024862503a222544e0963527fa0cf416e44699e3608548a940f184de013c9bb801b1b720fd4460858d03d24d340078ebb0bea11a42e68ab101e113068a382151e1511a60279377003636e41fa83f92606189c9a6800f0b1a3aeca6485f50b9a28947a789b512a90e26345952886a7007448689c72ac60704a719437020e250a195d145041e4712189d1011e3a086c90b428d847a3bc212ccf8d0482434a0fcc24704763eda0aec55f02ba14040158157264507360d280a30fa502564e18b0906fa2c4a038c09f1095013e00d804f278a006c027858b00e20e6c312801d012a17a40e640d786de2c2204ac01b009e025431981f90b1617d406b85cf0b960d744e741f983823ae40c040d78036013c2c585f50b9e3aec04a826f03f2035c70d92fe83f301c41cd801b0c4e013c2c585f5144a1a4433c80950c66172c31296451d761ce41fb946309a2006c2c585f50b9a3d3c2e785cb06ba532431386250bb614543fe880f0026555a027c0710736006c312801d009e17a42f581cd8d1622ca027c01b012a18cc027807104de07340fc891f0382035405c942b138e558c110c28706ad07e60e6801b012a47e402780710736189c312826f0bb629545e48bad170e06f43a183a528721f945e187c10faa0a3445b92f103f21b245d181f104424f8c0c88258851b006c0e6804f00e2176c34386ad28c507e618492f104f22e8c110954c839b006c04a91f90c66013c75d8071073609bc0fc81cd12a64bfa0e6c01b012a09bc06b85cf039907e600d80950c663aec038839b04de57ac23492fe809f006c0388095009e0fd413788c103f10a26198837d14c507e64908ebb07361ce2027c01b003a0254038826f07ea2304499833f23f23aec0fc830905120b1c0278677227107e61cd86910e71035eaf58edf227e090437c40718036035c9e281f900e2035c04a801b04de0074981863303ba21e41468ec9038a269a146cbad053e176499f829506c62e8a0fcc33d003601c42f4801d0bd6229400d809500e218942f5862726060482038c01b012a09bc75d820300e23b2406b81f90b160f0c2fa863329c6173c48f8a8f052907e600d809504de3aec10180711d92035c30d80cb17922eb4547837d23763c2487291c50b0e0162038c09526060cdc19e801b1d76035c04a86270c4a007408e80710b160f0c95185f50c660b8400985cf0b960d743c941eb97920df45d641c985c211f40c740718036189419e801d0c4e3aec19b811d28c2255c2e586c90d660254185826f0406035c03882c703d6006c2ed81c928c614545e48a55175a06f49f541eb812a57ac0e4c633038a03541308357138d01c6268863329c601c448f8bbf14aa2b842708cab2b4501c617095eb139e248c14692f110b601c208ec6b110d1035e06b8095260503b61a980ed0531035e04a801b11fa04740e480d707ee07ac388946283d7006c1378095003a077443c81eb0bd617a431386250c3607e43988deb0b55009e8de8f0921ca009c8e2429d86c60dec58342959f92439411e917883f313440659359143a1c5475c887b0ffa0714944801100260354a158717284e0ce434b8973053a15dc5268b8b14122e245c6890b022e574a0f5c01d03ba13442f586270c4a080c14a8841112a3b2439d86432c6a500414e8a4d14122e345ca81bd2c022e4a0eec5eb0bd2189c45289470e0a22da0e4c11d11fa025400d862504de00741fa88c11d92072443c81dd0b4a22ca0eec5eb0bd2189c312801d052a210444a873b0c8658d4a009207053a1e5c5c58b8d17020d8caca41c98bd617a431388a7128e1c14231411d812a006c3138ebb299204742c585f5144a07241fb893309be1a4a0e4c0d7023b02541fa83f909be006c04a8ebb0e7103a68c68fe7047a4402056c5890cd9025600d86270c4a00740e4839b03ba02540f5833f003609bc07494f52856482c06980ad01a207241cd88f11d76532433793c7124231a4a38816d023907ae07488bd29ea07241cd80ad01a2034c00d86270c4a00743439645144a07ac4e086c70e0a1b640b086bf082606c47a78125277a0bcc12e41eb83920e6c00d86270d0e289413780e929ea50ac905809500da3aec2fa93c70b121afc35e830b09a224bcab181eb09c207e20f5c389067103a60e4839b0036189c312801d01d207762f485eb0d16048649e946281d304840e4809512660cfc137801b1d764f1c49080e9299219bc06980ad01a20e6c478811d28564fb404e802115921b94aab411d867204740f5891e823b0ce419f8667077a159c0ee832b1eca3f747f69551120503a6137801b1266532404a866f067e) (ReplayFast.packedGroup 6 0xe841da80d5037a0e9c3f487e510e21f04985839f0a72161c33d870d26c10e7e29f8c50827b006c499869728c2137c26894630a2a01a413795a127d204f41d0930b073e06f41d387e90fda1f943c288710fc6202c3e0850b0a72161c2238c532c02316a2c3c1bd17ea58045f944478d2e4d840f88ec926ee0fd41e485b1088e0854ac8864f0d5114e60de8c432c023102285cc67188e317c2c386cf265902ee29c892880d3006c0348c25003601a453680bb185e0cfc19e830b003a518423484d109be30c46138c290e7e193c08c944510ea02e6410878728a2119c61593e915e606d4475406981760cfc19e830b00360074034850b009e11a4090801d067a0cfc2348755038a0494348839b04de4ec405c80d1117a06c433b86f10c92236c23f4677918228a439081a90c5119b653e836714d5142e03481c52a790c260e080d100fa01fc47c4069817601a4ae040d595f60dfc62d40698036007405d833d067e11a40e2804f07360c2c02485a101720ed4034830907ea4ddc3aa80bb28c647e437c833d0e424ddc19f80d508663b6a06ac39b0c4a3ae42c594a7127a0bc4170406981760cf41cd801b003a012419f9463038a02e43aa846928c209bc460806907d20cf41cd833f23f21bfc39085530b4a118ca2b866d023e142c1639037183502e68fc863301aa06049b380b90c070414083802a8b6304fc08c8bf518aa0ff422345a1809e012400d806d027a0ed2234c75528c60e6c04b862913821a3c51a43b5841206f41d083a70fd21e1409f811918b22bec62d959d189504f6a3083ed28e201fc03e806d038a013c00d801d04de56849f4822501ea0e7c09e83a18e8e1d0c633439f872229d45328a7b14e229f453b8a730a6e19ec3a386030d9e21b20c9d60f076a45c4106912e817724cc00d8c25032602ea195c05f04b902ee05d9471009e24cc3a8804904de006ca3086b30d720e7c9a189c906550e7ea3194710ea20124137801b0c4a0cac29886c7163d0cae1858bf114de30dc6198121187e06f408c93b106f21d0c61c8bff074e13bc19a867f181d09fe05b81190011082653e837f147506a60d4856902a626ca05dc0bb03271384a3040bb9266064c98583e1017644e20c9c751126653d4634855d1b323d3c07888850825026661f837f15e901661bc83771605012600d804916e2012438b8049003624cc5b8404981320124137861b019609fc02c40998092006c0c986971f9210b48dd9377008e026476183ef009e470a0c9c93303260166024801b0c36032c612805914de0cb41cf419392661d44024801b003a09bc0c9856d013207c402f88c121fa51ac10494710c52591432685db03ba1b246128bf1186630fc9b087430f8509fe02c88c107ea4ddc0f4c1e904fe440c10b8f1e84ff086410e8ece83d34714872821b1e110166764937700b207a478f821122b107a610e82131dc501668e291bb1e1215e402c41938ea236e493d86f28133026487290b50426440a04cc32b0432082c8ac404980920cfc14d833d03d20264185801b073e57ac9bb81e715620b14169804f186e064c6128a6f0cf604643a381bd074209fc37e96010fd211a42d882150fa2457481f91430c622e7a29fcc2f14f62c044398c6683d3026402481e907ea4ddcaf5888306130cf417a863304de518c0e287552516168c97f86290e761c2475d41e984de026402488c12bd601a60f491f9067e0b1413788c1067a2ac4034945707fe0f9c007934c83d309bc46091f91e9e0cf41cd833f003a01a4390873107fe16842e6815d8b1a17d204cc04904de006c0f49471067a0cfc04c830902ba36e4162965107fe53c2184c30b03e230f46128bf118661d1c9b093050741057604c8b1106110266a3083ef02ba36e404c84eb885610cc7ee415da8c20fbc03f807d00920cf41cd80d101a6007413794630eaa0c2487e93c705ea2cfc39d86290aba06c4384815c861357f4866842d09d614fa0f4c04900c251841f69651067a53d4af38a291462518c3aa873b03d218a43848ebb29b907a642e8f4e80931a54185826f0092518435986b912660e7caf5819327824a7c0f49413066e47e431993430026155cadf8308873f09bc00d81f1118251c46198a6f184a0e7c5f84193853657ac9bb81e7058a064a024c93328c219dc19a801b09c2012233bc06d009e0c2c00d89330ced203e45b8607944a162438285f485af181c30482d69007069440183db05c1167e2cf9150873f06f49b09305073d1c5ea3081c52a7a006c5be8b6f09a21c5a3cbc68b0b551ce65b78b7d0e2f292c356c331098d1a5e34b8c2f065a29ea34bc32f066629b2263cb6f16fa292c5bb84c716e919de6128c0f10fe29ba26ec04309b919be5b78a4b062e2daa29cc8a70d0614e2334c6070c1219a42dd413382664d62024ca6f184a2ffc61b8049186916863a69471127e4b9a264c74d2bba132431486831129161e9aa8c5086a7118c4d54121987e29bc6128af510e630d2078c06114520f9475d8628809f1344a304049837a168200dc04f00364d3402480111b7209bca15863301e20d4ca71933f163e006c1a985e901e2013c6dc9303269a004400786250b1a4ddc0e881210e621a2c4d7947102da161c452831d1281161e00d804f0b1a0d4c2f481d102421a2c2c3833c8243006c0278db90b1a4c0c31386250241))) (q (q (ReplayFast.packedGroup 6 0x9ec40783551d9a09b20d6c1a503591dae3138589138a203c3b5868f03e9183e949936a879b114c1e6860f25b5210601f93a89037545401546cf8d9e17ca40bd2b107da1bc23b8c0090ee217ca246c5b5108109fe13f88ef094a1232353c7530d4d1af634386bc861b293c1868a52864f2dc461e85b318750c4619383108bdf162451287050bdd202e2e8840c8f3b503c2b288168a0f141c12d43218ba2104a187c32706420c3c54646e38e961afa2ead4f90f3a1b8a07bcaaf190e03dc59c45d18ba2258a277c5d10baa255a1fec4f908f50036173857b00190c8e1fe832309de31f2309cd9918d2184c98f4419883228bc40583312b1d202e5118bb88fe359144ca47c5870e0dec642423988a61144a1981a1035608e23e1d4f1066d1f0616194848f5f0e6c3438a248e431c842ec471780821c5a3ccc7991f351e76a7c90a709464a1204cc09918491e1e1cd89a48eef50cc49c4771812e28d2332d60d0cc919bead8852f90ba1cea0c2c52f030911ae2f9839b12621b3c766401b803619ba22aca5f08d61152239c4731a091d76a4f8721a8661d9200dc01b181a0c6c536468d808a37a404043558bae0d5411b403b80761a3238bc039007a3d9a386c7310e521af237cc167098a527a332cc2d18c629e43328c5686570074040832b0ae11bce5908b5706ce2cb2372c89f08ad199e333961c8dc7492c25292428dbf0a1c1ad8731023d1b3e2c4870b144a17c2332c7470cc91ab6009935c8c0f1d441cd86872c8a0cd430383f28d53124c3b84665866222ba09dc5190275089600e822486c306f4332429d853a0d8202cc9c300b103c639580f0853b0dd414e449d893e127234bc5e912f51a2600489508cff00fc3f845bd8a3a16f2127c387049d19de25388d2851f1b7c14746478e9e2212076c64701d919b627c8555082600842ab847e83eb17ac2f4801d0ae104ce0f881328397072c0fa4669882a22b2332c4d32c01197e0ab962a88870d9c22145b1842a1eba0c1c01d03051686abe889c8b0f4a4c460456da2be106c7cd45438b3a234229fc45d172114e619e8177003a01149b48ac70f3914c64c191d48a170ccc50a42bd857a0afc83444998d2e584a24ac4950a15125e2988499092d14c691d9241094a41fa285c49b137d13c6a78823089df0cb454344ab886210a47ee4417882e225a246c48d131a48e2234cbd917620cc452c4447865e0cb455f440f8a86439a1fec323171d0f7616583dd08623f2a147c28f06b10e663a886be872f0e641cb43dd8596474a1d0cfd50836478a1ccd28d06fe0d945d5439795d24aac56f438583721d0c3bb4179a81605e21aac35105c10c5e18b8e9f083e3aa218bc43908423cfa13fd273131648cc477426f961631f41bf8c8c84b7510c42d420986f22dfa0f9d54714f6563c61741a98bd61d3444a884128010556448873a827b261439d40b9981202e45fe40f586da2fea02cc059070a30c2078c1d30e621a2c5494069813e103a027cc17186101260aa81a880370cb418a8a688013002400d806916de012452580f116fe1d3407a8ad906ca0ddc5b68b692c321b6ca958097033a069c4cc835516fa013c35640f580d2006c07895a116fd03c6004801b00d22dbc1378b6700920de41bf836716d22b645b681c102a655fc14387290e661b94371835716f2098410f85d906aa4e9c99e94371e9e2ddc5ba80f5146e145408a8b7308ce135412d87c50f0a206c98d84ab0616193416d400980d2006c5b5826f16ce0e5c5b78049149606f418b811728c651843aa84d101e22dfc442853116f22b645ba836506ee002407c8b6d16d202dc98d809716e61e0c3639471103a12f44458b7681e3518426881c5022e006c0348b6f062e06f4024837f0e860d9c56c83a716da1fa43c2931b01ea4e9a06ac321065e282205dc365296902e61bf8aec80d3006c05c8c250172006ca31946101761a5c034853109ce035453781bd28c614c43aa888528c213441c88049003600741378bf115ea30cc61a8c3906ee02dc0048bff022e11a46074069803602e40248099003602ec1d08697017201a4024826f2b8203c453781bd074e1f943e08bf1187e30cc1bc836726c22ffc60c81f32a76303a078c75527623d3c973930b29ea133205dc75500d2012400d801d017603c41968321062a19b45338a69073219a43438629101e1afa078d4610036007403480bb09a202e4090946109c2006c00e80690176518c28a875501724ec40788a6f037a30dc61f8c33186a30e43a184670d9e0ff427883a681e31d54a3880f1261503563a68049003a182c1ee92e7112a17ac3448987163d02ee3a880bb01aa1afc32f8665282a22442b681dd0c51035639b81dd07fd02e600d946328c21d5449984d109be1a5c06a8c2f14da309c61481190cf602e443a9573186222142988c2b15e6119c0da92d68173046405c40d5803624cc34b946109be13443aa8049003a09bc1c8813d01aa221410481bd088e09fc3a385870a720e9c3f287c126c207cc2778afb18220ddc2348c0289df06f43a383a70232580433d84ef189909fe5fb8c59188e2c04628827f18bd111ea30875d28e108263aa888528c21344024801b003a29ec51d8a7514e629dc3a383770372119c53383a708d21fa4534881f1171035609e801b12661a5ca3084df09a2012413785a10412) (ReplayFast.packedGroup 6 0x139c348811d00860b1c76e84f0823b002c044800904e60b5c3bb800b0112002406880ed067e09cc16b833d09ce1654ac98ecd1962138a076c00b011203b435c8a2681db002c04487532746289c27080ed066e53d408e82d50c262174b22411d8016022408e8753274603b419b8687001209cca7a9433031719bc9e8411d801602243a993a3144e138407683370d0e22f4a0e800904e6034c06894f5031650cc16b8647023a28d40b695b304ce0ef40f7833906aa09f427e8bbe86ab0ef42a89071048e08ec3cd8b9283df30d40f78b7085af19d404442d5878e555208ecef704c61b6c4cc40ed866a002c04480d301a222f416a8a270ea613849d1884b023a002c04480d301a20cd445e8a2709c2212c004827329ea03b44ab8611078e10449e842d58016022400482730be60cd404480d301a222f4a7a9593012e0b5417088991dba137413681531ded0b563a5938f0f262a4c39d826d0d0a0d3c42542cf86aa1bcc65c8cf284fb0b5c0b841ef83de15b20c5c0612746138430983e510ba118a08ec2e102fa1372005c18b00160312087c6d7021e1c1a062c00910d9002e005811d0316002413880c5143e0cfc19e860d0ed5062e005811d04ee01fc0c592a107e1062e167833d00160cfc13e8273023a09dc00e82d503150cae00e822d00561f4c32f4309872e286c2d9843685ab16242e78ec10d12222a13ec27701a2002c069807d059e0b5419f82c9067a0474185806d2a5a0c2413e8273065609b43968733012e15241ac84d107de19941cf84c7071316cc281432b823a002c1678277061209cca19833d01a2034c03e82d5003a01fc17981b102b20cac0cc90930a650cae1f7806927a10c2600582cf143e0cfc19e827700fa03442c482730d1211ac13642cf926609da062c6b90d620fc4023858f01020314330863f0f850316040805f0d5a031400e889b12c209b42eb832a83df410c167841c8017002c19f830909ca0fca005c11d001607bca96833c86ff10548074355998e1bca005c00b04e20c241aa827b87fe4d0c13d4355801607bc18482710c4a0cf43568177003a0d54023858b0102031402f826d0b9e08dc1c485f486ab047400581ef06121ab40bb801d0b8e50cc0b683bd0c4e189419e829b1d9a2714170934f05e20a1c2d583551dee27040d0837f0992192c31a896f1246181a325c2d70991171e9af828b193515b6a7595e889c7226c136441da082410a16bc415085a12447b541ef8016047419a84e525861d4c0d08277003a07bc2e382d70e1a0fc434086830b162a4c2b885cf11990c2600582768517010c0bf817d1915097612e828b09a6135c550428b95521354678425d99f22a8c26c8cec80e3136452d400b913a01c412e8009023a002c13980e703170fbc3bb410f849a259a005c0d301a201c403f807d023a002435b801d0ada00ac04e81b1066a200c271800b04e608b43dc95bc80e301fc03e80d301a20a2c11280e100e2043a0c1c41d081901c612e80d1003a01f403f828b029e034c11280e10056028c1848183001209cc1638071067a0bdc09282f307fa09b4399864b1136062c0734071803a01f403f828b029e034c11280d101c200ac0518183023a00241399433066a01c44398897001613e4206427dab5a09f2145c28b113b24cc19f428b92660cf403f801d01a2034c2b6800904ba09cc44e83ef0b2a042c76682e104da0a2c44d489d867a01fc03e801d0056002413980d301a21524396826d1ea63b3244bc55d26b61072167d0352ae10976167807f00fa034c0688009023a007411281830612053c44e83b30b9e09cc131825d067a225c19f425d81c2007412e84e3283a0cd41ed489d80fe01f400e80d301a20b3c11280e10056060c75c814f0612047405183f1283a21cc19e889785ee1dc2439c4e300e10b3e03f807d01a6034416789330d6f007419e833f10e615b4ade425d87e209742c5892c859f01fc06880d312660cfc2b6833d0012042c76682cf0ceb00242f942cf812e0b3a303c4fd067108c67b2841b20dd01c600e83350ada01c4015411d8c0e08c433a86b7023a2216138939b04ed005e2e8801707aa202a16ac07f044a038416a480f801209ca33ac3ed046204742e382770c0f24cc118456d81c25454170411d846224cc08e4543890a3fca0f1c42d03c513260b88397039315b444283bc823b01849bc801d04620fb431b82770ea218943038337023a0724358880e86ff01240c041c98d5a018431b83ed04ee1d4431289c5269e0074264829b252e020401681c90a8627b44918c53184e0dfc57c45438d2a19d487b91fb20d6150c8a946758cea27dc4b78b7501563e0233ad627085a4bac3178fe2823b1d4433a811d1c0522562ca82e105164d5a0b8d1f708363f720b7c1711fee05bc7b3486b886e2cca0b8c17102d64202118c061067a21ac139827701a2034c03f83ed28aa1cac3968637112a09440118897046209b405093d0912f018419e886b04e609dc068807f07da039c0cc94550e9e0944011899702b214ca44ad4550e5606643b8833e91171c2c3828786910b3d5c107841b2455220e0b3929290ff0f1cadc487385de545455981b090d70024435886d87fe4d0c13d827090d70fb421181a1033a0184004937902ee0cfc19e8625001209c41aa873105ea0bc41ad88699dee09b21aac6250eaa)) (q (ReplayFast.packedGroup 6 0x245b889f501563a5c7cb85b1083b0944087438f818a0a7c2e683dd25b614c4afa82d507f2139426f83f50a7a22ac48c829f0b9a0f7496d95f50eaa0e3c2f58a350b4a1074264c90f021d0e3e1ee829f0b9a20c418a85f50ca21634207838f10650c567ed842d23b107ae0f58b7085ab0c5421682d48133243404c4337928a218218dc31b066d10de08e81dc841310dc5b4820916dd0c7e4448b1714820c7c59944c78136104a0e6c1ab03990f661ec8b311fb90e1e1c3837b126d13063d288470b6e16748a3842d1f2d12c604d81b0892b03344f7446ba7fa58d416e446992261c1423181f4886f10dc5dd8375172d0846108831a889f21e42588418842302ac10842a985520b04827443787060df45c643d99fba3fa47cc855b1d3106a647181a8873f2f4c52c84d717b10c9e3fe801310b50c96234861515420ccc678431b86360cb4285431b93a60cbc4ee4273888e2a7a0edc00f07c9035606a8bad171e0c945e341a983b609cca3f40b18866471a00dc01b0162289c13b40b1803606a4193401b835211ac058831b003a23fc2e686a700364f1414f431b801206a40588436835306a4499827708d60fe42c581a9003a1d4c36288a50b9e0e7c08741a98162043c24c83f907ee4ddc1e4831b1d922dbc5be8a4b0e8e06f41d387e9103e547c5bb844f08d60fdc1ec83f90b16043c00e811d073e18340d4846e863711ac087811d04ce0c6c132913904ed11ae062810f089f453c13b4327816255b424c8326886f239c24c956d1e2110769ab93f1267502c620e8437278a107421b858b01621d4c3628933003a22942e7810f073e09da21bc0b1083a1b0c3a986c507f21a0c31c86a7003a071c48e441d81621d4c20e945504ed107639180b0881702bc05589ea873f04743128423063623921aec9f5014e2b82058c0b106ab0714041c083021d0486b21839e81630484058827684df289434883e6824304843a7888504ee043c30681210e9e047400e85e90bd615043848787027a21e41378d1d0e4e097c1aa426f8a9206840ce810f0c1a0fe418d83f7272209b4188801127e23bda090c40b04ee18943138549033a10440908eb907f2199c1fc890d0d3e4dc478441218242106443c82e305ba0a1c9bb89cf07f2190a090c12126ee0fe44868642824304842c585f50b96173c1ae89cf0529048617183f9024209bc3214411823a0c02205c0c504ed0ffe4eb91ba865317a4448878681ab035466e832918f90c6e313831a878f0f1c74b422f845e09b21e3cfd704363dfa193c32723d50ed63458306873f24841ef93bd0b4a0c1a1c4c5ad2aee09b21adc0af0156277a19cc61706710d56788914d23d608547888fd3019a27d218dc01d07f20fdc2c585a9252e230418d89c126d605349494339819209b219bc9cd13f20cc44f942d585aa0846748821d04223e8a195c25f021d0c6e1fb83d9252e0bec95d431589824752188c73b08c61a4a187c00f0ee50c3634583028613043c13b80bd04d90b567eb8e97042a3e5a164c58726d50a5e4b48fda84fb1624463867284e70c44186427184c656aa0edc30f03b62a1418a8a8283b70cb418d8c728333227c98f418b8ea209da0b0c91721c904864e1892b21ca076c52a411faa2a0a5a075c89f08a1002e00592c9058a03ac090833d023e0224b2880d329e21cac2a4411f82420cf4075810f00164b2416292790aaa01149bb8db903a20584068807d28aa0664394811f27a21cb41ce92db2676265c136411f823e0d620b0c0eb00164ddc346412181d6002c0908a27011104869bb89330d19047e1ad822d0ac103ae00592c9058a01140f3925d06163a2c0c5833d04e603ac7618ab109cd03ae06980d1021e50cc268839d24f2155c2aa804526ee36e40e8807d09be20dc0758647081a4f42075c0d3044a0344087839d04fa048408f8159036204540b080eb04e109f6262832b0a660d6439493a28243034c004806d184204844508c1b1f620ed4ab442738316002c6dc827707fe14e20c5c00b1d16043ca19839d26ee36e435d86b3110a13949d194f5031504861cb8a1b061216cc0904271801233c45d8838919dd03ae9b684eb01d5058603686fd09d62ab2090c86b197e0dcc682411f8a6607b2005c00b023b0e74087c80f04e103b624a84968017002c588800b0112034c06888bd29ea0c2c076833d067e0474164810f012e047c8498088821f022400480d301a222f4a588161021e1a4409293bb099621bc0d888a90c7a141423f410f9a3a043c073812082c3022400494b104e6034c06884e70d2221bc1338161115207b4a7a81ef8a7614ba0b0c12503621a4437885070a7607b208ec0ed067e0cf4005808901a6034445e94f5023a025c849811f89ce1d3c32387eb0d22049439d81b10db6058208ec0ed067e0cf40058089001209cc06980d1023a28c40f7827d024a132c0d8811f252614140738533033109f6030808700860b54044800904e603443098c6b04da4cec14382e083df002c08e8061010e010c16a80ed067a0cfc044800904e6034427384bf03de047c949840b1d9a2254136411f85aa28c4044800904e60344a7a94dd2c86157408f94ee83df0184043804305aa28c4044800904e60344a7a8ecd023e21a208ec0ed067a002c16b811d27763474227411d81da0cfc19e800b0112034c06894f52b26) (q (ReplayFast.packedGroup 6 0x118c1f242a1862e0a82244d05b23be124c8ed43cb813e0f2c2b443df87c20f7c007958888eb194c95d436ba382472424791ba86d319441b4836b15b111a6342888687971424209428f84ce2642071c47501c6492c2be924881c715d42bb924c812b038c147405980b2025205ccb1f26a2026204ac09501710e6e105916280d313fc034439798d609b419c91ae8653160c3b043138e621ca42f7429d853a035a001c5c500050a3e147857086035754180950c861f162c2d6430196965752179c4eb11ed0b3e5608ffa82f705ec7f4408fa33e023c7fd42a19e5e3c942138e9a851718242da427f8bd617a43cb82fa84df0f2c2d540958f8a02520f3c1bd037e276200bc00b065209dc3128627023a005c0f3846900160fd20f3c017023a189c180417f946a151a082c11d0279005e00583f50c4a047408285eb0bd21d3400e833d0d161e1c51a86d50db2005c20b417b9d3208547cc41058016041419f41078a7e27c2082c1051936041419e839b07f20fd40bd81e7058e3d4c187875509be24642e387550a8e06842688ebb07ce200426684c502fe0e5c083417f89120b3c255831282f7041419e83f909a20fd40bd875509be151c0ce819f03421b7c0bf82e108fa09fc16795eb020f041c39c417f8b1a09bc2fa85cd100105ee1cd82f51d9a16342fa85cb116d041e1ad82a0820b0cf41cd83f51d7605ec2a8810505c20bc414393e90c4e189445b93211279041619e839b020a041c0bf852f11260a2a0bfc33d073605fc0be88ab07ce4fa408782f30cbd15462c6930f0bea16c42e688010c4e09ba0bdcebb067a0e6c1fc83f502f61a9417882ef0a66137c29e810f116e4c242a846a59d760e6c17084df0a663d4c187891907ce131477b810f25260ce417a81ee82f753241cd83f907ea4d342c68013288e17d42e685cb0a661d5426f826f135a05ea03bcebd00ee0d42137c39b1d764d342c6800f04de17d21b4c38106d22b721cfc071073d1a369bb8eb905b1145e4cd82e2877b0a7c1de821903c7078c28b468586ba3d4410c8ed68d070f54372409b81361b92340c3f5118203122e9c8330af6527217dc39b05f5000e11d800281db13440764383801217c21b0c33106c10db61c1836c8b0f172c2c343d98ea60f62117c7432c610306060822e84d7174c135466f83aa256a2fdc1d3124d0bee3a689c085130cbc14442a583ae0bea12cc2af0e01000e152800283f317ec2fe87a081d307e412c80e88cd357ec767436b86d62db2332c9051f91141615180cd1d790a761c0829d06d22c721c1c37506d20e0c660428b851624ec87144e3839a0c1226ec94f23f5122624484e309ba1412330c0a91401197e44183388cab0ad409384cc8ca32b6c5b4836f1715192e324847908fe21bc132944281af0a7463b80d717f919163a7852b0ca9134e05784d289632c346008c911902323c3a48774857b02ac4f1426b84d6556215ac49109621332159c7eb0be507e60fc80e882c3058415882b3120e40ba159c2b5056640ea0b0c161057a43d4160902c89831cac260464387e20fe4030937887ff0ffc87242b1856e0ac415c907883bb07748d44635a12a186620d8f7689a72c241988a3c80e301c45ef84d514c101c626980708ac316cc2b0461589ca27b2309cfe7019a3c72254c51b0951141e0a880a289e30e6c1788a24810b017c04240c7a5262304063434989e20d2488a8577222105c628381708c231694a03460f83421522303c74f27451236246813c8baf183c1fa45c788fa144c17045a3a1c60c3a063c45308a2031c2d145b1834e06840c040c388ae030c26645abac0a36721e5c479269e0f2ca914507885a105428342f38736099417990e28b2b138419f45878e12191451541c9839210b420a883e8ac31d1442c86aa8ab7019ca1b45518a0206c2241c483067914e634d95f08a5f0b1c3524205a52e08143c34517a456106c7fc45078cd24012278c3490b0a15ec925448d8e661232244c4f10912141a26ec21b09b9138e7aa84f10436138a289d63726a5141693a85048a1714942918ae88a0f442c88a4505a46a122c92543a386b20e8c1ab44fd8a46149428b8b6089e344d4893910e89c74a14921848f24dd1376b018f2709163cc226dcaaf177e01cc50c44cb9af619241ac83570c8a544a264c2c71b79122625084892259130639887350e6e04f2248c5cd104911eea1992970671113e94b83f0888f3a3c10e8f8e88532824544833118fd09ce2238ce9066609ca1aec217043a44ca1a8cfb12716426c247908285ab175c1a888d70f250aee36e8512854725ac24886191ff90a867ee84291fcd08461ae8b7083bb077415d82a320a1077683c82a12369031610880c505aa1d5400e85e90bd6251c0ee883109b50b563aa82110652031416a844f0b121afc3438a8e889f17d43d78a8e87b31a14a85432989ca0fe218dc69d0aee1aa2183c0131359084600482d50932084418d80ab083221e4129892100361344062830727d21fac64d847b29921ed4a53844f12220f62183c2d510f203143aa844f0652151c20b819f0b9a4cec183873509910ca600482d50932084418d80ab083221e41298921018a1d5400e84c10bd217ac384868b2aca0ca2260d4c9123e529c9a783d8871f4cfc58f8fc885ab186c29880c505aa0f7414f85cd10620c542bb84c1071e) (ReplayFast.packedGroup 6 0x1164038832481c303840798ba917420cc452840f3803a10640048879050e1a640db40e1803a106443c93fb03060a1c116802b01c2510c0ab80f2845b106443c82870012056c0dbc3b306ad04e65548aab14822a943a2813883130cb41998acb1a0a33fc3a081398bc2148443240c1841a007420c8879061601f403f8253005606dc09c80c10307060c1968333197d060e54d832f1529030609c807f0616083443c841904a601f400e802b0182248400484550726060c3a285b306660cbc523800115461b4433d8189064a097432786a283130cbc19985ff0c0209cc53f92930812197a0c1c139018208342398139041a03040048455021e12642f0837103120cb42f98183283e29220c4c20d021e12641b8800908aa178406085f30306507c599418381a2039c1f683ef286607b43bb93d10a5a060a09cc20d10f2106403f830b04a601f400e802b036e03040c48be702722ea20dbc22d021d04e65308bb9037a0c2c43c892117be14dc08c800908aa1d0420c829b00da1b441b383a50fd21f943f38785103e215424c85e108b206dc038813905264bec2fc85ff06120a245e742938e82196c2fe859928cd04e65ef8a61023218bc318862d096615d426880e715cd01c603884a50271062603f830b041a21e420c825300fa007401580c103122eec185887912422ecc33d85370832002422a810f09321784149822d17420dc4113422d85da08b414387350e665612149c0090bf217fc1848baf0513028498f42278da21d14a33885710fa188c34e86fa8313002410684550e8a01fc18588790832094c03e801d00560304490833114c6296c33d810f09320a242f0818906120bb410f80a114a2110c36885150e3a105c51c83ef277d06264908a5b0a6e0e4439a85f9060609e41438a510da2519c42187e50fae08bc0c4834a8183083420c8009012e03040ea83088183083420c809700120c24087820d0832025c03f830b10f2094c03e802b01424c7c060822705260c3433582da8527034c03f830b041a21e420c825300fa00ac9fd86ed05fa0284849820d0832025c98f93fb07de15a449c42279b724ddc49c420d80fe01f449a42038dea0aa2002c7110009078e004845508b609cc5e741b38e621cac0998202834704640da851b029203e43c44191a66227a43f841558e2220c4a648ebb0b92529c09ec5890c120ec2067c755003a04f406785eb0e2217a44dd40cf827a033ca6487550a92068c0d0931d001214cc27c8801028a15149e281910b121ac40aa41918132380c9a989d4828b286422e8d06819f00243aa931d0a9206740d985150bb6033c0f186bd0d864f14185833701320a4c50c8d191a222ce466a8c35195208bc3a182270f7e1fa40c887d1028a514c1068bbe83c73aeca64801d0b12071c15d4155803a18f427d8154827b34743aa8549034600740f185eb0bd21c24312813c83c74f143aa931d0a661d5498e80992992002419b8d1d0a9206cc28a80ad2ada078c6958ab71a2e33745a0822f01f205e20f1c009066e0dfc27c81e286ff4ac418e833d052d078e0f1869b06fe3ff2061c0c31b390c1e18387fc8c13172c4a442ed8042004411682ec899f129c47a40798436133c09792e300f1177e2c585f08ac3162ca3744d58d0e1b8a257d37701890b2625b82c882bb00440ae942a871b034425742a9a9120d0c3dd87e107190a9e39d83b1282e061a0eec1dd05520a9c834426180a6083413044bb917e590c06241db877e0f042a981da86a712f41a9444b897606c2149c29312b10f4e02c869e874f112c1df427b8c120f4a0a4c14926e509d60048088825704ac51d41bb8c6203644a6412b821e2bd409589e115b201cc579832d037a09d457d811909aa06ec09f8aff0f061e1440e87e9074e1c6c3a384b516020f2427283f707e21f7c13d44d584ea2bec26a8af882572bcc13a8afb00122bfc3a48ad9065a04ac3f4887115ea24cc4ba8b0084eb177c57f875515ea137ca2a89e104ea0f4c2b045df84ea2bd41e9845b15ed0f4e26f83d3101a183c22b427584ea2bd215dc2bb0a6509d613a8af70bbe116c57f45df8012278413a856188ba2bda13ac6090e5a28ec3058aff15f617e413a8b010e8a19ec26b861713c24e8c57c8ad90b660cccb0a856110ea2084a28846715fa177c2958b028c2f1d1432042758c16185c13a464191762b62304c3d30e5a1cd426f8a0a84eb24cc13a45ef8b9a29122e3c9a922c906a60d484188b6b3d7c7ba823f1eb900ee38b803a8aeb25b49e14569946a181a2a2c08900350abe296854483c300e40f04261806638520d6c2af2995057600e858d0b9e4d340088ef70ad218340ae88a50d8e17d20aec58d0b9e3bac9bb8db927820b4c162934d00223bdc2b4839d0012005c30684c5003a189c130825f035a057436393510982067446f8337054630d45df8b3919aa0dec0bd415d8b9e05720d6c1ad02a61b7c19e438581322bd461f8385184915a62c685ac8aa33d140378ea489d7285c5078a11131e2882101c2f504050a4e14984eb1ff90a3655a8669048e0a3228ec075269237021f3c51d1aaa2d4a1f1ccd506f62ce200fc1c1003d0d7e1f184df07cd0c66a8e858b06323b041af454391c214fe38f95728a5f55d461644bb897620da284d4991861130e26185a50c821a4a27fc74f0e2513ae4db8542862f))))) (q (q (q (ReplayFast.packedGroup 6 0x106c8a5409d885a451a006c3c9016236e401580c100020024006823301421c847e78f4b100a1da42ee825128564fb404e935106320a7a050c001005602c46dc800d018208cc7bf80091f523efc7e4834304760282006c0b10056000400680a3001201f421691aa8147106c8d6400d879202c4000800d0e4202dc14f407d8b9a177a006c3c9016236e4000807d218a45fc8bc8247001901f61e480b11b72000403e8295238a4394006c0e7001901f60588db9018200041a180a300fa10b42c840a3848200ac06080090143031c1ac8b6c80fb02dc058402b800200ac31b807d147d027e00492b880fb00ac31b81d70182000406980d100fa01fc00495f5053e027c05085570be60c240518097023d028600492f88057000406980d100fa01fc004802b013e0a7c18782cc813f075ca5080a1103500ae00080c101c236e40eb80d301a201f403f800901e608cc7eb8f7f1f9a369c7cb859b2a2a00ac05b83dd053e3f2c2e6809f02263f6c14887590f964ba40fd84ad05ca212a079c001018203846dc80d1001210b407982230b160e2408740f381c200040608db901e610b403f81152722451c873800d8072083c00640f3800201fc0794115800201fc07380f3a72214c2073c07f000236e408a842d018203cc10780e6822b4e4420740f3a722451a073c07f000210b40738db901e620143d6811509a24e441f84115800204542d781e1081e0fbc876411580122dea079c009079e116c5bd40e7a722472a070c0c1000201fc0048a3f07de038457580e7086608cc7eb862125421b0c14b8be481cf28fc8f88fd921e645442cf91ed0af607843d292a1108e47d417340e180024ddc51f40c78e660c22060c07d01a657cca36800101a201fc00480b11b7202dc06087eb0e9e181c323956f04b61c4443d81610cb212c2060c675016102de00483ef257102c6000807f016e03041f7937701ce4a840588ee100b102c60588fc88183000451f40b78002424c1f78a3e81471a6499f4071a9ca08642814001841a01c405180010666078a051c071000201fc03e80d101a6083406080e12be6115c06383ed01ce12641fd833306821064004845510f20c2c610945521261cac0798188800302dc03f807d01a2034c10680c101c257cc20c800908aa21e418580011482043c24c836f0146115c94983ed07f65154849872b027203ce20485a081470024106807101e61152000c20d018201f406895f30932045403f807d01a2034c10680c101c202dc0048455003a01c4554887927f6053c0d887d30656028c0928aa30cf604ec55286d30b6600043a2839304e617fc41e88570fd6188c2f08a4682771024079c45b04e502de038807f00fa0344069820d0182007443c93fb065e0cb405b8a49029e06c43e9832b014603cc0a18ad281e7083443c801d00fe034c06893fb00fa01c4197832d016e2924185800908aa106406080e101e62b3c0a58749068212649b787eb15ae0c942f084670a3216e208ac45707da039a05bc071065e0834196807f00fa0344069830b27f621e400484550832007406080e101e62b3c29b87490726204c3f280b700561f4c2d090dd0cf21cac3478ad3278e1b4c41e85ff157e50cc1f68548816f0024106845500fe01f406880d30182038440987ed0fc61f941b281b9028e01c4197832d06164fec43c8419003a03cc56785370e920d041c9813b15a64e2408a819b02ae097c2a780a104722a0405b827282af056419780a3028710240f1413b8faa14dc1c988790da64bdc9e68279043e04ec0e683fb09e60c9209dc87927f60c2c0d88305013e19e4063883d0bfe09ca079c691257604942d0827903624e240a1814f15a604ec524407180fe01f406880d3041a0304070801d0832002422a887927f60c2c0388a5301e6296c34892bb024a168413c81b12712050c0a78a5d147204ee3698365102650b41a540f38012083422a807114c21d14529807f00fa034406980c101c2007443c93fb0a6e19ec087825f03fe126409d802b0fa617ec86e80f3147104ee529836314c204ec51c850707f61fac53185e1044e17fc52b84092596297209dca610e8a294c22d8a5725261024079c77514b901c61068499041a01c403f807d01a2034c06080e101e60dc41b78bbb0fd62b7a079c20d00e22ee443c8157024a2ecc33d8537018200241d9801d00fe07343e9807d01a2034c070845500da178c0798bb508122ebc2ff8647044e2eea079cbb909ae03cc56f8bb90cf61fac5dd8325027616f2079c6d31772135c0794157841a007403e807f01a603449fd81b102b2106443c830b19ce043c0ab864b102d055e03f807d01a2034c10680c101c201c400e93fb036205645da86d3029e2b7c0368bb3073e03ce0d1832480e301fc03e80d101a6083406080e107260074004845510f20c2c198874900e2050c0d28159029e2f8c57385350da60d9440987e90fca207c3ea834b04f24aec1828bdf0cf21a3c08c883d278e17fc5e7943307920e7c25a4071841a002422a80710bc61262038c20d00fe01f4060849910f2034c06893fb03620be417f801d037a002422a874906620384185836307660e9427187ed07f61f8c0388be701e60cc49e5864717c503ce28a860680e3002422a8749037a0d8c1d287e710aa1fa43c2887901a603449fd81b1024a045403686d127d6) (ReplayFast.packedGroup 6 0x7a04ad377012a005c08480090b1a4d340078689061224c400485f30b1a17c408e874f144902562c68109012a4d3400781a92aee047418489310ee206da0d4c277012b04249bb858d001a0b14169829b03a2002404a833703520754473836f009906a62ed8fdd1fda3f047f484a70af22354318867f23d204b4080873f289e06220bdc06d00ee05ec0668a1881730ca4a08404dac72279a006c2d1017216340068f73085a4c9c841400d80160b440068e8d26ee0792006c00d017204242c682d305a2047c162804d1eca3d847af863106864ddc6ca8f650d2a047c14d8f67034647a47b8849b05463dbc265858712ae1a240c4c01703a90136168800d017204242c68335035206249a6800f009a06e400b88e7084241ac120904a837300243448309295e081a0d4c0b9001a0cd49a68109021e11ec008816c83130b449bb842d20f502e69bb80b88307015428e40b985a60b4408f8183058a414c318800d00163b1419a8695053642140c486bb1eea043c12890851d8a42ac83b939b019a09dc8ba8633003e411448a80b8834715dc0dc400da6ee0b440068183034500369a6804d001a005c0d48354801b06a4168800d003e0b440d4934d009a075c74681e5885a3ada0ebc2d1269a013408482c5001a078c39281d705a24d340268109058a00340f18725019a27fc50783631421078e7b281cd885a41aa006c2d1058a06a42c6934d009a042416981d1001903ce7b2907501e640fa006c11d039a02540f180090d121dc4006830883c70cdc7468f6503af3d847af834303a902569c28ebb0129075654b8a0e839b047c14d81b7066e3d9c7468f651ec23dcc7b885790c6206e637b84a1020106de00481ab8c0e17ca0d4d37703060b44022934d034742142168f74831326f48f4418388560b4421993771ecd04c60b384c52675042e3db87c90c6208aa080c65d273e2202060cec51e0a3d6c33f8f2e809f4c44b2840038866000c9bb8f8e8007060c21790210006404c025c66d0ffa0044009879c8007012c7b9858103b2060c2ed80db009e409c2c7846d2542004c0238ea70006406c1d38487026206a47eb80c1060209847d1810105360aac2008fc482033a9c01e81010215030601e876502ce0f5427493570c5618fc2388fc510320aac3d6810a80074a840238ea70b1e119401e858103b206547ff805528b63f5c35c8fe927e63f14060800306821d747dc410b8b0207642ed91e5036e0792080c0db0f461eac408877f020204c4097901b1fae1ae49f98fe91f8a000c0fb882d1f71013e0258f73007a10bc810858103b2060c2ed82c30312124c2748167060220e43d587a90efe214c95a89812bd9012e21790210306012c9d794d5272e409c0d5866d2026013c7e285811fd21bd40018fb90df21d94a1983e907d6406c75381a328ea4b82001c5810005013e7f482490bb6060c21790210aaa3fa481386f5009e0394809842f204209ec085852d0fd6314c630846718b5013e3b2840d109235ec27f852d009d06de2ac8283060106ae15f8fe883530adc10b92ac834b03643188eae83471214af64189858615f4317849318da04d20c1c4330485052628d814882eb1ca40ba406380c61d9a01dc3b90075028600480a082ff074c10241758e660b520afc1a707990576388907282730d6c09580a913dd026e209809b081904567f48f991d323e0408a8f38821305749a640d38016453a050c0a1229e05d2050c00102ea53d477b88bd1b72034c00585f304c602f41ce82b301420424171815f071a4d443a7813905fa26e20afc0a11b7200040ba94f51dee002c159839d01a622f408482e304be0d3c0af81a9061e124414f410983aa042416d834f113105d62e79559046a44e400094f482b3000404341578e9e137c4ae414d9f1e435412093868287162c0a6413b8736444209cc74f02fd04963aa8629127a151a08fc11f024a421a08fc139215e047c30c807d212904e62198f76823f04e4843811f028504e609c811f215e04ec76380091eee4ddc81d824b092904e6856813b1d8e086c81d8139023f3ddc08f903b085a4ddc843411fa15a04ec763861b023e03345a28157211904ee004813b0111055e2d4842d210e18d42c581d30c12173403e8627040904ee092908707d60fbc8528001027640ec856800b20d21b0c10c86a113f2043ca19845d179d053ea61814b8c3609da0a1c42b215d04ee022934d027342bc9bb842b210d04962168f76823f411c0298f77019a05d41239078822b014c10d857b00661ecc3e5876f108a01d4230844c82270154708948081eb16742e940f3819a159a073d2bb054a2482070c1ab060a2682032cc6b067201941cb40d184ee043c306826c818f047444c40c19f1e3f147f48835202502de1b687c70dd203d41b8837d18ed02c6228826b08a5028e91b924d0926421204ec56b0b2101fe2c583f8808313748dd4039852a0ffa015c5830cb9003617a833c800b18842f34001801601fc0589391000214c404e800d016236e40158001001200e47df8fcd1efe3f2c1f680411fa6028c7ed85890596001414f4039813a00340588db900560004004840f085a0a7c1ee8039235602dc2e6811301460c5205bd1d107da472a051c2ad0a71027600680c100023e5c8a48637013902862c485ac801b030400080b1001a3e5c004809d00fa)) (q (ReplayFast.packedGroup 6 0x474235417f823a0c420bdc11d135905be08e832082d30474a8a415d823a13ba0a3c11d062504fe08e85d082630474405412d823a1fc2094c11d0d9d048e08e825a823704744d54113823a2652088c11d12ad042e08e928a8213047449e40dd823a0372081c11d115503fe08e846281e7047445b40ed823a2892071c11d1469036608e83da81830474b1b40bb823a58d2059c11d0e7502c608e81b080d301a49e840a384ce43f204ac11d1325024e467817e81230a3461a408f823a112a046c9cf025602ec2844075823a2c1409e839880db198c3358570800b0b8400282dc80ab50cc0874053a8661764058405180da006a018c03120ee10cc7b2403180623ad43ef81e280633d940e6803126ee40ba018c1cd0b1641d42bd80cd0062412411e843104621f3c48490730b9a01f40a1906d207e189c384817e806300c408f81cd005e08c418785d90c36097c0794031839a10c4118815d028500ae00293c08053102c330812a804b01f4976816c80431c0c81e401f8ea24e6a006c4a70b060cea002c025016618c4015800d005200c406c81cf003e0b4c14d937701c60014010816b011a492402881090206467c3bc875900a648841d580550b36065ca6787a1087e100c3b2922c80a70034015816b005200c414d802501b2040c3bd876d01660614172801f252e45940668053042a01d2028c01f000a0a6c0068025005200ac059937705a6038c0469249035248fc168895f0146023c910805127a1023e14d80e3004202344af80a3011e124c92481a91cae394c0b5803101b2073c1d5805502261d8c3ad875f0f9a1ffc3be88f3035a065c07f88b902360d14222812d0f15023e0478091012648b2046c02102d603642538840804318c401880d9204a3fec25381a310820eec05c81690fe61bbc60381b6800b007c169937701c600940598631005600a400682d105361bd4002802101723fd40d48ff880431bd40b5824d012a0aa42138677093e03b40c7922701264662002c02b01661bd400f82d326ee038c012800d05a20a6c002802102d6093404a82a9084e19dc9c585d5233a024c91540218dea18c405c8ff8800b00ac05986f5003e0b4c9bb80e3004a18c4014800d0536030401080b91f5a0b3c2e2810b109e0012010c6f5006203640b5824d1b8a02541548677094a465c8cd8021084e4652010c631039e13e4028817b011a12b41fe847900421594209408d8b360eac0899481011a1ffc2df841280a312dc02840c1803e0b4c9bb80e301820a6c00680b30056093437a802502d606e41a086770c6200a401880d9039e0b14098832b292609443cc80530b3a085498689010f62072c41d808d16c9030601580b3003e0b4c9bb80e3004a18c40068029039e0b4414d830b0182129425382a31fee024c7f883ad0b8604443cf82590ed20d04014832b2926537c7cd41118b3616747f782c91f35030637a8631006203640e781bb034a1974080816f0252217c4318db11b5a1f2442888f3035a0d1c1b780c11fe6024c7f883ad0b86179c3d0861f03f216642ce82ea8183204431881cf075e048ca3c84e902ce3fc42e185e70f42187c0fc859d022102ce9bb82d3003e1442015d377003e0bca014c01f001600a4790800d058a0b4c168802b26ee0302015c16b1d5100a69bb82d3001600a4791857d004a360c006829b06163c6c26787f30ff61fdc3fa878110a600aa014c0250016007c006829b005202cc318857d0dea02e49bb8e9b02d6093404a82a9094a3bcc7958093054102e601f84a7017102ce00582d31d564ddc21c8f3080534ddc0144095806e05ac0dd402985a6002c1628029001a009406c801f05a20a6c0718ebd012a1bd4798803f077621043f9837329b50256169800b05a23af41628029001a009406c829b012a3cc47a4803f07761fcc3e48811050a07dc1a184e91dfa107c0b38f40812b0b4c00582d11d7a0b14014800d0536197443387f9099e3c9c6e28e9a812713e40b34025858a007c049802526ee46da012c093058a4ddc0124093858a007c215842d1f8d01461fe80210b2500ae253863100561baca41873f0f9223cc33e88d5022e19fc0da81ad028e02541d480511e3e3834059813f069a1e0c0c4901880a319fc46a81b50f9206b40a388f30c6203640e784a7007e0ea444780b3069a17143d080510302165c21a405180a2024c3ab40b38cfa0e5408b80d9039e00fc1d487d90fb61f5c3e888710336210c5cf95170166165c30e85c104ae18120dcc7dd035906de3e481ac812b129c04a41a981b238620c4c59728cd061631893ac83031cbc43b951682f748848c982031fdd03b624b849d01da128c93e410982d600dc06c86310686223408140958b06036431882e880ef011403084f700930004040401f803e003416282d31b7204249bb8355002e01dc024809502f609040958725048230641a1842d1e0105ee74d8e950cfe3aaa04acef31dfa19fc776407785a60b14006801f1b7204249bb807702d63a6c74a8e931d560d0c2679375035901de78d842d1d3101267918f1b0cfe3bfa00fc09526ee01b42c682c505a60b4400f80170b6204249a68725001e004400981852836070c3f581810be617d4a6487551002172423f80491262239c0c481a902f601dc1b88d18835327d422e8bbc830b173426681850be9007e04a806d05a2) (q (ReplayFast.packedGroup 6 0xfd475c937702c221ec06b8026810b1fac04281310bd217ac00e870901e613043458711086e044c0a0814705c60b6c75c861101ca50f41fa4147803a17a42f5870901e61a2c31284370e1e36e400d8ef526ee06040bf83f4828300249e0808b00420584099816b23924704249802882670af40954113810a04c42f485eb003a1c2407984c10d16189421b80090e1e030426181b903ea0fd41f885a7013a04e2042c5e90bd6007438480f309821894388870f0dd204cc7eb811302823f440cd808482830a6c7ed85770c5e05047bf88d91b723f2c74b848f0201050614d8fdb03b222d41718eb91f95044e38887090fd63f247ed85e90bd6007407984c10c4a1c3c37493c11efe022c01095610c8a05040898fd106f63afa099c07d026317a42f5801d0e1203cc26086250e22002438793c502621fac19b8fdb1f923f2c7e8848f0fd60f8c61a413181820504a528a128227022c98b802081ff4f14388864502ae1b0c26a853d03460a7a07ac08b2ac207cc01040578be61a1c09484d480a3014496791d080a3014478892d101fe0144788804701ea47ac9688fd3022647b41e283eb23ba015c652856e82270144788804725a201f495140ffa4f243b207acfd3259a014478892d100020f12078c1d50b6a40e411e904c81df10ec286407f81de557a003c2e3000a05a4177829880070fa403f800301e20f040078011077e001c45f93c50aa60f9425e901508364964224818e81e30fa49e2807f000603c407a8431202903d61f4800681e301fc00183e9000e49c203fc3e9096e076a001c3e9031a06541df83c1000e53542f692890aa615cc00783e5096e03c4001807e81e310cc7c4407f81e201fc3108433202e3db472d82c30f4e1e9407a8851108e3e842db854d01fe08fc2a78fb281ff179c7f140f18866404a001c003043601fe2198ea080fb027c00e807f1b7203c421187550c4a070c005811307e201f4030937b089e16a40c882fb082203fa03ec07d021d044e3ef807e81ff058417183d3141101f603f87df01e2108c0ce86250eaa027c03f8177034209b477b93f1001600742e788ff0d5a070c0cf964b1b720fc4321811301fe19bc418807c81ff173c28a87550aa60a2c07f83b50d9212040ba887915aa145c02c81ce8227230c0fa407f813e01fc1fb80f12c96108c3aa86250342042408785a50c4a01fc00e801b022611bc068806b1261044e17d8697067903c604f827681bf247ca5b408588fa001203ec2e304ee0fcc20c802125a214c420787c1062900867b1807d1d660084042407da0ca01f4219906680fb01f40e89059019a00bc2c59377083640b482e8b4501be173400e905b207a4a5c2d4868b032d01f60e890590c361884833841b00fa4172042d06708663d8a010cdb9004202142b081e0810b02146dc817920c10216051805f0226189c04292ff02661c1475d4085814607c408986270ac609947b180f10146044c004808503c103c62c481d3028e17340e380f10bea1a0c098414788364172089c05f03f63d8c0a3858903a6080c08987870b9a41740dd842520c5080e38594b083f7051c02f87530259053e38580b2804300840a7417982f2047a0a7c14f03c3074482c414f9b72053c8168f63048e415a0a7d20b1b7240b4832857b029e07847b1414f87d6416c0008db9205a41942bd87a5108e053a0e8c42d1ec505e6326816105c6193426890650d86521207cc52902f24f0a02ec05d01f2290a0cbc58b00fa182407941358aee4d2a03ac13500e905ce000801a80eb182c3a88e7707ae043c476929307aa173403a869711fe1cc4343814307da074209ac0091cee005c08788ed25260f5434b814281fb229407140fba94e1c44a6440f981f203f4543405d81f203ec585405b80b601740cb403d807a1cf43d5877f0f4620441618173026a148495a417f897a05fa099c13325fd07e600e889083cf4a8400994c0835306a419e41cf8012073c32c8c81192a079c46241f7924a04b20f7c63b01e5074608980c4838300740aa41bb8e2217ca0cdc0c103364d9425c84fb0165055e27087530d81031e17f82f70189020e0e885c680e3020c00094f5117a00740e0830b00e236e490583bd0b9a4a3c06394e280e3020c000830b02ae01c40c681bb0866072a038c083000207040388077009e08a49e8415781060004185805f1d86594402381568107070404141e582060f820f1c00106a904c605986d90261075e26f945483ab16d4122824b2055073e4cf8815055a22c20e6c0d51412321c5858c8918f231f4543874701f212a209dca0d006620a204ec00b027636e42b0809d085a06ee0dd8232813b02742c8413b801604ec0e78a3f0276073c0e6850304260746216842b1f49073609d81cd039f01141f795d6839b171c10985028277002c0e681cf0bda027604e813a839f073400585ed0b21073600581cd08561ad20e6c42b0397072c105821922e506ee0dd820b04323e8a0e5d137042643020ddcf8f04263de20abc071147d047608e8156809f04740274125823a04920dcc11d060d06de08e82a6836b04741a94155823a055209ec11d0279064608e81908363047419341ad823a0c5a0d4c11d051d069608e82b48347047432a419b823a144a0cbc11d0b45063e08e81ee831304748714185823a12320a0c11d028105d608e81748303) (ReplayFast.packedGroup 6 0x532464d8155000a4f143aa93b10056070c01386b3066a20ac07680ab08f203fc0a28171039207aa05cc0f701a600743f594c91936055400293c50eaa4ec40e18595067e11e405c80ff028a559c0b840f7804e0014069802b066e15645db841d022902465708bc3175a2f2410888ca802f136c0484005821a005c00293ee802f068403e84e5067a04343aa80f7002e162c069801d0c4a043c06881ff0c12041a07bc0170b1616b42e7801700fa162c272801d0eaa0cfc19e868b0b161ff4237801101ee3bda002c07d002e162c9cb81c109ca0cf419f87550c4a04241788004821b034c13b4107816604440d481b280c301840d641019af612441ab40d381a6043a07ed5e10bd617a407e40ffa526043a05cc0b908260574211406980d207b200bc1e3002d0396046822100b100e61b58038815f35540724073888e086410b8ea680af09dc02b89331875015e6318a79189e015c62b83611859015e53c8c2d037a015c3f58c65189e01cc1bc8367180a307c0578c630662136432794d30cfa304c1438a0707661c92057c057038603fa039c0570fd631943a181bd074a1fa43f3878510e221540578101020e318c3a982af18ba25c4326865702ae3014185833518262dec08b807327b6127c09b407380e630ec0eb8a02820f0cc447084d90a7d040605780570fd631943a181bd074a1f9c42a87e910e213442708c630662150a057c0570fd6148c6324057825602bc6328c2d0a5e4f0c3f68795189e567463187531876075c50185270256015caa240ff89c24b0a07bc6db2a5654a4b0c80b302b609a2057c74f187609ec0eb8c4508ba280a056c3f1004e0fd2036c625018500ee01d850b15c614a45ed403b815a14945df851f0a4a14545ea864714b2007436c874f0716134426f84e517a6029408c80f71796284c2a38bb1080e06740d087471ed2043401d8b9308ca11f4036945126a202bc4118ba517ae1fbc40940f788ba27da056c515015a576c57040ad95c61d3c28a80a515c2150451c84df15ca0d8456f408b89ea3ffa018c08b109a00c405680f713f60dec4f140f786ee0dd409540ad940a27f41c089e4807b122c01e405b8e62016a021c13f079500ee2a98042806f00ec01b408989ca0472023c0470aa102060e586b480b71cac0da40438abe1a0a013c0ad004e022400080430102016c64d935e811302b400080891b72009c00583ed021e23b407b82e302c2041a07bc09d015a0004356817707da009c0448db9021e23b4313862507de002c02f81f701ee0c940b6829e81ef189c312809701aa05ea060c6270c4a030423f80f702f502b613a802784ee06ac13b800b004e17ca04bc65906a208642b6409380b64d1a044c09301120b5a049c09309ca025ca5880ad0c7207ba049c0ff0202024c0444101814603e207fc1d302a9024e000817728e6005c2c484170b9a05b42f780930be9022638587110111025e3858711012e02269d18088812f03fc38287eb0e161c442c485610002005c04e8139012e040433181130bde105a089c01d0bd207e40c2809304de105a080c01d0b12505c33981b704fa0da431f860d293503fe00e86b90d5e10dc09440f9803a162475d85f5027a31c207bc4fb01eb12e407940d78176071a057c74d0e29029e0998057015e27ea052c0f5014a2b9c3f58be7177200244fc81bf16fa17941be943927d22f8a052cb7d001227e45dc837b014e02945f38bd90a4a2f1c53095450f221e343c7881f105e1f9cac387190e3611745e7827b17be0e7c08c8149096a2f8c1e480d6814b00244fc81bf045e1f9c42a87bd0fda20243ca80a711960dec2f280f90a52093c9f583d1014a1cf436686cb058611743d1937f100e101421e40f5978e078c5f2846113f1039627e83e716ad024e3a6810f11da0fb404980c481c7139403e40d78a5658fa06ac4df00f9032e0138606817f163c31f81f8806f1c5c7c18037206102e6008801911920892055d2db02de131c09380b081534e1c0a6823b048e3ee2050c5170ce1025ea39801d05e612ac0aa8fe6810f0ae434e951a809301240434045808a4da402f8158810b1c140a7405d8ac201f202bc0a9015604aa01fc12f0269009e01f8027151e001a01fc03f01c6009c849800900ae15fa01fc027000e1c442dd809701a9009e000870f03ae071401385530b161bfc1fa40278e1e075c4998001000e1fac050801d0e220e0c2ae85650b9a066401383f51d724ddc319816105c64fdc2148a0901ea0a742698440804f071437f400d80ba03da003c0850e22001c36187eb001a009c19b82970dc1009e0039092801b001c042817304ed001e3f580071f923f5c0428711001a162c75c856126ee000c2d680211d2e3dfc0b0887b078e3f347d4823b184604ea006c711000e3f6c7eb80bf010a1ba47e5800d1fa202e4317848f004209dc2bb800101163a5c14d8100801b001c7e580bf010a1c3c388800d04ee137c013400d9f923f6c2dd9641033611f40108fbf03ba00fc00640b99fb63f247e58fd1058218bc05c40bfa78a001c14f87110c8a173496d8167071d001e04288c70e1e1c4406596410fd609dc05080d7278a191429e82810b9a02fc96d8413034a077c99f8f53000e05840e640d789be032e06584e501fd032e0428277004f02143f594af0e22032c05084e7000214f431986ff267e)))) (q (q (ReplayFast.packedGroup 6 0x14001862503ee139c23a831c8027003c013800500121fac0118003028a007464d81551d7653240e187552762186c2ed80130b1a07e403193a70246141427540138386004c03f84790c92023c25c80e0802700dc1a48ebd0cb20d442b68097013601e2007c023000a00c2001c015001e000c75d801b000a0fb41f480130189003e00280152c8600cc062858b0786003c00184af05c602841ec83de801f006c00a8005004e4f0400783e9018a000c75d801380d60d7a007c01500060014b218121018a57644bc800f002602d401640158036009c01d860b0006006c004801d000a189c01e85a900d60edc63592ff252e22a42a794fb003e12f4073814301ae16340218025002a03940f486670071009663585a9000a189c94b80e70b1a006c004801d1152035c001814300d64bfca7d801f0a9e01ec7668029004900f601d801b000a008c062403b8c4e001400d83e9018a0f54305801d00ea03fc03180d7000617342fa858d003600141f480c50a9e4a5c340802503d200a416d82871d9a00540464029800a17342fa858d03d2016405b80290202070c2fb4025800617342fa858d252e006c0048005014a00947668209008210b43324025800a005409c80df0cc9000e00d801d000a17ac3a685e9000600943058033018a01ac46780948067009c00d40258036000c00280250063009c0624025803617ac4b288cf01e5006e03e802e802f078c0198c9b07de078c00e80330b1600143aa80e3007a006c2f49377272e004401280170e0a02fc3c3887900760e8200dc0e3007a006c0578030807b03ec008401b81aa03bc23e9377003500c60f1803327de068407180050eaa0fbc2c58031074211bc75d94c90d1a00f406881f9054900c602c8613006100f64e88477063e0e1c30940338be600742c5874f278a01f4abb88c70be252bc2d68eb926ee00440aa85cb0112005c2a382a50342034200dceb9278a005e02e8005002e004400d402d8be6001400b82df000a008cb25802d019e0142017c009000a151200bd3c5002e001416c80e304f9005e00e858b000a189400b82d901b9005e00282d90bd2005a016c30b0d861062014c05902a602da011c46d0021007e0ff860d0316095400f81f70b120a9200ad3f9021e0944011802f07d2185400a80bd1146099413b833f018900560e180290162040c01680d9005e0fa443f810f0fd64fe400a81e30a7614b413b8885018e001408480b3018a4c842a785d705f20402017c1c30052040c016887f27f2079402d811b0aa64c2c0928276805b00a408782510046070c9fc84df09c212fc05888a3067e00b2014c10f04a2008c0e1815102fa054c00a802f09c200a42ca833d058e180c0fe886e805305440a981c302fa0054014802e802b078c00a402f821e019499d8271046e1574a6c402983864fe426f84bf005200b608780bd019212ec13b4029816206243198015a7de09da008c00500063ae42b08015005e4f149c888d9002200b401f809100660044014841b007900fe00280490052106c7878ed304323cf201ec06f1e7500be00a85611d72000c002937725120094017843100673aac7478e971d4e021c74e402f8b161ff400a8091008d00962348431009100569bb80150ac23ae40018005004a00f40198431226644d41ae802e806700140018eb90ac200540128033007b4a240248f8f1f0a3d747c988fb007d00ce00a93c5004a162c3fe80111d72106c0149121012201ca014c1e3000a012c0a184cd10f64a640b080a6804b00147bf8431083643bc87580070285005675c8005002a085c010802903b2158402491f30b0a00948f3849301b605940f440258ac20014024858b0ffa021400980c1086247ba00ac0910006162c9e287fd0022005402b81430c8a133200ac0031d720764014858b0ffa004400a8025007a00ca02bc1e313de118422e805715222dca01ec58b000a0c3c237845f04e210dc171827f18ea001c8f740338052076405440258b161ff40088515007a009403384cc8053024475c8003000a4f140f1814b0af6086c019809b00f200848ef91db09123f3448d8163005101e610d8033056220cc3d288470a96022c34e80cd00f2047a04dd4c329d2211422e88268123162c3fe8013002a021404894c91d764d3c30480f4812302142c587fd002a004c3a685e90c4a06c40bd86d9020902169e2858b0ffa004c46380d5269d00f6042842520263dcc01e9026810b499c848803d24ad01ce892911d063640ca017cf8d005e000c88b85770d3a03340c1404980e60f1a00cc01900220122033c1a7034206bc287404d81d61b949f0809a80572c9c0954017830e0212002c0d304ee02e405587550c4a043c08382650b9600140e187eb27623aeca64855b0dcd0016055810f04ca02e43aa8625000a009c083832b0056034c076828d0152013419b801701d214f43848ebb0132019c7c080b10436140404840178a4a005a076c0d301721d540558625000a009c083832b0256239c076937d09920e8c19b8b1f1d3103b636480050616176c28a8709070902e60558755000a034c015800b0a824c74067832b0402239c19b8ea2815700ac0558755000a034c0058541263a033c0c98139176e3f92055c0b9000a03dc3f594c90eaa4ec4055833d09ce120c3488a0709e21b9c07940ab817203dc069801d0fd6) (ReplayFast.packedGroup 3 0x9c04f400580022c42001c75500122214002800f000e1624312800301f20e9a002c00f000e0014313862501761624001801d0bd21c44382810503ce01342d58017074d001e0198006801f001400180ac800f001400183f700220fd2002c02f00060154011800f00120cdc0038005142602647f084151fb9001601180050006003c0048337000e186c390816d256e35ec0098b1f1fbd004e6bd8b1f1fd23f2474c8fdd043a00d42bc809a800f008c31280131b3a105c00e80050a6603f433380068027000c30580c31521003e3aa8003276201b4007801d193605540e1802300060014548801302fa042c14f87552762)) (q (ReplayFast.packedGroup 2 0x140e292c3000e000400488e909da024c007801916220f643a98695006e0044040850327a2020ca728bc510ba167470b8061056e014c07840118032000458881c509da1d4c02f80a3025a21749e8400f80022c445b88071013a140c0158045043240e2003c009019617ca002c005000e28fc0008666800f) (q (ReplayFast.packedGroup 1 0x2c0028007001224a40e284ed0002024c3f5800d06460082004c001000e2c440078009147d003e00281c509da00040038b1100ee013c0af80688013) (ReplayFast.packedGroup 0 0x1827706aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31812 : (runProg 6 (evenMask 217) (s31812,get4 s31812 0) p31812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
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
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h70 h76 h84 h86 h88 h94 h96 h104 h106 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31812 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3647,(R Z7007 u70 70),(R u1 Z3 1)⟩,⟨(R Z964 u84 84),(R (R Z4792 u86 86) u106 106),(R (R Z7702 u94 94) u116 116),(R Z964 u84 84)⟩,⟨(R u38 Z1880 38),(R (R Z5333 u86 86) u106 106),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2815 63),Z6227,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3875,Z7133,(R (R Z188 u76 76) u84 84)⟩,⟨Z1256,(R Z4964 u76 76),(R Z7847 u116 116),Z1256⟩,⟨Z2135,(R (R Z5535 u96 96) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3045 127),(R Z6691 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z483,(R (R Z4191 u84 84) u86 86),(R Z7244 u94 94),Z483⟩,⟨Z1388,(R Z5086 u86 86),Z1388,Z1388⟩,⟨Z2331,(R Z5750 u96 96),Z2331,Z2331⟩,⟨Z3202,Z6808,Z3202,Z3202⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4561 u36 36) u106 106),Z7432,(R (R Z718 u70 70) u94 94)⟩,⟨Z1517,(R Z5208 u84 84),Z1517,Z1517⟩,⟨(R u49 Z2548 49),Z5966,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R (R Z6906 u70 70) u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3722,(R (R Z7031 u70 70) u116 116),(R u65 Z28 65)⟩,⟨Z1025,(R Z4867 u36 36),Z7739,Z1025⟩,⟨(R u38 Z1931 38),(R Z5361 u86 86),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u40 Z2871 40),Z6310,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4006 u96 96),(R Z7164 u116 116),(R u65 Z239 65)⟩,⟨Z1291,(R (R (R Z5005 u76 76) u96 96) u106 106),Z1291,Z1291⟩,⟨Z2153,(R (R Z5598 u36 36) u96 96),Z2153,Z2153⟩,⟨Z3091,(R Z6725 u70 70),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4272 u86 86) u96 96),(R Z7269 u116 116),(R u79 Z555 79)⟩,⟨Z1405,(R Z5131 u106 106),Z1405,Z1405⟩,⟨Z2358,(R Z5780 u36 36),Z2358,Z2358⟩,⟨(R u63 Z3239 63),(R Z6837 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4642,Z7459,(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),(R (R Z5247 u84 84) u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),(R Z6043 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,(R Z6926 u70 70),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3773,Z7058,(R u1 Z45 1)⟩,⟨Z1084,(R (R Z4910 u76 76) u96 96),Z7762,Z1084⟩,⟨(R u40 Z1978 40),(R (R Z5390 u86 86) u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2952 113),Z6535,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4072 u76 76),Z7186,(R u79 Z340 79)⟩,⟨Z1307,(R Z5035 u76 76),Z1307,Z1307⟩,⟨Z2225,(R Z5662 u96 96),Z2225,Z2225⟩,⟨Z3120,Z6744,Z3120,Z3120⟩⟩,⟨⟨Z591,Z4340,Z7305,Z591⟩,⟨Z1447,(R Z5155 u36 36),Z1447,Z1447⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z5830,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u63 Z3266 63),Z6862,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4700,(R Z7637 u94 94),(R u79 Z786 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5271 u36 36) u84 84),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u49 Z2701 49),(R Z6086 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R (R Z6960 u70 70) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3843,Z7113,(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),(R (R Z4935 u76 76) u84 84),Z7813,(R u88 Z1158 88)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5411 u86 86),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2995,Z6587,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),(R Z4146 u96 96),Z7225,(R u65 Z434 65)⟩,⟨(R Z1339 u94 94),(R (R Z5063 u36 36) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u112 Z2274 112),(R (R Z5725 u96 96) u106 106),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3164 127),Z6767,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z669,Z4508,Z7356,Z669⟩,⟨Z1501,Z5186,Z1501,Z1501⟩,⟨(R u113 Z2532 113),Z5860,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z6888 u70 70),Z3324,Z3324⟩⟩,⟨⟨Z887,(R Z4752 u86 86),Z7662,Z887⟩,⟨Z1813,(R Z5302 u84 84),Z1813,Z1813⟩,⟨Z2768,Z6151,Z2768,Z2768⟩,⟨Z3602,(R (R Z6984 u70 70) u94 94),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3677,(R Z7012 u70 70),(R u1 Z9 1)⟩,⟨Z969,Z4824,(R (R Z7709 u94 94) u116 116),Z969⟩,⟨Z1912,(R Z5339 u86 86),Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6246,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3880,Z7139,(R (R Z192 u76 76) u84 84)⟩,⟨Z1264,(R Z4971 u76 76),Z1264,Z1264⟩,⟨Z2141,(R Z5546 u36 36),Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R Z6707 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4212 u84 84) u96 96),Z7249,(R Z506 u76 76)⟩,⟨Z1393,(R Z5104 u96 96),Z1393,Z1393⟩,⟨Z2341,(R Z5762 u36 36),Z2341,Z2341⟩,⟨Z3211,(R Z6818 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z726 15),(R Z4570 u36 36),(R Z7436 u94 94),(R u15 Z726 15)⟩,⟨Z1521,(R Z5222 u84 84),Z1521,Z1521⟩,⟨(R u113 Z2572 113),Z5995,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,(R Z6911 u70 70),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3729,(R Z7036 u70 70),(R u65 Z32 65)⟩,⟨Z1046,Z4881,Z7744,Z1046⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z5367 u86 86) u96 96),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6443,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u38 Z262 38),Z4018,Z7169,(R u38 Z262 38)⟩,⟨Z1295,(R (R Z5010 u76 76) u96 96),Z1295,Z1295⟩,⟨Z2158,(R (R Z5610 u36 36) u106 106),Z2158,Z2158⟩,⟨Z3095,(R Z6729 u70 70),Z3095,Z3095⟩⟩,⟨⟨Z567,(R (R Z4286 u86 86) u106 106),(R Z7280 u116 116),Z567⟩,⟨Z1409,Z5137,Z1409,Z1409⟩,⟨(R u38 Z2368 38),(R Z5787 u36 36),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3248 127),Z6843,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4650 u106 106),(R Z7567 u94 94),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5256 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2636 113),(R (R Z6058 u70 70) u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R Z6934 u70 70),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3797,(R Z7071 u94 94),(R u65 Z69 65)⟩,⟨Z1094,(R Z4919 u76 76),(R Z7766 u116 116),Z1094⟩,⟨Z2015,(R Z5396 u86 86),Z2015,Z2015⟩,⟨(R u113 Z2958 113),Z6547,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4092 u76 76),Z7192,(R u79 Z346 79)⟩,⟨Z1318,(R (R Z5041 u76 76) u106 106),Z1318,Z1318⟩,⟨(R Z2237 u111 111),Z5693,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3124,Z6748,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4366,Z7334,(R u15 Z622 15)⟩,⟨Z1469,Z5167,Z1469,Z1469⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z5837,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u63 Z3273 63),Z6873,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4732,(R Z7642 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R (R Z5276 u36 36) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R Z6094 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3553,(R (R Z6971 u70 70) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,Z7117,(R u65 Z129 65)⟩,⟨Z1168,(R (R Z4939 u76 76) u86 86),Z7817,Z1168⟩,⟨Z2086,Z5418,Z2086,Z2086⟩,⟨Z3006,Z6611,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z446 65),Z4160,Z7229,(R u65 Z446 65)⟩,⟨Z1355,(R Z5072 u84 84),Z1355,Z1355⟩,⟨Z2295,(R Z5730 u96 96),Z2295,Z2295⟩,⟨Z3177,Z6777,Z3177,Z3177⟩⟩,⟨⟨Z683,(R Z4522 u96 96),(R Z7367 u116 116),Z683⟩,⟨Z1505,(R (R Z5194 u84 84) u86 86),Z1505,Z1505⟩,⟨(R u113 Z2536 113),(R Z5879 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R Z6892 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z4760,Z7677,(R (R Z912 u84 84) u86 86)⟩,⟨Z1846,(R Z5313 u86 86),Z1846,Z1846⟩,⟨Z2781,Z6167,Z2781,Z2781⟩,⟨Z3616,(R (R (R Z6989 u70 70) u94 94) u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z7022 u70 70),(R u65 Z20 65)⟩,⟨Z978,(R (R Z4849 u36 36) u96 96),(R (R Z7724 u94 94) u116 116),Z978⟩,⟨(R Z1920 u102 102),(R Z5346 u86 86),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2847 127),Z6258,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R Z7149 u116 116),(R u1 Z201 1)⟩,⟨Z1282,(R Z4986 u76 76),Z1282,Z1282⟩,⟨Z2145,(R Z5569 u106 106),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z6715 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4250 u84 84),(R Z7254 u116 116),(R Z510 u106 106)⟩,⟨Z1397,Z5113,Z1397,Z1397⟩,⟨(R Z2345 u111 111),(R (R Z5768 u36 36) u106 106),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3220,Z6824,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z732 15),(R Z4588 u36 36),(R Z7442 u94 94),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5227 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),Z6026,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3454,(R Z6915 u70 70),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7043,(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z4889,Z7754,(R Z1070 u86 86)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R (R Z5372 u86 86) u96 96),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u49 Z2921 49),(R Z6482 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z268,Z4040,Z7173,Z268⟩,⟨Z1299,(R (R Z5015 u36 36) u76 76),Z1299,Z1299⟩,⟨Z2204,(R Z5615 u36 36),Z2204,Z2204⟩,⟨Z3101,Z6733,Z3101,Z3101⟩⟩,⟨⟨Z580,(R Z4296 u86 86),Z7285,Z580⟩,⟨Z1413,(R Z5145 u96 96),Z1413,Z1413⟩,⟨(R u112 Z2390 112),(R Z5820 u106 106),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3253 127),Z6847,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4668 u106 106),(R (R Z7585 u94 94) u116 116),(R (R u79 Z757 79) u111 111)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5261 u84 84) u96 96) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2662,(R Z6063 u70 70),Z2662,Z2662⟩,⟨Z3500,(R Z6938 u70 70),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R Z7096 u94 94),(R u1 Z89 1)⟩,⟨Z1129,(R (R Z4925 u76 76) u84 84),(R Z7794 u116 116),Z1129⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z5401 u86 86) u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2978,(R Z6559 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u88 Z385 88),(R Z4116 u76 76),Z7197,(R u88 Z385 88)⟩,⟨Z1328,(R Z5046 u76 76),Z1328,Z1328⟩,⟨Z2242,Z5707,Z2242,Z2242⟩,⟨(R u63 Z3128 63),Z6755,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4444 u106 106),Z7341,(R u79 Z646 79)⟩,⟨Z1491,(R Z5172 u106 106),Z1491,Z1491⟩,⟨(R u49 Z2524 49),(R Z5842 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R Z6878 u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4738 u76 76),Z7647,(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5291 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2738 113),Z6103,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z6976 u70 70),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z149,Z3860,(R Z7122 u94 94),Z149⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4944 u76 76) u86 86),Z7838,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2108,Z5509,Z2108,Z2108⟩,⟨(R Z3014 u106 106),Z6655,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),Z4168,(R Z7235 u116 116),(R u65 Z452 65)⟩,⟨Z1371,(R Z5076 u86 86),Z1371,Z1371⟩,⟨Z2316,(R (R Z5736 u96 96) u106 106),Z2316,Z2316⟩,⟨Z3192,(R Z6782 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z691,(R Z4532 u96 96),(R Z7389 u116 116),Z691⟩,⟨Z1509,(R (R (R Z5198 u36 36) u84 84) u86 86),Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R Z5911 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R Z6897 u70 70),Z3359,Z3359⟩⟩,⟨⟨Z917,(R Z4770 u84 84),(R Z7685 u116 116),Z917⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5317 u36 36) u86 86),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6194,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3620,(R Z6993 u70 70),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3706,(R Z7027 u70 70),(R u65 Z24 65)⟩,⟨Z985,(R (R Z4861 u36 36) u106 106),(R Z7728 u94 94),Z985⟩,⟨(R u40 (R u38 Z1927 38) 40),(R (R Z5353 u36 36) u86 86),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨Z2855,Z6286,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),(R Z3982 u84 84),Z7159,(R u65 Z232 65)⟩,⟨Z1287,(R (R Z4995 u76 76) u106 106),Z1287,Z1287⟩,⟨Z2149,Z5575,Z2149,Z2149⟩,⟨Z3082,(R (R Z6720 u70 70) u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R Z4259 u86 86),(R Z7262 u116 116),(R u15 Z519 15)⟩,⟨Z1401,Z5121,Z1401,Z1401⟩,⟨Z2354,(R (R Z5773 u36 36) u106 106),Z2354,Z2354⟩,⟨(R u63 Z3232 63),Z6828,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4628,Z7448,(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5235 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),(R Z6034 u70 70),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3460,(R (R Z6921 u70 70) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,Z7051,(R u1 Z41 1)⟩,⟨Z1075,(R (R Z4904 u76 76) u84 84),Z7758,Z1075⟩,⟨(R u38 Z1943 38),(R (R Z5377 u36 36) u86 86),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2940 113),(R Z6519 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4052 u76 76),Z7179,(R u79 Z328 79)⟩,⟨Z1303,(R (R Z5029 u76 76) u106 106),Z1303,Z1303⟩,⟨Z2218,(R (R Z5656 u96 96) u106 106),Z2218,Z2218⟩,⟨Z3113,Z6739,Z3113,Z3113⟩⟩,⟨⟨Z587,Z4322,(R Z7291 u116 116),Z587⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5150 u36 36) u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5825,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z6855,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4684,(R Z7631 u116 116),(R u15 Z761 15)⟩,⟨Z1712,(R (R Z5266 u84 84) u96 96),Z1712,Z1712⟩,⟨(R Z2671 u36 36),(R Z6078 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3521,(R (R Z6943 u70 70) u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,Z7108,(R u1 Z104 1)⟩,⟨(R Z1150 u24 24),(R (R (R Z4930 u76 76) u84 84) u106 106),Z7806,(R Z1150 u24 24)⟩,⟨(R Z2029 u111 111),(R Z5406 u86 86),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2987,Z6566,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z414 1),Z4132,Z7201,(R u1 Z414 1)⟩,⟨(R Z1335 u94 94),(R (R Z5057 u84 84) u86 86),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2258,(R (R Z5712 u36 36) u96 96),Z2258,Z2258⟩,⟨(R u127 Z3153 127),(R Z6761 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4472 u96 96),(R (R Z7350 u94 94) u116 116),(R u79 Z657 79)⟩,⟨(R Z1495 u94 94),Z5178,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2528 113),(R Z5852 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z6882 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z864,(R (R Z4744 u76 76) u106 106),Z7651,Z864⟩,⟨Z1799,(R (R Z5296 u84 84) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2745 113),Z6131,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R Z6980 u70 70),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3866,(R Z7127 u94 94),(R Z166 u36 36)⟩,⟨Z1235,(R (R Z4949 u76 76) u86 86),(R Z7843 u116 116),Z1235⟩,⟨(R Z2130 u106 106),(R Z5522 u36 36),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6675,Z3018,Z3018⟩⟩,⟨⟨Z472,Z4184,(R Z7239 u94 94),Z472⟩,⟨Z1381,(R (R Z5081 u86 86) u106 106),Z1381,Z1381⟩,⟨Z2326,(R Z5741 u96 96),Z2326,Z2326⟩,⟨Z3198,(R Z6790 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z696,(R Z4550 u96 96),(R Z7423 u94 94),Z696⟩,⟨Z1513,(R (R Z5203 u84 84) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2544 49),(R Z5955 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3412,(R Z6901 u70 70),Z3412,Z3412⟩⟩,⟨⟨Z940,(R Z4782 u84 84),(R Z7693 u94 94),Z940⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5327 u86 86),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2806,Z6211,Z2806,Z2806⟩,⟨Z3639,(R (R Z6998 u70 70) u116 116),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,(R Z7008 u70 70),(R u1 Z4 1)⟩,⟨(R Z965 u84 84),(R Z4796 u86 86),(R Z7703 u94 94),(R Z965 u84 84)⟩,⟨Z1887,(R Z5334 u86 86),Z1887,Z1887⟩,⟨(R u63 Z2826 63),Z6231,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z189 u76 76),Z3876,(R Z7134 u116 116),(R Z189 u76 76)⟩,⟨Z1259,(R Z4966 u76 76),Z7848,Z1259⟩,⟨Z2138,(R Z5540 u96 96),Z2138,Z2138⟩,⟨(R u127 Z3049 127),Z6695,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,(R Z4194 u84 84),(R (R Z7245 u94 94) u116 116),Z484⟩,⟨Z1389,(R Z5087 u86 86),Z1389,Z1389⟩,⟨Z2338,(R Z5751 u96 96),Z2338,Z2338⟩,⟨Z3203,Z6812,Z3203,Z3203⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4562 u36 36) u106 106),Z7433,(R (R Z721 u70 70) u94 94)⟩,⟨Z1518,(R Z5210 u84 84),Z1518,Z1518⟩,⟨(R u49 Z2549 49),(R Z5987 u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z6907 u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3724,(R Z7032 u70 70),(R u65 Z29 65)⟩,⟨Z1027,(R Z4876 u106 106),Z7740,Z1027⟩,⟨(R u38 Z1932 38),(R Z5362 u86 86),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2881 u24 24),Z6311,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4008 u96 96),Z7165,(R Z244 u70 70)⟩,⟨Z1292,(R (R Z5006 u76 76) u96 96),Z1292,Z1292⟩,⟨Z2154,(R Z5603 u96 96),Z2154,Z2154⟩,⟨Z3092,(R Z6726 u70 70),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4274 u36 36) u86 86),Z7270,(R u79 Z556 79)⟩,⟨Z1406,Z5132,Z1406,Z1406⟩,⟨(R u38 Z2365 38),(R Z5781 u36 36),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3242 63),(R Z6838 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4644,(R Z7465 u116 116),(R u79 Z745 79)⟩,⟨Z1629,(R (R Z5248 u36 36) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2633 113),(R Z6050 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R (R Z6929 u70 70) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,Z7062,(R u65 Z63 65)⟩,⟨Z1085,(R (R Z4911 u36 36) u76 76),(R Z7763 u116 116),Z1085⟩,⟨(R u40 Z1983 40),(R Z5391 u86 86),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2953 113),Z6538,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4080 u76 76) u96 96),Z7187,(R u79 Z341 79)⟩,⟨Z1308,(R (R Z5036 u76 76) u106 106),Z1308,Z1308⟩,⟨Z2229,(R Z5671 u36 36),Z2229,Z2229⟩,⟨(R Z3121 u116 116),(R Z6745 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z618,(R Z4344 u106 106),(R Z7321 u94 94),Z618⟩,⟨Z1452,(R Z5156 u36 36),Z1452,Z1452⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z5831,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u63 Z3268 63),Z6869,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4704,(R Z7638 u94 94),(R u112 (R u79 Z788 79) 112)⟩,⟨(R Z1761 u102 102),(R (R Z5272 u36 36) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6087 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3538,(R Z6961 u70 70),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,Z7114,(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R (R Z4936 u76 76) u84 84),Z7814,(R u88 Z1159 88)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),(R Z5415 u86 86),(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z2998,(R Z6591 u116 116),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z437 65),(R Z4148 u96 96),Z7226,(R u65 Z437 65)⟩,⟨(R Z1340 u94 94),(R (R Z5066 u84 84) u106 106),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2276,(R Z5726 u96 96),Z2276,Z2276⟩,⟨(R u127 Z3165 127),(R Z6768 u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z671,Z4510,(R Z7359 u116 116),Z671⟩,⟨Z1502,Z5191,Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z5861,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z6889 u70 70),Z3325,Z3325⟩⟩,⟨⟨Z888,Z4754,Z7663,Z888⟩,⟨Z1814,(R Z5305 u84 84),Z1814,Z1814⟩,⟨(R u38 Z2769 38),Z6155,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3613,(R (R Z6986 u70 70) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R (R Z7013 u70 70) u116 116),(R u1 Z12 1)⟩,⟨Z972,(R Z4827 u96 96),(R (R Z7720 u94 94) u116 116),Z972⟩,⟨Z1917,(R Z5340 u86 86),Z1917,Z1917⟩,⟨(R u127 Z2840 127),(R Z6250 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3881,Z7143,(R (R Z193 u76 76) u84 84)⟩,⟨Z1265,(R Z4977 u76 76),Z1265,Z1265⟩,⟨Z2142,(R Z5549 u36 36),Z2142,Z2142⟩,⟨(R u127 Z3057 127),Z6711,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4216 u36 36) u84 84),Z7251,(R (R Z507 u76 76) u106 106)⟩,⟨Z1394,(R Z5105 u36 36),Z1394,Z1394⟩,⟨(R Z2342 u111 111),(R Z5763 u36 36),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3214,Z6819,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z727 15),(R Z4572 u36 36),(R Z7439 u94 94),(R u15 Z727 15)⟩,⟨Z1522,(R Z5223 u84 84),Z1522,Z1522⟩,⟨(R u113 Z2573 113),Z6011,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3446,(R Z6912 u70 70),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,Z7038,(R u65 Z34 65)⟩,⟨Z1048,Z4882,(R Z7745 u116 116),Z1048⟩,⟨(R u40 (R u38 Z1936 38) 40),(R (R Z5368 u86 86) u96 96),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨Z2912,(R Z6450 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u38 Z263 38),(R Z4022 u106 106),(R Z7170 u116 116),(R u38 Z263 38)⟩,⟨Z1296,(R (R Z5011 u76 76) u96 96),Z1296,Z1296⟩,⟨Z2159,(R Z5611 u36 36),Z2159,Z2159⟩,⟨Z3096,(R Z6730 u70 70),Z3096,Z3096⟩⟩,⟨⟨Z568,(R (R Z4288 u86 86) u106 106),Z7281,Z568⟩,⟨Z1410,(R (R Z5138 u36 36) u96 96),Z1410,Z1410⟩,⟨(R u112 Z2377 112),(R Z5788 u36 36),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3249 127),Z6844,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4652 u106 106),Z7568,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5257 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2645 u116 116),(R (R Z6059 u70 70) u94 94),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3495,(R (R Z6935 u70 70) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,Z7072,(R u65 Z70 65)⟩,⟨Z1095,(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z7767 u116 116),Z1095⟩,⟨Z2016,(R (R Z5397 u86 86) u106 106),Z2016,Z2016⟩,⟨Z2961,Z6551,Z2961,Z2961⟩⟩,⟨⟨Z353,(R (R Z4096 u76 76) u106 106),Z7193,Z353⟩,⟨Z1322,(R Z5042 u76 76),Z1322,Z1322⟩,⟨(R Z2238 u111 111),Z5696,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3125 63),Z6749,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4384 u36 36),Z7335,(R u15 Z634 15)⟩,⟨Z1470,Z5169,Z1470,Z1470⟩,⟨(R u49 Z2509 49),(R Z5838 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3291 127),Z6874,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4733 u76 76),Z7643,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5285 u84 84) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6095 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3557,(R Z6972 u70 70),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7118 u94 94),(R u65 Z130 65)⟩,⟨Z1171,(R (R Z4940 u76 76) u86 86),Z7835,Z1171⟩,⟨Z2104,Z5419,Z2104,Z2104⟩,⟨Z3009,(R Z6619 u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z447 65),(R Z4162 u106 106),Z7230,(R u65 Z447 65)⟩,⟨Z1366,(R Z5073 u86 86),Z1366,Z1366⟩,⟨Z2300,(R Z5731 u96 96),Z2300,Z2300⟩,⟨Z3182,Z6778,Z3182,Z3182⟩⟩,⟨⟨Z688,(R Z4524 u96 96),Z7368,Z688⟩,⟨Z1506,(R (R Z5195 u84 84) u86 86),Z1506,Z1506⟩,⟨(R u113 Z2537 113),Z5883,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,(R Z6893 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z4761 u106 106),(R Z7679 u116 116),(R (R Z913 u84 84) u86 86)⟩,⟨Z1848,(R Z5314 u86 86),Z1848,Z1848⟩,⟨Z2790,Z6170,Z2790,Z2790⟩,⟨Z3617,(R (R Z6990 u70 70) u94 94),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3699,(R (R Z7024 u70 70) u116 116),(R u65 Z21 65)⟩,⟨Z979,(R Z4853 u96 96),(R Z7725 u94 94),Z979⟩,⟨(R Z1922 u102 102),(R Z5349 u86 86),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2849 127),Z6270,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3886,Z7150,(R u1 Z206 1)⟩,⟨Z1283,(R Z4989 u76 76),Z1283,Z1283⟩,⟨Z2146,(R Z5570 u106 106),Z2146,Z2146⟩,⟨Z3068,(R Z6716 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4254 u86 86),Z7255,(R (R Z511 u76 76) u106 106)⟩,⟨Z1398,Z5114,Z1398,Z1398⟩,⟨(R Z2347 u111 111),(R (R Z5769 u36 36) u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3225 u94 94),Z6825,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4622 u106 106),Z7444,(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5228 u84 84) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),Z6027,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3455,(R Z6916 u70 70),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z7045,(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),Z4891,Z7755,(R Z1071 u86 86)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R (R Z5374 u36 36) u86 86),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u49 Z2927 49),(R Z6494 u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4042,Z7176,(R u15 Z315 15)⟩,⟨Z1300,(R (R Z5016 u36 36) u76 76),Z1300,Z1300⟩,⟨Z2212,Z5627,Z2212,Z2212⟩,⟨Z3107,Z6736,Z3107,Z3107⟩⟩,⟨⟨Z581,(R Z4306 u86 86),(R Z7287 u116 116),Z581⟩,⟨Z1414,(R Z5146 u96 96),Z1414,Z1414⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5821 u106 106),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),Z6851,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z758,(R Z4672 u106 106),(R Z7586 u94 94),Z758⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5262 u84 84) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2665,(R Z6067 u70 70),Z2665,Z2665⟩,⟨Z3505,(R Z6940 u70 70),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,Z7105,(R u1 Z91 1)⟩,⟨Z1141,(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z7795 u116 116),Z1141⟩,⟨(R (R Z2025 u104 104) u111 111),(R (R Z5402 u86 86) u106 106),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z2979,Z6561,Z2979,Z2979⟩⟩,⟨⟨(R u88 Z396 88),(R Z4122 u84 84),Z7198,(R u88 Z396 88)⟩,⟨Z1329,(R Z5049 u76 76),Z1329,Z1329⟩,⟨Z2245,(R (R Z5709 u36 36) u96 96),Z2245,Z2245⟩,⟨(R u63 Z3140 63),Z6756,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4464,(R Z7343 u94 94),(R u79 Z647 79)⟩,⟨Z1492,(R Z5173 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2525 113),(R Z5845 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z6879,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4740 u76 76) u96 96),Z7648,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,(R (R Z5292 u84 84) u106 106),Z1796,Z1796⟩,⟨(R u113 Z2739 113),Z6106,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,(R Z6977 u70 70),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3861,(R Z7124 u94 94),Z158⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R (R Z4945 u76 76) u86 86) u106 106),Z7839,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2109,(R Z5510 u96 96),Z2109,Z2109⟩,⟨(R Z3015 u106 106),(R Z6663 u116 116),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z455,Z4172,Z7236,Z455⟩,⟨Z1375,(R (R Z5077 u86 86) u96 96),Z1375,Z1375⟩,⟨Z2317,(R (R Z5737 u96 96) u106 106),Z2317,Z2317⟩,⟨Z3194,Z6783,Z3194,Z3194⟩⟩,⟨⟨Z693,(R Z4536 u96 96),(R Z7395 u116 116),Z693⟩,⟨Z1510,(R (R Z5200 u84 84) u86 86),Z1510,Z1510⟩,⟨Z2541,Z5915,Z2541,Z2541⟩,⟨Z3378,(R (R Z6898 u70 70) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z922,(R (R Z4773 u84 84) u96 96),(R Z7686 u116 116),Z922⟩,⟨(R Z1866 u104 104),(R (R Z5320 u86 86) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6195,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3632,(R Z6995 u70 70),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R (R Z7028 u70 70) u116 116),(R u65 Z25 65)⟩,⟨Z986,(R Z4862 u36 36),(R (R Z7730 u94 94) u116 116),Z986⟩,⟨(R u40 (R u38 Z1928 38) 40),(R (R Z5356 u86 86) u106 106),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨Z2859,Z6290,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),(R Z3984 u84 84),(R Z7160 u116 116),(R u65 Z233 65)⟩,⟨Z1288,(R Z5000 u76 76),Z1288,Z1288⟩,⟨Z2150,Z5579,Z2150,Z2150⟩,⟨Z3085,(R Z6721 u70 70),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z531 15),(R Z4262 u86 86),Z7263,(R u15 Z531 15)⟩,⟨Z1402,Z5125,Z1402,Z1402⟩,⟨Z2355,(R Z5774 u36 36),Z2355,Z2355⟩,⟨(R u63 Z3233 63),(R Z6829 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4630,Z7449,(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5236 u84 84) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),(R Z6035 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3462,(R Z6922 u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7052,(R u1 Z42 1)⟩,⟨Z1081,(R (R Z4905 u76 76) u86 86),Z7759,Z1081⟩,⟨(R u38 Z1944 38),(R (R Z5379 u36 36) u86 86),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2943 113),(R (R Z6522 u94 94) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4056 u76 76) u84 84),Z7182,(R u79 Z331 79)⟩,⟨Z1304,(R Z5030 u76 76),Z1304,Z1304⟩,⟨Z2219,(R Z5657 u96 96),Z2219,Z2219⟩,⟨Z3116,Z6740,Z3116,Z3116⟩⟩,⟨⟨Z588,(R Z4326 u96 96),Z7292,Z588⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5151 u36 36),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u112 Z2492 112),Z5826,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6857,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4688,(R Z7633 u94 94),(R u15 Z763 15)⟩,⟨(R Z1736 u36 36),(R (R Z5267 u84 84) u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2672 u36 36),(R Z6079 u70 70),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3522,(R Z6944 u70 70),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,Z7109,(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R (R Z4931 u76 76) u84 84),Z7807,(R Z1153 u24 24)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z5407 u86 86),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨Z2989,Z6567,Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),Z4134,Z7215,(R u1 Z415 1)⟩,⟨(R Z1336 u94 94),(R Z5059 u84 84),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z5714 u36 36) u96 96),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3154 127),Z6762,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4476 u36 36),(R Z7351 u94 94),(R u79 Z658 79)⟩,⟨(R Z1496 u94 94),Z5180,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2529 113),Z5854,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,Z6883,Z3319,Z3319⟩⟩,⟨⟨Z875,(R Z4745 u76 76),Z7654,Z875⟩,⟨Z1800,(R (R Z5297 u84 84) u106 106),Z1800,Z1800⟩,⟨Z2753,Z6135,Z2753,Z2753⟩,⟨Z3595,(R Z6981 u70 70),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3868,Z7129,(R Z167 u36 36)⟩,⟨Z1236,(R (R Z4950 u76 76) u86 86),Z7844,Z1236⟩,⟨(R Z2131 u106 106),Z5531,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),(R Z6679 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,Z4186,(R Z7240 u94 94),Z475⟩,⟨Z1382,(R Z5082 u86 86),Z1382,Z1382⟩,⟨Z2327,(R Z5742 u96 96),Z2327,Z2327⟩,⟨Z3199,Z6791,Z3199,Z3199⟩⟩,⟨⟨Z697,(R Z4552 u96 96),Z7424,Z697⟩,⟨Z1514,(R (R Z5205 u84 84) u86 86),Z1514,Z1514⟩,⟨(R u49 Z2545 49),Z5958,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3413,(R Z6902 u70 70),Z3413,Z3413⟩⟩,⟨⟨Z941,(R Z4785 u86 86),(R (R Z7694 u94 94) u116 116),Z941⟩,⟨Z1871,(R Z5328 u86 86),Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6219,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3641,(R Z6999 u70 70),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R Z7010 u70 70),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R Z4815 u96 96),(R Z7706 u94 94),(R Z966 u84 84)⟩,⟨Z1897,(R Z5337 u86 86),Z1897,Z1897⟩,⟨Z2829,Z6234,Z2829,Z2829⟩⟩,⟨⟨(R Z190 u84 84),Z3878,Z7135,(R Z190 u84 84)⟩,⟨Z1260,(R (R Z4968 u76 76) u96 96),(R Z7850 u116 116),Z1260⟩,⟨Z2139,(R Z5541 u96 96),Z2139,Z2139⟩,⟨(R u127 Z3050 127),Z6699,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z491,(R Z4206 u84 84),(R Z7246 u94 94),Z491⟩,⟨Z1390,Z5102,Z1390,Z1390⟩,⟨Z2339,(R Z5752 u96 96),Z2339,Z2339⟩,⟨Z3208,Z6816,Z3208,Z3208⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R (R Z4564 u36 36) u106 106),(R Z7434 u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1519,(R (R Z5211 u84 84) u96 96),Z1519,Z1519⟩,⟨(R u49 Z2550 49),Z5990,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z6908 u70 70),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R (R Z7034 u70 70) u116 116),(R u65 Z30 65)⟩,⟨Z1038,Z4877,Z7742,Z1038⟩,⟨(R u38 Z1933 38),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u88 Z2889 88),Z6410,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u38 Z256 38),(R Z4010 u36 36),Z7166,(R u38 Z256 38)⟩,⟨Z1293,(R (R Z5007 u76 76) u96 96),Z1293,Z1293⟩,⟨Z2155,(R Z5606 u96 96),Z2155,Z2155⟩,⟨Z3093,(R Z6727 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4276 u36 36) u86 86),Z7271,(R u79 Z557 79)⟩,⟨Z1407,Z5135,Z1407,Z1407⟩,⟨(R u38 Z2366 38),(R Z5782 u36 36),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3244 63),Z6840,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4646,(R Z7486 u116 116),(R u79 Z747 79)⟩,⟨(R Z1630 u24 24),(R (R Z5251 u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6051 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z6930 u70 70),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,Z7066,(R u65 Z64 65)⟩,⟨Z1086,(R Z4913 u76 76),Z7764,Z1086⟩,⟨(R u40 Z1984 40),(R Z5394 u86 86),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2955 113),Z6539,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4084 u36 36) u76 76),Z7190,(R u79 Z343 79)⟩,⟨Z1316,(R (R Z5037 u76 76) u106 106),Z1316,Z1316⟩,⟨Z2230,(R Z5691 u106 106),Z2230,Z2230⟩,⟨(R Z3122 u116 116),Z6746,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z620 15),Z4360,(R Z7332 u94 94),(R u15 Z620 15)⟩,⟨Z1453,(R Z5165 u106 106),Z1453,Z1453⟩,⟨(R u112 (R Z2503 u111 111) 112),Z5835,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u63 Z3269 63),Z6870,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4708,(R (R Z7640 u94 94) u116 116),(R u112 (R u79 Z793 79) 112)⟩,⟨(R Z1762 u106 106),(R (R Z5274 u36 36) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2707 49),(R (R Z6090 u70 70) u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3539,(R (R Z6968 u70 70) u116 116),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,(R Z7115 u116 116),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R (R Z4937 u76 76) u86 86),(R Z7815 u116 116),(R u88 Z1161 88)⟩,⟨Z2083,(R Z5416 u86 86),Z2083,Z2083⟩,⟨Z3002,Z6595,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),(R Z4152 u36 36),(R Z7227 u94 94),(R u65 Z440 65)⟩,⟨Z1341,(R Z5067 u84 84),Z1341,Z1341⟩,⟨(R u112 Z2285 112),(R Z5727 u96 96),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 Z3166 127),Z6774,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z676,Z4512,Z7360,Z676⟩,⟨Z1503,Z5192,Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z5862,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R (R Z6890 u70 70) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z889,(R Z4757 u96 96),Z7665,Z889⟩,⟨Z1815,(R Z5310 u84 84),Z1815,Z1815⟩,⟨(R u38 Z2773 38),(R Z6159 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3614,(R (R Z6987 u70 70) u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R Z7014 u70 70),(R u1 Z18 1)⟩,⟨Z973,Z4836,(R Z7721 u94 94),Z973⟩,⟨(R Z1918 u102 102),(R (R Z5341 u86 86) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2841 127),Z6254,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z194,Z3882,Z7144,Z194⟩,⟨Z1267,(R (R Z4980 u76 76) u96 96),Z1267,Z1267⟩,⟨Z2143,(R Z5550 u36 36),Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z6713 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4222 u84 84),Z7252,(R (R Z508 u76 76) u106 106)⟩,⟨Z1395,(R Z5108 u106 106),Z1395,Z1395⟩,⟨(R Z2343 u111 111),(R Z5766 u36 36),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3215,Z6820,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),(R Z4580 u36 36),(R Z7440 u94 94),(R u15 Z730 15)⟩,⟨Z1525,(R (R Z5224 u84 84) u96 96),Z1525,Z1525⟩,⟨(R u113 Z2574 113),(R Z6019 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3451,(R Z6913 u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3732,Z7041,Z35⟩,⟨Z1063,(R Z4883 u106 106),Z7746,Z1063⟩,⟨(R u40 (R u38 Z1937 38) 40),(R (R Z5370 u86 86) u96 96),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u49 Z2914 49),Z6454,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4024 u106 106),(R Z7171 u116 116),(R u38 Z266 38)⟩,⟨Z1297,(R (R Z5013 u36 36) u76 76),Z1297,Z1297⟩,⟨Z2189,(R Z5612 u36 36),Z2189,Z2189⟩,⟨Z3097,Z6731,Z3097,Z3097⟩⟩,⟨⟨Z576,(R Z4290 u86 86),Z7282,Z576⟩,⟨Z1411,(R (R Z5141 u96 96) u106 106),Z1411,Z1411⟩,⟨(R u112 Z2378 112),(R Z5817 u106 106),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3250 127),(R Z6845 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4656 u106 106),Z7570,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2656,(R Z6061 u70 70),Z2656,Z2656⟩,⟨Z3496,(R Z6936 u70 70),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,Z7080,(R u65 Z71 65)⟩,⟨Z1096,(R (R Z4923 u76 76) u84 84),Z7768,Z1096⟩,⟨Z2019,(R (R Z5398 u86 86) u106 106),Z2019,Z2019⟩,⟨Z2965,Z6555,Z2965,Z2965⟩⟩,⟨⟨(R u40 Z366 40),(R Z4098 u76 76),Z7194,(R u40 Z366 40)⟩,⟨Z1323,(R Z5044 u76 76),Z1323,Z1323⟩,⟨(R Z2240 u111 111),Z5700,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3126 63),Z6752,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z643,(R Z4428 u96 96),Z7338,Z643⟩,⟨Z1471,Z5170,Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z5840 u106 106),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3292 127),(R Z6875 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4734 u76 76) u84 84),Z7644,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1787 u36 36),(R Z5286 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2732 113),(R Z6098 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3560,(R Z6973 u70 70),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7119 u94 94),Z141⟩,⟨Z1181,(R (R (R Z4941 u76 76) u86 86) u96 96),Z7836,Z1181⟩,⟨Z2105,(R Z5420 u96 96),Z2105,Z2105⟩,⟨(R Z3012 u106 106),Z6623,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4164 u106 106),Z7233,(R u65 Z449 65)⟩,⟨Z1369,(R Z5074 u86 86),Z1369,Z1369⟩,⟨Z2313,(R (R Z5732 u96 96) u106 106),Z2313,Z2313⟩,⟨Z3186,Z6780,Z3186,Z3186⟩⟩,⟨⟨Z689,(R (R Z4528 u96 96) u106 106),(R Z7374 u116 116),Z689⟩,⟨Z1507,(R (R Z5196 u84 84) u86 86),Z1507,Z1507⟩,⟨(R u113 Z2538 113),Z5903,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,(R Z6895 u70 70),Z3352,Z3352⟩⟩,⟨⟨(R Z914 u84 84),Z4762,Z7680,(R Z914 u84 84)⟩,⟨Z1853,(R Z5315 u86 86),Z1853,Z1853⟩,⟨(R Z2800 u102 102),Z6186,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3618,(R (R Z6991 u70 70) u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7025 u70 70),(R u65 Z22 65)⟩,⟨Z980,(R Z4857 u96 96),(R Z7726 u94 94),Z980⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5350 u86 86),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u127 Z2850 127),Z6274,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z3974 u76 76),Z7151,(R u1 Z211 1)⟩,⟨Z1285,(R (R Z4991 u76 76) u96 96),Z1285,Z1285⟩,⟨Z2147,(R Z5571 u106 106),Z2147,Z2147⟩,⟨Z3071,(R Z6718 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z512,(R Z4256 u86 86),Z7256,Z512⟩,⟨Z1399,Z5115,Z1399,Z1399⟩,⟨Z2348,(R (R Z5771 u36 36) u106 106),Z2348,Z2348⟩,⟨(R Z3226 u94 94),(R Z6826 u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4624 u106 106),Z7445,(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5229 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2593 u116 116),(R Z6030 u70 70),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3456,(R Z6917 u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,Z7047,(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z4892,(R Z7756 u116 116),(R Z1072 u86 86)⟩,⟨(R u38 Z1941 38),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2930 49),(R Z6495 u94 94),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4044,(R Z7177 u94 94),(R u15 Z318 15)⟩,⟨Z1301,(R (R Z5018 u36 36) u76 76),Z1301,Z1301⟩,⟨Z2214,Z5630,Z2214,Z2214⟩,⟨Z3109,(R Z6737 u94 94),Z3109,Z3109⟩⟩,⟨⟨Z585,(R Z4308 u86 86),Z7289,Z585⟩,⟨Z1424,(R Z5147 u96 96),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5822 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6853 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4674,(R Z7587 u94 94),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5263 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6070 u70 70),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3506,(R Z6941 u70 70),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7106,(R u1 Z92 1)⟩,⟨Z1142,(R (R (R Z4927 u36 36) u76 76) u84 84),Z7804,Z1142⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5403 u86 86),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z2981,Z6562,Z2981,Z2981⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4126 u86 86),(R Z7199 u116 116),(R (R Z401 u70 70) u104 104)⟩,⟨Z1330,(R Z5054 u76 76),Z1330,Z1330⟩,⟨Z2246,(R (R (R Z5710 u36 36) u96 96) u106 106),Z2246,Z2246⟩,⟨(R u127 Z3151 127),Z6759,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4466,(R Z7345 u94 94),(R u79 Z648 79)⟩,⟨Z1493,(R Z5175 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z5846 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6880,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4741 u36 36) u76 76),(R Z7649 u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1797,(R (R Z5293 u84 84) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2743 113),(R Z6127 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R Z6978 u70 70),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3863,(R (R Z7125 u94 94) u116 116),(R Z164 u36 36)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4946 u76 76) u86 86),(R Z7841 u116 116),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2121,Z5519,Z2121,Z2121⟩,⟨(R Z3016 u106 106),Z6667,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z459,Z4180,Z7237,Z459⟩,⟨Z1376,(R (R Z5078 u36 36) u86 86),Z1376,Z1376⟩,⟨Z2318,(R Z5738 u96 96),Z2318,Z2318⟩,⟨Z3195,Z6785,Z3195,Z3195⟩⟩,⟨⟨Z694,(R Z4544 u96 96),(R Z7396 u116 116),Z694⟩,⟨Z1511,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1511,Z1511⟩,⟨(R u49 Z2542 49),Z5931,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z6899 u70 70),Z3395,Z3395⟩⟩,⟨⟨Z934,(R (R Z4774 u36 36) u84 84),Z7687,Z934⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5321 u86 86),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6199,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3633,(R Z6996 u70 70),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R Z7029 u70 70),(R u65 Z26 65)⟩,⟨Z990,(R Z4863 u36 36),(R (R Z7731 u94 94) u116 116),Z990⟩,⟨(R u38 Z1929 38),(R Z5357 u86 86),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2860,Z6302,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z237 65),(R Z3986 u86 86),Z7161,(R u65 Z237 65)⟩,⟨Z1289,(R (R (R Z5002 u36 36) u76 76) u96 96),Z1289,Z1289⟩,⟨Z2151,Z5584,Z2151,Z2151⟩,⟨Z3086,(R Z6722 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4266 u86 86),Z7266,(R u79 Z550 79)⟩,⟨Z1403,(R Z5127 u96 96),Z1403,Z1403⟩,⟨(R u38 Z2356 38),(R Z5777 u36 36),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),(R Z6835 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4632,(R Z7450 u116 116),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5237 u36 36) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),(R Z6038 u70 70),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R Z6923 u70 70),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,Z7056,(R u1 Z43 1)⟩,⟨Z1082,(R Z4907 u76 76),(R Z7760 u116 116),Z1082⟩,⟨(R u38 Z1949 38),(R (R Z5380 u36 36) u86 86),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2946 113),(R Z6526 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4058 u76 76) u86 86),Z7183,(R u79 Z334 79)⟩,⟨Z1305,(R Z5031 u76 76),Z1305,Z1305⟩,⟨Z2223,(R Z5660 u96 96),Z2223,Z2223⟩,⟨(R Z3118 u116 116),Z6742,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z589,(R Z4328 u96 96),(R Z7296 u94 94),Z589⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5152 u36 36),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u112 Z2493 112),Z5827,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3264,(R Z6860 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z764 15),Z4690,(R Z7634 u94 94),(R u15 Z764 15)⟩,⟨Z1754,(R (R Z5269 u36 36) u84 84),Z1754,Z1754⟩,⟨(R Z2673 u36 36),(R Z6082 u70 70),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3528,(R Z6945 u70 70),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,Z7110,(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R (R Z4932 u76 76) u84 84),Z7808,(R Z1154 u24 24)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R Z5409 u86 86),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨Z2990,Z6571,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z423 1),Z4140,(R Z7216 u94 94),(R u1 Z423 1)⟩,⟨(R Z1337 u94 94),(R Z5061 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2264 u36 36) u48 48),(R (R Z5715 u36 36) u96 96),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u127 Z3162 127),Z6763,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4484,(R Z7352 u94 94),(R u79 Z659 79)⟩,⟨(R Z1497 u94 94),Z5181,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2530 113),Z5855,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z6884 u70 70),Z3320,Z3320⟩⟩,⟨⟨Z885,(R Z4749 u76 76),Z7655,Z885⟩,⟨Z1808,(R Z5298 u84 84),Z1808,Z1808⟩,⟨Z2762,Z6139,Z2762,Z2762⟩,⟨Z3598,(R (R Z6982 u70 70) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z174,Z3873,Z7131,Z174⟩,⟨Z1247,(R (R Z4951 u76 76) u86 86),Z7845,Z1247⟩,⟨(R Z2133 u106 106),(R (R Z5532 u36 36) u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),Z6683,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,Z4188,(R Z7242 u94 94),Z478⟩,⟨Z1383,(R Z5083 u86 86),Z1383,Z1383⟩,⟨Z2329,(R Z5744 u96 96),Z2329,Z2329⟩,⟨Z3200,Z6792,Z3200,Z3200⟩⟩,⟨⟨Z704,(R Z4558 u36 36),Z7429,Z704⟩,⟨Z1515,(R (R Z5206 u84 84) u86 86),Z1515,Z1515⟩,⟨(R u49 Z2546 49),Z5959,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R Z6904 u70 70),Z3417,Z3417⟩⟩,⟨⟨Z960,(R (R Z4788 u86 86) u96 96),(R Z7695 u94 94),Z960⟩,⟨(R u38 Z1873 38),(R (R Z5329 u86 86) u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2811 63),(R Z6222 u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,(R Z7000 u70 70),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3661,(R Z7011 u70 70),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R Z4819 u106 106),(R Z7708 u94 94),(R Z967 u84 84)⟩,⟨Z1911,(R Z5338 u86 86),Z1911,Z1911⟩,⟨(R u127 Z2834 127),Z6242,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3879,Z7136,(R (R Z191 u76 76) u84 84)⟩,⟨Z1262,(R (R Z4969 u36 36) u76 76),(R Z7852 u116 116),Z1262⟩,⟨Z2140,(R (R Z5544 u36 36) u106 106),Z2140,Z2140⟩,⟨(R u127 Z3051 127),(R Z6703 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z502,(R (R Z4210 u84 84) u96 96),(R Z7247 u94 94),Z502⟩,⟨Z1392,Z5103,Z1392,Z1392⟩,⟨Z2340,(R (R Z5761 u36 36) u106 106),Z2340,Z2340⟩,⟨Z3209,Z6817,Z3209,Z3209⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4568 u36 36),(R Z7435 u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1520,(R (R Z5212 u36 36) u84 84),Z1520,Z1520⟩,⟨(R u49 Z2551 49),Z5991,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R Z6909 u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R (R Z7035 u70 70) u116 116),(R u65 Z31 65)⟩,⟨Z1045,Z4878,Z7743,Z1045⟩,⟨(R u38 Z1934 38),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u88 Z2900 88),Z6411,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z261,(R Z4012 u36 36),(R Z7167 u116 116),Z261⟩,⟨Z1294,(R (R Z5009 u76 76) u96 96),Z1294,Z1294⟩,⟨Z2156,(R Z5607 u96 96),Z2156,Z2156⟩,⟨Z3094,(R (R Z6728 u70 70) u116 116),Z3094,Z3094⟩⟩,⟨⟨(R Z562 u76 76),(R Z4282 u86 86),Z7279,(R Z562 u76 76)⟩,⟨Z1408,Z5136,Z1408,Z1408⟩,⟨Z2367,(R Z5786 u36 36),Z2367,Z2367⟩,⟨(R u63 Z3247 63),Z6842,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4648,(R Z7487 u116 116),(R u79 Z748 79)⟩,⟨(R Z1631 u24 24),(R Z5253 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),(R Z6054 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R Z6933 u70 70),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3794,Z7067,(R u65 Z65 65)⟩,⟨Z1093,(R Z4915 u76 76),Z7765,Z1093⟩,⟨Z2003,(R Z5395 u86 86),Z2003,Z2003⟩,⟨(R u113 Z2956 113),Z6546,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4090 u76 76),(R Z7191 u94 94),(R u79 Z344 79)⟩,⟨Z1317,(R (R Z5040 u76 76) u106 106),Z1317,Z1317⟩,⟨(R Z2236 u111 111),(R Z5692 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3123 u116 116),Z6747,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4364,Z7333,(R u15 Z621 15)⟩,⟨Z1454,Z5166,Z1454,Z1454⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z5836,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3271 63),(R Z6871 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z811,Z4724,(R Z7641 u94 94),Z811⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5275 u36 36) u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2719 49),(R (R Z6091 u70 70) u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3543,(R Z6969 u70 70),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,Z7116,(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R (R Z4938 u76 76) u86 86),(R Z7816 u116 116),(R u88 Z1162 88)⟩,⟨Z2084,(R Z5417 u86 86),Z2084,Z2084⟩,⟨Z3004,Z6599,Z3004,Z3004⟩⟩,⟨⟨(R u65 Z441 65),Z4158,Z7228,(R u65 Z441 65)⟩,⟨Z1343,(R Z5071 u84 84),Z1343,Z1343⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5729 u96 96),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3175,(R Z6776 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z682,(R (R Z4516 u36 36) u96 96),Z7361,Z682⟩,⟨Z1504,(R (R Z5193 u84 84) u86 86),Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z5872,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R Z6891 u70 70),Z3327,Z3327⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z4758 u36 36),(R Z7675 u116 116),(R (R Z911 u84 84) u86 86)⟩,⟨Z1817,(R Z5312 u84 84),Z1817,Z1817⟩,⟨Z2775,Z6163,Z2775,Z2775⟩,⟨Z3615,(R (R Z6988 u70 70) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R Z7015 u70 70),(R u65 Z19 65)⟩,⟨Z974,(R Z4839 u36 36),(R Z7722 u94 94),Z974⟩,⟨(R Z1919 u102 102),(R (R Z5342 u36 36) u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2846 127),Z6255,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3883,Z7146,(R u1 Z200 1)⟩,⟨Z1268,(R (R Z4981 u36 36) u76 76),Z1268,Z1268⟩,⟨Z2144,(R Z5567 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z6714 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4248 u84 84),Z7253,(R (R Z509 u76 76) u106 106)⟩,⟨Z1396,Z5109,Z1396,Z1396⟩,⟨(R Z2344 u111 111),(R Z5767 u36 36),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3217,Z6821,Z3217,Z3217⟩⟩,⟨⟨(R u15 Z731 15),(R Z4584 u36 36),(R (R Z7441 u94 94) u116 116),(R u15 Z731 15)⟩,⟨Z1553,(R (R Z5225 u36 36) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2575 113),Z6023,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3452,(R (R Z6914 u70 70) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7042 u94 94),(R u1 Z36 1)⟩,⟨Z1065,(R Z4884 u106 106),Z7747,Z1065⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R Z5371 u86 86) u96 96),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u49 Z2920 49),Z6455,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z267 38),Z4026,Z7172,(R u38 Z267 38)⟩,⟨Z1298,(R (R (R Z5014 u36 36) u76 76) u106 106),Z1298,Z1298⟩,⟨Z2191,(R Z5614 u36 36),Z2191,Z2191⟩,⟨Z3100,Z6732,Z3100,Z3100⟩⟩,⟨⟨Z579,(R Z4294 u86 86),(R Z7284 u116 116),Z579⟩,⟨Z1412,(R Z5142 u96 96),Z1412,Z1412⟩,⟨Z2384,(R Z5818 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3252 127),Z6846,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4664 u106 106),Z7577,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5260 u84 84) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,(R Z6062 u70 70),Z2658,Z2658⟩,⟨Z3498,(R Z6937 u70 70),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3810,Z7095,(R Z87 u70 70)⟩,⟨(R Z1102 u24 24),(R (R Z4924 u76 76) u84 84),Z7770,(R Z1102 u24 24)⟩,⟨Z2022,(R (R Z5400 u86 86) u106 106),Z2022,Z2022⟩,⟨Z2977,(R Z6558 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R Z374 u24 24),(R Z4100 u76 76),Z7196,(R Z374 u24 24)⟩,⟨Z1324,(R Z5045 u76 76),Z1324,Z1324⟩,⟨(R Z2241 u111 111),Z5706,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3127 63),(R Z6753 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4432 u36 36),(R Z7340 u116 116),(R u79 Z645 79)⟩,⟨Z1490,Z5171,Z1490,Z1490⟩,⟨(R u49 Z2515 49),(R Z5841 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6877,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4737 u76 76),Z7646,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),(R Z5290 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2733 113),(R Z6099 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3561,(R Z6974 u70 70),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z146,Z3859,(R Z7120 u94 94),Z146⟩,⟨(R u88 Z1218 88),(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z7837 u116 116),(R u88 Z1218 88)⟩,⟨Z2107,(R Z5463 u96 96),Z2107,Z2107⟩,⟨Z3013,Z6627,Z3013,Z3013⟩⟩,⟨⟨(R u65 Z450 65),Z4166,Z7234,(R u65 Z450 65)⟩,⟨Z1370,(R Z5075 u86 86),Z1370,Z1370⟩,⟨Z2314,(R (R Z5735 u96 96) u106 106),Z2314,Z2314⟩,⟨Z3190,Z6781,Z3190,Z3190⟩⟩,⟨⟨Z690,(R Z4530 u96 96),Z7387,Z690⟩,⟨Z1508,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2539 113),Z5907,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3357,(R Z6896 u70 70),Z3357,Z3357⟩⟩,⟨⟨(R Z915 u86 86),(R (R Z4768 u84 84) u86 86),(R Z7682 u116 116),(R Z915 u86 86)⟩,⟨Z1859,(R (R Z5316 u86 86) u96 96),Z1859,Z1859⟩,⟨(R Z2801 u86 86),(R Z6190 u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3619,(R Z6992 u70 70),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3704,(R Z7026 u70 70),(R u65 Z23 65)⟩,⟨Z984,(R Z4860 u36 36),(R (R Z7727 u94 94) u116 116),Z984⟩,⟨(R u40 (R u38 Z1926 38) 40),(R (R Z5352 u86 86) u96 96),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u127 Z2852 127),(R Z6282 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3980,Z7158,(R u1 Z213 1)⟩,⟨Z1286,(R (R Z4992 u36 36) u76 76),Z1286,Z1286⟩,⟨Z2148,Z5572,Z2148,Z2148⟩,⟨Z3073,(R Z6719 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),(R Z4258 u86 86),Z7261,(R u15 Z518 15)⟩,⟨Z1400,(R Z5116 u96 96),Z1400,Z1400⟩,⟨(R u38 Z2353 38),(R (R Z5772 u36 36) u106 106),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3227 u94 94),Z6827,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z738 15),Z4626,Z7447,(R u15 Z738 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5234 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2595 49),(R Z6031 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3458,(R Z6920 u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7050 u116 116),(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z4893,Z7757,(R Z1074 u86 86)⟩,⟨(R u38 Z1942 38),(R (R Z5376 u36 36) u86 86),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2932 49),(R Z6515 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4050 u76 76),Z7178,(R u15 Z320 15)⟩,⟨Z1302,(R (R Z5019 u36 36) u76 76),Z1302,Z1302⟩,⟨Z2217,(R (R Z5653 u36 36) u96 96),Z2217,Z2217⟩,⟨Z3110,Z6738,Z3110,Z3110⟩⟩,⟨⟨Z586,(R Z4310 u86 86),(R Z7290 u116 116),Z586⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5149 u36 36),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5823,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3259 127),Z6854,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4676,Z7595,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5265 u84 84) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u36 36),(R Z6071 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3517,(R Z6942 u70 70),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3826,(R Z7107 u94 94),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z4929 u76 76) u84 84),(R Z7805 u116 116),Z1148⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5405 u86 86),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2984,Z6563,Z2984,Z2984⟩⟩,⟨⟨Z406,Z4130,Z7200,Z406⟩,⟨Z1334,(R Z5056 u76 76),Z1334,Z1334⟩,⟨Z2252,(R (R Z5711 u36 36) u96 96),Z2252,Z2252⟩,⟨(R u127 Z3152 127),Z6760,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4470 u96 96),(R Z7347 u94 94),(R u79 Z656 79)⟩,⟨(R Z1494 u94 94),(R Z5177 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2527 113),(R Z5851 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z6881 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4743 u76 76),Z7650,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1798,(R (R Z5295 u84 84) u106 106),Z1798,Z1798⟩,⟨(R u113 Z2744 113),Z6130,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R (R Z6979 u70 70) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3864,(R Z7126 u94 94),(R Z165 u36 36)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4947 u76 76) u86 86),Z7842,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2122,(R Z5521 u96 96),Z2122,Z2122⟩,⟨(R Z3017 u106 106),Z6671,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z471,Z4182,(R Z7238 u94 94),Z471⟩,⟨Z1377,(R Z5080 u86 86),Z1377,Z1377⟩,⟨Z2319,(R Z5740 u96 96),Z2319,Z2319⟩,⟨Z3196,Z6789,Z3196,Z3196⟩⟩,⟨⟨Z695,(R Z4548 u96 96),(R Z7412 u94 94),Z695⟩,⟨Z1512,(R (R Z5202 u84 84) u86 86),Z1512,Z1512⟩,⟨(R u49 Z2543 49),Z5947,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z6900 u70 70),Z3397,Z3397⟩⟩,⟨⟨Z935,(R (R Z4777 u84 84) u106 106),(R Z7689 u94 94),Z935⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5325 u86 86),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6203,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3637,(R Z6997 u70 70),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7030 u70 70),(R u65 Z27 65)⟩,⟨Z1023,(R Z4866 u36 36),(R Z7732 u94 94),Z1023⟩,⟨(R u38 Z1930 38),(R Z5360 u86 86),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2870,(R Z6306 u94 94),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z238 65),Z4002,Z7162,(R u65 Z238 65)⟩,⟨Z1290,(R (R Z5004 u76 76) u96 96),Z1290,Z1290⟩,⟨Z2152,Z5586,Z2152,Z2152⟩,⟨Z3087,(R Z6723 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4270 u86 86) u96 96),Z7267,(R u79 Z551 79)⟩,⟨Z1404,(R Z5128 u36 36),Z1404,Z1404⟩,⟨(R u38 Z2357 38),(R Z5778 u36 36),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),(R (R Z6836 u94 94) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4640,Z7451,(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),(R Z5245 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2610 49),(R Z6042 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z6924 u70 70),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3771,(R Z7057 u94 94),(R u1 Z44 1)⟩,⟨Z1083,(R Z4908 u76 76),Z7761,Z1083⟩,⟨Z1977,(R (R Z5381 u36 36) u86 86),Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R Z6527 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4060 u76 76) u86 86),(R Z7185 u116 116),(R u79 Z335 79)⟩,⟨Z1306,(R Z5034 u76 76),Z1306,Z1306⟩,⟨Z2224,(R Z5661 u96 96),Z2224,Z2224⟩,⟨(R Z3119 u116 116),Z6743,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z590,(R Z4332 u36 36),(R Z7304 u116 116),Z590⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z5154 u36 36),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u112 Z2496 112),Z5829,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨(R u63 Z3265 63),Z6861,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4692,(R Z7635 u94 94),(R u15 Z766 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5270 u36 36) u84 84) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2700,(R Z6083 u70 70),Z2700,Z2700⟩,⟨Z3531,(R Z6959 u70 70),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3842,Z7112,(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),(R (R Z4934 u76 76) u84 84),Z7810,(R u88 Z1156 88)⟩,⟨(R u40 Z2040 40),(R Z5410 u86 86),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2992,Z6579,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z426 1),Z4142,(R Z7224 u116 116),(R u1 Z426 1)⟩,⟨Z1338,(R (R Z5062 u84 84) u96 96),Z1338,Z1338⟩,⟨(R u112 Z2273 112),(R (R Z5716 u36 36) u96 96),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3163 127),Z6764,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4488 u106 106),Z7354,(R u79 Z660 79)⟩,⟨Z1499,Z5182,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z5856,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,(R Z6886 u70 70),Z3323,Z3323⟩⟩,⟨⟨Z886,(R Z4751 u84 84),Z7659,Z886⟩,⟨Z1812,(R Z5301 u84 84),Z1812,Z1812⟩,⟨(R u38 Z2767 38),Z6147,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3601,(R (R Z6983 u70 70) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z180,Z3874,Z7132,Z180⟩,⟨Z1248,(R (R Z4955 u76 76) u96 96),(R Z7846 u116 116),Z1248⟩,⟨(R Z2134 u106 106),(R Z5534 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),Z6687,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z480,(R (R Z4190 u84 84) u86 86),(R Z7243 u94 94),Z480⟩,⟨Z1387,(R Z5085 u86 86),Z1387,Z1387⟩,⟨Z2330,(R Z5745 u96 96),Z2330,Z2330⟩,⟨Z3201,(R Z6807 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z710,(R Z4560 u36 36),(R Z7431 u116 116),Z710⟩,⟨Z1516,(R (R Z5207 u84 84) u86 86),Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z5963,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z6905 u70 70),Z3418,Z3418⟩⟩,⟨⟨Z961,(R (R Z4789 u36 36) u86 86),(R Z7696 u94 94),Z961⟩,⟨(R u38 Z1874 38),(R (R Z5330 u36 36) u86 86),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2814 63),Z6225,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3644,(R (R Z7006 u70 70) u116 116),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31812 ok31812)
