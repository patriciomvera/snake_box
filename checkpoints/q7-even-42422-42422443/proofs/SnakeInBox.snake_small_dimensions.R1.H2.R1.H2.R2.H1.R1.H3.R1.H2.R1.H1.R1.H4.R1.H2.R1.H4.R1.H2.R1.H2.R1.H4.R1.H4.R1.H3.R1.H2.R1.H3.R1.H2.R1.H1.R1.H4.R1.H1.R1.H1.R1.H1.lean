import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36541 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8658034785) (lf 891787497707962376) (lf 57349)) (node (lf 1826977) (lf 94568939520044) (lf 8560118003799113007142) (lf 1826977)) (node (lf 118211393151111) (lf 9297969746852769595420) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584161895) (lf 747672311309844488) (lf 7584161895) (lf 7584161895))) (node (node (lf 4899151881) (lf 3424565) (lf 8560235080896750436360) (lf 4899151881)) (node (lf 1400875) (lf 136350381572160) (lf 8560172056890246201400) (lf 1400875)) (node (lf 50033618231379) (lf 1135001672419541036) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927727) (lf 891794096455729172) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 3440993) (lf 9932406804) (lf 7600842263877932630150)) (node (lf 133603213615283) (lf 774698306382430224) (lf 8707908145663846449220) (lf 133603213615283)) (node (lf 66526963769429) (lf 9150566944242804670516) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028069) (lf 1004410480452206634) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 31337759301653) (lf 107212047974416) (lf 1044926379994693668) (lf 31337759301653)) (node (lf 4362543129) (lf 100059853537304) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695256) (lf 1135026961187029056) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 16980599019) (lf 1044943972181205062) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204359) (lf 3318163) (lf 93467615510536) (lf 1204359)) (node (lf 2214797329) (lf 1080959579020197934) (lf 8707908129171172032550) (lf 2214797329)) (node (lf 57729259970569) (lf 981870486714122268) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 891787499385962504) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3522881) (lf 828739301008506892) (lf 11476885643)) (node (lf 8633913990596238000266) (lf 113262784577614) (lf 108864805060676) (lf 8633913990596238000266)) (node (lf 48933972369477) (lf 963865983540789294) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 93464864047140) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1319057) (lf 3260781) (lf 7305712375291212873748) (lf 1319057)) (node (lf 64325255864341) (lf 1134986279256653840) (lf 9002984000946279481426) (lf 64325255864341)) (node (lf 1794139) (lf 927841584031531062) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 909828286174543928) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 95668450738200) (lf 945857082320945188) (lf 3959660571)) (node (lf 94905178124557991190806554) (lf 6442975256) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1876163) (lf 138546787287112) (lf 1876163) (lf 1876163)) (node (lf 14020102025499227619420) (lf 990907373118521426) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 4630618117) (lf 3375385) (lf 7748461248061741924360) (lf 4630618117)) (node (lf 3557138469) (lf 1080971125167358006) (lf 8707836073776157229098) (lf 3557138469)) (node (lf 120410416439435) (lf 1080949679992864796) (lf 120410416439435) (lf 120410416439435)) (node (lf 9224444023324234301610) (lf 1004384090159480844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 3162443) (lf 97865930522636) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 138551552344148) (lf 120960372670546) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 7896026217641687826484) (lf 51132995510293) (lf 51132995510293)) (node (lf 1974505) (lf 111057050353700) (lf 1974505) (lf 1974505))) (node (node (lf 15944596496403) (lf 3375481) (lf 7305793440084505690132) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 963856087935844376) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956933029675162) (lf 1080966172667019322) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445145505848) (lf 14093639762) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10477894764999764770828) (lf 131952334995480) (lf 972885277557686308) (lf 10477894764999764770828)) (node (lf 1564847) (lf 1117005965339246616) (lf 1564847) (lf 1564847)) (node (lf 7047258149) (lf 1135020364117311566) (lf 7047258149) (lf 7047258149)) (node (lf 1153060609204256988) (lf 1099000919389798492) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 10134560903) (lf 3309861) (lf 7748515291257270468616) (lf 10134560903)) (node (lf 1035927981061849222) (lf 113260637044800) (lf 8560262125584258891826) (lf 1035927981061849222)) (node (lf 1062970471896088716) (lf 1080958476085624876) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104396091621) (lf 1044912086343999500) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3424599) (lf 8707745985290935238668) (lf 3154255887)) (node (lf 131953073684624) (lf 1135039058432458864) (lf 8560181070686570725444) (lf 131953073684624)) (node (lf 8191327264458147414166) (lf 963869282075738164) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315731) (lf 1004400584578973734) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 3539327) (lf 8117540251321749930004) (lf 85771907383428)) (node (lf 35737953558581) (lf 95661806960664) (lf 35737953558581) (lf 35737953558581)) (node (lf 105181121531399715726983196) (lf 113255335444544) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 141303956054201) (lf 1004413780731969604) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 990879889489035404) (lf 85768349704220) (lf 1044953867785797668) (lf 990879889489035404)) (node (lf 11953940565910847266882) (lf 1117024657037197336) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047274535) (lf 981902372954128470) (lf 7047274535) (lf 7047274535)) (node (lf 2056431) (lf 6567707497755597504520) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 548869) (lf 8657838145) (lf 1062924286098178056) (lf 548869)) (node (lf 1826971) (lf 810743601377476654) (lf 118758396592166) (lf 1826971)) (node (lf 963883583311200390) (lf 837755299040804892) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8121098345) (lf 801715506838388744) (lf 8121098345) (lf 8121098345))) (node (node (lf 9195012228) (lf 3522871) (lf 8707836055084459556872) (lf 9195012228)) (node (lf 90068884478223274941366282) (lf 113260637044808) (lf 8560181064089500958776) (lf 90068884478223274941366282)) (node (lf 102157552558725185994768402) (lf 1080958476085887020) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 945837291984273428) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 3539297) (lf 972858889278357524) (lf 10035172900632860393480)) (node (lf 8929043885775664726162) (lf 810727102596153360) (lf 8117540278809540624454) (lf 8929043885775664726162)) (node (lf 66526426865689) (lf 9150666023434607001652) (lf 66526426865689) (lf 66526426865689)) (node (lf 1135043461982863588) (lf 882803389875388466) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 48932092846101) (lf 963859940119330832) (lf 882798990016725028) (lf 48932092846101)) (node (lf 136901614297269) (lf 963870381587218456) (lf 136901614297269) (lf 136901614297269)) (node (lf 12987084341976450662432) (lf 1117024657037197376) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3293453) (lf 8560054936911655288840) (lf 1335435)) (node (lf 6509830161) (lf 107214463893556) (lf 8707691958588081111082) (lf 6509830161)) (node (lf 12101532535098123517960) (lf 1134992876326420508) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7449960523) (lf 945830694914506760) (lf 7449960523) (lf 7449960523))) (node (node (lf 1155085) (lf 3227973) (lf 972854491231846412) (lf 1155085)) (node (lf 59926403964965) (lf 1135020366734786638) (lf 120959433146436) (lf 59926403964965)) (node (lf 64327672045651) (lf 927837185985019950) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200706664) (lf 105015708942372) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3422740499) (lf 3375473) (lf 7231952420594004721684) (lf 3422740499)) (node (lf 101716973740181) (lf 1134986279256752144) (lf 9003074072938827055186) (lf 101716973740181)) (node (lf 50033349713947) (lf 927841585239539766) (lf 50033349713947) (lf 50033349713947)) (node (lf 16577880279) (lf 1004421476508172344) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 102265520603160) (lf 1062950674377408548) (lf 10537361547)) (node (lf 138001260044443) (lf 113254932742168) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 1135024762163740744) (lf 1892547) (lf 1892547)) (node (lf 139105067245805) (lf 1062972121699680338) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 8707691939896383438856) (lf 9463472261)) (node (lf 1368103) (lf 102265520717882) (lf 7969822200036403380274) (lf 1368103)) (node (lf 1941707) (lf 810742495222071340) (lf 1941707) (lf 1941707)) (node (lf 68727060930605) (lf 1004393985764278284) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940485) (lf 3293515) (lf 8707691942095406694412) (lf 9731940485)) (node (lf 16040452267) (lf 1117010366271782998) (lf 127557845188696) (lf 16040452267)) (node (lf 1761367) (lf 837768493180338228) (lf 1761367) (lf 1761367)) (node (lf 7852679251) (lf 118753631862820) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004497941) (lf 3539321) (lf 8560172037099036901396) (lf 29139004497941)) (node (lf 101717107957911) (lf 1134992876326060056) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 1080966172667084858) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775554745) (lf 14967046232) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10478164980977407000588) (lf 774708756574732316) (lf 1098986069003108388) (lf 10478164980977407000588)) (node (lf 1441222253865320480) (lf 6443139096) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852564549) (lf 1117010363385823316) (lf 7852564549) (lf 7852564549)) (node (lf 1056863) (lf 1099008066416705644) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 8707745983091911983112) (lf 13355835527)) (node (lf 7046750245) (lf 5637693504) (lf 108863999754296) (lf 7046750245)) (node (lf 13893198023) (lf 94563637723180) (lf 13893198023) (lf 13893198023)) (node (lf 16175177901) (lf 122605478903828) (lf 16175177901) (lf 16175177901))) (node (node (lf 3154239495) (lf 3359067) (lf 7969939272735994298380) (lf 3154239495)) (node (lf 1466419) (lf 79169132363792) (lf 9002920942854914785348) (lf 1466419)) (node (lf 1777753) (lf 1116991671688036404) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 882796792805621798) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 98966516703364) (lf 13086752803) (lf 8560280123490093989908) (lf 98966516703364)) (node (lf 4362543159) (lf 95663954444312) (lf 4362543159) (lf 4362543159)) (node (lf 14832853149) (lf 1135020364117164096) (lf 14832853149) (lf 14832853149)) (node (lf 9445854497302812229816) (lf 1004421477313478724) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 778273) (lf 783720904101576748) (lf 1062970465587003428) (lf 778273)) (node (lf 11953940565910645915652) (lf 774704902646890524) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1080983764853325914) (lf 16040927463) (lf 16040927463)) (node (lf 2023647) (lf 7748299118475156291592) (lf 2023647) (lf 2023647))))) (node (node (node (node (lf 286739) (lf 141304157634800) (lf 91268592222216) (lf 286739)) (node (lf 1564815) (lf 107214061174830) (lf 134151559610406) (lf 1564815)) (node (lf 48933166964805) (lf 981870486714056732) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803303) (lf 1004403881100640264) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2885787659) (lf 3506491) (lf 8707908112678497615880) (lf 2885787659)) (node (lf 129204361732267) (lf 117658683621448) (lf 7969939296925250109496) (lf 129204361732267)) (node (lf 133605361377491) (lf 810743595270570030) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 1004423673115541524) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971768328) (lf 3309923) (lf 1098959680723779604) (lf 1224996691971768328)) (node (lf 31339638579237) (lf 837748700360425488) (lf 8707908146763358076998) (lf 31339638579237)) (node (lf 66526426767385) (lf 100060390490166) (lf 66526426767385) (lf 66526426767385)) (node (lf 1135041812513980596) (lf 1004421476105519154) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 84628054144109948558278664) (lf 107212048171024) (lf 1044928579017981988) (lf 84628054144109948558278664)) (node (lf 16644513974) (lf 1135007169977434136) (lf 16644513974) (lf 16644513974)) (node (lf 876647) (lf 113256140750920) (lf 876647) (lf 876647)) (node (lf 9298289549712696230074) (lf 1004421477716131914) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 7158066364012550996100) (lf 3440913) (lf 7305712368694143107080) (lf 7158066364012550996100)) (node (lf 1335331) (lf 1135006070465912884) (lf 120957688315946) (lf 1335331)) (node (lf 12175256455500754599946) (lf 981870486714220572) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846266603) (lf 990866691188293640) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652990688889487364) (lf 3162439) (lf 91268860657676) (lf 9887652990688889487364)) (node (lf 15906218155) (lf 6443139107) (lf 118760544075846) (lf 15906218155)) (node (lf 64327135158293) (lf 95663954755630) (lf 64327135158293) (lf 64327135158293)) (node (lf 16175194345) (lf 778276) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013707411) (lf 3482023) (lf 107762072190996) (lf 12013707411)) (node (lf 101167217918100) (lf 1134986279256850448) (lf 9003056061838852423768) (lf 101167217918100)) (node (lf 138003542139091) (lf 1116992771199762486) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 1098979471933562936) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 113260637044760) (lf 14093533220) (lf 14698111123)) (node (lf 1126004372998013082) (lf 6443040792) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 138546787385416) (lf 1925283) (lf 1925283)) (node (lf 141304224719069) (lf 1004423677678944344) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13221601413) (lf 3522845) (lf 111059801817096) (lf 13221601413)) (node (lf 6912663591) (lf 107214866645050) (lf 120958225186866) (lf 6912663591)) (node (lf 1810629) (lf 810742497369554988) (lf 1810629) (lf 1810629)) (node (lf 13429788193594314407980) (lf 14966423564) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 95118293049477) (lf 3490127) (lf 120955675049996) (lf 95118293049477)) (node (lf 131403384971431) (lf 119859854442586) (lf 129757136912476) (lf 131403384971431)) (node (lf 103367511432038939215052822) (lf 963869282075672628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8255332403) (lf 127556167467044) (lf 8255332403) (lf 8255332403))) (node (node (lf 46732801187861) (lf 3391869) (lf 8560181044298291658772) (lf 46732801187861)) (node (lf 100617327796375) (lf 94562832187416) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398294557) (lf 1080966172667281466) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956283625) (lf 15570821224) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521223348365) (lf 89620667170844) (lf 1098987168514752548) (lf 88521223348365)) (node (lf 614467) (lf 117654187327512) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1117012562409111636) (lf 16443580645) (lf 16443580645)) (node (lf 909407) (lf 6789032397843495747592) (lf 909407) (lf 909407)))) (node (node (node (lf 7305658333200028598407) (lf 3359023) (lf 8560181037701221892104) (lf 7305658333200028598407)) (node (lf 3825508361) (lf 119857706909760) (lf 120958627840056) (lf 3825508361)) (node (lf 16040714383) (lf 1116987273641525292) (lf 16040714383) (lf 16040714383)) (node (lf 16980484269) (lf 801722103908155412) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956871) (lf 3178845) (lf 8560262104693537964044) (lf 9731956871)) (node (lf 32439284424723) (lf 1116971880478343184) (lf 8707809066472044118084) (lf 32439284424723)) (node (lf 48934106603545) (lf 963869282075836468) (lf 48934106603545) (lf 48934106603545)) (node (lf 68727329300533) (lf 1004418176765280294) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838659603) (lf 734172510832263184) (lf 765703198936973348) (lf 5838659603)) (node (lf 8120639543) (lf 98960341893144) (lf 8120639543) (lf 8120639543)) (node (lf 794719) (lf 131948912214080) (lf 794719) (lf 794719)) (node (lf 2056315) (lf 1098986069003329604) (lf 2056315) (lf 2056315))) (node (node (lf 188431) (lf 94568939257900) (lf 1099008059235991588) (lf 188431)) (node (lf 47834058006599) (lf 783712101364776988) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911047) (lf 1135039055815114848) (lf 16040911047) (lf 16040911047)) (node (lf 1827007) (lf 8707529810309797806088) (lf 1827007) (lf 1827007))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 7969741112153366380552) (lf 1204357)) (node (lf 2214830105) (lf 107214061338670) (lf 8560235097389424853030) (lf 2214830105)) (node (lf 48933166964745) (lf 1134992876326354972) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582820) (lf 14966390792) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10403029131) (lf 3408193) (lf 7231790286609372577804) (lf 10403029131)) (node (lf 129204361715851) (lf 13087014984) (lf 8560262128882793775160) (lf 129204361715851)) (node (lf 1089988771729391762) (lf 837765193034842158) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1974385) (lf 1099000914557960212) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 3309929) (lf 8560036929110215540756) (lf 9731940489)) (node (lf 64324987412517) (lf 1116971880478670864) (lf 9002983996548232970314) (lf 64324987412517)) (node (lf 16644776150) (lf 100062001102902) (lf 16644776150) (lf 16644776150)) (node (lf 8121147447) (lf 14966784056) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107194376) (lf 89620666875928) (lf 1044932977064558628) (lf 84628054252200188107194376)) (node (lf 67623924949035) (lf 4832362520) (lf 67623924949035) (lf 67623924949035)) (node (lf 106994141370981130044981282) (lf 119852807913544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926889492573) (lf 1098989367538212938) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 2483101701) (lf 3178773) (lf 9002812823478508863496) (lf 2483101701)) (node (lf 417827) (lf 107214598209590) (lf 8560172049193664806954) (lf 417827)) (node (lf 14698537163) (lf 1134992876326518812) (lf 14698537163) (lf 14698537163)) (node (lf 16040943787) (lf 1062972116733624328) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720907) (lf 3293511) (lf 7231889365801174908940) (lf 86321394720907)) (node (lf 25841409253391) (lf 131952334995540) (lf 118760812511306) (lf 25841409253391)) (node (lf 64327403610181) (lf 1135002771931267118) (lf 64327403610181) (lf 64327403610181)) (node (lf 17248952557) (lf 122608700391460) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013756563) (lf 3277173) (lf 120956211920916) (lf 12013756563)) (node (lf 134152768102548) (lf 85766202163224) (lf 134152768102548) (lf 134152768102548)) (node (lf 138003407855771) (lf 102259413745722) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528305946681) (lf 13288333382) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8043618171440365453450) (lf 117658683621400) (lf 15838576676) (lf 8043618171440365453450)) (node (lf 516151) (lf 113255335444504) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 963883576398102606) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1153060609606975724) (lf 1098997064119607384) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 2617319431) (lf 3522847) (lf 127552476479496) (lf 2617319431)) (node (lf 127005875298439) (lf 1080966176089964602) (lf 7969876243231931924530) (lf 127005875298439)) (node (lf 1810573) (lf 927836086473326636) (lf 1810573) (lf 1810573)) (node (lf 16175177963) (lf 945832893937762316) (lf 16175177963) (lf 16175177963))) (node (node (lf 6346382602072256233604) (lf 3293523) (lf 7305793435686459179020) (lf 6346382602072256233604)) (node (lf 16174669969) (lf 131954482479200) (lf 134156257230956) (lf 16174669969)) (node (lf 135804250415303) (lf 1116991671687970868) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443662547) (lf 129757338239012) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 8117513229723985657876) (lf 83418980840616371454885892)) (node (lf 9076653869361651925142) (lf 94564442800152) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 6443040832) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 16376389748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117288054694580748428) (lf 89620667334684) (lf 990907372917112868) (lf 8117288054694580748428)) (node (lf 1663171) (lf 119853210615832) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 138546787385428) (lf 16443547845) (lf 16443547845)) (node (lf 2105583) (lf 7969624018563054534664) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1140924421) (lf 3522863) (lf 8560199052099731406856) (lf 1140924421)) (node (lf 1333096278577676296) (lf 6442999872) (lf 7305793459875714990136) (lf 1333096278577676296)) (node (lf 16174932113) (lf 981879282807242796) (lf 16174932113) (lf 16174932113)) (node (lf 7584211047) (lf 9932890132) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706443) (lf 3342685) (lf 8707854071681992327180) (lf 13892706443)) (node (lf 102816619602099) (lf 702640713149677584) (lf 8707836088069808390212) (lf 102816619602099)) (node (lf 66526426882121) (lf 1116991671688134708) (lf 66526426882121) (lf 66526426882121)) (node (lf 112434528969722038816768052) (lf 1062940778773078054) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159239) (lf 837759150552727568) (lf 882796790993436708) (lf 12282159239)) (node (lf 66524816023605) (lf 98962489376792) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 1080981565829988416) (lf 1827035) (lf 1827035)) (node (lf 8389615675) (lf 945864779774967878) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614215221262) (lf 927836092177694764) (lf 97867675353126) (lf 86441664369572614215221262)) (node (lf 98531217785703672605851654) (lf 810733700471226396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 1004384089891045384) (lf 15503777959) (lf 15503777959)) (node (lf 8658067569) (lf 801715503818375176) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 90117) (lf 8658034753) (lf 972852292208590856) (lf 90117)) (node (lf 1269911) (lf 107213927219244) (lf 8707691956389057855526) (lf 1269911)) (node (lf 127007486173319) (lf 819740898383806492) (lf 127007486173319) (lf 127007486173319)) (node (lf 66527500755017) (lf 1004393985495842824) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 79174032212100) (lf 3359031) (lf 9002956938666584981512) (lf 79174032212100)) (node (lf 32438747504683) (lf 136352529055808) (lf 8707746009480191049784) (lf 32438747504683)) (node (lf 50033618214931) (lf 963864884700430380) (lf 50033618214931) (lf 50033618214931)) (node (lf 7449731119) (lf 1004411578487455764) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3473761) (lf 882786895388770324) (lf 1187857)) (node (lf 102816619585683) (lf 774698307187736592) (lf 9003056050843736145988) (lf 102816619585683)) (node (lf 53332287332377) (lf 1080962874132398132) (lf 53332287332377) (lf 53332287332377)) (node (lf 139104933028021) (lf 1062972119015325738) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 48929945346069) (lf 927831143100301328) (lf 1062940778772611108) (lf 48929945346069)) (node (lf 8120705081) (lf 100060390408216) (lf 8120705081) (lf 8120705081)) (node (lf 12986944728738600517664) (lf 131948912312384) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 16980599003) (lf 1062958370959122502) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1335431) (lf 3326211) (lf 7231889363602151653384) (lf 1335431)) (node (lf 4362346521) (lf 1135002774548742190) (lf 97867943788586) (lf 4362346521)) (node (lf 57730333745161) (lf 85768350007324) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449976939) (lf 1004411577682149384) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624369291) (lf 3547567) (lf 9395535884) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 113260637192270) (lf 111063828348996) (lf 8633913991695749628042)) (node (lf 64327403610195) (lf 981880382318706734) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657386792662171752) (lf 122606955348004) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 3309933) (lf 7969795161945964691476) (lf 1204243)) (node (lf 64324987297813) (lf 927820694518611984) (lf 8560280157574954451026) (lf 64324987297813)) (node (lf 51133398278219) (lf 100061195862070) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 1004413779926663224) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 107214061027352) (lf 972878680487821348) (lf 6107144219)) (node (lf 102816351084699) (lf 131948912050200) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 981902372551442504) (lf 1876131) (lf 1876131)) (node (lf 14020102025499227553884) (lf 1004423677276291154) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 2483200005) (lf 3424537) (lf 7969822176946659196936) (lf 2483200005)) (node (lf 6778363941) (lf 1135007172595253302) (lf 8707854088174666743850) (lf 6778363941)) (node (lf 8634058124478159274122) (lf 1134992876326617116) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1941613) (lf 105012755988492) (lf 1941613) (lf 1941613))) (node (node (lf 11610988683) (lf 3195211) (lf 101164465455116) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 117658683703382) (lf 127557442535506) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 819754094670823476) (lf 64327672045589) (lf 64327672045589)) (node (lf 2105585) (lf 122609103093796) (lf 2105585) (lf 2105585))) (node (node (lf 29139004465171) (lf 3424633) (lf 7748515297854340235284) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 85768349646872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 927843783054786618) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955257345633878072) (lf 14966997074) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85837127537679366701088780) (lf 131954482479128) (lf 990899676335603748) (lf 85837127537679366701088780)) (node (lf 1441187619047669792) (lf 1135020364117164056) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7852630117) (lf 981902372551442516) (lf 7852630117) (lf 7852630117)) (node (lf 1056891) (lf 1062977062656868447) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 7969876220142187741192) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 113262784528448) (lf 9002983983354093436978) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1116987273641459756) (lf 1695823) (lf 1695823)) (node (lf 16175177957) (lf 1062926485121916940) (lf 16175177957) (lf 16175177957))) (node (node (lf 5301739535) (lf 3178841) (lf 9002893890470824935436) (lf 5301739535)) (node (lf 131953073684624) (lf 702640708586242064) (lf 8707755023276515573828) (lf 131953073684624)) (node (lf 9076798002144061571222) (lf 981883680853655604) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315699) (lf 1004403883113906214) (lf 16846315699) (lf 16846315699))) (node (node (lf 98966516703378) (lf 89619861889040) (lf 8560262109091584475156) (lf 98966516703378)) (node (lf 3825655861) (lf 95662343831576) (lf 3825655861) (lf 3825655861)) (node (lf 12839492374438441861148) (lf 113256140750912) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 136904835801273) (lf 945863680263340100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 270363) (lf 89620667432988) (lf 1062968266563715108) (lf 270363)) (node (lf 11953868501719538221060) (lf 1135039055815114776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7986798663) (lf 1080981565830070358) (lf 7986798663) (lf 7986798663)) (node (lf 2056415) (lf 81372987424776) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 90119) (lf 17249050873) (lf 1098953083654012936) (lf 90119)) (node (lf 1237135) (lf 819750800632234030) (lf 120957419880486) (lf 1237135)) (node (lf 1035941177349128326) (lf 85766739329052) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584161865) (lf 1004400582565707784) (lf 7584161865) (lf 7584161865))) (node (node (lf 9664798854) (lf 3359035) (lf 9002983960264349253640) (lf 9664798854)) (node (lf 90068884532266470469812234) (lf 113262784528456) (lf 7748542339243313807416) (lf 90068884532266470469812234)) (node (lf 102158438002440724053245970) (lf 1116987273641721900) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 1004418175557320724) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224988445433233416) (lf 3162467) (lf 990873288056274964) (lf 1224988445433233416)) (node (lf 8929061900174174208146) (lf 810727103401459728) (lf 8560262136579375169606) (lf 8929061900174174208146)) (node (lf 66526963769417) (lf 9298276004821570879540) (lf 66526963769417) (lf 66526963769417)) (node (lf 9298276040563618513076) (lf 1004410480989077554) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 48930482233353) (lf 981874338628845584) (lf 891806189405683748) (lf 48930482233353)) (node (lf 12416630964) (lf 100062001020952) (lf 12416630964) (lf 12416630964)) (node (lf 843877) (lf 1135039055815114816) (lf 843877) (lf 843877)) (node (lf 16846250203) (lf 945866978798223434) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1597579) (lf 3326221) (lf 8707628889501600137224) (lf 1597579)) (node (lf 6510092321) (lf 963877534721294388) (lf 107763548586026) (lf 6510092321)) (node (lf 1663051) (lf 927827290783072284) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1004418174752014344) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559947) (lf 3260741) (lf 990868890009763852) (lf 15944059559947)) (node (lf 59926403964941) (lf 117660831105108) (lf 127556503011396) (lf 59926403964941)) (node (lf 51132995624981) (lf 95663149350958) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 101161445556260) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570453523) (lf 3408241) (lf 7748461254658811691028) (lf 5570453523)) (node (lf 134702591025331) (lf 981863890047156240) (lf 8560280160873489334360) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 9150512902146787754038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 1004423675531460664) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 10939269144) (lf 13153894436) (lf 12550643867)) (node (lf 855786745484361882) (lf 5637734424) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 119853210615880) (lf 1892515) (lf 1892515)) (node (lf 139105067245789) (lf 1098993765584724050) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 9002839845076273135624) (lf 10000343173)) (node (lf 3691372583) (lf 107214866546746) (lf 107764085456946) (lf 3691372583)) (node (lf 1663117) (lf 810742495758942252) (lf 1663117) (lf 1663117)) (node (lf 13429788193594314408036) (lf 1004400582834143244) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 95118293082253) (lf 3342667) (lf 107761535320076) (lf 95118293082253)) (node (lf 11745419407) (lf 1117010368419266646) (lf 129756868477016) (lf 11745419407)) (node (lf 48934106587207) (lf 98960878862388) (lf 48934106587207) (lf 48934106587207)) (node (lf 7852679219) (lf 122610042732580) (lf 7852679219) (lf 7852679219))) (node (node (lf 46731190542357) (lf 3187075) (lf 8707745989688981749780) (lf 46731190542357)) (node (lf 135802102669491) (lf 810742494416699416) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057755) (lf 963872580610719802) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456473) (lf 14764728412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10478164982626875768844) (lf 783715955829489692) (lf 972886377069330468) (lf 10478164982626875768844)) (node (lf 1597507) (lf 131948912214040) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 1135024762163740756) (lf 7852564517) (lf 7852564517)) (node (lf 1007727) (lf 630578717038575624) (lf 1007727) (lf 1007727)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 9002893888271801679880) (lf 11208417415)) (node (lf 3825524745) (lf 13086916672) (lf 111063023042616) (lf 3825524745)) (node (lf 16040714443) (lf 981879282807144492) (lf 16040714443) (lf 16040714443)) (node (lf 16980484325) (lf 747678908379611156) (lf 16980484325) (lf 16980484325))) (node (node (lf 5301723143) (lf 3391835) (lf 8117513225325939146764) (lf 5301723143)) (node (lf 32439284441139) (lf 79169669234704) (lf 7969939303522319876164) (lf 32439284441139)) (node (lf 53332287348821) (lf 1135006070465953844) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 1004410480183771174) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1237015) (lf 10939293760) (lf 9003001981259928535060) (lf 1237015)) (node (lf 35737953558553) (lf 1080959575597105176) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103053766813) (lf 117653516222528) (lf 139103053766813) (lf 139103053766813)) (node (lf 9187586568371679461560) (lf 990899676537126980) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 221207) (lf 810742501865848876) (lf 1098999263142838308) (lf 221207)) (node (lf 15369543813) (lf 774704903452196892) (lf 15369543813) (lf 15369543813)) (node (lf 16577798375) (lf 1117012562409160794) (lf 16577798375) (lf 16577798375)) (node (lf 2023615) (lf 7969660047360073564168) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 7231871349203642138632) (lf 77978150488493595035746308)) (node (lf 1826959) (lf 107214061240366) (lf 7748515307749944885286) (lf 1826959)) (node (lf 57729259987013) (lf 85768349941788) (lf 57729259987013) (lf 57729259987013)) (node (lf 136905372803301) (lf 9127321608) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5033271307) (lf 3522875) (lf 9003056017858387312648) (lf 5033271307)) (node (lf 102815948431499) (lf 117660831105096) (lf 8117513249515194957880) (lf 102815948431499)) (node (lf 120410953375891) (lf 810743596881182766) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 1044916484390510612) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956877) (lf 3342691) (lf 91269397528596) (lf 9731956877)) (node (lf 31339638579221) (lf 79169669562384) (lf 9003056051943247773766) (lf 31339638579221)) (node (lf 103972048137830297584173128) (lf 927841584031465526) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1135043461982748852) (lf 1062972119552196658) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 84628054252200188107210772) (lf 1080953530431176720) (lf 11945787428) (lf 84628054252200188107210772)) (node (lf 16644513972) (lf 102259413696536) (lf 16644513972) (lf 16644513972)) (node (lf 942187) (lf 1080977167783411784) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 990902975072010314) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1089541) (lf 3457297) (lf 7969795155348894924808) (lf 1089541)) (node (lf 303139) (lf 837769597188259894) (lf 127554758180906) (lf 303139)) (node (lf 12175328513094792527882) (lf 85768350105628) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726091) (lf 1044940126038065160) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887652997286160605194) (lf 3211591) (lf 8560036924712169029644) (lf 9887652997286160605194)) (node (lf 15906218125) (lf 10939531348) (lf 120959567364166) (lf 15906218125)) (node (lf 51133264076869) (lf 1080959575597416494) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974511) (lf 1826852) (lf 1974511) (lf 1974511))) (node (node (lf 14161191059) (lf 3506545) (lf 108861583835156) (lf 14161191059)) (node (lf 134152768102578) (lf 774704900767711256) (lf 9003074076237361938520) (lf 134152768102578)) (node (lf 138003542139035) (lf 1135007169977679926) (lf 138003542139035) (lf 138003542139035)) (node (lf 2039929) (lf 13154902084) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 113262784528408) (lf 14496235556) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 131948912115736) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 1117024657037197384) (lf 1990851) (lf 1990851)) (node (lf 141304224653533) (lf 1044953867785855064) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 13221666949) (lf 3359007) (lf 115457848393736) (lf 13221666949)) (node (lf 100617059360903) (lf 981886984287633466) (lf 127555295051826) (lf 100617059360903)) (node (lf 1941701) (lf 819749694476828716) (lf 1941701) (lf 1941701)) (node (lf 13429788191944845590572) (lf 882782499154460684) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10537246853) (lf 3162451) (lf 127552744914956) (lf 10537246853)) (node (lf 8781505959233624260750) (lf 1135026963804553306) (lf 134155183489116) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 981883680853590068) (lf 119311441748167) (lf 119311441748167)) (node (lf 7718199347) (lf 127550328922148) (lf 7718199347) (lf 7718199347))) (node (node (lf 83417800140907063963435012) (lf 3416479) (lf 9002902902068126203924) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 927836086473162776) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 113254932742208) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283609) (lf 15571083368) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 121506840682645) (lf 107212853215260) (lf 972888576092618788) (lf 121506840682645)) (node (lf 680003) (lf 1080981565829988376) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1135026961187029076) (lf 15638241477) (lf 15638241477)) (node (lf 115457138689183988937637950) (lf 76974940848136) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 1122313) (lf 3440943) (lf 8707754990291166740488) (lf 1122313)) (node (lf 7046897701) (lf 119859854393408) (lf 127555697705016) (lf 7046897701)) (node (lf 8781650092016033906830) (lf 1135001672419442732) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368016167084) (lf 1004400583371014164) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 11745239183) (lf 3244381) (lf 8707836057283482812428) (lf 11745239183)) (node (lf 63225878470707) (lf 702640711002193936) (lf 9002956971651933814852) (lf 63225878470707)) (node (lf 53332287348809) (lf 981883680853753908) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727329169461) (lf 972868785353195558) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 878287698908119056) (lf 801731996492808228) (lf 5838921751)) (node (lf 66524279136281) (lf 98960878764056) (lf 66524279136281) (lf 66524279136281)) (node (lf 778331) (lf 136347495596096) (lf 778331) (lf 778331)) (node (lf 8389615731) (lf 1099000917779185732) (lf 8389615731) (lf 8389615731))) (node (node (lf 516119) (lf 107213926957100) (lf 93469628776486) (lf 516119)) (node (lf 47834057990151) (lf 6715425576528734748700) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911015) (lf 630578720997998600) (lf 16040911015) (lf 16040911015)) (node (lf 9445859000902036996286) (lf 9002677715489687502856) (lf 9445859000902036996286) (lf 9445859000902036996286))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 8117315064743311228936) (lf 1335429)) (node (lf 2214830097) (lf 981880387217866798) (lf 9002956955159259398182) (lf 2214830097)) (node (lf 57729259986953) (lf 927827290380369948) (lf 57729259986953) (lf 57729259986953)) (node (lf 136355080093924) (lf 882780300131205128) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11476770955) (lf 3440961) (lf 7748299120674179547148) (lf 11476770955)) (node (lf 6862972516324592599178) (lf 131954482479176) (lf 8560280143281303289912) (lf 6862972516324592599178)) (node (lf 1089990970752647314) (lf 95662343979054) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129856946281) (lf 91265840758820) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715085) (lf 3506539) (lf 9002758786880050085908) (lf 10805715085)) (node (lf 64324987412501) (lf 79170474934288) (lf 8560280153176907939914) (lf 64324987412501)) (node (lf 16644776150) (lf 1080963973643763766) (lf 16644776150) (lf 16644776150)) (node (lf 7986896951) (lf 882806688410271800) (lf 7986896951) (lf 7986896951))) (node (node (lf 1269787) (lf 107212852920344) (lf 12348489764) (lf 1269787)) (node (lf 11585104751532957909034) (lf 113254932676632) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 6443139144) (lf 1892581) (lf 1892581)) (node (lf 68727329366109) (lf 1099000918181838922) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 101164197019656) (lf 4630585349)) (node (lf 1368227) (lf 981884785264377910) (lf 8707746001783609655338) (lf 1368227)) (node (lf 15772377291) (lf 963856088607408156) (lf 15772377291) (lf 15772377291)) (node (lf 16846250187) (lf 1098953083654496264) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743115) (lf 3424585) (lf 7305676342096147333132) (lf 95117487743115)) (node (lf 61026049810471) (lf 131954482479188) (lf 127556905664586) (lf 61026049810471)) (node (lf 48933972254741) (lf 819754092523339828) (lf 48933972254741) (lf 48933972254741)) (node (lf 1974509) (lf 108864469516324) (lf 1974509) (lf 1974509))) (node (node (lf 14161240211) (lf 3309941) (lf 127553281785876) (lf 14161240211)) (node (lf 1499191) (lf 85766739034136) (lf 1499191) (lf 1499191)) (node (lf 138003407790235) (lf 102260219052090) (lf 138003407790235) (lf 138003407790235)) (node (lf 66527500640313) (lf 14966898758) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1286173) (lf 117660831105048) (lf 16375513124) (lf 1286173)) (node (lf 516143) (lf 981897974504865816) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 981897974907617358) (lf 7315726437) (lf 7315726437)) (node (lf 1153060609606975708) (lf 1099000919121363032) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764803079) (lf 3178789) (lf 129751499767816) (lf 4764803079)) (node (lf 819750800901554310) (lf 1135009371618508858) (lf 7969885250431186681906) (lf 819750800901554310)) (node (lf 1941645) (lf 94563637657644) (lf 1941645) (lf 1941645)) (node (lf 16980484331) (lf 1004418175020449804) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 3424597) (lf 7748515293456293724172) (lf 1171471)) (node (lf 16174653585) (lf 136350381572192) (lf 7453376426261984362564) (lf 16174653585)) (node (lf 119311441649815) (lf 1135006070465888308) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662515) (lf 134148203995172) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 3359103) (lf 8560235087493820203028) (lf 99516339626131)) (node (lf 9076653869361651826838) (lf 1080958476085461016) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 131948912115776) (lf 68725718556701) (lf 68725718556701)) (node (lf 136905641107641) (lf 891820484734795844) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 990879889489084564) (lf 107212853379100) (lf 1044950569250865188) (lf 990879889489084564)) (node (lf 1728707) (lf 131948912312344) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 1117024657037197396) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 2105567) (lf 8559919828922833928200) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1677860873) (lf 3162419) (lf 8707773004689676255240) (lf 1677860873)) (node (lf 1333122668064718884) (lf 13087014976) (lf 7748515317645549535288) (lf 1333122668064718884)) (node (lf 1974417) (lf 94564443127852) (lf 1974417) (lf 1974417)) (node (lf 7584211023) (lf 14966489108) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3318163) (lf 9003001976861882023948) (lf 11745222791)) (node (lf 100617462112403) (lf 6641602564839673528336) (lf 9002983993249698086980) (lf 100617462112403)) (node (lf 48934106505241) (lf 1135006070466052148) (lf 48934106505241) (lf 48934106505241)) (node (lf 139104933028083) (lf 1062972118746890278) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 89619861864464) (lf 891803990382395428) (lf 14429642887)) (node (lf 3825639449) (lf 1080962874132037656) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 1117010363385823296) (lf 1827031) (lf 1827031)) (node (lf 8255266907) (lf 972886377539240006) (lf 8255266907) (lf 8255266907))) (node (node (lf 1319067) (lf 107213927120940) (lf 101166210285606) (lf 1319067)) (node (lf 98531217821732469624815622) (lf 810733701276532764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266164902) (lf 105012487553032) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 8658067553) (lf 828737101985251336) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 155653) (lf 8657969249) (lf 990866690986508296) (lf 155653)) (node (lf 1269903) (lf 1080958479508570156) (lf 107763280150566) (lf 1269903)) (node (lf 127008023044231) (lf 819740899725983772) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584161893) (lf 765686709819359240) (lf 7584161893) (lf 7584161893))) (node (node (lf 79174032212100) (lf 3424567) (lf 8117540244724680163336) (lf 79174032212100)) (node (lf 32438747488267) (lf 138549404860480) (lf 9002893914660080746552) (lf 32438747488267)) (node (lf 63227757748243) (lf 981879283209945132) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194347) (lf 909808494965243924) (lf 16175194347) (lf 16175194347))) (node (node (lf 9346855575561) (lf 3490145) (lf 891794094777729044) (lf 9346855575561)) (node (lf 6863008549520194945170) (lf 6715425569931664982032) (lf 9003074065242245660740) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 1116991671688233012) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905641205941) (lf 1098971775352168490) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 31337759285257) (lf 89619862028304) (lf 828755793682972708) (lf 31337759285257)) (node (lf 66524816023577) (lf 927841584031383576) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095537184) (lf 136347495694400) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980598971) (lf 1062972120894373958) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597575) (lf 3178765) (lf 7305676339897124077576) (lf 1597575)) (node (lf 6509830169) (lf 837768497676632116) (lf 101166478721066) (lf 6509830169)) (node (lf 12101532526851584983048) (lf 1080949679992668188) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7315742795) (lf 909801897895477256) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 3178821) (lf 882782497342259212) (lf 13624500363)) (node (lf 1417261) (lf 113262784675918) (lf 115461874925636) (lf 1417261)) (node (lf 48933972369429) (lf 95663954591790) (lf 48933972369429) (lf 48933972369429)) (node (lf 1657395039200723052) (lf 105015306240036) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422724115) (lf 3342701) (lf 8560090972305744085012) (lf 3422724115)) (node (lf 11363716797751741530132) (lf 981863889644453904) (lf 9003002015344788996178) (lf 11363716797751741530132)) (node (lf 67626206978123) (lf 963870381587365942) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130775) (lf 1004418177973239864) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 107214463729688) (lf 990893079265738788) (lf 6107389979)) (node (lf 138001260109995) (lf 136347495432216) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 117654187327560) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 1044950569250971730) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 4630683653) (lf 3473689) (lf 8117396129536604045320) (lf 4630683653)) (node (lf 3557072901) (lf 102265520652346) (lf 8707908131370195288106) (lf 3557072901)) (node (lf 1663173) (lf 9150666010240467468316) (lf 1663173) (lf 1663173)) (node (lf 68727060930667) (lf 76972189581324) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 86321394720901) (lf 3244363) (lf 7305739392490930634764) (lf 86321394720901)) (node (lf 11745452199) (lf 117660831187030) (lf 134154512400466) (lf 11745452199)) (node (lf 64327135043605) (lf 8855256909476329340980) (lf 64327135043605) (lf 64327135043605)) (node (lf 1990771) (lf 115455096930340) (lf 1990771) (lf 1990771))) (node (node (lf 46731190509587) (lf 3449251) (lf 7969876226739257507860) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 1080949679992307736) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 102260219117626) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 14497079384) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10478164982626875818004) (lf 136350381572120) (lf 1044942872669356068) (lf 10478164982626875818004)) (node (lf 1441222253865320504) (lf 117653516222488) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7315693637) (lf 117654187327572) (lf 7315693637) (lf 7315693637)) (node (lf 1056887) (lf 1099005860212703327) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 8117450172732132589576) (lf 13355786375)) (node (lf 3825524773) (lf 5637668899) (lf 9003056040948131495986) (lf 3825524773)) (node (lf 12322920488879339945998) (lf 1135001672419377196) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980517101) (lf 1098955282677751820) (lf 16980517101) (lf 16980517101))) (node (node (lf 3154239499) (lf 3211609) (lf 8560181039900245147660) (lf 3154239499)) (node (lf 16107552912) (lf 774698303697911824) (lf 9002902928456405270596) (lf 16107552912)) (node (lf 9076798002144061472918) (lf 98962489540660) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16309182643) (lf 12819152934) (lf 16309182643) (lf 16309182643))) (node (node (lf 98966046916740) (lf 89620667195420) (lf 8707836061681529323540) (lf 98966046916740)) (node (lf 31339772813337) (lf 927837185984806936) (lf 31339772813337) (lf 31339772813337)) (node (lf 12839492372788973043740) (lf 1080977167783411776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445854497302812360920) (lf 1004418178778546244) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270359) (lf 1080953531236483100) (lf 1098997064119549988) (lf 270359)) (node (lf 11953940559313576148996) (lf 6641602571436743295004) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 1117010363385905238) (lf 6912794663) (lf 6912794663)) (node (lf 2056383) (lf 7231790284410349322248) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 155655) (lf 17249050865) (lf 6272640657369000624136) (lf 155655)) (node (lf 1564823) (lf 837765199141748782) (lf 127554489745446) (lf 1564823)) (node (lf 1035945575395639430) (lf 927827290380304412) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8121032777) (lf 860288693024784392) (lf 8121032777) (lf 8121032777))) (node (node (lf 9664798852) (lf 3391803) (lf 8560280116893024223240) (lf 9664798852)) (node (lf 102816082665643) (lf 10939433032) (lf 8117477220718175928376) (lf 102816082665643)) (node (lf 102158438020455122562727954) (lf 1135001672419639340) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 1004421474092253204) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971784716) (lf 3228003) (lf 1044916484390027284) (lf 1224996691971784716)) (node (lf 8929061901273685835922) (lf 810727104206766096) (lf 9002983994349209714758) (lf 8929061901273685835922)) (node (lf 53332287234073) (lf 837769591081353270) (lf 53332287234073) (lf 53332287234073)) (node (lf 1135043461982863540) (lf 909824987639660594) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 48932092846089) (lf 981891930814890000) (lf 972870983906312228) (lf 48932092846089)) (node (lf 136351858475188) (lf 1080963973643681816) (lf 136351858475188) (lf 136351858475188)) (node (lf 876645) (lf 113255335444552) (lf 876645) (lf 876645)) (node (lf 16846250171) (lf 1004418179181199434) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335443) (lf 3375377) (lf 97865662087176) (lf 1335443)) (node (lf 10805813393) (lf 107214464090164) (lf 108863060230186) (lf 10805813393)) (node (lf 58829979639883) (lf 927827291588378652) (lf 58829979639883) (lf 58829979639883)) (node (lf 109412288176133265261412394) (lf 972852292678778888) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 24740957921293) (lf 3293509) (lf 1044912086343516172) (lf 24740957921293)) (node (lf 59926403915789) (lf 119857706909780) (lf 129755526299716) (lf 59926403915789)) (node (lf 64327135158341) (lf 95663954657326) (lf 64327135158341) (lf 64327135158341)) (node (lf 16175194349) (lf 122607894986788) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 3441009) (lf 7969822183543728963604) (lf 10134659219)) (node (lf 134702322573461) (lf 9298140877041540218896) (lf 9003002018643323879512) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 963870381587464246) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 1044936275599810616) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 13086752792) (lf 13288128548) (lf 14698127515)) (node (lf 1126004372998078634) (lf 117653516124184) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 131948912312392) (lf 1990891) (lf 1990891)) (node (lf 139105067180253) (lf 1099000918718709842) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 107761266884616) (lf 13221568645)) (node (lf 3154436103) (lf 927843788759089210) (lf 111062620389426) (lf 3154436103)) (node (lf 13624713357) (lf 7600869300864496861228) (lf 13624713357) (lf 13624713357)) (node (lf 110016824881924623630630956) (lf 1004403881369075724) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10537279629) (lf 3359055) (lf 115458116829196) (lf 10537279629)) (node (lf 16040452263) (lf 1135024764781297750) (lf 134154915053656) (lf 16040452263)) (node (lf 47834326425623) (lf 927840484519837748) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896979) (lf 120952655151140) (lf 7986896979) (lf 7986896979))) (node (node (lf 46732801155093) (lf 3219847) (lf 9002893894868871446548) (lf 46732801155093)) (node (lf 101717107859607) (lf 819749693805658136) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555816989) (lf 102261024522298) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905775456441) (lf 14967079004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 86322065875085) (lf 819744752848519196) (lf 1044943972181000228) (lf 86322065875085)) (node (lf 565315) (lf 136347495596056) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 119853210615892) (lf 6778560549) (lf 6778560549)) (node (lf 1007711) (lf 6124949611188743929864) (lf 1007711) (lf 1007711)))) (node (node (node (lf 13355901063) (lf 3309867) (lf 7969885227341442498568) (lf 13355901063)) (node (lf 7046897703) (lf 117658683621440) (lf 115461069619256) (lf 7046897703)) (node (lf 16040714439) (lf 94564443029548) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 1004393986301149204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301985295) (lf 3490139) (lf 9002956940865608237068) (lf 5301985295)) (node (lf 32439150206995) (lf 79170474541072) (lf 8117513256112264724548) (lf 32439150206995)) (node (lf 48934106603593) (lf 927840485727911988) (lf 48934106603593) (lf 48934106603593)) (node (lf 68727597867093) (lf 909818390569893926) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 10939531331) (lf 8707908119275567382548) (lf 3691192343)) (node (lf 66524816023607) (lf 1135002771930857496) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 119852807913536) (lf 16980353181) (lf 16980353181)) (node (lf 9445854497302006923448) (lf 1044942872669577284) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 221199) (lf 819749701120606252) (lf 1062977062656868388) (lf 221199)) (node (lf 125357547602052) (lf 8043555121041219354652) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 1135026961187078234) (lf 15638257863) (lf 15638257863)) (node (lf 1958111) (lf 8117233999950018412552) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 7305658325498614562824) (lf 1106053)) (node (lf 8191210140627507527822) (lf 927837191689322542) (lf 8560172046994641551398) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 1080949679992602652) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465828) (lf 12818907144) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5033517067) (lf 3350935) (lf 9003074032256896827400) (lf 5033517067)) (node (lf 102816082649227) (lf 119859854393416) (lf 9002956965054864048184) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 819750793988456494) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16040714415) (lf 1062930883168428052) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187983) (lf 3539303) (lf 7231871355800711905300) (lf 1187983)) (node (lf 64325255864371) (lf 79170474868752) (lf 8117540281008563880010) (lf 64325255864371)) (node (lf 103971162662587912732344344) (lf 100061195796534) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2023543) (lf 1099000916571226162) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 1116982327450206224) (lf 891810587452260388) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 102260219002904) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 1135020364117164104) (lf 876579) (lf 876579)) (node (lf 68727732084845) (lf 1044946171204460618) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 872488965) (lf 3490065) (lf 8560090965708674318344) (lf 872488965)) (node (lf 319523) (lf 100066497396790) (lf 129753781469226) (lf 319523)) (node (lf 12175328519691862294538) (lf 1080949679992766492) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726059) (lf 1044909887320743944) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997285959254020) (lf 3227975) (lf 6789167508031340363788) (lf 9887652997285959254020)) (node (lf 129753983303820) (lf 6443139139) (lf 127556637229126) (lf 129753983303820)) (node (lf 64327672078421) (lf 963865984212058158) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175177961) (lf 107764957872164) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 3539313) (lf 111060607123476) (lf 12013723795)) (node (lf 1098979476296319124) (lf 783712100156669976) (lf 8707908158857985982556) (lf 1098979476296319124)) (node (lf 138003407855819) (lf 981884780768084022) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077785) (lf 13154115652) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698111115) (lf 10939432984) (lf 14764703780) (lf 14698111115)) (node (lf 532543) (lf 136347495497752) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 1135039055815114824) (lf 1990819) (lf 1990819)) (node (lf 139104664527069) (lf 1062968266563772504) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 882786900221427845) (lf 3473695) (lf 118756383326216) (lf 882786900221427845)) (node (lf 127005875364007) (lf 102265520914490) (lf 134152364916786) (lf 127005875364007)) (node (lf 1613965) (lf 837764092986343468) (lf 1613965) (lf 1613965)) (node (lf 13429788193594314358828) (lf 909804096918732812) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11610988677) (lf 3227987) (lf 129751768203276) (lf 11610988677)) (node (lf 11745468561) (lf 1135026965952036954) (lf 129757942218856) (lf 11745468561)) (node (lf 135804250415315) (lf 98962489475124) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 129755190755364) (lf 16577896691) (lf 16577896691))) (node (node (lf 83418980732527781374738436) (lf 3473789) (lf 7969903248337021779988) (lf 83418980732527781374738436)) (node (lf 7010591510958326464662) (lf 94563637493784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057749) (lf 5637734464) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283577) (lf 15838576735) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572181645) (lf 85766739091484) (lf 1044946171204288548) (lf 121506572181645)) (node (lf 1614019) (lf 1117010363385823256) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 131948912312404) (lf 16443613413) (lf 16443613413)) (node (lf 2105595) (lf 7231754255613330292744) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13745036271623) (lf 3457327) (lf 9002902895471056437256) (lf 13745036271623)) (node (lf 7046733833) (lf 6442975267) (lf 129754720993336) (lf 7046733833)) (node (lf 1974479) (lf 927836087681400876) (lf 1974479) (lf 1974479)) (node (lf 1957999) (lf 828743701672427540) (lf 1957999) (lf 1957999))) (node (node (lf 13892722831) (lf 3277149) (lf 9002983962463372509196) (lf 13892722831)) (node (lf 63225878437907) (lf 702640711539064848) (lf 8117540277710028996676) (lf 63225878437907)) (node (lf 66526963769431) (lf 98962489638964) (lf 66526963769431) (lf 66526963769431)) (node (lf 112434676557187077582389332) (lf 1004421475300212774) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12282159251) (lf 774708755769425936) (lf 828753594659684388) (lf 12282159251)) (node (lf 4362543157) (lf 98961684070424) (lf 4362543157) (lf 4362543157)) (node (lf 778327) (lf 138546787287104) (lf 778327) (lf 778327)) (node (lf 8389615723) (lf 909835982755938374) (lf 8389615723) (lf 8389615723))) (node (node (lf 778263) (lf 94568939323436) (lf 7453250308979743342630) (lf 778263)) (node (lf 98531217821735768226848834) (lf 810733699129049116) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577781959) (lf 1004379691844468744) (lf 16577781959) (lf 16577781959)) (node (lf 2105473) (lf 747672307484622856) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 8560036922513145774088) (lf 1597573)) (node (lf 4362346525) (lf 95668451147822) (lf 8560262118987189125158) (lf 4362346525)) (node (lf 57730333745221) (lf 85767544700956) (lf 57730333745221) (lf 57730333745221)) (node (lf 136355549880550) (lf 1004410478170505224) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 13624254603) (lf 3473729) (lf 8117234002149041668108) (lf 13624254603)) (node (lf 8633913991695816810658) (lf 136352529055816) (lf 9003002001051137835064) (lf 8633913991695816810658)) (node (lf 8929206034056095482002) (lf 927837185984954414) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186217) (lf 122606686879780) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1187981) (lf 3178861) (lf 93468420816916) (lf 1187981)) (node (lf 31339638464533) (lf 79171280240656) (lf 8117540285406610391122) (lf 31339638464533)) (node (lf 16644776150) (lf 1116992771199598646) (lf 16644776150) (lf 16644776150)) (node (lf 7986798647) (lf 1004410481391730744) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378259) (lf 94568939094040) (lf 882806686598234148) (lf 1946378259)) (node (lf 11585104751532957909018) (lf 5637668888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 131948912214088) (lf 1925349) (lf 1925349)) (node (lf 114852675792889672658419804) (lf 972892974609006674) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409392645) (lf 3293461) (lf 7231952413996934955016) (lf 1409392645)) (node (lf 1400995) (lf 100066497658934) (lf 8560181056392919564330) (lf 1400995)) (node (lf 14698504331) (lf 981870487116922908) (lf 14698504331) (lf 14698504331)) (node (lf 16846250155) (lf 1099000913752653832) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940491) (lf 3457353) (lf 7969759128750899150860) (lf 9731940491)) (node (lf 61026049810447) (lf 136352529055828) (lf 134153975529546) (lf 61026049810447)) (node (lf 64327403610133) (lf 819754093060210740) (lf 64327403610133) (lf 64327403610133)) (node (lf 17248952553) (lf 108858027065380) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161436819) (lf 3342709) (lf 129752305074196) (lf 14161436819)) (node (lf 65424767508519) (lf 927827290380009496) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675210) (lf 981886979388473402) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445950812216) (lf 13556768842) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129505521677) (lf 10939531288) (lf 891820483057057828) (lf 51129505521677)) (node (lf 1564859) (lf 113256140750872) (lf 1564859) (lf 1564859)) (node (lf 7852597349) (lf 1080977167783559246) (lf 7852597349) (lf 7852597349)) (node (lf 1153060609606910172) (lf 1062970465587028060) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 134149546344456) (lf 4765048839)) (node (lf 1035927981531652258) (lf 10939334720) (lf 8560181060790966075442) (lf 1035927981531652258)) (node (lf 15906611397) (lf 981879282807078956) (lf 15906611397) (lf 15906611397)) (node (lf 139104127639725) (lf 1004421473555382284) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1140973579) (lf 3359063) (lf 7969876222341210996748) (lf 1140973579)) (node (lf 11678351504) (lf 138549404860512) (lf 7969885260326791331908) (lf 11678351504)) (node (lf 118211661586583) (lf 927840484519903284) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 134155384815652) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 3383707) (lf 8707809040083765051412) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 1116987273641295896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492374438441861204) (lf 136347495497792) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956185305) (lf 1004411581708681284) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 990879889489084556) (lf 963859940924637212) (lf 1098993765584617508) (lf 990879889489084556)) (node (lf 1613893) (lf 136347495694360) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1135039055815114836) (lf 1892455) (lf 1892455)) (node (lf 2105535) (lf 8707493781512778776584) (lf 2105535) (lf 2105535)))) (node (node (node (lf 40133852274697) (lf 3277107) (lf 7969939270536971042824) (lf 40133852274697)) (node (lf 1333122668064718856) (lf 131952334995520) (lf 7969876246530466807864) (lf 1333122668064718856)) (node (lf 16107815056) (lf 1080958476085788716) (lf 16107815056) (lf 16107815056)) (node (lf 7584210991) (lf 882786897200971796) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706439) (lf 3375457) (lf 8707908114877520871436) (lf 13892706439)) (node (lf 133602945179827) (lf 774698305040252944) (lf 8560280149878373056580) (lf 133602945179827)) (node (lf 66526426882073) (lf 963869282746941492) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905641320629) (lf 1098969576328912934) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14429905047) (lf 107212047908880) (lf 972868784883023908) (lf 14429905047)) (node (lf 8120639541) (lf 1116991671687872536) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 119853210615872) (lf 1827023) (lf 1827023)) (node (lf 8255135803) (lf 1004421477447696454) (lf 8255135803) (lf 8255135803))) (node (node (lf 1319063) (lf 963864889196724268) (lf 7231952430489609371686) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 8855247889082935050268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 74773166325768) (lf 1908841) (lf 1908841)) (node (lf 8658067521) (lf 9127100424) (lf 8658067521) (lf 8658067521)))))) (node (node (node (node (node (lf 286725) (lf 8657969217) (lf 1044909887320260616) (lf 286725)) (node (lf 1564827) (lf 1135001675037114412) (lf 111061815083046) (lf 1564827)) (node (lf 1035945575865442498) (lf 837755298235498524) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 66528037642313) (lf 1004396184519131144) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 79174032212100) (lf 3506487) (lf 8560262102494514708488) (lf 79174032212100)) (node (lf 58827831894059) (lf 138551552344128) (lf 7969885253729721565240) (lf 58827831894059)) (node (lf 102158438020456222141603906) (lf 9298140892434703007788) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 1004413777510744084) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143082815497) (lf 3514795) (lf 945837291111481364) (lf 18143082815497)) (node (lf 8929061901273753084066) (lf 810727102059282448) (lf 8117513257211776352326) (lf 8929061901273753084066)) (node (lf 48933972287513) (lf 1135006070466150452) (lf 48933972287513) (lf 48933972287513)) (node (lf 139104664461493) (lf 14966734898) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945329673) (lf 107212048072720) (lf 11408850980) (lf 48929945329673)) (node (lf 8120639513) (lf 100061195714584) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450695200) (lf 138546787385408) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 16846315739) (lf 1098987168514957382) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1204363) (lf 3244301) (lf 7969759126551875895304) (lf 1204363)) (node (lf 4362346513) (lf 107214463828020) (lf 8560118005998136262698) (lf 4362346513)) (node (lf 12101532535098123534344) (lf 1116978477548503068) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7315742763) (lf 1004413776705437704) (lf 7315742763) (lf 7315742763))) (node (node (lf 7453250302387237781643) (lf 3195205) (lf 891789696731217932) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1080977171206242382) (lf 118760409858116) (lf 24741897609229)) (node (lf 51132995625029) (lf 1135002771931004974) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723048) (lf 122607492284452) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5570207763) (lf 3285391) (lf 101165002326036) (lf 5570207763)) (node (lf 11363716797751741415444) (lf 79171280338960) (lf 9003056058540317540434) (lf 11363716797751741415444)) (node (lf 51133398212635) (lf 100062001168438) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130743) (lf 972882535221231672) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 107214597963800) (lf 1044936275599491108) (lf 10537361555)) (node (lf 138001260109979) (lf 138546787123224) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 1117010363385823304) (lf 1990887) (lf 1990887)) (node (lf 14020102025498824900700) (lf 1062964968028889170) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 8560117987306438590472) (lf 4630814725)) (node (lf 88255274414894044026257412) (lf 107214866481210) (lf 101167015591986) (lf 88255274414894044026257412)) (node (lf 1810635) (lf 783720897994670124) (lf 1810635) (lf 1810635)) (node (lf 68727060930661) (lf 122604942032908) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95117487743109) (lf 3260747) (lf 8560117989505461846028) (lf 95117487743109)) (node (lf 11745452175) (lf 1080981571400237142) (lf 120960775323736) (lf 11745452175)) (node (lf 102762974726248130400632852) (lf 9150404814656219037748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255348851) (lf 122609640030244) (lf 8255348851) (lf 8255348851))) (node (node (lf 15944596496389) (lf 3506553) (lf 8117450179329202356244) (lf 15944596496389)) (node (lf 101717107957927) (lf 1116978477548142616) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 102261024423994) (lf 1810525) (lf 1810525)) (node (lf 136905775554777) (lf 14496292952) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478164982626875817996) (lf 136352529055768) (lf 1062957271447273508) (lf 10478164982626875817996)) (node (lf 11806492703664705568800) (lf 119852807913496) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693605) (lf 1080981565829988436) (lf 7315693605) (lf 7315693605)) (node (lf 1056879) (lf 1099008059235991647) (lf 1056879) (lf 1056879)))) (node (node (node (lf 11208351879) (lf 3457321) (lf 8560172030501967134728) (lf 11208351879)) (node (lf 2617548809) (lf 10939433024) (lf 107764488110136) (lf 2617548809)) (node (lf 12322920488879339913230) (lf 927836086473392172) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091565) (lf 81370236092436) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5301723147) (lf 3277145) (lf 8707754992490189996044) (lf 5301723147)) (node (lf 16107536528) (lf 810727101253746704) (lf 7969903274725300846660) (lf 16107536528)) (node (lf 9076798001593970114710) (lf 1080962874132201524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007157) (lf 14966636582) (lf 2007157) (lf 2007157))) (node (node (lf 810733704834072708) (lf 102265520676922) (lf 9002983966861419020308) (lf 810733704834072708)) (node (lf 66524279136309) (lf 95663149137944) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980353243) (lf 1117005965339246656) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360888) (lf 972885278027612228) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 270351) (lf 1134996726765027356) (lf 1044956066809085988) (lf 270351)) (node (lf 97926681115941660810297348) (lf 774704902110019612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118569510) (lf 1135024762163822678) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 2023663) (lf 7305577260705321746440) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 155659) (lf 17249018097) (lf 6789149491433807593480) (lf 155659)) (node (lf 1826967) (lf 95668450885678) (lf 129753513033766) (lf 1826967)) (node (lf 8486466157489704943750) (lf 85767544635420) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820872) (lf 828737104602660872) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1138699) (lf 3473723) (lf 9003001974662858768392) (lf 1138699)) (node (lf 96218878664843) (lf 13086916680) (lf 8560199078488010473528) (lf 96218878664843)) (node (lf 102158438020456222074355730) (lf 810743594733699118) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 990873288258060308) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224996691971784712) (lf 3260771) (lf 1062930883167944724) (lf 1224996691971784712)) (node (lf 1482805) (lf 9150395787665754980368) (lf 9003002008747719229510) (lf 1482805)) (node (lf 66526963769369) (lf 837769592691966006) (lf 66526963769369) (lf 66526963769369)) (node (lf 1117027414004498612) (lf 972875382422962226) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 84626873552489231146975240) (lf 89619862126608) (lf 990885382684229668) (lf 84626873552489231146975240)) (node (lf 136351858475188) (lf 1116992771199516696) (lf 136351858475188) (lf 136351858475188)) (node (lf 942181) (lf 981897974504865864) (lf 942181) (lf 942181)) (node (lf 16846119099) (lf 972888576562495562) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597587) (lf 3408145) (lf 7231925392399170682888) (lf 1597587)) (node (lf 10805805200) (lf 1135006073083625524) (lf 118758665027626) (lf 10805805200)) (node (lf 12175328519692063694914) (lf 963856087936303132) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040960235) (lf 1004421473286946824) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887580933094851559428) (lf 3342661) (lf 6789149493632830849036) (lf 9887580933094851559428)) (node (lf 11611234445) (lf 119859854393428) (lf 134153572876356) (lf 11611234445)) (node (lf 46734814781461) (lf 927837187193028654) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194345) (lf 1564708) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403094675) (lf 3457393) (lf 9002839851673342902292) (lf 10403094675)) (node (lf 134702591025301) (lf 1080943082923098128) (lf 8707908156658962727000) (lf 134702591025301)) (node (lf 121510733439179) (lf 100062001266742) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 1062950674377728056) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 13086818328) (lf 13556596772) (lf 12550627475)) (node (lf 1126004372998078618) (lf 119852807815192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 136347495694408) (lf 1925315) (lf 1925315)) (node (lf 141304224719085) (lf 990910671653404760) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 108860778528776) (lf 10000375941)) (node (lf 6912598055) (lf 102265520816186) (lf 118759201898546) (lf 6912598055)) (node (lf 15906611403) (lf 810742496564248620) (lf 15906611403) (lf 15906611403)) (node (lf 13429734148749317144620) (lf 9396019212) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11611021453) (lf 3457359) (lf 118756651761676) (lf 11611021453)) (node (lf 96218744414351) (lf 119857706958938) (lf 127558113624156) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 98961684168756) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986896947) (lf 122610311200804) (lf 7986896947) (lf 7986896947))) (node (node (lf 29139004465157) (lf 3375485) (lf 8117459186528457113620) (lf 29139004465157)) (node (lf 135802102669479) (lf 94562295316504) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718605909) (lf 981886979791339578) (lf 68725718605909) (lf 68725718605909)) (node (lf 136905775325369) (lf 15570108479) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572230805) (lf 837759151358033948) (lf 1062958370958917668) (lf 121506572230805)) (node (lf 581699) (lf 138546787287064) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 1080983764853276756) (lf 15906709733) (lf 15906709733)) (node (lf 974959) (lf 6272523563778688778248) (lf 974959) (lf 974959)))) (node (node (node (lf 13356032135) (lf 3326251) (lf 8117459179931387346952) (lf 13356032135)) (node (lf 7046750217) (lf 117660831105088) (lf 118759604551736) (lf 7046750217)) (node (lf 13893165199) (lf 1080958476085690412) (lf 13893165199) (lf 13893165199)) (node (lf 15906676909) (lf 1004396185324437524) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956875) (lf 3539291) (lf 8117540246923703418892) (lf 9731956875)) (node (lf 63225878454323) (lf 79171279847440) (lf 8560235113882099269700) (lf 63225878454323)) (node (lf 66526426882133) (lf 9150512901047276126260) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867061) (lf 1004413778718703654) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838675991) (lf 107212047581200) (lf 9003056024455457079316) (lf 5838675991)) (node (lf 3825655833) (lf 819754091852234776) (lf 3825655833) (lf 3825655833)) (node (lf 138553297944732) (lf 6443139136) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445854496202495295672) (lf 1062957271447494724) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 778267) (lf 837764099630121004) (lf 1099005860212703268) (lf 778267)) (node (lf 1630279) (lf 774704904257503260) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 1117024657037197408) (lf 15638257831) (lf 15638257831)) (node (lf 1958079) (lf 8559955857719852957704) (lf 1958079) (lf 1958079))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 7748380183268449107976) (lf 1138821)) (node (lf 1318945) (lf 95668451049518) (lf 9002893904764476096550) (lf 1318945)) (node (lf 57730333745223) (lf 1116978477548437532) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117024664621465828) (lf 9127583752) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9597722763) (lf 3375425) (lf 81373255860236) (lf 9597722763)) (node (lf 129205167055019) (lf 10939531336) (lf 8117540271112959230008) (lf 129205167055019)) (node (lf 981902380672499858) (lf 837765192497971246) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8855513644349823500462) (lf 1062972117538930708) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 3211625) (lf 7748380189865518874644) (lf 9731940489)) (node (lf 29140480991253) (lf 79171280175120) (lf 8560262138778398425162) (lf 29140480991253)) (node (lf 1777878) (lf 981884780365217846) (lf 1777878) (lf 1777878)) (node (lf 8121147479) (lf 12348809272) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252200188107210760) (lf 1134996725959720976) (lf 972875381952888868) (lf 84628054252200188107210760)) (node (lf 32439015923739) (lf 102261024309272) (lf 32439015923739) (lf 32439015923739)) (node (lf 942115) (lf 117653516222536) (lf 942115) (lf 942115)) (node (lf 70926889558109) (lf 1062960569982378058) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 1409359877) (lf 3522833) (lf 8707664918298619166728) (lf 1409359877)) (node (lf 352291) (lf 107214598045750) (lf 7305793452179133595690) (lf 352291)) (node (lf 99740291233317385788735498) (lf 1116978477548601372) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1062924286098661384) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652997286160605188) (lf 3260743) (lf 93467883945996) (lf 9887652997286160605188)) (node (lf 1433647) (lf 13087014996) (lf 129755660517446) (lf 1433647)) (node (lf 51133264076821) (lf 1116988373153349678) (lf 51133264076821) (lf 51133264076821)) (node (lf 16175177961) (lf 107758515421220) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161207443) (lf 3178869) (lf 118757188632596) (lf 14161207443)) (node (lf 134152566751380) (lf 810733698323546136) (lf 9003056064037875679324) (lf 134152566751380)) (node (lf 120410684874907) (lf 1080963973644025910) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077753) (lf 14966882372) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698373275) (lf 13086916632) (lf 15570108452) (lf 14698373275)) (node (lf 516155) (lf 138546787188760) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 113256140800078) (lf 1597603) (lf 1597603)) (node (lf 9445872513900345131228) (lf 1062972122102333528) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1105927) (lf 3490079) (lf 120955406614536) (lf 1105927)) (node (lf 127005338427527) (lf 107214866743354) (lf 7305793456577180106802) (lf 127005338427527)) (node (lf 1941725) (lf 94562832351276) (lf 1941725) (lf 1941725)) (node (lf 139104396091627) (lf 1004413776973873164) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11611119757) (lf 3277139) (lf 134149814779916) (lf 11611119757)) (node (lf 16174669997) (lf 131952334995552) (lf 134155988795496) (lf 16174669997)) (node (lf 119311441748119) (lf 1080962874132135988) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846332147) (lf 129749620613156) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 7969939277134040809492) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 963864884028997656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555767837) (lf 117653516124224) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238745) (lf 15839518828) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 720662262378037388) (lf 927831143905607708) (lf 972892974139195428) (lf 720662262378037388)) (node (lf 1630403) (lf 1135024762163740696) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 136347495694420) (lf 15906676933) (lf 15906676933)) (node (lf 2105591) (lf 7305541231908302716936) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1140924423) (lf 3506479) (lf 7969903241739952013320) (lf 1140924423)) (node (lf 7046897673) (lf 10939531328) (lf 134152767569976) (lf 7046897673)) (node (lf 1695889) (lf 963864884029325356) (lf 1695889) (lf 1695889)) (node (lf 7584211051) (lf 1004403881905946644) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222795) (lf 3293533) (lf 8560280119092047478796) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 702640712344371216) (lf 8560262135479863541828) (lf 92487031301390908245950482)) (node (lf 53332287348761) (lf 1080962874132299828) (lf 53332287348761) (lf 53332287348761)) (node (lf 112434676557187077582389300) (lf 1044926379995160614) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 819744752043212816) (lf 11140382756) (lf 14429642899)) (node (lf 35737953542169) (lf 963869282075574296) (lf 35737953542169) (lf 35737953542169)) (node (lf 778319) (lf 117654187327552) (lf 778319) (lf 778319)) (node (lf 8389615707) (lf 1004413780866187334) (lf 8389615707) (lf 8389615707))) (node (node (lf 778255) (lf 107213927022636) (lf 8560054953404329705510) (lf 778255)) (node (lf 98530627489893313900199942) (lf 810733699665920028) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577781927) (lf 666607518017028104) (lf 16577781927) (lf 16577781927)) (node (lf 8658067577) (lf 765686706262540296) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 8707610875103090622472) (lf 1138823)) (node (lf 6509830173) (lf 107214061436974) (lf 8560280133385698639910) (lf 6509830173)) (node (lf 48933166948361) (lf 963856087936204828) (lf 48933166948361) (lf 48933166948361)) (node (lf 136355549880548) (lf 891817738707189768) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 11476787339) (lf 3506497) (lf 747674506507878412) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 138549404860488) (lf 8707908139066776682552) (lf 8633859947400709554314)) (node (lf 51133264076883) (lf 95663149285422) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 105014769303588) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187977) (lf 3244397) (lf 97866467393556) (lf 1187977)) (node (lf 64325255864357) (lf 1116971880478736400) (lf 8707836095766389784658) (lf 64325255864357)) (node (lf 2031833) (lf 1135007169977516086) (lf 2031833) (lf 2031833)) (node (lf 7986667575) (lf 891813887665029176) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378251) (lf 107213926793240) (lf 891813885987192868) (lf 1946378251)) (node (lf 11585104751532957843482) (lf 117653516058648) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 136347495596104) (lf 1990885) (lf 1990885)) (node (lf 14020102025499227619436) (lf 1004421478253002834) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 2483134469) (lf 3326229) (lf 7305739390291907379208) (lf 2483134469)) (node (lf 1466531) (lf 107214598307894) (lf 8707755008982864412714) (lf 1466531)) (node (lf 129207314800843) (lf 9298140883638609985564) (lf 129207314800843) (lf 129207314800843)) (node (lf 15772246187) (lf 666609717040283660) (lf 15772246187) (lf 15772246187))) (node (node (lf 95118293049483) (lf 3539273) (lf 8117333081340843999244) (lf 95118293049483)) (node (lf 11142328850567594852390) (lf 138549404860500) (lf 118761349382226) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 819754093865517108) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952553) (lf 122608834625572) (lf 17248952553) (lf 17248952553))) (node (node (lf 1220629) (lf 3252619) (lf 134150351650836) (lf 1220629)) (node (lf 30239992635415) (lf 85767544340504) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 102261024358458) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643491687329514818043960) (lf 14966931530) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237020685) (lf 13087014936) (lf 945863679390810148) (lf 51129237020685)) (node (lf 1564855) (lf 1080977167783411736) (lf 1564855) (lf 1564855)) (node (lf 7047258181) (lf 1117005965339394126) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 1098999263142862940) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9597689991) (lf 3260709) (lf 7305793433487435923464) (lf 9597689991)) (node (lf 1035923583015338118) (lf 13086818368) (lf 9002902918560800620594) (lf 1035923583015338118)) (node (lf 14832672909) (lf 94564442964012) (lf 14832672909) (lf 14832672909)) (node (lf 15906726061) (lf 990868890211549196) (lf 15906726061) (lf 15906726061))) (node (node (lf 1140973575) (lf 3408215) (lf 8560172032700990390284) (lf 1140973575)) (node (lf 16107552940) (lf 138551552344160) (lf 8117459212916736180292) (lf 16107552940)) (node (lf 9076798002144061571270) (lf 98961684234292) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 1004396186532397094) (lf 16577880243) (lf 16577880243))) (node (node (lf 810733704834072708) (lf 3506559) (lf 9002956945263654748180) (lf 810733704834072708)) (node (lf 1515577) (lf 1135001672419213336) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 138546787188800) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141303956185273) (lf 909834883244310596) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990878240020267148) (lf 981874339434151964) (lf 990910671452045348) (lf 990878240020267148)) (node (lf 55531042054213) (lf 138546787385368) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274567) (lf 1135043453861691476) (lf 7047274567) (lf 7047274567)) (node (lf 2056439) (lf 666607514057605128) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4899086345) (lf 3309875) (lf 8117513223126915891208) (lf 4899086345)) (node (lf 1333122668064702472) (lf 131954482479168) (lf 8117450199120411656248) (lf 1333122668064702472)) (node (lf 1728595) (lf 1116987273641623596) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 1004410478975811604) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892968591) (lf 3408225) (lf 828743699055018004) (lf 13892968591)) (node (lf 102816485367955) (lf 774698305577123856) (lf 9003002007648207601732) (lf 102816485367955)) (node (lf 53332287332425) (lf 981883681256456244) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104664576181) (lf 1099000915765919782) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963870385950048390) (lf 89619861930000) (lf 990883183660941348) (lf 963870385950048390)) (node (lf 66524279119897) (lf 1135006070465789976) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332555800609) (lf 1080983764853276736) (lf 53332555800609) (lf 53332555800609)) (node (lf 16980599027) (lf 990900776048754758) (lf 16980599027) (lf 16980599027))) (node (node (lf 1319055) (lf 981879287706239020) (lf 7969822193439333613606) (lf 1319055)) (node (lf 127008023109831) (lf 9150395794262824747036) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243913) (lf 122604673597448) (lf 62129454243913) (lf 62129454243913)) (node (lf 8658034801) (lf 882780298319003656) (lf 8658034801) (lf 8658034801)))))))
set_option maxRecDepth 524288 in
private def p36541 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13149095115896212b488a548d8aae5152a45c21d291306840e2548789624bb2a06c4c509624bba46fc8010aea51f424088e911d625744a988fd11be50340f284cea90b173c30d5483900214042ab94732903087ca3fc909038a21464518850a8ab08aca2a547d834a1df4240852aa8f71e141d645898ae216221f6c04d07d951e62f7861aa8ef142428084ef17a11a1634386850b7151d64808943928a250aa39c571043e155c2c25471870e0dc41c18b80a8df0e1c1c189aca8db032c0ef546b8bde185aa34cfe31fa606fc82b546780c651960258082a8c70b1414e5461859a1ac416f545fa29a4bec25292f2a8bb45ac97f84af2649516e3eb87df0f6d34761e6804502ae50541f344998dca12625c7cd1d171d486e0d480bf03ad485e40686670f71446e88d921b095e485aa2cce991f5a12bc7b94499827a126258fcbb500f62c7aa2bca830702271aa2ac571101216149e883c8811b013c157808ca8a716a40128260875f0ef41d7486f912a21ba68ec38106de34725c7cb8f06d22e92a28c1330935513e00e8025010551360108082a89715ec28c544980c60982a23c5790af61252a22c5f70be61fca17bc23905ed510e25284af20c551061ed8133093150fe3c283aea78b20349e2543d87b61262a1dcb8306d22e62a1cc04b011150de1eb85ed08154df611d85ef04b921c69be8870a86b03841615433845a15b4a1743b1877a0ec2a18c3bd0f0a0ec2a17c1ab03b950b631f80a5054150ae349868f0b710f8e1e683e2a61708dc048828aa5bb4c2c97b841b25b921a61558868a617108420a930aa85314446d2542789fa13dc27d8daea84b10842df83e6a84711ac2214cc7a6f220921b3c3672846509465d8385198d50961b5837319b1508e1b38b7d16de0db45b854218fbe1f543b6541f8ff21e829b7c3d10c564dbca0d541d80825062a0dc237012a0a2aa0cc5c507d121a62e28627079a08dc0488041051621a41f448ad91f622b241ec8fb10791afe35f86b10fe5505e1c386f8a82b22bc41fc895107d423e83f908f095a4192a09c5a50b4e1e429aac5f926a950462e785ef27c1503e3f287e10fbe09541ae820b05a550362808584a8171a94495c95112a624aaa04c7fd078d501e2b888050b0d50162e38627046e02449da828928074de442d5401a7c2202c3f953ff87ae15f42bd840ea7fb1d343af87f2a7f70254144487b929621ea9fcd3f904e209ac8bc53f9a3fa099c8ce53f7a7ee172c2e39304a7ef471c2e191c8a7eb04f424e434387720d0a99cc3b526714fce01d83e484bf08ec03782cd04bd4fc61a39354a7df13ac27b8bcea7db15ec9ae8031034e08529f5c3b5100a4f3c9ea93e9912e4f9e4ae8870838715c42c381c327cb23fc425c95310954f8e353937d11994f863c0877f0b714f7e11d825ea6ab08ec9aa53dd8ba21d6430b53db8f0615ac3de53d9834614b29ebc67d0d4d4f5633e824b05854f4e2b8822b2672161c9e8c89f120b241c48253cf87720da499c53cd8772092c33e82c303e20d129e5c04f270600c29e4c77d034a0e729e3c3bd0f1a4f1634287f2a78715e41de878f0fe54f06372813d0611078636a85b90e461c3a0efc1df03f607829dbc599276e194a9dfc5e500ba0fea3b7c7850fe51dae3b787d70ed54ef648f885ca7771e6c32953b9902a22929dbc91d1296242a9dac233007e0ab412353b38c4a193a9d8c6270556193a9d7c0d9039a074410a53ad87ca194c9d5c8a9123f24fc48f53a38d320b82434d3a310d14ea6024939ea74f1cc40be8358a74b047c04348c191824e8e4a588a4a743007c00b939f823202129cec5c9008a13141f4539b8dc61e3c18553998b960c8c12353978e6205f42715395821e25444a9882e9077217c493883aa72723044a58824a7231d143a887f2a71f06fc05b4947908e241c4a341698f0615020b1c1690032058a046c09b01b1022e046801501154e3630a938b8e961d743f946558bde0d3403582608ca319542c68650a7134e0c0af53818c4a194a003c5b90d2e1b5c3f94005800e00149c0538781360b1414f538582be009c9c1811b01b14e0e097812d04291f062be869508e51efe3df87d50f814d3611f832d26994e0636582f6917323ec45c537f8fa61a9c4ad937d92ba24a2458c94b1181205640a88b0a6f704c40b25379929621a29bbc02702cd235e00380030c4e0a2240ec81d11ad245e2ef83f89033206448b5375826605829b9c02702c121f640e887c916720644595371918a24fc46a536f88664db6410886ca6d70f541f653698ca64d9e460894b12394d963fc86a6a6c71b0430c48c98262059a410c821119121ae49f886aa6c304cc0b3535f920620ce4988832a6bb05dc0bd8030a6b705e40ba8030a6b31e0c0d68540a6af0384087535580de09829a9c88b12ba253a1e4c3b507914d4604f82c705451c4e194813106111c36389859f0e190d9e9a8935306fe0d9c5c05353a6a234741b28ba4a6a30de41b08377171d4d3e9a7849f096649ea9a7d27d094e4a429a6c1310db60c229a5c1fd040607729a4c7dd0fb6073c0e98214a68f07fc10281dca68b12fc2539294a683104c210841d20d94cfe9a0933ea6874304851831921ad4d069a091bb062249529a0c315063e464a99fd19b248e0c6493b533d809e059a99dc4a10966456299cc22b078d) (ReplayFast.packedGroup 6 0x10ac33d94c8a9ff038c233841b0d4d53f607094fb8792534408654f9a9721a92a7bc7a310a321444ac54f5834a1df41cf50bda17a0ab492054f380fe4f4aa78c1a50a5953be1c08b7ca84b50942c354ed8bde4f7aa75c7fd079153a60d68542a9cf19ec23254e580fe043aa71c5f9081953863bb852ca97f52fca1154df81c619ec08782750d4d537621c8542a9b7171c15693b5277a194a9f9d3f32845532ea658464a9b306dc3c785428d53052c0e246a38d521f1c35154d7843a535640383c8a9a733a403f810f01c611d467754a188ee528467454d1906a227aa67c905296752cc2c454cd90120f22a65c42b08c1508e4049422a993038c23254c79066043aa62c5d10c35530e48d86a6a98306840e354bf8aae33e2a5ec67b07e2119aa5dc3c92973228449a54b787020f0aa5ad46f0b11211e423889ea96713fc67c54b187e2109a240c1a30eee120429554a199de51f6305867b0d4d51c62c3946f920a24caa35c11f0115518e30593d6a8bf1a0c1614837821e20dc3535457903a22aaa1ac92b0f4550963d1891511fd508e1e4889f120a161aa0cc8ad10ad50464378858a813017c0308214a80b207c42b4837906e24d288dc5c922354fee2e7946aa7e7155467c53d98eee249a9e9c0e3021d224e4498908a79f04f4372830a82cf00540108166a78b1e842e187a2a70b013c9c253af809e4eba9ddc3d928454eb61e693ac91bf1c5c46f41c3843e070a9ccd21328bd4e3e01e938ea70f170c9dd536f876a4f4a9abc3bd29412e3e2b9947c92c300eca12495f8f024f124aec09526dd256ea37945692a708eca314951877650d24a6d471171d252e11d9410928b0ed4a04493f879a506249cc2ad280924c61e693f2925f18ac9fd49278ae64f6248bc3cf122d241e021939891f720249e748ed847a4e1a160c3bb05810a2e11b828a851308dc144443787a210da451c22726ad161e2b8858687eb0f3c1fa43fb879e0fea1a2c3b906890b0e1dd82c288670f44219434187720d021cdc3b707350afe1dd82be848f08cc12343c7876a0f1a1e2c3b507890f0e1da83c287cb0f341f243e1879a0f821f4c3cd07d1122e1e9848a87ef0f3c1fb43f9879e0fe21fec3cf07f9121e1e98486891f0f4c247448987a61222296c5730a5911962bb846490a7228c42948a191462282449c8a311252226451888890f3228c43c4837914620da0fcc90703f1213e483884e91a3241c4684895920e23b241ac9071069211e4838846802722540094863912a218a415c8951055207e47d881e91ef23ec47b482991f620a246cc8fb11b1246e498892e919f24c446748bd926222f243ac93110e9219e498886691b7251446d4881928a2202470c94511c122ee4a288ba922b254c4a848eb92a623aa446c9531119243e4ae890e9047257441148e992ba23a246ec95d11b923364ae88cc91172574445488392ba220a489c927127123d649388f491cf249c47348f3927e23ca462c93f1189209e49f882691cb2534472490b9296242a409c94b1025234e4a588d28fa725843e9491192be1f4a487c95b0fa518b648d862c8bcf24542f34599921e1662486c90d0b31242e485859890b3244c2cc4857922216620fcc85703f1215642a81f890a721640fc482390a607e2009c8230025207e40f80129037206c0094817902e004a409c813002552be234844287430edc1d0439d876e0e721cfc3b7073d14ae2b9852a899f15d426744d18aea1342233c57708cd10c61e88430886b0f4421a442f87a210ba246c3d3091916162b885848b0315c42c045838ae2160a99dc4bb2675527611e949ca87708aca1d547b877a51ea1f6c3d507d905a62bc8168a89308eca24543f877a50faa19c0cd286551461ed9450a7e317e49f854ad8452501a99cc8092671506e315941aa7eb1b949fa539d879a4e729dac5c727694e6e11f939aa7930edc9e453bf879e4efaa4ac5d326d54d662b5935885a70f0416944738afa11ca14dc23d05350a7e11e829e853b08f414e453d8af214f2221c3d908851c4e11f871286af0efc1ab435b877e0d6a1aec3bf06b912561ed849487670ef41d943ad877a0eb21d5c3bd0755098611d826084bb08ec12e42638476098a150c23d05414d4611e9350860b08fc1824309847e0c2224ec3db0939125e1ed849684b708ec12d440d87ae1032273c57b09cd13962bd84e489c715ec2714355877e0d521acc3bf06b10c3611f830c860f08fc183430b847e0c2a151c23d0545103e1eb840e88170f5c205440787ae101a204c3d70811126e1ed849a89bf15ec26f44e18af613822a2c5790a8915062bc85408a7f15e429f45438af2150aa29c3d72929511e1ed9446a85b08f4a1645b78b6e514a9cbc57b272d4f0611f93c0a74f0efc9d3465584761952a55c5d10e1552a60c994a79202210e4a28842a94b17e412f54a38b4e1c2a432c94510c922164a28884a9430a341d5549f8356075a88dc6f907ce22b449d4d1d824a347288ad11522355276163809f053d526e41e893aa93317dc2f78766a92f195c33085b8a92b01bc2fc840ea92708fc3c2877f0619524607d80f700610f9e1e683e6a91f16a401293dea87715c44048584a427484c25184bd0972450a909d213096212b48a25213a2ae13149755117a22e0e04a1d511797320dbc688449987b6126288ad115222e)) (q (ReplayFast.packedGroup 6 0xf944538819115e20ac74f96610d32183c3999650acc30f0416f82e5054a040c06796471c85597e36c943cacbb011c01d8dfaacb716b415156598eae185270fc4130842387ab1bc3bd077e0f0414e96370535595eafa8ee4acab04c41865653823251924a3c947032534c61b48d30aca30efc4a683911d51593e2d6870aac9b00540108164ac973d4413a8e14ac930ef41df83c104b6008418685a704b9591e04880b0ac8b18fc05282a2ac8758e477256418c5610caa9cc30f0715221ea9c888690bf16f418d885eac7f15dc07681f8902f22cc40b485f8d96217ab1ec3bf078258ee2fc806f04c558e61df83c126f958de2d2801f04c558d62e89362ac671c0c28f563180ca4e92b17c5df07e958b604a862b086958ae04980b4ac5301949cf485f8e6a12f437c46f790be244c37b562783ae117c0ed56258db21c22b11c13d0dca0c32b10c05329295856b0a80b0ac3f4ed442e891f0b8e193ab08c3bd07825842b0ec3bd078254a2a0bc6cb024a587417b887f10f620f449b941702ad58761b783712937055ca4d86f89a3f347c1b78ba6ac371b6c1835619aaa202d2b0bc09101695856413885cac27075499e561181360a6ab07c41b0bbe016c1fd560d89a65102b05c4d32c1317b420656078da604ac24543ed8bb20fb2b02ccbd16e60dac6655603848e1be4489885eac0315b43de55ff86d2333aafec5d307d957ee1e0811f2bf31b0417255f78db25142afac3bf0782018c12d44cf89fa133aaf9c3b70ef2243aaf8c80729f7089ca7d43a1834a0e82a9fc6e32a7d57be3bc87a2aa8303b4aa055898452038cac48588abdb033411681dcabd70894af4c193108624042c455e7836e1e3c2a055e5844a01f467c40ef81de03c401855e3a9a20f1aaf0c1a12bbf1de41ce55dd8ce21ef2aedc72f06b957663fd854b0b0d575e40495d4a96708a4a5955d584521622ae9c71f02e60d12ae8c2832a55573e2ac81c6899f05bc38b84ceab9b1b9c19b55cb8b9a0f9aae4d35b00620bec1ac55c78cf61a92426c91b10994f2e04d823d279556fe2a985511bb150a61b9816d0e320d12a13c4fd285137966f28bdd176213e45e84de5a84e50a46f255b1ab622f3427f8bb4ab7756ecadf4bed8a9615645f655bb8a1a56eaae2c6490f4d570e0be84e6aa2b0894a8a55c1844a065aadfd5bf1b4e143c5d655bf89ea56f627b8bb4ab77142c2798bd4ab731c5c39e55b7834e075a09bc13b026e0852213c60b084d56d60ee942f03520a82ad9c50d0a06367aad8c50b0a022eaaad7c801044a143ca8a55ad84461ff41bb83c6ab570ef40d58214ab5306ac1d855a7835a10ec2a155a580fa3422ad1c5550a065152abec1732af956860298164a99b08ac141877d034a53341cf888d911a2262acfc635053d56769f482c0ab3708aca6655998efa53c2acbc1ab287d187e36d870e8c3b18742cd861eaa5f54bc9afd35f0219342e0d58d0aab2b0a341d8485590aa04320c1c2290ae2043c41688331046240c0c18588ab2701f40cb5591829208640e2558f843e54baac6c7770f4555ceab981c4ab171f7c9cd8358ab131194467c8cf1205561e0b781f8ab0b0bac9e4558385d60e72ac0c131060922260be84e48fa722243e954258ff65092abfc3db07b214faabec71f068555ee21e81b50a8555e6379815122d555de0d88214aaeb21440e35573909e2242a7bc1a10ef253dc0e35571809e0362ab7c46708ca177ca9b8434aadb02c4ab5c82b115d532640f886c8287050ca6455698fca1ef2ab3c04b281200c2ab2d2cd226e1314953556380965586a048082aabf415c905826723695576421889b078d53763c194dcaab7416caacd20f04ce46e2677c21f0a06052c6779472aaaf212c0e355558b3a16b43874b7d85262df2a8ec5d10e1d23ae47588fea9df088403d810ea9a70f240e394cf909e227aa59c0e30219528634c82e4a7e754441f353ed91ba23f42c44b7d860600c2587cb0f08f62df2685c28d2861031606293ec9a0b19f49ea887190e21a92674c1a7035200c25becd0519d208945be4ce999d23412684c16d032d33a66848b0f19d22014a5094cf1265336636c944090ab20cc42a48378c1601fc41b4bff835650c2587cbff161e34141148ce919b22024a698833120652ca67cc58919df529c0cc4bff9a0a34249f98d0b19b22014587822917fe15b4a7783c726de227c4688cf9035a54743c18ceeaaa71f5c3ef87bcaaa320ac492554f81ae19c4a1781dd0f7a06a4aa6c78105460ad29f9cd05161e08a49f98cd8aa971e143de55498ffa53eaaa3c13302c9551633287bcaa871ca43f955418d061192a9fc6df0fe554f634182c0aa77227ca9cc9050b1154de4108856aa6b010405a55338c7a0a8aa5fc0e102192ffe5ff94bf19b154c63f382d2aa5f15643fd8586aa5b240c48d883311fa4f9c070867d27ae2544137810ea97f2c3c682821b297d54ae0d08779073d54a631a829caa4f17649b555258ffa548e1e495218f46547e48a88989a0301f40874cf99a02152467c551d8f0606b4a6e551b8456508aa8cd4b50d49545e114807d0a1a54562c494a7032d544e4218830aa23218c457550fa6be1622a86d3e71059542e1e39509908e065aa83d35b06b554160768466aa0708742ac9422aa031e3c2a254c9833a071205dc0c7017600c2677c54319de) (q (ReplayFast.packedGroup 6 0x121c246800f024605c43cb8dbb177608940c888411086363c46e8901082616243e284d090433d340de842d1e6e01047a985bf094e0fa445288d30b2602a43ed857b040208243f485232dd2123409188211e2a3b7413a8e3d00961474b7a87669043164c7a6842d1e6e129c0208f530b7e0fa445288d30a46123409188b1012610c445588f5122622bc41588212d2a09d470c569581261e5e274857b00e6012cb4a86f50df21e5c187815f037602bc2af969b81c608a4a87d50f021d20862c98f4d085a3cdc25380411ea616fc1f488a511a6148c24681231156244c054820104122084025969b0df20c3cb7948219e9a3cdc2538f530a4615e46ff84211b31004629183d111f6231c410881d10ae004424656f780c60d1c162825aadeb0ca4b79c1dd02bd10b67a681bd1ea61f6c3f48765085a3d847b98f690e6a12d4b7985232d3a3d92b79c5791ba110b63f481bd0fb61d947a68f53085a5bcc39a96f504d23b2ab7acf531dea5a947c4ce2f04ea3b2a216cf53085a17842ef96fa885b3d4c7dd841d008216fcb7e83e9114a22c47cd96f5102a0f343f487db0eca15ec2bc96f32e025bdc2d38f8907b64fd478a8239121610b477f8edd2d4a09d471e570380c60222216c579277e0fe427a84fd085a2f627c4c57b0afa101c7c457019f7615ec2bc8fad2dff148c6e684f51b855bf625f84b31f755bee2bd857d1dfe514c7c456f3ade63e6c7dd84b32d3a15e47d696f98a463742b7bc57b0af25a8ab7ac57b0af2164c36288fb2d463eb2b79c7e30fb615e425f8dd11bae152c3dd8ddeade304c418556e386323c1ab32c11f08f906f67a98e7b2daa3d340de96e3094e127c7b48eb92d3209ccb32944aadc75a642bd8f650966145c7cf41bd9e7e5a640de85231e8518a631a8672837b02a423085d51e7e024cb4c86291eca16fc02083e9114a22bc45588b1105623d421a8621037a02d42b282a50f265b82314cf370af202a479f8201041216fc02083e9114a22c447d81bd03ba30c20decf3f0c5215e46e680a908c2190cb4c81bb037a1564b6586651d66373cb71880509d25462b77d46f0d4918b623288d10c595bb613a8ec6add7170401f8246add3148cb1e56e78db604c4196830aadcb0d1c9a656e3807e17042bd857d1e6e3d347a48f431e7e148c1f488a51162234c47d8593090e132c79d945304d23b9ab70c6bb0ce5599e2e69666adbf214c484858287f301742f283f8a8eb51d43a054278a1e509ab6ec16f044a13dc3fd96dba9521612b6cc62511aa207446288ab086a000c49f53ff80ca4ffab6bc79b1ba55b562ec96d380a64daab68c57b0afa5a42b67c0a9040208242bc813f037e076429184ab18615b3615b810305b92c461558b10ad9715e461c8dd30a9a3762b64c5790afa5b1e052863f08855b1636d830aad871e4c2b756c1803e0362075c57b0a2d039e07380eb10255afea8f879ead7315e4b5c56bd8af615e4b4956bb8fc61f6c3de56b9978e2f242a68b3eaa7b03b4a9e56b78cca11f2b5ac45b0f795ace10f96b1ad5a161a472c51511ca229aacec0ed0d065672a02c1270d9250120e1c1a303855abea6183c6ad5b51bc35356ab900e0f12a61d4c311395aa6a8f87a0ad4f1284b4e8e5aad4b018ca1c56a382661272b50c3470715246648c969f915a0f92b4ec57b0af25a5ab4dc73328955a6636c9446ad2f04cc24b56958e661462b49c3db27e95a460328408ad1f1fec3d3568d98725a2e2a58c3090f71e3c0db83b0800b172449b893b10f622b400283e6aa471ff43bb95229da318942e28ed0a9c701bca715689901e1db23b7c80d0edd23ee04988faa0570ab44834ff9854e40aa7f0cfe106320c6c7ef4fe19fc20c8c7fc56878b261232006c48b001a0feab42c7830a795a0e2d38260ad030b149ef567f88c659d2b3ec093016159ee36187f32cf3147c3928516aceb024cb3a56778bbe106c02d83f8aceb189421956738c4e0aac9855671868e0982b37c7850f7159b61a38308acd71f7c3eb96698e0e1ee2ae1c7312b85599e0238246a6d3024c3129369086559967b28f1d093e1d6c7b45663807e00e47ea5661852606cc1d5461f865a187ab2ed45707d1595e2979450aca3011c2e683e8ac9720242c354d3843a534ab21c8ab07d158f609586d3091958a63da95f58baa1c42686cd0d048d55263138652a7d71d6c3864949914225229dec35f06654e9607082272a913b96313864e9dab169c2cf861a9da30fa49d5864e9d771ad430e4eb587ce3a96a2b848a9d3f0b6c30c4e4384d2084270fc0492c51352603280849a87006401093a49a1b218445683e899330f041724b118c4e4e1a47dc52308690bd69de864e84233b94afa821082af06240ab4211ac86592c77295f505ea08446fd80351c850bd6b2b82112cba115475a42119c3e3ad422983bd07823b941df825d0b4a096c00f82a31c3e3a7c02b96431da258f475d8eb52bea37ec20d84551c860244b248ea504720f3c2ee87ef04223b542dd86270556111423982f50d3211ec3278b1111f50bd611c9661104a0bd46a44b1185ea247247dc3bd077e0f045888d391a1a32646a38d430d0625449f488fa85eb204c17a890a9a930ef41df83c11a72343464c8d471a92350c07693ea9c3f590c76883bd07823b941df825d0b4a096c00f82a30bba16fcb1e95f51c3e) (ReplayFast.packedGroup 6 0x3eec7d48f65094a3da458882731e390bde7dd85c104663ea477d83cf0b2a15ec2bc857d10fe3bac7b9832309623d941ed93f5092e511c7858123004e00842d386c50b5a110c7b082751c3a512419d93df05ee21f42cc82c50c563c0243fcfbb008617047d4813f1df615ec2bc84c50826516477f83db27ea125ca238f15024600842d386c5062e21fc17b833b04c121feb4f887e9f773ea47dd8eb9098a3b727e0c0212d053eee7dd96991d8d3eee7d484af1d713ea622880eb1f5122e645c88609f533ea4b4c8fbb1f8212f47d84fbb898612dc7dd4fa99f5212dc2558f9e9f533e8c2528fb09f371ee42b74efb9df61342789c187175513462bd857d09a13bee77d8f1282af049c25281569f0b12c437c45e180c64ea22cac5dd0bc2177c2ca8ecf27fe3e122cac2750b293e361a38309004259c27c2c5df1e753dde02697029e2709d47674f03819a058a77dd6d11e753bbe1978edf83aa058a767c57b0afa388ca298e029d475a747784e9786524dea748c26904ea380a737c3290262390602781648b2b15ec2be85949c4f026c14f4b118eb6512a33fc04f0fc6082409896e70062026c1d843119e320c4478343f981ce116c72841bd81ce39040de845b1d2d06f60738e411c4e3d4c0738e41037a0fe474841bd9cd208cc737867f1d322c447a981bd0b820f4442b88ad1d4639fc761c04707c93a8e07384551c8119fe0738e411ea619fc1fc8ea30bb239fa33fce6f0cfd3a1e2bc857d013a110a737c6250c4e3a1cb648e6e9d470fe473f8bed80a24daa33fc67f1cd2039c7208f5317da3a4622a8e7e97db2fb4713c44b1d0d2fb622c82330b8206f41e9804707ca229448586d31ce622c47488523086a0254737827304d209d473b8e6d2dee37e2588c57b0af21b243658e8b2d2639ca0e1c0e70af615e46d38c1f1b46369440081c285df105c2098f6881cf039c22482ef1cf519feb4c8e8a85df19fc17780e72d923d4c75184471d9e2c442228eb89623189c15580910b760f34020877b1dba5a7476384a7283a21a445288af11520e54469882b123e5b9c05a86531d4e154cb1e48dd8aa620862ac8dcc8f2f1e6c37a477b879a12fc58893ab283919fe76c82ef81ce3d4c33f882105de3a5c3cb877b2d3a3ea23cbc57b0afa17842ef87968ef71dec13a8e388ef715e42be82330b825b243bd8bed11ba18842218027002e00fc1348efb28ce040cb23882910c25bac187816497db5b243bd803f104a09d41348e391df6519c081964691bb0f4c9bc890b26161b4c36483951e265b9c7e442ef9042039cb64867f0ef63d4c46e82ef037a3a2c1348e6d0c4e02442e0823304e609d473b8df900c6389c2238bec9c4f0f4c9bc890b05121b4c15b8e73068e096a703c0a905692fb67488627007e17042bc8825123a2fb4b0b42ef91ba20840738f5307b215ec2bc93f51ce60bbc2228e7e85df06f401f85c1079a0bbc1f283f987f2104c74142ef8c4e08cc45288af26f2242c431967305de4ed26c7c82b2c8d2376410862701ce5b2433f877b007e3d4c2e088dd0376363a46ec8210c4e039cb64867f0ef600fc7a985c111ba363eb0b882b115e2494327827504d2182c1f284451b1d2376073867f2d9202a415a88dc97db194c2a985590ab6373246ed6c90ef61f8c3ed8579088e1ef47a688dd191a153464348dd8af2154c5f68c849043039cb648f531cde5b2413a82691c0e5a9476f477b855a0a9c781467f8892039a246c3e92ad602d2073c0e71cf619fc3bd8f571e7e208404986251ea616ec76187930ca6248c45688dd1c4e1232761c0e71cf619fc3bd8f571ea616ec4108f3f0126189446e8e270af215bc0dd80b5105622bc246c4511d7212340758eca91bb15e4430885d10522372713cf531eae09d49da830f1c32047c6e8c04b289a05926c7ce1d2d4a3baa5ddc4211261237648f80b50ca621060dd96c2904300fc02084511d711e5e7c294531df51dee33f8f57055a3aca33fc45701cd18b631a82a08b2b17842ef84d19d3a514c75f448d883a0f92241c22b10120f1c9e8943a885b55ac1f243f98af615f4210840900ca37e2073c0e71cf506f62bd857d0bc2177c73694531d0505c62bd8579288e125c2cf801926d5039e0de8f4d01ce05c41fc80eb2d3a1f6c3f485790eca10b42418523093e3742241c7e30fb615e47d684b51ba2375c2a58ddf08a61eda216c5791f763e7c25496f887f33d340de80e702e25a74075857b0af20fe47dd8fad093e5bfa1fccf530fc61f6c2bc87351f3e12a429184530f6e5b5c7db41719ea63e6c1fc81710e6a512c7c843f98fb61fa4075876482e33e6cb4e8f8d09523d4c0b880eb1f2105c66cf8423082e389cb688f7681cf3d340de8f532d3a3cdc1e685bf0082039c0b88f8d1f36129c36483e9114a0fe448582331d850fe62bd857d0bc2177c77794531eed05c67a985bf2d3a0fe4b76817087f3010425388fb11820fa20b8d69d28d638aa073c0e72d3a3d0a073cf531042039c71382751d85039e0de88211f363d342168f3700823d4c2df84a707d2229446988150b2a164c1e680a902e21decb688f7708260fe40068483091a039c048867f08c2190c316400d8b261644006448d89060fcc40943f9ada23ddc1fc96a51ddd05c603980410b7e129c1f488ab11ea244c457882b114a234c27485790afa)))) (q (q (ReplayFast.packedGroup 6 0x1d8cb7c5039834655d4ac64fe18ec618720e5cfe11fe60c5c81c41c98392078c0e541998fc21f64b344195833207940ca571583d60712b89c323098a3432b88cba306fe3622b87c38717454746035826089f313e42828bc4a32b4a7c8248421250544168e8910506364652b86d3cf06b95c2e0268084ae132004a3a5341a6822f846ed85031bdd5c1e03793deae0b1d6c1c9500b9fc2402ab81ccd72d86340a9a0d34117b614045e553418a1e14246ea5063a10e4d048315701a0ea424c209906aadff01b426d840cab6355dcad85265844a143c38c816d100216244808843110a250c932819306361cf2b7ed1491e2645bab7dc017003e0222b7cc75b0bb55bde40082250a1e1622b60c0152d815bd62869514adaf5b5cb7a8fff08224002b7ac419083e46f2b61c22b2d855bce44295d2addb20acb3e56d7a006470420a91ca98e331c41c28c56ad9f088cb6756d18456142cb6156cf8a1e5b0ab64c13106114b8e20d842125c55b0e404953baa764ce2b53c02701b1127609b849ca8eb142ca3a8588ad3f05345f556958eb6147a05bc7190e8102ce05b800301655a360329436ad0f240c48d869e85a30b4434b5683845a075ab40c6cb2235598e032840aac7f056400780b4abff007c14f54178642505a67cc22519f14eee31b93baa75b17149d651538a1a454a75ac4a71d691e5e2e18796abcb1434af255c58ff25712ae7c21f2b9d569611095a4a9fb089ca7e55798ab655e246fc4f511bd3ea62f48fa89a1b173468648198a9a206217bc4f505ed1dbe1de876ea05708cc81555bf80820fa2adec5c5270156ce1dd963eab4f1534adf55778a1e56caa5fc227297d508e11494228903154424054b7844252da9eac3bb27a93b0e2e68ec2a7ff0aac9ff54ff808e598aa6ec5692b4d516610e94eaa88f159ca6e541d879a50724b0c3cd12c124be11b892e91db0abc47653598af24d625ddc5bf177550ee2e684c11a194ffe048862705114fd60258164a7db0194a1c48898e6222229bdc5d10eae51e29b7c5e90bd61fca985c6db06561c3a972c5ef2d01499638c8342a4bf0a3443d52578b0e233c2335169835a15028a9c08106de5702892c5a90b4218527ddc7871f75448603684089f93080c0fe81d89f7706b424885690a813ec631b84429f5318bc2e785b89f4717c42054f8980d20852795cf2b09fe14345764f6189fe14345dc4f2b95d6140c58d4f259e4636c46ec850717bd3c8e7918da10a062eda791c4ff0a1a2f3a78ec16503b13c4e25f84c522d13c2e1c4825c9e033c0418c831722a53c06890832324bd3bfe77f92650646449277fc319062e45ba77dd2e50632495a77ac32903b53bc6a9f830a81eb15f407a82149dd7088c0c949bb84760f5c2fc93e0937326e44dd85b895c70874113822315c53ad629196e90aca3a9647988d495932b2427b8ada9d47140c2ab91609d0f3a1c7518ccf02922e72751c15102962dc2743cb3917ea05346074e5b8cf6038c44f889d106a234448d94ff021d1a3634685b89caf20249b74e4d8c921fe43524e4b81c619ec2334d0d808e3432724c09b0541369e3ec87e10f6d241e4058764914f15e4abb48198346165233fc21f0389165610f81c687f30874a6042f7900208949f684ce83870c8c18d8ea6801b03ac0e1969907f2003472e8f9f08a217f40738fb12d9e11147c8400d838611447a68efb07f2070c2fe800d093e132c2a3857b0402082417b8c2f03b204fc07385950a46111472b42f7893e132c2bd85950a9a3712006c54707f2070cb4c800d040208242fe8e5b01ce04fc17b81d91eee38ac0c396b88b2b15ec2bc84cb093e370a1fcc455038703ac77d83cf0b2a17f41778f370b7e241c07381bd07f25a746d381c31cba3b2c7db8f9f1e2208cc02386d31032242c33f48198c4218947438f908387369c2fe8907037a5a740738f370b7e03ac77d82ef0386392c72d8e472d4e1b4c09584cb008e3ad20e1cda70bfa241c0de969d01d63cdc2fe81bd1df60bbc00683cf2d4a070c7538ec71d46132c369812b09423a920e1c5fd0b7e011c1f288a5114e234c40c8e4d038609d47158e0b09df132cb0341c38e6606f42598e4909de07540e14ea39bfe3b1c25089609c9b16fc2ca860f0d3215f408e847c9c9312842598fa29b4f17f448381bd2d3a03ac77d80e7001a4d341a387e90bfa1f6c3b682ef1b4e3b2c1398f289b4f15ec2bc8da70e763c9472684cb089611646d18f230a463caa6d3c57b1b4e56f46d74a9186560c22483d46b05ee03ac77d82ef0af6241c5488d9709ee366a548c0eb1f11241e0758efb05ee0bbc5d5470b8db61c2a43fd68d1865217e78383171d6519fe45283e48b3357fc65f43fb8a465a1c47d400d801a03ac77a400d9df617f420b800d1dd60fec17b85991e26380a1fdc0e710fd003677d84170b2a17f42df890710be039c0de8e491d3a08cc75183cf0af6132c2508a9115260f9c452881511a600341fd890b00ae1b243698eff0cfe3b8242fc9070b7e3bec20b857b05ee0f9c455891310be3bc42658d9690bf15ec2bc885e920f011c74e485f87b64fd4b4c8ee110be3bfa43fc4551c91166602682f71df6105c27487db0fd217f4a9387650b32367a43ec233120e500c49745999dfe1cd477a42f785ee5a647dd8599097612bc7cf8b1104e63c922ccc2f72d32) (ReplayFast.packedGroup 6 0x36b4be7d6c31ab552ee40397cf29765f22bfac5e92fe7173c30c57f182c20cda8ffd0432346099c8ff57ef8a063552bf6cda509e22ec2b58c8052d615fae6ac8daf1b5a308c10e86092eed4cce3818906a3ef0b3416f4fcf9f9e09bc13a91709f9f464413391f6970b3f3c1548fca86db0db45c25245854e49127fccfdd1ff2402285ec2a921794ca62e385bb23c14c1699492f9260a128c9785329a666128425c9328a6674ccc256931eafaf3e8cbeb802109355e8637297a0afd317149fb57e7a0b64b5413a91b8afcb546c5a75781af625e02bf0c7e10fb21ee40cc97e0afc71f843ec87bcafc31bfc34657df900a5ab2a61c8072986535a689c1a129a50dce1b98d12928f0dcc4a35519900a0894a8c5781af1e5e02beed0d3055a46da86ad0d5246a0a9c8dc473f90061cfc1e357db826e125abecd4290c0e5ab2bebc7e70be25d34bc257d58456088c5d857d384565f4611189bc98e331c45a857cf8446087459d57cba2b212b48a35783af962e8cbc18c14af9b068c2a6867eaf97356c60a8d711afe360c0d19198a90756c4a418bb1179214145ee57c9900e1a92a37d2dd28de1a8abe3c13102c15f169f382c2a1cb105487257c3a90656c45d057c1900a5462751c14b1d455efe3dd832f03bd5ef611597bb901216249e8959a8d43201c35057b9830e449abdbc7030ecd5ed63818768aeef201c3509477a9725352a13d42728ee5ddc5e440c9817a03249ad57b383720852baed47b2eba50fabd8d78f044608745a157af851a56a2428c779034221443d157ad861a0cda449d58f112654aabc6c7ef0fda18e4151978d013e0852b9cc8d12e7125262738a6e89f313e4831473f92921cfabd5d3cf2b8557762b695dc8d53156c354576faede54aa579c22304322bcabd4c7771a795e9e8939247062e466abd2c22b0b1119b633685b8af4704c499e57a1827a126ab8fc05d2e3d5e7e31c8006aaef10549865483ab6255dc28885091b352fcea418bf2af3b056c0eb579b8526029abccc807078d5e36050978caf2f05b41a057958db60c22bc9c8011006360abc7c22b2f1d5e460928812af1f087c1128b38a6134bd484284152611338e6758ce50a96338a6e4cdc9083a108c8264dc9a556107c82c4bd5a5924a9c210905489f313e427d85110a0e372227cc4f9179a13b45ea578d8c720a8abc5c54d0aae3662bc4c8891bc95e1e013830aae235c4466b57858be2101a078c0f102f201c2bbfc59b2efd5e0e0a58d70ab7749dc893831b248d3796add8de49a4b05bc0b68d248f8b5d2c3e25781974208646094db39006201c6d9577f8b3a1a5abbed3bb08c1026604c809704295dee31c829eaef351bc96e577789ea2f12bbacb4302a22de2abbd5771bae141c6d7577382da3452bb8c14b0ab61fec2819752aedf4d4caf74d4f8eee353a14ec6390539520e0a4814d180951cea3981eb0296520abb6c50309fe2d42bb5c9f713ea16e2b6dc7fb2db5233e1f888cf0b115da62f48618919f233ca8257678046102abb2c55509055d8e2d385ad0d2d5c560a582230ab6251444d889f1086213cb8a494782da1c644a3576186ee2c3abafc35906ae05e49ef575d83660a7ab9dc7fb02921564ba955e9aeba0d7263fc55b2e7514062808b5d18fe322a280c5012bd231eab6dc2250a0605342aa96daaebb080c1d9575b8c5e19cabacc2f9075d5d5e11d823f06ad5d5631c8e26aea708642c2890111fe210c4259715ae2a064aba8c7e10fb21ee2ab9d5e1034255ca346c6910d19529e18083aea2bb155c0a58583294e06428a5d15d0942452aba7c04f02c15d3627184df02f6102aba5c3db07ae137aba4c23f07b61b942dc574783ce119aaf4c50118fe2d52adcc99d133e16e2501ca01140616e2a54c2fd06b1465e18d9196a8e7140c112814b295251ca3bec06d06b90bde281816f05ee56e425895e88a571df40d2852aae8b473420a91c4ae87143463d57418492574a882d10516962d540a88b328f8b4d7427245018a1214045ac47438db21c3a39fc7430f8a1cfa92bc3ef24ad5cfe0d6849aa33313fc10f855723315cd6272973509bd5cf604f829ea2a705b48a9573b8f42214642881c4ae7310acaa0439b8ef20e6ab67c3852d9d5a7eb4f838506f22d2ab4fcb4f06fe3122a40c1ad0ad2150aa3fc56b29d1251e4a3873ca33351fc2c14f0185f24e9a77fc17d06b9072e77f8f010836072a5fed48123322ff2a40c149029633da8ccc14d18694416882969f17c944160a4814b189d402ea40858697e72fcc0a58cbe9dff3bfc882919923dd072e0e5900aa3330c6c19191988fa70ee438f87d32ba540d68038319206903d611680f4ae6f1564241573582ee126a78ec02703523c72b99c2f9287d5cc617c943f2e5f080c1ae572d843e5302b95c5430a7a06c4a1e4887900208944435429900a162296ec8050b01441677f910c9e033c048824887a852143c4435063a5ba418a8dec421083646f26e3c4f71b8d5ca69c1817eae4f1fbc3f687e706ba0e8c10a57258a1a143c6ae5687900a5a1c2c44c7f8a06143c63f56f590125bd2b91c13904295c8640296f48f2b1e54487571f8bca0ff2b8ec1b7035e126ab8dc17d06b55c6687e90e10826439ab8bc50d2ba95be68489301082a4c42441c8830689532e48288d10b0216242a381e7299559a609b849aaaeb)) (q (ReplayFast.packedGroup 6 0x616e113807b2bc7578c08755c180f6570442393388e7b05bc38b8803078e226c42188e112863bac26784b10e7952d6a5a93d6ab270884ac95859908e5e62b90c0812e41575640295d488831104239585790161edac2ac7cf0d4d614e39284e4b0a319f4070883680a30144a4a584f82ba034c0ef584d8b36167cba6973509360084205584b880e5e14c24c5f50fe5611e9b78614995319ec33e8ca8b08b175c9b55577a5f655dc8455327894e12fc993584384760b4ac20c227304954c6a98835cb07f166c9b5582f80d21022aa0c2270791396e11388071cb60f2241dc6832a8260bc16141539076054ac1ec5a70c2945be8b79302aecf16acbb349f593ea27dc018583b8b3616943395839840a076ac1bc6710f7d40e610d80ad20715e760ff820501965a0cbce815d01dd60d63188672afb31ffcbec570d82fa22249cb95b92e1960ce38187beb063184c30893e0b05f234443b400d801a3d4aa7cc80729f20f12c16c5ed0c315ace2e785a50c624ff430b5331900a5aca986d33108364c32c15c5e92cb127161eb89c4b0130e041b48b8aafff20143fd8d8a9823155c2a48c10afeb13149f957e98c161a8a46fc54911bd0b4631c82d0afbf1734c04579383aa5ffaba1c6432fd12bce1108af2ae371ffcbc954a98e5652a2a82c6832a0951fe3c1947eae0f1cc4b8d55b98bf25c1aa6ec78b29b934161dd8d04aa9f15b4aa755118d2a1a2416f5185afbe50a25e6c6ab2fe92b261c08383179927162f885b8937b54449da44fd855a461227ac4f51592271227ac4f5137a13f456144f58a1e13d44dc50d5b0524352922cb552e8631a263bcb5518f613dc63b4b5789d6140c5ab51898b7256e450184f713f942e685c82ad0556462285cd0b90552429213ec27d10ca226a87ed1ed248a43f2c14d24121460aa485b5241855a4902c01c5e90d2d5f869cc9213097612848af4dc79b8e3752904d2c9241209a48d956ef9ade303c2a68d6c8ad751442b59374a5bb065c42383c2a43f23cc45450f3823e43ca8b7d327095e45ba8f7d1ef300644428f7c4ad098a441a8c1d205235609a495550f38d66066285ed0bd21e545fe1c18bdca0374634910495b843a47da3f6c8052dde4b7212fd01b22fe09d4133921e8333460c08e87e10fb247bc0cc87b90f7a5da4381963329065f842288ff50be6097c83187ed12b62a7454d860925311fb63f087d90f721bfc0cc82d5300e1fbc03587ecafc31f843ec918323de1ee438181992ed204743f38391056a08f431c82d530525f84015948f2e620a8ac14c63905a25feac10c22513595e7e07693d48fdf17cc12e47ed8fde1fb43ec87e72eae0d6c34685f32f3e0ad2350c6a12f31371e6e38bcb303f13ac5e94dc78a06371abdfcd1906de2e82bd9cd1b06de2e8aa5dd20920aa099c8d95471a3f640ec133919aa82318aca08892ea6672014a3886a4a3ef607cbcc51ef8ce2460a168c5f305a1460e99987e10fb260848c1861d2975460e99987e10fb260848c1518da3de2e128c1c2df0d2a045409091f70c3a4cccbf184510ada159c8c1851f0fce0e44a4197312f66418a8c1d1830c3a463499997e30a8e0d7cbdf982798ae395c636518da6661f843ec918d30431c0c3dc580f81022e8a8c6c61d23195ece7d1801f2f653f367ed826d1f99480e2a387bca3070b2416f501fa03e46a48c19008a03f480c8c18265203d480e82482672405460e138826b230548a68d490c9054e48a2bf5d087203209a480157bf823a2e148fb91eea4830aac8c351ef9f9e47bc1559814a31b4ccc8fb9220970b49045c250bda17a463415590a8a4830aac1568ff6a1e7490487982a723c54886bdf922123da099c84857bfaf7e4024134901eaf7f09d4c075333a6665fd4a5dd1f71fe94cce3f397f530424ccc08e94bb08ae1f843ec97beab6317c42368696a43b487413391e0a977114cc1097f529762f566e48bd4a977190c33a94bb2b625faa350d4b90d416096c0f94d4b04702040cb58218fc21f6422b96330f7552ee1af978129753f5e7eb84131fb5376e306860b1bb55fde4318246a97719d4a5d97f6b03f52e4be45641812a5902c0ec4a5096e4c928acc4bd096a128c8ac581ba19e46cc153922ea10712fc2539082a037406c80282692119606685682672165605e7e682691fb56056856826f213d45fe8f3826f22fd47be8f78fceb027476488584b123d547be1338275054e42ca88ad11504ce47ba9f9d6670b9a011c9f95811894247728bad1750721603e8c1826f23d945ee02c805b22f544be894912f095a44aac06d6672a223b0ab40c03b2d01602e19c97c70665460619c9175868e0cda7fad175201e401c7fa826d1ff5403e807827304ca4072807d00f208d45d68ba827704d609c48c05175a40245d413791a6a40309d41339200b01317142df91eca60317042e385cd2601601e2f993dea01f09a480758058076446abd9c7ef0fda008403697b2a52b601426284af2529601694284b124f53fcec028fe51fd212b47f95805b00a13142579082b00b41ac2589060b00712bc8ee580189ce1462bffc04f26e95ff645288b1086945e68e2917904de3ffa806d02904d24032bfdd7fb20b23ff41349010aff75fec8db826f22ed5fee1338275241947be88a826f23de503488657f9a37e440c25891c8a9775f04a5d8d58afef) (q (ReplayFast.packedGroup 6 0x11dcbe4867b15415436a59950d2a79653e08e994d130e29acca78a39947226daca7c19b044e06ac52883b7040a652c0d68aaf0ae602a442a594b87ae0f6407080e33295653655b8a6b136e653451c95ed0cda261aca6c50f09ee653455e8725155528e61eb83db02da05bc51c594d89d213dcba58aaa8f8303fc3e04a399472570c555594b95421f0450c59498e4e0d5ca4c975eb28f1b8424a594587123c02ca1c783093565065a5850d18951ece3f9853531191eb63d987ad0fe564fec9f85110a162de2c9fcce50a1e2dcabcdc7050ed502de38c80b6836706ccbcd593d843e153480554258ab2087ca12593b9016145c3b659398146110ac9bc62f0c621fcac9ac5d50db21c42891d16722120c648915933863e4b32c98c66f0cbe16e2c97cbfd168a05445bd4ddd986a35c46ea97371bb964b61978392b257202c3b6576f8ff61564bb759298e0a176ab27c59d2c9d64862b38168998b3314c90836b06ca335ac93d1c123ae12bc88459258a06378abefc17732394c063f387d90ed9471e98097df238e16ec8e259238df61c042dc592196f60d845d15565aaca648489884b9227d648625d84bd255d33166628b8d06ee346ac8fd14d096a451a874d29121d212b487a591d8e4a138a886d0ad037e4432c8dc28d05a552d610f854d0b0d3bfe9dc8ec2884f50a448088bb084d2bfe30588050a1a52d2572caff00fe02045724aff95fe01ec5a844858e623bfa1e9c05b07a6205440984852c1d51d6a3a9452b23311a491c588d8dba126a45bd88d116d645e2d3859f0c296456360861cb22717bc9b1591188d2102ac87c3190646447ac86d13f062e4952c85d36730f56426a68810ab20f0dac8fb57abaf564e9ac5ec80b0d5e62f2c82c59d0b5a1c42684c36b1a11640e25f95beb2030c3c68658ff85d6491aaa1c57b2a856206a9f830ca9371b24093949ab0ab08b40ed48538b9a56fa088c04b3101042e08581e702211d063ff889b113a250c48d98550e810ee61dc816d10a563f63fe81a30aa6534ac7dc72b06b60d7417e8392a94f1e24a5358f98b36169c38855ff84ba096c2d295feacd303fc36e9668b1ef219413f58f58ada1efac79c56d03bd4a56381876aa25f4a5489758f1af42570aaaec19504465572b94d729042955aeab580aeb1df08f415a58edaad602ca948c4a1097243b2896d27d252212bc896570f87065c3ac75cbe107023622c21c5ab0b46185ab91c5a50b3a1852a62c23d308551d69cb93548ddf2224adc9706864b0de43778324a63f0efc0ba972324771c9c1ac50e18ba617b430d50b9a17248ec8e382a721c14be616f847b05b94bc6234968ca2970ef41df8329060925063ab94c49107220c8b292f9095e4c7a441d14b0976129497843718446089c57740b78a1620043068371049602dca3a894103ca220a32ec65d0f7163a6aa89616b1cf55ac1f14237846e024440958e584de0032c71c67b0fd955b6ab68930b1c31b049ee58df823e0b82c6ec5cf0d6e19cac6dd5b901fe48e2c6cd5d527a25e625c7c54f171d635e39284deb1ab1b043b658d387821a4c3f958d1845a032c0ee58cf8bda101a0d8c1b50361631ec63879e9cf33d2c79a84c11cf118cec5b86330a8563360a48cf4887f62dc2dc843f0a85632e36b86d922d163260db878f075d631e4ac88a1079163167d384af1edd630e2d185b50e1163062e88708b17f3dbc1f68e368c670f642ea8632836306c40184caf995e0b5463a5521aa420f1ac5ed8310fe562ee0259374aa0306dca8058b98ae615c46e658b78f0e1e2c2dc54578b92515ac5ac01b005a05829b9c01726e562ce2f587290b7162c62bb85711b6d62be16295b8b15b0b54adc40038aee15cc0014faf897e3ebac55d88b037e231c47a855e8c6718cc2dc58a98082622c46083e4b14f134c7ba46ad8d5a1fcac52c8d91275628e2bb8573012a18ac21b5883b11e620cc4a58a1901e1c943b2589f80420582c4ed60d1f4d626e2b985710ad236aac4cd3690de64ed2001c8b5102a2314452843100060f92c45c5770ae6622ac4ac5730ae26252a2bc4ad07ce515c752c5730aea1b24243455d8ae615d436484a90aba3a94243455d8ae615c43cd84a90ab9625e010943cb12715cc2ba84ad0d92624c49f58958f361572c49d457090d624647388b6b11f15dc2b98625085d58be2bb85752c5d62364738514b117024c2185887a8ae621ac44c1bf0abd621e2b98575024e1222c42c431310722c44785881826600c2c3fc05b07ed61f62b69836b0f7189421a58798cf6155c998483b81da20eaa08c237282161d637d87010d1961461df87270fe55d164039850a47301bcc3c46138c2618442dc52378e4a1d9a811d2372472106c81151bdb0ea46f4ba24b0996e601ec58458798bf2102ac3bd403048d61d68038fff08264002c39c08100fe2b9ac38c72d09c961bea9f8306ac07172cb01586da06640c4208902eb0d701ec59d46dd8dc21b743f951d9895a4762c34c5ef04c14d4e9a9839eb0cf1b5c36a87f2b0cb086c05681c6a9cb1ddc2a7879ca8bf089ca724f2981da517a793cf291e4e0852c31c1c5109622641e1553b900e08aca9d58618e461c842dc585f878e07c444d88432b255706113836b2aba5692336c3812b81197632e866ca92f203ca4b87210df61d9aaf1c2272bc56176b3e93932ce9) (ReplayFast.packedGroup 6 0x20cc0cc8a1101c20eda19ec8cd14f625f41148199142203843fd85710a1e274c38b83bb004a16a400e83d707b646642b4890f14e611d438a8a6314be263423288cf14de570c1318a37135a0214ad283b900fa0cf42949016898f29ac106864314f61fec2b8850f13a61c5c0cc8a1107760f541eb83db0d4a11ec53f867d224a15a4539847714be298c55b85812996240447e891111b6233438a94bd29ce29bc27389ad02d6080c11288232d0614a409f84c68e33190c53d87fb03322844376ca3901521a94475897c8d4b143c06689d2841b143c37686a5041a29fa376d1990d4a29fc53d87fb0ae2143c4e98717033228441dd83d707b6151c2b48a7314d62864376879d15061b9c3798a272612240447e884311d2243c5c78a6f2b8628dc38c89ac971f203c0cc871f171e28dc523838905f26522984c54714f61fec3528a7f0b0e08a423d897c943329ac2a3919914f61fec2b88717033228441dd8957129e241448785810e2a263627484eb2e9629ba475c0e104524d7c2c346a591d60664508867d0d4923ae53d982114f6143c4e98a1914e6152c0cc8a110fef19f4999450f8a1e29ea38bc3d907b61de44c6450fa33223ac54187f70e2e066450883bb07b20f6c2b8821f0ab2143c2c288fd120a2444af9898ca3330664508867d0d0629fc23a8a628a1f143c4d651258332284407080ed12fa294623b8a6291d729ec53588eb07b60f64a808a47034226b40a5919914bd23ae5358a7b0ab2087c0dd8793005e0f5400e83d707b629cc2b7848114de570c3928a372e9626b40b0816d09d2052c8a7914714be10548ae44818ab2087c3fd84eb090223ac2c249fb93f629ca0ccca6b14f606644e98557043e261c5318a5108f629fc33d8805280e297c481891b14fe182c35347ed8a2e59e4273419994a20b5452882d914a227cc0cc8a8714fe19244c38a630cf616842d7867326121a962a38a6b14f6297c27f87ec833329441eb83db0332570c537898714c60b649878a7f0cf6190c53d88050d4a297c499860b156e0fc446897472d0d066652889f301e600942d0802b0b5e0f542d483d705b2098489294330542047c1698a5f0c3206648de8241144d449653f89f30b4216bc1ea85a907b62a1c3398649023e488480f91250ec64f749828a6aa61f0f541ec80cd0ada1182984c0cd14714c1ec87990c952b13dca8a4a4b87b20f6c525950115294b7ec0a827530314b0640281a3029264f2959c3d707b605b40b78a3f2b862b12868c6492bdd41fe03d89aea0730f641ed968495bf19ecbe04ad18e4a5d2a38cd15314bd1c5e1eb83db0e321c5c51b95c314dd2abec288725146e29bc27581732dbd29465288aaf05ae27ca557ca5114f60f641ea8aaf12fa261c5318ad114be2adc23080a90056007415280d9143229cc53585490452160c481883329652b4632186690cca27cc5438ad1041b083452f4ad18ab22b4256aca1914e52abe22b8aae95a308a43fd858711fe212c1ec83db30ca40e4a12819b14e61dc42a246ed8ad229cc53586ed29c92abe4c38a6312fa29ec11480e3155e15b42b48a8714e657644818833076f0edc0874aaf94a20b5c5574ac18a8e160c55bc4ff14d52abe4e9897d14a200ac00e89f301b202b452f89f312fa00941ea801d07ae1b040439719237a01fc5c282c5302d2a86541850b8a165f62528c98714c629fc33d897d01c6294454387f9154220dc52f4a5192fa0edc53f898714c6038c5288a7a954308844d64a5193f629cc114810f1066240ca56854914d527ee1ec83db0f06159c29e49878d2a261a4c6ca470eee5404539498787ae0f6407f847292e7080c0fe81da876f25f403d89ac841b261c4b983b7041a294401283d5003a0f5c28b8089261108364c683b707ae0f6cae18aa1101e1c94ba584e7040607f4106934b03b627ec3ab934d156e28647a685b30b5e1acc3f98791075623b412f468987ae0f64344847293f700941ea83d707b627ec557930f082a50e484749fb956e1b044fd4ab7804a4ea2557c02507ae0f6c2569307082a594c83f4aa194a20edc2d985a107aa0f6c384851f14af4c7497a84ad2659294627f8507137d263635d898c93b74b4491882a92369263623d83b7101a1ef43c2898d09fe1efc360802507aa16a400e83d707b6021c984851f0eb63fd4130899bab86145a4c6c98d01ae28e24c6c5b3004a168401585af07aa16a41ed8a0305424b4495492c113b648c425782ab2272594c86843b794320f541eb83d907b6263456885730a9e2b7c406866508c2554c3de80a9019a11d43c28991154a295c07183b7034a29ec113810d10aa53ec416816b0f8e2334273846707e22b124c6ca1907aa0f6427f85550a922b543328461019a263453988092bae4f44aa04973930e00bc00e816108f6266c01283d5003a25cc042807d14a22a8483284af1fd92a8625584a71fc929461ea83db1fd241fc2609060943306b4abf49fb87aa0f5c97e906508364b7a4edc3d507ae4aa4959841520ad261e4ed8ab714d6653410289fb130e652c0d68aaf0356066c50c4a3987aa0f642304a19901208a42b98a51076e550444f8a3903f127ee50c89fb329e65340d68aaf07aa0f6423086711582152ca8d8a6a9433653cca681ad155e06ac5288a6b07aa0f641158809299a286416c8abb0792227448d84610c86))))) (q (q (q (ReplayFast.packedGroup 6 0xf54833901304d23ffa017c089004a00ac2d4826107b6104c80e9081046a0944256802f21221aec55d402f87b6420425686c907b241e42e480850e6600bc1e586251216229449b939d2b7e1be43cb8fef1fb60c3cb09908c87e3022400e80250206021c2d485b70b420f541eb903d207e104c9b19046811302241f8847b15350fc623d8081138502264c089b3135d00ae04283f1003a0e2405b83d707b6570c2db8505004a0224266875b0ec62114111802b158e2a6c0b7808125b900ae05b801d004a02242db802b145628a40b780812dea28b2015c0b7114611e416c82db0b66020401585af053e523c11185b7005e009400e83d907b62a4c4fa8a1315163f3c0b7824105060f0c525889f112e56cc9f38f2904de476c29491d48b67088c2db85050b662a4c0b792dc8b6716dc28285b30b4216bc1ea85a907ae46f4b6182411405228e05b82230b6e14141ea83d71146226c4218981032e06540b78a93237a0c8cb8048a3816e088c2db83c2908b0fc40428505003a009404484cd0ec60e2405b85b707aa0f5c4e189af134a46f4120899f05b60b5c4b789a3044e01fc4518689906622741e143f187e2270c2db80250b420f542d4801d07ae2a6c04486190102269c81e43f1816e274c04283f10e32523c4c3944f07ae0f6cae18689108a02044d9c07f12dd21162db83d507ae40f454e903e8d1326bc549816f10890fc6a2783d707b6570c2db85b30b4216bc2d4816b04161a2442289b912de26cc4d7807f07e1211611188451303020403d8980908b16dc28283d507ae40f481f8197108a20cc54e8a8b27a6260254ec4130d82411a4e9c0850e4e203c4e98a9d0d821d9a54ec01d004a0224042875705b2523c7fa4a6f8b6e5bd21f8c3f1207d269e81f8413208d266e20a8421251116de28285b7016e29bc1eb83db06d2266c4d34a8f816e2a1e28297bc950711cc23e4a7b9302089c28288090b1229ec4818a8b1066261c4518a1294ff202cbdb4a7b81c6543a539c6c11fe929be1c080b694d72e147fc4a638fc21eea52fc4212479294611680cd285d1c66393835a8b0b1fec2c24085810a147c2828718810b1414012801d0a3e0212523c785242d28e63ef87ba83c7078c9a94a3784465e62042c0850999289e0b78eea94330dec1c38b0e94235aa4a2c49f385f20cc24e9c5050b6d271e06b81de936f1294976497d893e450a282c97d09d2141456889d28a0b14144f989b68a0b14144e38aca8a0b142428249fb8ffa578a4fbc8070d4d25f64be84f109f62a3a4e3c9f7138e26da4fbc4e915a2271c4f9ca8f0a222af24e3c4e915a2271c28485071539271e2748ad1138e141628289ae93a72aac2d985a10b5e16a44dc8507152526b6ac894cf2b59263696284a1255d25f64db84ed135d25a60d1993c876f241444a83b68eef1ddc3fe87a0911b2234af04949815a534a493c2090fe5244615691b2919f011c2e688ce91b743a486e48cfacba5ba2466c6bb05cd21c63938356904f06ac1d5479da562104c964448f8aea15cc2474433a5d612ac8a243f382560f8c45288b111a6204c21983f32c0d16de2db8719823e13322dbd44f099b16841ea85a907ae13349b19062899b16842d484cd0b6e1c649b1873da43a09d4137917c8e331c64bf544cd8e7a133438c908704e6400a38cc5a10b524d8a266c3d720da0f6cae18a9320fa133438c9043071202dc4d78a9d0446200ca85473d87ae0f6cae18a930e321e744138389016e26bc54e82230e7a2a3a413c79d0b4216a48d1827526c64a623cec5a10b5209c413b936323c11c668d99055145209044fb8275259216842d48e9f20fe260238bc54b2db91bb69dc83e68dd31714155864f275624c2352c7df0faa1da22f1c80b2f69143e11183812f31131e40295d50cf65ab21dcc0950c565ff2106d167095e4c820ccc7df0f7102de1068a8713f6066450884c714c603b43418a7b0772274c10f8a5f156e15c405b83bb07ae0f6c0d1854d0b0623f4466950510460fc40b58a6f08f6139c53f87251541131e23b80b6877302dc528820d150e02dc1dc9433148d0ee60cc8a1101da1a0c1068a8714f602dc23d930f14fe190c338880513e60a0c43882c0876f249c3e194b4816f06641728199142225f4070820d150e0eec1eb83db101a466453583b70a8e15b42b389d314e629ec10d81a30ae611d45318a5f158223f4466882308ce05ac1f88a6f0af6570c2738a370fbe1f9c55780b715050ede535820d150e19948cc8199142225f407083bb07ae0f6c81c8a3914e629ec23a8573045215245318a5f076e2adc4e98583034623f446688232aa6119c0b583f112910ede054897d041a2a1c0cc8a11005616bc06b829f13e62ffca868283148d0cf627497e0841b143c4e984c70ad20cf4528833d0d4a040c539820d07720edc2e1864314f61fec2b8850f0e2e066450883bb12d20f2c1ea83d707b61a0c07686ed14fe19243228a6b0dd2297c55b8581299623f448888cd0e2a119c23294bd0bc629bc48684e7104e26b40b580b3044a208c29490cc8ddb11ec19ec4c7077229ec3fd897d0452161c48088fd1212210c376833d14d51bb61dc8a7b0ff625f4114858703322844a968a7e898f083438c83b994f6143c4e985470a962b521dbc20d0c8629ec3fd819914221bb453d87fb098e25f411485871206) (ReplayFast.packedGroup 6 0x146227ac5b5047e168c2d8823b0b5612144bb838909e925de11f823b090a16d42d185b10b5621c427a40db81b62a844d540db9012566ca8d889f113a20d448d897705ce264c4c180a901ae284c4ac823b29f6042c06d8073298a5fec33a89858bfa1a9a4c1c97713260b9c4ac822b1306036ca628675142e60924c1c97713260b9c4ac8a0d2b36227c468951b132a260ca73842b130a15542a48557132e262ca3f8970932b0a94acd889d1236227c4688835112e202411583b50ae225645068a0f13622626087823f047608f433d8e4b2b8e539ca6f86a7079e17f42dd860104de3f3c8b994110d9e1b444874977ab36227c41a822b09d2256411d823d0d160b5c35d86c105a6036c4c48977132a043c11d823d12b21a2c16980db1549265611d823d12b21a2c16980db0046006c4ba8aa5010e29024bbc23f0476121411e89590d160b4c10580db1012283405494fb12ee5d9c4bf836930a65b444ca4989847608f44ac868b05a6036c4048aa7015253ec4c44aa792b20b5c11d823d0d160b4c06d86c10d76566c44f883504562834553898313f2043c039901a954f256416b823b047a1a2c16980db0d821aecacd889f106a08ac55293d3131326242758984954b01cc2da85a30b6208ec2d5823d244246344ba945f2ed5264e4048959141a2a9c4c980e3141e2702509ca1312e12a862818a66953b1c541ae4a9b81c6578a509c5571309281633d91f693cb29f44048ae114b228142d185b10ce608f44f290d50ab2284a54cca9b159e2a644f14a9b9536277c2a489d8953715342ab8aac953315445594a938c1629ee11183810795290611e8a6a945708ecbfd49bf81c626fa513c2272f31288e1c186090795288600d85a326d5287696f98171f95256e33d895a9437082c1694a158c860ad2507c38130b5283607f86952989282e35d82e293eb08ec4e590b104d2434a4e5c23b047a0a9c8f98269246525664ac89cb0c86283c35d8a2108ee285450e89e98cf608acc12495992b20b724e5c95905ba08f44ac89e91343047486a4959943a282c4e58959141e08f440489a1144627d44068667141a0ad40548d130a8e15343de87831435268650788091416272c10e823f047a15644d08a0d07660eb450d877131fa54940548a178c8663ba4d0ca0f1416272c10e89a1142702a46894a11829201ec0ca4a0b92b2274e06b866931dd26864ac8a0f31de190c3338a230ef254924acc9591342274cc3e89ca941308fc501d2d3236a0c6492849d3934227d45068959141e2884403823f043a280c19b8333027e0d7c4e94a03941228ac4d089f5141a283c504821d1442201c50589d3878e227c427948b0a8e26844ac98369343256451189d31396280c5048a9b113e225c427888b1342286c1d98a0d2bc226b45098a1c935b04fc18d8a269343283c0d18553135a2682501ca2313a6272c4ac823f14220cdc5018a1c9423256411f93bc93a7256411f89d306be2904505ca0f06ee26824e9ca23153228343bc8a0f1442201c53d89a1142e088c4a28899122a1e8c2aa8a1c92b328845498a230dce283c40389d313962a645068a7b0ef21e7c4ac88a12d56283c11f823b06be2684c61836b10e2282a4e9ca9314461b9c50789d314362a743bb49d3941e28845498a230dce201c1d98a0d0ef2274c5084a9d92b22284a2c47778aa61dda54dca0f2b5a268254cc23f047a209a549c23d05ca033c547c67105692a2e3818164950f020cbfd4a7b847a190c537c0d70569292e3fc86490f3d29061998a08947f088403d818e945b1b0430b4a2b82922682514c7f921a1289e11f990d2375287e90891bb04ce41721d9c1b70765284e2ac821f29125f3433f8a0d1436066c1d94a038ab2087c09f823d141e251444f884f29125f34506887b143527d611f823d28f5274e2ad8a1693871a3c16949bf9006578a4dcc4ff2a751f0e11285030b111e9e304899e8f4b1e9c3e187a493670074c5e4585843257842ac88912ae624140c48584935f134ca7140058d96001437c49a5875e0eac4d1c63d1c4d267e115867b0795264627b8a26930f0b1416f498196f619245bf496f8e8e1d4c3f948a3aca604649d0806100be4eba422cdb11846154c6d547978fce1f643b2433d8e4617ea106d21327320cf4106478d83fe60e22dbcce51cae332a2d9c7fd2d520f122d7c5591cad16a600e87890f1a184a2d0c99700fe2a7a294c3192c05141601d93ac899b12e425192ec87e312d4259849f25e50f6e2a8855b0aae37b210dc21f043a086c58b43b3847e08f43c783b287b3087410d897a87af15643d143d58a3e22221e5c8072d5d02de05b904d08364aaa05bc4150826416200eca8f1532007405b8a8f0b6e14144df822325665e6444d884330450946403955c8113088cc2c8eea810b17241f3402f900a57aa015c8072b81009620d9278803b00bc00e8089005602dc0128a871321009623c82d9004a0944125808484a32a1c50f4085950e287c2db80850a0a0f5c1ed8aa51e5221cc42188852ba62b1439284e7137e05ac1118196805f2a6c0158a410112270c0b680b714de2b6200ec02b003a02dc012ca87147d0076044801d016e040c53d8a98803b141400e80250206021c2668089005616a4130808507aa0f5c1f8875b0ec65c04128802f20e24054134900084a3141426680850ec6)) (q (ReplayFast.packedGroup 6 0x424417884b14820fe22d0c5a107af02c406d82b705ca08ec3d1886b00e60f5a435c0db12f6038452283d9056e0b7411e82e50cd20ad40548109105e212c29694c08f470f6405880db056e0b74172823d0cd20ad4054824d28b263f444f88350f4625e4070810912b218ac04a962d26da0a2a3d1d459112e222c44f8835109e63f41ec83d101b608c41e281a12bc254ac2ac81c1012a58b44c78125118a0384084807900ee206a3b9c11f2ff51c5608e82b487af1b04bfd424d8162036c15b824d13e2281c4f78a010ffa08acacd889b113e225c42193e715420b741938f2907ad0c9e9f380db064e13d6a9e83d788f227e2193c01d047e08ec06d824b13da121450085710b6a168c2d885ab057657cc38a835d06ae05ac1af89fd133a46241cb819704ce464a160c1ad0ad26342126c24d01620c9c54289d1148a29dc1eb80db056e151c2a58a71035a274c16043d7950a1fec3bc80db056e08ec11e83d7056a190caf78957112a53c453881ad0ad2482c8da98d104d20b9435b92ce87af036c05480cb11d625ea193c24d01620c9c52d89e715ba546cacd88970a8e13d405483d731a206b45698549157d13d6404857101b60eec11f823b047a13d49a590b1216e430412582bb0732290c54e890e89eb202406d80cb29fa265a193c24d0ffa0e5444c8915064e13d406b87728eeb08ecaac44f5849a1ff41ca8899122a0c9c27a877393c615544ec44f5847a0ad43fe8395113224541938547047e08ec9a583d705b663443b9848506aa0d743939843072613d428c92088ee706b406d823b0ee6092c22492068ee728f42a58a3a87af08f415a80db056e008c11d801b05ca1adc54343958792566cbe843278ffa093405880db047a0c9c3d18643056a02a4a8d89e301964e944c743278ef2546c52a42c1abda0b92126c0b101b608c41ca89eb07ae07b40d0819f033a29144b38a5528b21564a2a889b113e225c44c8881109e4f9c48a89890f961dd43b982c30582092c127824d051628cc436886b12ee13d440f890d06be289412286f1029e0c9a4c4c7fd047e08f451587a10c861b9c15a80a9039204fc4d643d781620e544f58aa5113e255ca2c8a7707ae212c47f958e87af08f45228a770ef21fecae7898907ad2a9648280b1072a2a94ac78a76954b213c4f5823f047a516444c8915154a29542ac95cf0cfe02a409f82b50c865a3c37389ad866e2894c8789ad23252a961e285590ab62aca4f5c23f13e227bc50087fd28b21de40d08559113e225c44c884f1116245433f95e10f4204fc18d86e7066e27aa4fec0db077608fc11d824b057227b424289fd133a15d4ac34aa181b60adc16f4a1781b60adc11e88ef856a033c172452d8ab6299a1e2d459113224543fe81a1047a57bc4c494d2872b2a141ca951b15b90e56542821d047e08ec1ca8a43090a2b3456e97bb09e62a7a1caca85043a036c11d824b06d2481c1e1889727ce3ca45548a4108722b4a058c23f047a0ecc1d683ab132a1dc40cd81ab078a2a145218ad313ce0da40588395148214b21cac8ef11424ce456e40b181b60f144ca8a4304960e540588a169483153456e4a17847608f48f99177241e506c2e39379123a4e02058c395078a2654521823d0856036c1258a0704760acc8f991772162506c6638a07007e02c2227c0412c2d02c606d82b7047608f433482e50206591c058809323e90f1606d844f04960f12227c23f047a0eac0d583ad0ee226541d98a3513da28ec22789cc878b08ec4ca83c5061e0d8c1c591fa889f08742a998fd131254921e2c395076608fc11e83ab035608ec8f9819b01b6113c4e889df0ffa0da41e2889f112e22549f38f2911d22574a7048e98a9e2762227c23b22ee08f48f9839511d2483c50b920b089e117490392052836500cb334a2b843a549250bc3b3142523a61d988e91427156c2a98aac91d30e541d9823f047a0eb43b883ab035608ec8f991f922ee284c32182b50152066c4748a710ffa534a474c23b072a0ecc11f823d075a1dc41d581ab23e647e48bb8a130c860ad447480a90336071c06783d891d308f411d91f3072a036c42493e711d23ca44ae93d8942727c44ff89c906d2154c10e98fd0b66548c01f83190b9661dcb394a0da3e60aa48bb49b1847608f486a920f2372045c133905a932b08fc11d823d075a0eac3ef972e932747cc8bb82a9241d26263218e06930b08f48108ffd14560aa435b905a92b308ec11e91f304ce461a263c9cf015a25e21dac0db047a0a0c81042d991a25412086c2b72745036e06d8a7712b2283406d8aa3004608ec00d84c705b21b044c780e3044e0ed4054810d1066021c44e8ff506be0f0a1dac9850476256426382d90d820ed4011823d0036021c8c649858476256426382d90d821aec011801b010e4882263c0db15ae131c08f811d2fa2201c4ac8a0d01b62a8c33d83b5047608f4a6a9825113a463448d8984898f0ed415282e6876b0ed44ac8a0d01b62a8c2bb8a0105aa263c071822705ae2b5c40394d5113e225c44e883511a2246c4c440db81b6256408f82d90b4608ec2d586192ff5036e06d8959141a08fc011823b0036020c2638ff506be5b0c4bd8a61135608a403d93d31062210c0cb816d02de28d42428a6c898f036c2fe86c12f7a036c4ac8a0d12f629842638a7c931709ac8be4983890a) (q (ReplayFast.packedGroup 6 0x15d410e823d016251ec52a81a101b619c415a80a9019e263c07081c7113e55041e1880306be21c456d41c78162036c1dd823f0476213c0fc81c702d60e520f3c2dd047e08f4058947b03ce066c15c8671056a02a4067959b113e20d41d989cf12e20694a5989df288e275a1d9c19b047e08f4058947b0342068c4bc8a532966511c52642b9948a06844e841e785ba036c1d980e103ce0fe44bd41e781b60ecc07082dd03ce0fe44b841e781b6021c1d9959b113e213c15c80e501d203840f382dd076b08ec8bb823f23f20a940588793046208f433882b5241e02a406786270b8e07044b18653024a010c48f881a87670b7411f823d016251ec1d989cf148a202433882b50152285ca69880d07ad0ece2b8823f0476121416e80b101b60eec15b823d076a0b944068667056a02a41eb83b308f2087c0e38823109605ac44c835d2b36554c3938a6d0ace2a0453888df14cd11e611f823b090a27444ee945509ee26621d9c849112e16541d943d78162151c3de878315310ed616e80b10ce20b7416d85710162036c1dd823f0b4608ec2d5823d056a02a408b97fb0c2e21c439383d927ba0d743df816b0a8e208c4248897038e0eceacd89d0872b0d742a3955285bb0b7450089c9043e08fc11e80b128f627bc0d08087072a0ecc1da43c5843e501a1dac0db13e2566c44b93e71e5227e423c8aa0876727c4acd89fd113d0e5626380da85bb00a400d82dd023a036216ec23d0162036c15b90d50cca0b7a084c89d078d021e084808703c7078c058408785b608f4011801b12b2021c81041098212036c15b89f114020b7416f8809072a225c9f384f483c719c41eb410982120a9406d82b705be08f48c3823b23e6256413490212466045c35b90d482130a9400d802901b208f406d82b714164352058c1e302120ecc1e280b101b614b42d08283076a154a2d0c9cf0ab22952296c52d13a10ed61e281e307660ed4058455383c60ecc1e280b1054a168c2d8823d0ce648d432489e515ad0ed606d87fd072a225c9f3888b2a7a11d452695d113ad078e05882a501b616c411e81e30506461c1da8553019a42dcc6e89ca8aa7036c05882a5098f0adc16e43b5847a036c05881e3050604241e282a5056e435491a80a9019a1e6417184750d821154bb39233245648b42098a5d29fa25fa0f1c3b3078a042452a8555149d042605882a501b60adc11e810903c660a406682dc83c702c41d981e3148a04241e282a50b4616c41da96e125a10ed62b48a5514a608aca9141e3821202c406d823d050648c40f184572469078e06d80b1054a0adc16e823d01620334c14410987660f1405882a501b600a411e801b021227444e7828303c660a406c811712b20ed20f1c7790ffa57bc0f1952482130ecc1e280b101b6042452282830342154a084c3b3078a02c406d823d28b2227c44b884f27ce222cae885a102120aacc1482a9039246d422f8a55149e46ac25d9454821302c406d83c528b2225c9f38899111657442d08915113e213c1d982a5047e00a400d87a50dce1dd431580d9098e04249a18a248eeb0f143d286e7076602c48da8a09054e0424512462b816226c405883b3054a16c411d845d14aa293cc6e94550972460a2d0c3b301620a9406d85a30b6208f4a9e8a4d0b4248d423a86728b430ecc1e280b1054a00a411e801b0c9260a452c847901b1154eae88891111e222c4278875129e6194514897b14fa11e4a9e8a6087670f14058823f047a0ecc1d58995035616843158a3b139a08742a998fd2482548a315c23f047a0eac0d583b3078a1dd4509862a8eeb08fc11e83ab035602c43ba80a901b616841e287fd03360eb43b8823b29a61e8c1258a0c8f47549411589e28eeb02c411e82a50b4616c4b7090d48c5723a44ef45a1847a265451a80b10476168422d89930c0b092c06d45a181620a9406d85b1047608f486a98dd049627d48bb43c5878a265c05880db054a16c411e85a10496290c4ca8a5b0506461c4ac8269204248cc08b98dd21a916861e2899701620a942d8823b047a45dc8f982a7055242c4907811731ba5fea1e2c0b101b60a94b664327ab3655044c7424d86c263fa084c23f03921e9409f95cc8163042412680b1064e16841e282db13d50f1606d83d70c860f145228a7d0cfa1fe4302855328165632302c10314ee156410f976f10a253dcb16803d1b1e232a1e2c3d70c86036c15b82df0c0a29641e2855b15711816a2c8899122a225c445821d0ffa036c118867d2eee1814305860114920f142a983d10ef25784a95879f0d9618aca9b962c8b430c9c08480db150a281c10e82db142e2b84321867d2eee182c54f432782120c9c5428a0713ce0b6c50b82c115c2190c5698add157e08ac06d867d0a924cca193c1090162036c15b83f913e227bc16f87fd08f20e544fc8a011136227c44b868301da08ac42183272f890fe62d185ab1d3e08ec3b943d9afa629dc11289aa87af036c15b8a1705bd042606d82b7047a0b7417289d30cd20ad4054810913a2279c9d28970821302c406d82b705ba0b9411e8669056a02a434c824d07b20f5c52d8997034203841fc85a1021225643ba962d26ce19422d0ca85047e20bc419884b113a07041e1813f06be0dd41988a2e87f3036c1eb899701c202c452d8a8507b20adc16e82e5047a19a415a80a90b42) (ReplayFast.packedGroup 6 0x272c4e0969d1392130c0b849c99d3213044e449cb8952129c4e4c4531ee527067d684bf08a63d924d8c98f0a8e1f8c3ed88dd0f765b2a46ec98f0af22374b458c3291bb15e446e49ad931e15e467a8cf30a9a2fe20b8ce99095212fc74581711cfd26ae3b48de493531d5ca25499d8ec614624ccc7630725265e640854b18f126562aa8549190d263e1048547040207740ed80d3131e5a742bc8f4308aa112c22d8f371e7e3d5c25385232db2374cb1e879b1e0e259c7ac4993964a1554596498f8a8e080410481dd0fc61f6cb5a49898a8e5aea4c2cecb1ed23c447cf82f71f2125fe7d683231d8d070e0e18e991cd20c6473941c383863c5418b8edc8d731a542be83c12cd11ab63fd95168cc71ae435646598cb2198c27a497b8ce260ca4bcc57921e61c0c40587830f6e1fcc4bbc65b0cd61a124bac0492ac125c638286fd09e925b6adc888892d714242818dbe92cf04c4196816492cb0c840c2949a87730ee4761496390f60c32394c72902ee13824aec0ad2a5d25668b0933b228d253e40286a6929719f41e549278ad206b4c2a49258ba21c42486cce119ca13ac66f48eb8b9e19ca474cc7716ae2d642788c8291bf01b47c441b7836e1e3cbac48cf815a53ea447c0a50c7e0a7a43cc47708ea0b9a43ac249288a17bc006486ba3760c6c8c94855910a5e5a07ec0fd00611ca626f88890e520c22428d42d05ae59122d5c5ab0bde17b40388030905f5eac91c97068fa71f9c3ec87668f8f014caa347a78bde18622f8c5f13091007600e99228f4b0074c984111803a0442319c01d0c65197600e865c887f007421f47a3803a62da3bac01d316506c600e81b0818b00740624741803a33a238ec01d2f391aa600e98308d1b0074a4b4685803a6182340c01d2a0d199e00e98748c27007430940c9803a0322326c01d16f9192e00e868c8c5700747d440ef803a03ba30bc01d2b91181600e93ca8bcf0074a1545b9803a559a05dc01d017516c600e86848b4300744a54595803a50020f0c01d03c1154e00e93e0800f0074003452d803a4d6a294c01d26b900c600e803089eb00742dc44cd82de202454a44c78f36194223cc593270d0fe63658528805b00b400d816487af18243a043bb8de615543d043b7a13e0aac8b843b59f9e40347fb43b380820f8a1ccc207124d071e28181c6872f089c1e343958ffa55021b8c3830f4d0cfe25a84cc864f15341db42f7894e233a178c7fd2bdd0b7e33e89f685bb089457f42db8456636215ec2272e890aee2e8982a816302c480742b990125e92143c5c932050a16115837085072024bff42318262452a0fcc01d056e036ca4841e7844a0bda0f1c21f2015071e10c915c834b086435440e9900251ca072c5750fa502c61389200810712f4c0e402986fe4992011c5c50c95002611e80db0046002414181e30d821aec91990d50152047423a84552ece48ac916841312fe2a5ca868a888013078c01180090162036c1dd823f047615b44e98665038e03a4aa98573034a020c4ba80e1045200a405480e513f21a0ca598855105a05ac9f3888b06ba25449e4833f13d9039623a81e2805302c400481e3101a19949ed80290b62039423a844281cb078c058866503cd020e23d81e28047036c15b81f901ca0b8c11f823d016251ec07289ef03f225e4011801b010626a403d898481cb039411e823f016251ec11880a901b607e44bc80e114b257c45224231847e08f4058947b03f225e406d82b50c86199c52c867d308229120fcc1e30012033411f823d016251ec16d866521aa27ba0f1c0db056e078c16f41e7801202c42b685a300364dac23041c78162203400489d30cca4f6c4ff40e98012274c50040e593a60022043c89f106a52fa004c2dd047e08f4058947b038e079c0048a33139a28d440481e3101a199c15a80a91a26151c2a687bd0f0628ea004c2dd03ce0ae4043823f047a02c4a3d8009139e07e452280db0496036cacd8395113e07b407080e901ca213c1da41f9847e08f4058947b139e079c16e82a5010e036c11d87c70cfa1a0c15d8a59149a199c16d8a45056a0c9c054889f109e257440c92070872294a004c2dd03ce0ae42b882a5010e02c43c980db077608fc118823b050e18148fc9177072e0bcc17582850cfa1a0415e82f12b36227c0fc816d1382199c90785c70ca64edc49280092fed0bc653e823b22ee0a9405887930462199c4b582f1241d0a1611f823b0c0a47e41758087072e036c14381e7057215c41dd828507320b0c43b81f902da26aa1ccc2dd016219c411d80db010e03b48bb82dd054a02c43c9823d056a483c2e38653123a249445888632c82599c903844d24090a1611f823b0c0a47e4179808707320e5c06d8285050e079c2b882dd07762024acd8395113e225c07080e9109e243c38e83b3241e08ec8bb85c705ba079c15c82a5010e02c43c98231276e0ed44b243b38ce202c21cad59b27d20b0a178c5c7276d0ae6115821f13a1079e16e81c7147a021c06d823f047a02c4a3d8a55050a079c15c828712da0a943c980230476006c159824b23f245dc90782f305e20bac1ca939f20210e562e380db049608c413a8039048e216c42e88131216247c074805b0d021c7432693d510f2179a15cc0db0476092c85841e7816208f40548a8e838f079c16e8a7713c608fc11d84851586)))) (q (q (ReplayFast.packedGroup 6 0x1ece00687b293cf0034c4647ad801a1eb24f2c00d2e51278e006938a93bf0034c4049dd801a634a4ecc00d263d274e00697da93a3003477849c1801a611a04cc00d01311b7600686dc937b0034c3349ab801a612a4d4c00d2d652616006985092bf00349b746bf801a1afa3b7c00d0edd24f6006967a91bb0034a9f4875801a56aa302c00d0c0904de00681368b7300342dc483b801a558a3f9c00d28111fc600693ae8fd300344af47db801a5112376c00d27f9165600685948bcb00349c8457d801a4f1a2bdc00d2719001e00680068a1300349c444ef801a4e0a268c00d2709132e00687f2842b003410a449d8a12251a22fc00d0dba12721f1cba109d62e7a107c00d039a4e22100c00d11be102a0e1c00d04761ea43d7865b288a13d2006d46b001906f6125883a82e35854b754157a76a00fcb0a40eb8b4e167c30c40e78bca242a006c1bd099606f40758e2f01ce0d7c3ed857b0fd226ac7598047037a039c1328ecf01d638bc0b8800d2d3238ac25095cb114a22bc469883f09de055c7058df9065a13420b8c1c309d205c20e1c1bd01ce0d7c3ed857b0fd238bc6f281c30ed906f607382711d6505c62bd851708bd039e0de944b041e3c640de857d1d7226141f18e4701ce04fc0b8875b040115f61f1820f1c8e37fc0de8f19001a15f439987630eb63d4c0738edd084221d426298048afb512c0de420f9c3206f478c89850af905c60b8845d1e9906f60de845f1c5e3b2c01c800d02e23d3410785cd08b2115c1f28e5d137a3eda107c171041e3d3222fce2f02e23d340e18f530842083e2288f68837b3c6437681bd1c7a27043ac87f0837b1f6c2bd87e90dce06f46fc84bd1bca1d9446e81c39352083a0decdff0b961b9c006969d1c561b2425189d10df224f4431845f1c3a06f40e1445f9bfe00340b88f4d08be11746fa93b51c71070e6ff8e1d008e070a4e8c57b284d06f61ee84110379272616282b4938315ec6f244d1801a15ec67a8cf109ee1342376c6ed11ba15ec4d8d7ed131f13ac2818bac92ff19ec99848dd8af61f8e6cd8d9709ee2eaa376c1711e9a106422881bc8afb09d47a945798ce20b9a268c00d0af62dd45bc84eb16ed132e0b88f4d08a238721f1c17108b23d32104c12507c50806100820903ae05c47a687e30fb615e47cd420f91ba083a177c5a70e1d083e4d881bd1ef9070e0068e1d223638f20dec1bd1ea62374711841f1eb906f620e82ee801b263c265800d1ea609a4107898f1382134475386db061e132c0de81c3001a05c47a6962913523b1c5888ecb094a15ec2be96911d8e3afc76c8eb9082225fc2e280450dd9132e265898e938338644e08f5331ca263a4e0c98f041e13443ac85d113824c2c75349c1931e099c2e8820f0eb2134498594791dc1263e7ac84d11e0e3acc1918e7b02620c3c9fa8eb309a23c1c10789c1068e263a4e0ceb3064639ec2688f0702620c3cac083090b4e270412e898e93831f8c10483b1058a263a0e1c47f2d325a740e1420f841e3c6242fc027054106f60b88f4d037a039c76f8e4689a30ba442f82e909a126a60b884511e99134626889c11d65134618784cb1cf605c47a680e71dbe3942265c20f1e320c3c3ac83118ba254742d38a2c841f27441078f5304da0032107c9d1041e26a426589c8841f27442e884cb06be083c3f4831106b2187c3ab8f4889972744b4c835f041e15ec3f4857d13b213441888f4306b6132ca298f3a89a32744b4c89d913ba134418e857b0afa274ca298e8b09963a0a4eec57d04da09ac1328f531d8e37fc265968d1d7d27661ba837b0af62e7a268cec7099613424e9ce6d063a3a724e8ceb3063e3d62188c35f269a0c4475943fb9162234c1fd49cf855255224e6c3651a31272e1bd8375173126c64d88e2f082a3da24e4cecb063a3a324e0d6e31eb126c620c84111c3926b66d88213176d267616282af05c10bbe177857b0afa3da47ae84232d2238724c7cee704ce38621f1c04502b250541f1497f89964efa0e1c5790af6070cb49897f1d1526262658da4930b15ec4ce48dd8af615f4c6748758d921b2c76396bd1d4d084e27b850d1b5105c60b88213001a3d4c1348eb28fe300344e48f52842705c42e8898904261d6498589c102e25a642bd85191bca11244c2421390ea05c446e898f0426083c10082090fe21c0c3ab89ad1e4e058c4e689ca8fe315e44d8898f2dde1fc412487e9041e0d6c43a89cf1c22099c75649cf870634c24c4c98911b91fc63f888758d8215f4b3247f182e223742a387f10fc61f6c4e78e0310ea2744aa293dc93a305c42e88e1128f226b64d8817111ba1c0c4d6837b1395273e4d8817111ba263c109820f040208244e789d10e061d5c4d68163139627341bd8f2693a3273c0b885d1131e1fc43f1820f0fb61fa44e8861f06b2274c43a826113af0054c4f49d39dc609c474e49d182e2084c107857b040208244d489cb1bca3a340c28f26939f05c43ac88dd0fc61f6c2a387bd0cca18724e6c57b1bca1d644e68e77031a37e24e6c187031238424e5c9b1131e5ae24e4c2491d2209bc6ff49c191ba151c3f187db08a61ef24d8c7e311ba1f6c2a387bd02e25a647a18453094e3cda0b8c7db0fc6151c46e81710f6d23764c789b111ba5b2a4d8c57907b626c42a4854f188526c62bc83db187e155461e41719362) (q (ReplayFast.packedGroup 6 0x25b42424c858a9e32123cfc7fd0f3e547cad643839e222e641c18bb49f6f47ec13492729f5b06c429f4fa9a36a415c13a92ce9f3f0a9c8104c1198225bba7cdd137258e493c95f90cf257246cc18b8159895605621d9c0412ad60eca7c8c3a702720c327c4d0c323360a9c9124f7d971e0852384c5d50e113dce6d08d9b1ed3156460e4919a08a4a6c13a91a48e2f35ac6b78b9d1aea1c5c6b6460f8b7e24643074f65978e2f242a58bce9ebb13bc0b04f5984963ca2384c9bd0e113d4e50c8f5306ea0df45d24f539ea62c3a61bcc371ae5013602696309eaf1cb42fd4f53870e0e0c5b84f4d877a08527a4c009003a1ee27a1d1b7055248ca51ec25f108b211451e978b185130fe2a48c3e9e7f48948cd82a924e90f561ea851c9e773ff415490209e6f14b41c84f27855a46b278cc59b0b4e1c224b2c03712c93c5625c96809e230e1c1c08d5c876f13f4535827104d60edc80f4f078c7a132a77dd08904e2478a778d17f17413b8640787650fd63b82775d82921f93b9e13b827121fa42b41559190956f003455b82149dc3203c3b298a11dc13b8e956905b08424b52770c7df13553b7e91c84072242576a76ec4852472222276ccde51c323b3e91c84849d97478413b900289fb48a476582ab09f93b2e85082a921693b1e1d2833280e301c43a04ebf901a1ee275cc6e306653ace392817e9d5b107c20c8efa9d4f1cbc1ac4e9f80a6611274ec64109e93a6605082a084c7173c1314e918b921734ba191f09d1b26f43874e8b998245aa741c50719e939fe3f387d90ed139ee2f698709bf30ef4265857d8afa37e2739c7df1ce539de342876484c727ac33940c5a9321d9c3938262817302e40624e738c821cba736c9eb0f2139a62ea964f0ce53976335865b0e5d2e3e00f8b8e89b3136428e4e518dba50f2725cbfd325e2f2a723c50d2e7538f6006840c9c73284c12d4e2f845a0762715d72b0929389e39784ca9c17382c7eb842121c9388e393838914fd387640589849c3313a4bc44e118fb60982705d0d921be106c7ea4729a7821ca2703c4c113fd380e4ff84c528b9273666a89cd174137fe3188df98f1213d26fad5430e5a13d2524d1231492465c8f24b05960e2b9c1b58b049bbf16b41504d8f8a3e48dc28b43e387c62e746b584f71add34f6af7958d1a792ca657b8b15164e5cdc59443e387c6140c2788d769afb153c6be4d818a9215546c04993932615242a58b289a6308945744c37986e375cb9b8dde9a5700743e94d138dba33a609b943c99a3131426192f4998312ec25e84b725fd321e2f8840a9907320c8a48fef082a4542641cc830842104c7f34c839fca106c8a04c81a29e451c20a8fec8e5f1cbc39584f48c7718ec2654c798e921d542654c77a006478421091c0971f009c0bf471391ba1c4a5c2c74f0ec2132a55ed0d3157a432a568c0090aa62b2a0c4c189031a2b425bfd03b24ce10549344b7da1e65d6a56ed03b24ce107c937473b93d619cc8798ad28e73027c080473795ba1cdc96b873925911cde39b873b25992d5e5ab92ab082e4a825abc411083a4ad2596d33b258e130489b4b25adf24b8c834841320e5297e8118b2514be4092592c413082a40a2588cd9b2f16307257fc6850ecd2b860568c0a958302dc56092a095bb49dc939873524dd2b6e2fd855295b32b2c3ef8a7e95af1e1456549a58136269414d4ad5897e4b5a569cabb0ce506267f1818920a92b460c29136959f40ecbdc926e959b092410888dd06a627ac27a4acb8e062b1e40587b8958b1f7c3ea87668fe3026c3f89570958745d41c947f181361fc40e8806b0c092b0695a8421209d2afe93b8323224d2af62108fd295771a142ca4ab98f5e26f255bc4db08112ace8db84211ff92abe19091ba955b1f6c1314aabad121dac2ea86848237046c089821495532a245bc84f316e52a9eb62830702ea2a52552d93f161d2a8629484e6953f43cc2ca4a9d8f4614f241ec03d107a20a4b1f4a99826a05fa54bcd6706d634aa54ac71906b617ac30a4a8f89ee5cda544ccd116ee0dac6604a87807e59f2542d8910a252a06473851294fb1fac3ee876882af0ab40ab4a778e4a5d32538c3a3056929b646e830894cf32946b1979f1a3114ee29d8a5a9487290c53390e7054e48fa533c2a9055a42ea530c4fb1bcd2976358976894b718ec22145398a720e6252cc27d078d29563d1854287530ea41514a538f0606e22d4c3bd0b52132a0acc127037e00f41fd883902b1293e0498156949b4f3ca6c96929493448c191831724c5291621e853e9487429c8e782ab231529068c790ab055647a251ec5590a96308251dc1af006128d682a8415256128ce28696c2945f21ecbd04427844a0204213486ba60e21ac8804a2d80f608841c09509144d28ae2e7982c9453179c512c1f905a5285e162888e942701ac0338214941b0b5412d4a0b827a1b94b364a09896e2cfa503c02702c914262848a01839a08524ffc9ff1402457c25f91429403129c254914c93ff5f2c8b549fd814208524fcc0e30cf620da4fbc3232fe927d62e785a1306927c64f8818d030e43fa4f8cffb03123f7a46fc70911be1b5436b86be91bf60f4384400d801a237a4f7c00d2ac125d600689748be300342f84663801a198a451c00d114526ce00689b292df00344b749ed801a61ba4f5c00d326d) (ReplayFast.packedGroup 6 0x1dac8cc86a50f7623ac959d0d5130e4042920ca19169548de703830a955348dc9204a89951213ec5544a4da186466c1569274911f2934447887aa5132b9481d4c3f930e5cc24dbc3db0aaa30fa41ed2b31b350826104980d107925f6393928892b34cec4ac84b712f9256699d89b712b12cb659692a69d173a2c6604433a2be649cc068432a5eb5b0c63052f3afba4b52944c5e725114bb61649828a2cf16b48b352e39aba18246ad52dfa5ee34348f04da99b4a36a42a58da2a5bb14345ba52c59b36395c6aa52b389063552422c84522bd24469658911219d4ac695d90d3149e46da952c4ab254947be8f797f89b4f19c433282e693df012c0e981cf13dd2b6e6d38adaa5473534acc8dcc986f30dc3048ddca537361c3248c5ea533316c72b8c7aa51349942ca50dba5124722251c4a321b54a268e084a3237d49e625c84a32549372e6ec93ef1b9534ce40287f91bb12a3e6968b871a6634545478d2e90db440425d91aa8413428c8c99101235608248da483da54644c4954922b219624bc0df883d10d9426684c8246a2971ebc3d48e269b87372c2a58dc299e3080c8a544cd99e233d466784cd16e939ce3f38e72a4d3166ca5150d986165d8c4e84e07826a4362343c6870bf5380e277816493ff380c4ff84c31c0d371e90e84608ce717544f587a90ce513c62788dc6841306fc104526584aa0cf2931cce52d86332a52dc7ab0f06296c23052518dca570a922c539026d49066248381169548fea6c93ce9e9b04e409a8f4d060d48f6587860d0c12339a91bc37b06ea2d3a91ac37b06ea0d8c5c0515d90161d9a789d6fd1e264572918cccf245b0e045ba52299756337c0a48c1c8c771c44bb189bc8c6f18dc31d521d94b63ec44c25217845a527a909ccf519ee54ec6674ea793963a9c665520f870a5d82906c7ab231538464c28e10a417210c51f52098c7a18e463c5207930a0e2a900c37506f62e7284cc047213147d6306860b1b113c4eb7e8f1309824cda8f9c7cb2a492bfe4058afea3e31a142f151259b3a2eac6558d23224a35523ddc80b0f75389e1df8e2697230e041b48b908f5b43cc3d651db87464756b2d830ca39f1c9c30b44eb89d645ca8d2d70f31d546662d2859d0c31465ec8b98c089d70f8cc04838106d213ac5c44b4d969a314c1b78b4e89e313c4c0f8bda89e313c4c924c298aae15546145099807e010c84c5191a1e617ec2ca518f83561a0a8c5c7df0faa1d928c1d1832c894626a169183b1925b1a8bfc4a7264145d62ac8b3ea2e7430468a836f173945c6953980d236530be6198c2f09ee2cfa8b5c67d2a31459e2cf8672a2bf4bd4c0691de988b182c3068c44a2bb4c0c26192fca2a3504c3ed514f8ab22f8a8a6c0192899452e0fe81d68fe358dc3f845a9901e16a20e1c66b03852596258896487771fec1dd51478efe650a892c2232249334625e8cd0884f14342134b7d88f62df24e7c5c7139d450e403947c86031e241804a918db62a42522c1b51489450602395ca8cb3002432c4f918dc63e423edc2490fb544ae1c09862a25300ecab646e98c4e1ba22cbc11f0e790f4e2cb83d2a24b19f4c8341e79002079a891c3d12821446e398970c935318bc4d4464d847e193230bd7570c2d43fe9d382552e913a2e2598e8a998343fc660991ea1ff4bd497d84c32289219e4339129094a49ea74ec0091d393a2e25c8e8a90cf128425d912a8213219c08450fd83425642778cef117420dec66a50e786ea0dec5d3498f89fe263a778c37507022de2753c38116e50d561ac97570a5908ee753823b06a9381e2558e0725e50e1e7788381070e3612372c6e52e3a4f3a340d7570d01439620c927899871b7427149cd939a330c5bc83611715330e1b583771985437eb02836106ee2e0a86ec36b1a5d436609c8214a1a31434040904286030c041d650cdacfa55449d950c187020da45c350bb801203ba85bc3a5066142d617f83aaa16333545bc8d07044642b2855d0ab168542b63fe9520a1572f7c5bc95791791429e96491b304ea41524a2c7fd2d7e2512850cba109f635da84fcb4309f630ea840c52909c541fe99591df04ea421274ec5b11d393afe27f8b9c9aaf1aa475f468381420a8a072cd57193634446a987fb0d060392701d45d1c06521c4ff4137826e279a7b0c4e91ec22ea46c68ea318352d76b4f8b5d2ec2318a83cc2e92bc141ce36d975e9beb37d4265506d97d231cc636973718ad41a640687bca08b37e418650398db20cda814d1b31a1a4a9a736c1ad1cd902e60bd80b8969b0e041b48b4ca04b4914bb68b590a0e31b2811c50d203b0e04b614c8bad86322a80dd6c316b140660ad815d00611cf639e97ea9cdb081c1cc81ab1cd9405e2818c5aa02b3ff4c06904ca0234044138826b22ed40467fe82652021402e805900fa01a46dc1389058a01b09cc13b8ffca01749cc8cd827520753ede7db919b22ee09b48db4fb79f6e09cc132920c9ff33f8c889826722013fde04881569fdf416420b904e9c1b084470a82671d5d37ee1088e0d04d609946fd4ea9829a316a706c2111c1a099c7544feda3464a6413a904282e300fc0b84fe784e2099480c4fdf98ae5ef46364fcf849209743edc2110fb51df68908fce881b56e42f6877d08193f6e62b96c318d93f5e24295b92b853f3eadc95db080d3c460408b4e92db))) (q (ReplayFast.packedGroup 6 0x2d2a68fc5d917d92e465c88d1ea0db18f43c8505fa472439a813c42320bd3fde12992f89df71f7c3908e9c9c7b17b471e4b53a3ca477c25491d685330a6416944eba04e2d420bbd1a11fda13ac0bb86b71df513ae8d086c109d6174c30c85ef1dcd13ae8f184772342478c08e86c109d617f40bb8ff716a5409e62b838120d93fde081830f1dce468c35790891fb2400c7fb9026a3470c3c04091d12345478e36082e6a3a30e040408c5696a72d645ad8b53100a19ec35394cb1265468e8d1980d24f9472e9228214a34313ac81250ad92be13d2275c4eb215a3fb277dc5cf1df545f6397835aa1cf5c1c20391210bea0d6a868d59f303542f6997908904ea478a7e6c6951f993fb67f68ecb9d9609cc98450b3a3664b2c154922ea15f400c20d91ca9f9b03fc1694ee78d7e47fa50ccb1d015a308a135cee71f9a09dc13590b289d713aca4146af858a4be2320c6af09f913ae3208a19215a5a24392872709d5190650c800902ee42bc37e87050b6242b4b4494210e4e1a147fa8cbb0d7613f42258640a15f1dac856c6c114332864805501f8ed6520a65dc2c52bfd2d2e00f81b914250d5e397835694332d2c50c8cbb25653feebaf937c9df7002477d4fe78b7e171494f4efb8c3a46648f888ea9dcf431c7e8826f215d28668058a190c39046e9b7811a943328645a58a4c82375d3c9b9812f025a046cab84e839c0e0c326fdc64909e132ee50c861c97030b9c5c092f8976b424413891ec971319246d84b81822a0b4a540c8ab0e6a2a025b7d1d109c92d2e08e82e6954b412453ec2752351286650c8a7c9513174c3d3901e94fb466447544ed89da2f2250cc1770bc61c8c30c85cf2cd5134608984d093e3459cafa498b85a60b824c4c2c92ef5249691a892516e20da45b7492587020dbc65d490d969601ec57d46bf9fce262a357cee714d5184650994ec86fb4d548e898528623227448d935a82ef0c440bb8aa924dd0c46812817782ee3d4c91e817786fa1dac73f86a5121a05dc18886110d5e24945bc86c10bfa151c5bd86bf28de09c4135898122fa387422893552dad249604086c10d7f400c7f385ef233218642e78efb055a0aa47ec88ed204d1abe9c1850d07023352308c37d0ed629f473f86a502ee4c1c357880f0c211abe2658985171118468cc837b04820d8c1ba8ba31702387487388eb0c9246e21bec90d02ee0df485e935d15110df64868177217a4d741be80091bf617443a2936d0c221afc35785950dae2492486cea702ef49bc0bb83110a8e24349a9824116f2395c5b8490d8a1a02042838ffb048233d21bec2411d0505de188854702ee1dac2fe933116e624346728725044a1da4407880b1996339c67586490d421f2c856417782ee402a188c989062214045ae926e862326247a9837d062226249378aa504824cea1bec98913e228645da837d16e527c64c4923c8e6f4e5c9aa84df09c217dc8e8431193120c4439b4989a6ce26249c6898926ce4e2c39b85d12482262680590d126ce1cdc0bbc6c124de1d143a885d12ed203ac30c85ef0bda37ec9af895f23f605dc5d88bb30c922edc3c18bab2e6a263a0bbc5ed233e27c40bb8cd9271226248d041778bda1d143a885d11cf6635c0bb95f70e221ecca3f8162a713140c27b8d96a3f740ec13391faa1a34d9c8689389271b40947f65389a1a24d9c9c4938b88f62b948129042a7131cdc2e890d124834d9c30c85ef204a47fa81fc41f082240fa868d36724824c04a1090d108f6203c4c2926f26760904058987326aa411c20b903ea1a34d9c920926f26760904868860b208e02049c1d2dd16f1434668190d116f549069378e83048249047fd536f87824be29b3c73726de3a9c85ed36726ba42f4572900304e61b0484350bda6ce203c9c18ff5260250843ed898526aa097483182c50d7617645f690bca7074d9c0049382a70b0dec5a8536f9d4e1cdc9ae8a8926de4092544d30128424e14173880f15125a229c2c36306f60dd41738b810e4e5a225c4c72517114dbe9b78e82a7071afc36b86a912492dde279850d16ed1afe3a28dfb0d7d4dbe39b935d04821b049b6c5d12ed2466430c935f0bde17b432196d708fa115422283b70f825cf4239535d88f64d9c9ae8ea6a6cf4d9c7f3827104e64d8c8435367a00609dc13591e122fa4d8e2e887a6a6bb4d74741535f9bf617443a887452ed2186426585ef0ce6407a741d2dd1d062de296ec4ff25b94d761ba837b174213fc900535b8c921a8a9a9cffb24824cee7fd8423234d4bde3059046a51302b440c52418d82107c20c919d233e2e2e2e9982c97130dec1b18b83171213cc5c5498b9316400a582c0f32e791cde39b8b05247b520c9374737960a4bdc39b8501260e490239bd289161e48f43608736a47b2a9430e923d25914a2650c824106fa2bc45da807f1ff92c1697b8b0525124cc4173880f0ed21c9481d926f30e62432998c24123354c7e09c83b0960b4bdc98f8e7f0d4a3a9c99882e7101e2614582807f20a94cc67538e7f0d4a0b9c4078769151326143928a88a63f4c1c97b931f2657203c173531f9cfe1a943b489850e4a13aa97bc47b25ee1874805530984e2421a983d93323652afe55f919aa5ef047497b930726114c3e5a5808118954c26812926ea60f4bdc23d876b23321a943dd88eb14994bde08e8aa908f6) (q (ReplayFast.packedGroup 6 0x1dd62a58d988e2f4d1c00482a5072220445018de520511a8638b8dc32672211c4c842db866e04fc187946b0c860d7c4eb866f0cbe295c1c48c010d4230bc6e583e3151e51642ac889b1b8a0b6c44297408d4300241af8d7d05b65fec3af8e0d14ba3c943ba855902d62cfc61a972118390b6ebc08d6f1baa2f2469797992ff605b444d85fd10861a8451f867d05b62c9a6bec2a530d2096c16a8dc9202a30de5d5807b16353006152902894af0a941af94830c3a30da509c1b30dc20eb2501c3bf272e1cc4444848500de529401887410f66029a370c6e1096612d495746e1a59a12fc95343ad875a51ac1af86e10716260c50183472abd260e6678e5719e91b861d681b328d60a9418786e08fdf0e44397d3971bc91b869639057236a4aa420f93f28a9f39ec30c43ad83660bea128c87b2f42094219fca57067e4bfc250932485f74b1c96984b9255109461d683ab0dc25c720d9c67105660bec0ef89830492084450981b305aa08b4adc851f0a2e153cae141b3801219bc509825105660bec0ef898313be092410881b328d60b9412a82cd0f4a147c274800906be1d841c48b850dba1e8cb618d81211e280c5b8807b160d09464c1824904220acc17d934b03be197c337800914261cbc12882d5045a56e428f851709ce153e3b0838926b909463378a1305f60acc0ef898313be0924108813f0366190c1728255059a147c274800906be0e245c287710f461fbc128854f140642c2128cbdf1be22cc403d82508a9f153c67f8bd90de61e7a3f7ccd50fde280a509c2fb0566260c124821107160e443b08a1326aa4d1c17282cd15052ca60d6853e93bf0ca4b50498385660bec9a581df0cbe19bca35800913061cbc1ae832913bd260ea358b288fdf35f46c342fb836651ac15882b305f60b544c1851f049208443b0876318020e2409087ee980313a41af838b02c60d1c789886b1bba42ac24185570aaa3002855ce8717ea155ca3482752215377666a90ab1a0e5c545fd498393be37745148983072130f6621854f187937766ee938293bf28a41c942fb836651ac17289df05f637761c4851e85f70b9415982b128d606cc33789df05f60b2c16693551507112454142fb80122ca41c4851902fa1214c7d832905f6179c02a8a2496530e44514c7632ff5277e1e0800907160e4c0b187610ec627fcbfd8255059a1b743d24301ac924d4a17fc30105fe28a20d9c1b30a3d264e22480a692f74604bfd41b3932625ec0d942db85aa32c20d9c7630ec2264c1c484e928d60d7c0d9813f2ff6092410882db13be284e16a822d0fdd277e274935f05065b0c4ef42db827e377416d82d513ae096a16dcd3316524d7c16d89df973a57acb61977283671d8c3b08993071251ac00482b300aa0cdc0ef97fb2c924e2c16a82cd059608bc5c28e071f22277c10a8a1302fe14a422481b2a71759241c482e502424d4a4c9c99307254d7e6b78dd9164e2f243fe921380f655724c9c38b09d251ac159835f0ce219bc9098993199e5b0c67a499385aa1d8cbfd83bf09d200241af8347059a09544358a03170a04fc3d18f65132601ec0ca8843113624049af8d712baa35ba9afd5ad26723762909c4e906be484c172838b0ec64d7c116816310d64e261a397faa6bf0e2c1df87630ec2145c9af97fa8fdf097471c825b0fde17dc9a985a71cda005401097f0a7070ca451789fea48b56e412e8e390fde17dc1018205248a139a9b3d3672f414dbe0ef942f2de14db6a41873ca6cf21ec9e7535fab720d1cae1886b26bb04cc0b1816503ba06b49a38015300e04da96fd2df23554d4e12e8e391f221f6a96fc4bf094e4772911c03f0632488c92598e72c2d493e966924f063246ca3f5c7df0fce1fac6fa4c37986e4b7a7a6cf4d06114cee22492eb9f9a4d543e0525589524baa517ca2f2c4545be2f884f4a07346d488081bf2145193ebd0903909350e5e1cb864e94a709743ed87850492084412e825b1c721f6c00f802114a5456e138827723cd45268b7940d22b612b48a44ae1986602b4593485f8c7a0e9442f89de8a8b1e8c2a2495d8452257250ccae12a3628627ddd2f90d660b4a190d4dd1f7613d218ad25506420c5488f5255a27e0c4c92a5331ac461e3cbd052b7a0b6105495b53098aa61ee2983c00d042a080407c8030a4fb59841d582050b5527f604f89fca45f0064b5349a7826227424cdc6db10e10096012899b134d008e25f879b0045410e26a87b296df2dbc821922f24f9321e28b8c8709cd437eb0290df17320d9468841db83b611640eb52cb87fe145a570cae116254ace63296c319194a1e3fe98c6a0db0e948364efb8e463bea920cf3b20b516a640780090b52274275cceb9207d48d6b8385168047008c49f522f882a4a1a783d6111e0e39228f8cafd2d862c0a012d281004a40f21cbd3ab07c9021e04383969327264c59351eda3e248bc8f68ba0a45f0dfc1bb8d84a3ff17ec6fc51f1961e33541c28b78a3db0de45ee50a18fbe17ea011d3ab00452e7e850850d09e62e7a8e8d281207a09d48ce51a385ae56e28d0c0d1017e1a02661c87112491dd673d84f50eea330a17ac5c705ea091a872d2cd254e12b495f503f8666595419c4b6fa07e439481e4a35946a4a9a4d8c88916dd1f8e4d887e2a1cf427c6114e9d80120ef46fc87df1d3a23741d64b4b8042) (ReplayFast.packedGroup 6 0x11ec39d4aa78db62a9a7a4c21d22552b3611f8acc8a13013c28448df8ba2237a107c1fb041d25e62b38978800b172400246338baa18ca32ec0090cb930f687f9706936f202c7a4487f90fe26dc61e46798cee19e448551219312412a87dd4d90f0655ec31650eb955e5b2499f4373870a0dca84ec25b1fe91bde101820b0ded1bc6378975a8963427487d84b121d5442e22b81de998f0244b0b8cc70511439e97a8c88a1631d040ee50ab802e4dda84fd22f2679423e184931f060d422e8939271037e430a371c12d09cd0c9609883248b434d149424325ad921b8c182432181aa015216dc32506420b6c2d0508389726042835c6352eba54a280dd01b169d412e42f84caa08345248f782751fe540be1848307027250c2038d347269601c40ee472b8b4e1cacbaf4abf9bde5b0c6c44aaf957e40bc55791008fd71f5c3f54dffa3364fcc93343b19bfe0ec2817c31d063e44fa809d04b207a12b48204315862a56ea7b2cbf5070a2cda7abce0706093d1622980069e67493495e8319235d3c6600c80532f59307e40383c7141e226c0f8920a814f06a40534a139426439c60f84f716753c4e031970a9c67458499684b126392d5e986908a8f3b2d5c3ce92a69c4f59b42d396709c1b1c943e24ddd89ae13548e5454580320c321dec3bd060906c60d885449baf4dcc9ba90809b9f36743048d9e9b9761b492c841524b537260a4850d2ea51df6242877c980330040ef4dc3a4722b026c0d06b063240ba6bed6db173127063d487af1381221e4438ce4997b06fc89d488796e62c3c4438cbc931b49e44c64cfb83ba50bc3414c35aaca21ac66f4c0182ca04bc0ee47758eea36825a0d80d21452cb60e989d695ab02fc0688030953b5b0c6aa49ab93260594296813106b90e9e1df84070efa26ac89084090b4e01a41d34a6386920d2c1d38399042928e651c91b685ef0bdc9614a39a3661cd48dd4a13a13e14342798b4093230ffc44449598756080c93e49319322132a07ec0f901f92116902826720991bc63ec8a6288671f642fd42098fae28e20d9c9591659001e0d985d528d60ac41598845041219c4c9a95f508ae112400498f9153a64143ad87490eaa1d6400399050eaa002423e84330de11b5e3f1873c88671b5c49887c105c9001e00482d5024211dc00383bf040e284c12e81dd14790ece1d98cf4841306cc422875b0eb251ac15882b3054a0c3c195832f08660adc22b844917aa08248b8901510da3ea413a84b7227510ce422838903660cbc187875b0eb251ac1528bd505ca048422b8643224a1d64bfd875b0eaa092412d821100424914b2f87e308652116422861d28d6147c5ea484583662114338870c908b147c0d9832f061e175400482b3054a115ca4181df0ce2112442296251e322a72547d14b0721295e1ff8f5694273ccc7a2841f083a38ca503c67d29f1280e8eb84ad23c9074e0e981cf0429264e00b8a0693231f6c34b497ba02609a483341b388ae06ca37bc0a70a51172e2e586f7048d24c69aa94a51c4d0ece1d9898291032c3c5ba8ccf2d9e33d242ad1ab24960c6495746e38dc656a21d3c215074e48da423c52d06b91e7e3c199468e3f45449ef4325a5be0c9216dc27505b51c5e9c4838a8de33f3417246eb92f60e42370c6dd28810bde95d925325560bdc8db45a1a64e168219fc3f1067d1a860b1956485f71b8417d45a1a5de12a498143ad95aa4aaa190d08f064a09d41904325a3d647648e14321a66e4bf4256932285b7420c83084a920d506cea3582b1056606cc1d682db14260c849b385a103be4d2c09f81310dd60c94378835f07163d949cb86a08de34e6c8b4432585d20d7c6b78dd519ea3764b55889b110222141928dd7323a3714abe8d2f068e2f24a5d84fb1b351bae15981df046204c415887170725168615882db06424d9c50983ad036651ac38f86710b420e2c1a39397108e52ea2d0cc330716058c5e4834702923fe21d9ccfb0a9633ca190c2b110aa209c159934b0376284c16d83ad036651ac00482a50c860d7c1c583930e4e0d742d083b30f3e493c2bf93430cde3c8c2a586f10dd60f8c1908d6c8dd74ce4a5c86ea8de313c46e78321911217e419046eba3ee1a8c3e586770cf217f44a28dc90de21bac9118ffd2356464c49883cd047250623cfc2a516ea33ec2a58cf320520b042868b0b00f640521d9c1bb1ade37545e48cf51bb23534b5593430ef2225c3cf888b0de226446e693c929ea0c640488ffd2356020403d83b2932306ec29082c10abe2c9c47a807b115656fc82645a18f761684483485594260b6c1d6871f02c621aa38fccf517f215643388cfa87e30fc438f84bf24a91c7e1f8917f25f51c5e40587bb17fe1f844e8454f9b6e32c421c92ea85b70c3c1d681b328d6002415882b3054a0d7c50982db05d20ca402a81df0ce219bc32f854f07121a1451787170e3e40a4423cc2f0ab2372a38fc009323a4204101820b13251c5e0ef8d6f1baa2f246198d2f146e40e4a34889b04ce21522a7c30f290640a216dca13061e0eb40d982b10566190c1af83370ce20b6c0ad815d104e1c5c1c48c010a9e372c1f184f10e3e4ce444e891b2fd21f8a38fc7fd179237146978d4d146e15d438f889b112e22149f395f32ba64f3433a8249144a32c22a7c2b3269606cca35872509ca4d54337854f2ff5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c3c57d8c49121a26fa6b9c5d30f4d2e965878d73029a2e9285dc11d03bd2e0e5c182148783487c1f44071801201c214dc2a10536169431c83c10b2902e600480b926953dce82f95c2953b23d4019964291b7585caa895488c27184c8c544a38946236a4add21122ee0c648fc42fb823e05dc2cd85cf0bae0bec08f895b0baa115c2cf8bd507120d7cbfd826106fa008454e943d067d256e23b845b023e456c35d85d70b9e190c1af94832176606c4ad42fb88ae0bea3cbc3a320d50bee08f915b0bae17542e791bf06be0e4c1c5918b0f2e38745ea82fb1ee64b128adc8cd237e2334335915b08ae08b42eb85d50b9e167c1af81dd035a069c08f849b067e4a5e5ea8774a37f047c0bb515b823a23323bad2c50eea366a874c15d00a93d3610281ab21d1298e5318f4c9f1b167c2cd8f8c9573077c86781f2894b129425d915a894b46fc25291028d5720342e887a90cae1aac55c90ac9d67143415c4bef8d165d6a5f5c9851d652cce29881368d5b11ec04541f383e62cca0c1c7fb0d5a060caf24be7920607c4a6341f397de2fac281901d17cd060e0f881eb03e6060a948c381078d4a160b784fb30450e16110807d0a22200c1c2985f2bc500be286802ea1a314345af49a9a1a22442145c627051523ae4d488ea9987330c7a943f384720fca216c041085a54d2446c88d28b1323e16e8c8ea4fb51dc16f526585be52e4acd52619a060ddc5ed525d8a2e2a863928aa0a4b713eca585259854a05da92ad34f24fe4a4c2509296a4a3022c0bb524d8bda644235ec75f0d7a18724f6c4a72ca11fc6265834b13d90b3e16787f091bf1d5c46f524b80ca5192915c3ff09c941c620f9070a44701f480d5071882241c2871c34f04b9128e94884a321c5256e5ea895a9f3f3f4c7cf8ffca4331aec00350bb8d5e1cf283ad3551c72080cc294ce399c6105c2119074a00f42bc85d9006a42f50b42305093957e420a843c51f210d338e989841921251df6adc877c98d7609c6368c730a9631aa670cb7319ca33ac67196dd19c1369644d8da52de6349a86dd0db16f2088c66a4be9845a07740ad815d17d139ce739835ca3bf156463250cfa26e433c0df92c6a39b1f3cb84512d8012241c8c58977158d43be3cd8da0a1b708941158b70a1074cbc84190f087470d241d182149917322c63150bb88324732836cc4918a26504b614d25a3be43bc5279314975b072c3f14b8389ae33a226ccb8509b12b6e46e906d09950eaeb6383aa8f6f1edca2d8ada82e734945d6817317052a763f18a9c97d342ec0e94a0397d2280c86d486790ce44b2874ce9905a539de2ed8e76894743a425152058ed664ac3885083a40a4782633c27520f92fa684190da92b72fa46378c5712b6319a905c41f083a401a902ca4f262d3ab600485db2611360600b81b88b335b5c7568d8086c716641ba83631a294466b618d0687531e14563439981420e6431e83a8988b10242038015307d309e6228c270c12309254eca9d1b350cd624c83349bb7446490c84af2429373e6ed8dce9d2363c49d34d9f9d224fda1b8cd551b36367c6ce83711b19443e26092a49fe349b493b84ad24cd313e7f88275221d0ec600483b097cb313c6288be5291a31228f7c47b0c3947aebbf9768a3b736c4bde8d5ea17311443df4eeb94d642e42108eea85df166c17751c58012154c3dd4ddfa4a24e9a1d1c0a10746377c91b50958bb24c2a814c7eb09cd1f763ee9568a003493c8144d81b0da5b5c6c0900106321044abb5037a0d618a2705c60d1b5d290e53590b9082a290a52fd1bd14be0a9c70550359ffe108c8e25033a9c60b4c7e697848ce71f7c3ea86728fcb40d481945bd8b7a1f92818d03720120c6484a5001a062400281ad1eb206a10648f7503396ae40cc8ed91e0a06742bc18c90330836496a8faccd71cae340a8ecc6ed0c3943de8ec90f68f17579ca1682a10f1614f281ad035212547be8e69313063249728f5c417084642bc818d031063241d28edc31924c147668f39335149e4c6a55fcabf2d8642868fa92e2957f18348508abe8c1b18343048dac837b358c68c81bd1949475e86a8cbb2ff542be8578423082e40023f2c7350de91ee63f287b89c0f0854703912a9fdf3fbc21184192569473e95d92d5236e293c86950a18c1636ba3cac69b0f2908a61428228962f0a148508221162d472e6fc89a6911f5a4c44793cea3874f0c1a598c8a1430a141148ba09a630aa49154a1b8b4a0954aed82a1143529b63dc90a126111ca64448728845308a469843bd877a29b28b7c9eb22dd445604b81009fe744547f9517f879a0f3c96d4ae395c62ce21b6c36d173524c64f58930a2d315c42ba85771b71277637b9852803b007434289dca2b7128488344338fae10ca8a8c2590c2d353e3bc8d4e94770eacb308a3a9efb0a8c341809f1ef9452e26585fb0f453d967b28b0e8dc70594aa386e28cdb05bc3364739859e1ce2334c6691e8945267f1913b04ea4402846d8092f7d2aae1029594923324648ad908d04e6401254bc6b71555056696392bf219e4ae40ac9136892b014cc0543738d8a1252107c373152d081e103820e9d1713a4745512b8142476a892c69324c943fe1c491ce949f0ab45274a57900a518a348c69114ad0a663608fe081ef03dc14c453b8196485a051c0a30a750fce1e783f28e77) (ReplayFast.packedGroup 6 0x80c0fe80c908ae077411e801d056243143358e5d2192112431a949d03fa115c87d86f108a605f406482032c3a28a414f817707260d7c1a4880b15a650fc22f8a1b067e42ac7cd886b186a2ddc0878982853f18d4a4e961d053e54a48358797111e42ac3c2833f155e1eec44050c9a5f2587431a823d05920b148be835d0726202c70e87850c5a009c4e850c5856228a417d862894534314162811f219228a486282c5023e4044a3850c9a18a0b1408f861d2ff5431e6c585591829431615892f8951f2b7c666401d823e175431a823d056218a400e90c5218e0b2454750c7856243142ea8629003a4c2c81b50c5a18a0ac42ea8629003a1ebc3d4961d0c6a08f46fa851b02ed431615890ad85924be200ec23d0baa202c31a87a9003a4be284fc4e92a1517d627184e10bea102a819d79b26d53f9e91191f090033f9c40088031ab13f9e6d788091ab93eeea6895409a93020c7194049809235227c2c30f07253d464f186ed02ed3ad622387c0902f016c40b960e9c8744348f34dd183be07ca6b5d4e31f9a60bc8194d4f8a5240a2062c80f018916866a785a12539353e6a79293095a49fa6a7d345095249ea683d27124da499c9238eb524d533fe4078768947b2b0451e4cfdaaa65f8c2ca4c99823a32643608c859d5e390c7a84b0d8eae465a4cacfbb05cd0e8693b92710f3649d21cdc995190a3232087c38919ca0e245bc8cd521b60d7c1cd8b0d296e020444d889f108620d408781f1147e564c25b8cf487372de486d860b04fa201c94883cb0492226c44b889d0f9619d433d867d1086222c48d8ced19264a147e68cfd0502121417483a11a0e4d6c1cd906d051a33221d0ce1d0f0a1e0c66483a119fd2c36681847b161927062b481de891b010424646ab8baa1aac4e04d458b9e60ec1318614894b1294c934d2d9a9e16ca66ccb272a362c525c7d3b301265862131c75d0e96098a531c2c930051fd646e8a628e571fd414a82f90fce1f84af442fd85fa1caa57dc73332292a765c789fc8fb71f7c3eb87db21c50ef63eb834b0779236e3648f8484fb020411188070c1609f4948484184925c1a21ac2af0d5d02d69da88611052216c458803f0c4a024c21a94db016a148442047f5804e005c14a8a248fe711dc91c47dd89d205da3c3c5d5306a5d6c63c8e688af721ac9f944978bda04ccb0684d3092e167c3c398cf08da15ea037c06f2499194e187886b09a3134484f4565871248ea148c5ef0d6e5fca103c16700be005410381d10fe509363bc942483c3132c4b7955503c1009606b8d2d0ce20d5401290c9049a4a7c14882a5037615948d4856d04ea077c6e890488acb4a0c0208fe7020602cc41588af023e46541f24025804a0d5469680d7049a19c415a8565023e47422b2c67105220d54012824d1a5a4a0457d919d04d247f410bc2c505c9009606b8355049a19c47f382a50f2606ec01290c7008226fc94788db244e61f46a2856d03be4d2c3389553014a18fc126851f10164f6c6b540258ce20ad41aa824d0ce23f9c15287930376085c3298923115a2eec01289bf28d63f42012c2170ada3514c3e8355052219c412680092aa65f8c3ee934b03be264c01295f70a3e1c042ca85a5153a35ac2b284a725150096c3e8d45052259344c983551a5a093400482a50f264d64c6595470222583401980252759085e31186250c4216441aa824d0ce23f9c6a284e930fa0a446968009054a1e4c0dd90ad0ada554c9a581df153a264cb2684a722b635ac2909359035a4f6cc658cd92a8e04440ee87f52c1a13240198025042e0f9445288af115622a440a882b11ea247c2b186512852240c419919f218a583c7e8519f885a02cc00580dd021e56241fe8275233d456ea3f95f7251542b631286210aca15b454ecd4530fa0d541488671049a0024aa9934b03be4a340528d6b2c9a4d6408889188acb0d5412686711fce3514c3e82911a5a151caa9934b03be264c2b28d6b08c115963c981bb0a424d642b28a9d2a8d35aeafb94af0a3e139cc9d4d4586aa35149374a27b212289a6a2c671049a15b4aa9992b290526fe04995bd2aa254d2428c99324350d561aa829112490d561488f53052219c4126800910161c9c3b387010df621443c287810f56154c6a582551a8a264cb78835501a226fa6a5c72723424d2c38c4d45a8da2bec172485190165772148c56d138e035c338856d0f7e0cb415a95970e0e1bfc0ad815d1a5a0a4416a8403ac8a1182148c671056a5f8caa9824d00122144172828f058a0a4401884f50bf6100c23e48518ce20ad4696885108c134b606b98f32daa61f23dcc7bf03a64d243dc4d0b872631322d5c285078d06663eb8198849b035c12644cd87265ccc1c8424d849a1744c3e424d8d821874338880b049a08b416a954e849b1b0464c880b27b60ad4c7990ad00120b946858291058a0b2434285950b4e17b4a28987d0e061d643ab8aa70b5621c4c6b8cc324aa0934266987319bd093692a824d1aaa35bc69d8d151ad613cc1759248849b34b46a28d2f049a35326a2d3392d8613cc44b888b1a8934b6696824d1a9535166a28d992b0a348a856c5d301ae5b4cc7945ab8f621eac4de90ac834f08140d385aa95f71acc57d4c4d9ea614666f2851924dd2bee2b682d70fba554c3f4876f01ae26fe0ef82b513260a8a486cb5d189a)) (q (ReplayFast.packedGroup 6 0x279a4f2c21113c9278e10889e293a708444e949d18422274204cc211013126f610889bc914f0844453495f8422257a49ec2111279237610888dc8b7308442dc483b842220ea3f4c2110fd11bb610886ec8b2b08442ca45e584221792277c21109dd132e10884ca842b084410a4adb869e0b141cc44ed8fc613b428384fb1b8913b62768bd08cdb2c6c6cd8d551756365c3f1866c955b08446894a9984222e0a531c4390f8127f6298846090ff08440e6901903a20032410c7e3258d0f6e43f95a707b620846e949a7827e0cda4ccc559043e563c9f294c091d3130453146dd84225d8c36e47899c92485a358c21113fa0a8a303c2211a01181610883072f2a1e1401084cb0bce2ab22fbc25525f115462a8913a8b53088c684457d830a311a238c5f722a10406108964d0202380a1f9c2111ea10a563ef857c84830b2481b40bd842203d409f823d06be51ac97c8999058e0b141c9838b0eb21d343af86ed090a0d7431e820303fa05e430286c1017a0b9c23898c9287e0a543c48e3d2d4614b40198053048211dc90e4241946a33840fd9343249e21541208f331812556c79392792362464c049862507e511c64c982a083f723a47ed40f58d62269c85682110d62269c0988329077a16a4500875f0c0e11c40fd81fd05ca03d40b1447184221ac44d3813106520ef42d48a010c721d7c30387632b6211c43948cc91c0e0ca4b268a98934f08443af83290dda269c3c28ada99930d241a397272f192b6e108832902620ef411889a723862b6a358c329072516a610886b10b51181e108828d0592269a285c50b0c0e473264cc149188d18ee108863a990f3e343854c85897212ec89f4629856218a251aca35190a1064208904c990b4a8420f904e988f154489d857b2262311cafe8fe2988f01cc2a8913b0af644c47fc8ac38d8235ca2a8c5fd229244042bd91310aa209a478991128af732148808073229215442bd91e294c712fc89f457b854a298c2f68ac3226e107c1339113234632649f893dd0af52b0e53180731ff2468c7f08c9894c701cc899841504e23fe489382990bde0a941ee98e12aca15ec9f983472a7115ee1ee95650af5154623d8551054a298c8989101008e0b5408f8fe304ea44ec1388ff9224e17bc9be93dd068e44fc561911f0e661d8cab283f894c7298c89d811f08f635cc7fc4a63a202047c6234551823e3f8c2a891312202321c5318c9984e2449a643cc35227a047484b9101055a047c7f185512262171423d810322523fe4048898722391546643811d212e047c7f18035020630d489e844508a244d489c81df012659f40f98825116261ec2a6855118f5321e08e9097186a44f41569100986b30d4642d46b1fc530d68808c3504ea44ea623c2751fc530d6a358c34987f1d5c0bb4c358b9e1adc3d38ff89813435c8dd82ad25b12f0611098592b252bce31587d29477002415780d514750db60558812841f083c1b68bc095c7086c5798ae28423321475782112bf63852108c26704211846b1c861097cf17bc7fd4a978baa2a5c2d8896e972f134cb2f4a2994524ab2375c47b0c3a1baa5bbd2cf037e434a5a8c07b176100de01e8036962f118423a96c6806f00dc0228fd495eb2f2c5dc8b9d133e2f22041cd490106130c255932092b333046688e8b09824cb20d7c1af12b12a9ec358af481cf0f3c0734a63884244ec20f8299226d296e1a68e38945334c48d541d7835a075a46dce4d0c921fe4a1a471b9ffa556c1568fd289172e246d643438aaa2eaa121c47b18da2d44637916b188d063e28f81768283050469f8b970702047c1a1903a828330245148cc928d62e5c10c8d3f0282063c880814b1a99063e5cb83891a1e05b41af847b1aa234fcbcc889b1086063a0a0cb9719920e24687816d04320d7c23d8d512f32226c4428843048605040c7c13f031e0d0e0408d46828333241c48d0f02da0d7c3998a5b066e0ba4b1197972afa0d0c12482670e36287c7fc90530296050424598a511b5296e3ac8d4d02964522514c30f172e30240a4824102c64402176c3890e3108de17682369423516c48349eb89ea154c4f587bc8e270d1c548450999321422118c2310e25280631c8a62840f326410348a384464a42378c6710de11cb664c88a28c0b326430243bd8fce0ef21aac35f06a91106396922a81f303e422041af835e42d2114c229162d1ce60338738827304e489549ab87a245fa07bc68f01ed028623d80a081b3013c06c898383a2326450044d1993213424bed679190d223ebee92b0877f0efc4be48818ba22a9a17fc23f05fd217ec5a8dd6805b00b44d547efa08639421cbc5c5072d1eb62ec8e8c8f2f1ea452d46f18ace43ea31ac009216112c61bd8a1088bf417c44442fb97ce56ba14fc05326c105662588159227e12ac87641598952130c84d40c9b026032488884ab23b9032625484c3220d02f617380a1823e0ac451482fb08ae0ac4314801d041218d405095ed056218a400e82090c6a029487d8a2908be44b414f80bd0192009c18793730c9e1fbc0ac463594520074158862908be44b414f80c90c5a30fc1c8445f8562587400e829f0c5203245be8635047a18741c486850dda202c3d6878510be3a6431695ed002e009cbf8429f856228a40bb40c985620324514810f871605da064c2b1047a431472e866b2192) (q (ReplayFast.packedGroup 6 0x145a76dc4d308d245a24f7c6b50072172425689ed1d4a3e5c40e844711560a1c7de452f808200e42e486b50a5e3e9c256965d1d4914be35a8edb082a38dc08f80390b923bf47de852f098a3a544f798ba8a5f15cc2b889ed1b9a14bc7cb4efd8d6a00e42b98571050e12fc45588f50abe06ec0df98bb1d293b6e35a8041007217242bb85730aea15c4c5494571f2e3e9c76d8fbd050e12fc45288ab102a23d452183f70abe38dc02b81bf023e519474a4edb8ae615c42978daa9d6711147c94e6584ea3b5a47cc2751d9101be47c806e90a712e44294e519eda386c71dc2751d6d374e7b6841b1c35327608f8df2972312e47d74b4d9eea290cc5d8e2490a715d42b8885295e715cc2b89888950315cc2b88e25315638c24f6d88b118256fa47cd3b92c5d214e20e8a8101091ad622d86b500711d2e43188f88d6b115c22484531c9e3cd47a58287114a22c4c458f3c8b9b17346fe82771da5173613982711c69125e25f84c51d1d00e676d80391f8e51ac71d84531ee211247cc845b1cca622c45888a517763f1435a88c31166290c7c384571f7e173442989ed083e23a47d584971f7117362e698a8807300e476d471d808201be2e283e480731d2c5a68f7100723e1c20a8eff148500e638e8e65169a3dc43a585c7007262a413382751f323bf40378fc480731c7473282ad0e9600e42bb8af31f3201fcc2e4af38e9664645794a438aee15d402d841507ed1c765218fc5169a3dc43a58573023a1b0413382711dfa3cc44ce82991e0a3ee420f83b90e392d365218fc50ba61d2c36087a715e7099c77e4a4384ea1d2ea358e3a8e3b112c7cc4607866e0ce41c48e508b03077c9a594512051124603e86072a26064217ec7792f510b06492923b1ea5054e08f82c102a6445c30582fd0582054c1aa8b910ff20b5423b9117211a45cc27f85550b02240c48d8a570d4e19ec64e838116c90bf61af82fd1fea04741608b4d19764d5417e835f1d66445a17ec2c1023a11ec5a6911705fa261c3d393551ae6173c52142fd88f60d7c0bb80eb058225343ab800905fa02845798b8085fb0d7c0bb811d058225343ae87570e964be45a68925076e0b246e9833285833d74160901105aa56e408e835f022a0bf42488ef11d4e0d7c3778b751fd90bf623d85ef2fe63e6c15a42c1a0223d7416a95b9023a0024116835f0e3a0bf416084911d223df415a8f9b1fda0f8c3f184ed09e60e0427f8bc49f3708b423d86112332463a7bec7a508a6115c12c90e90c693d76808811506be05dc23b9239092308b428b8e912b8612440d68a98979f15a45e74eb38c82114c52f4b7589fe2dd41f14cab8a1a13cc5e24b8d8ba259621b4cbb70702357a0a9c47b2f6611ec1c083691719010e0218153048d327e8318c9f083a41c264fcc9f0832105c8334c9fa04e4b825b3cb6719560e0464f4cb180fa08844808903108620cc0cb81f10c0d32ae64f8b67196228cc6554cff81d61c8467f4cb3801a50da564cac919623ccc23d8ac916ce0e046598a37113e24147598caa979f3a4428b4b7586ea48b2564c2d50621228e5e498cd18650c4623d8f3306222f2c1b5cdd520463672188cf3306e2228c1b5835f06ea4304564838116ea2f245d5860b1eba2f3c18894ea9ebb1c9c2f18c6989d25ef21b8c22b04462f221b5cf332f32227448d836b08ee31a21b5c47b1e665e6444e891b1146036c7ae8cab1b3611dc1b88d8d2d8619ec4cf84e90fc639342fe87251b42241ca35836a9ebb3cccbcc889d1236227c4828eb3228611dc6db4cbf9236450a634cbab22862ee25aac6e50429228e799847b18fa201c5aa88a3113e24146348eb318f50dae37d87010bce1c0c0bb87590e920e2c2ca82552ff50d861b58b8706c22dd21b5c37706d632fa7abd175179d3d4686e8bc89e672e74799847b1ae235bc11284771ac219ec8c2860b1aa93cce5ce8d6f1e4f14346aa4f138c924cca757c2d502ed3a363608e838eb2187267bc0172a99296e4de870e8bf7554c2fd89ea8107296c0419159227d00ae6678b0b19ee2dd40158cbe9c674f241ce81a11861296e0418e33227e12a48ab42118422296a4f5c21113d52a5e1088a969ca3084474142638422098a701c2111c0538f61088f5c953b084454e4d458422351267ec21119f91aae10886aa892f084424b41e184220782599c21116651e1e108878691d7084447546538422194a05cc21101712fa61088be891bf084446f47f184221fc21d1c21107451fd610887f49c73084483a4931842224c226cc21109b138561088f569c2308448b74e078422472a6fac21123b11c2610887089bbb08448a54dd7842244826e9c211209535461088f7c9a9308446ee46e184221b82596c2111659351e108924483a708440e947ef84221fba4bec21112f934c610893068f5b08443d64d1384223942687c211246d27be10889ee9a13084471e4b4b84222d2a339c2110ce53406108920899d308446744ce18422436254fc211153d334610891908c6f084431b4c798422384209bc211026d30261088df4956f084455b4bd1842231e25c2c21117092e0e1088e389577084455d4ad384222b4a39dc2110e7508061088200838708440e14979842225e2006c211001925d610889748be308442f846638422198a4d9c211136525be108896e8f6708443d949e78422) (ReplayFast.packedGroup 6 0x1f440f481f70f92171c1568a87106e4eca042c0851e6909a621f864b0b4a110423990290a3e14d44b7408584d211440ef80848d6b622c9c9962a810b393c22880850b7a06fc7a5408588a2111422985771d1e3a5474285bd0e96156c73385c701090f0625b83c08b7b15c4611455d84ea3af2134c55d04d1081e2bb8575040e0fdc70d80572871157624b855d28d6386a2aec49700721b0475b827104ce3c6c77485ef27b909a624b855d1eda3adc13496a51dd115767288497adaa00e2247d62f040e38d223cc7930e190ff62f69635007104ae369812b091d017620e85bf07cd013645a88c5311d00e6026805d07fa00e42288e5e807301341fe84791c7e1ad4731805d0072130cc4184451ca911e61fe804d08f2396435a8e6300ba00e4228855d1cbd11e602e804d0d6a0ff473180390ae615c472284791be611442228e5f1caa1e6cc4788c7317623d40dd856288f301341fe805d2c4209d473043fd88aa01721e0c5750ae2061c20c88b7040f15dc2ba987e80c35e4c7bf405d80ba3cd202fd88f1ebd017602f805d007212fc7a5405f80ba018402f803b07fa1ad422582071f7a0a7c7c9420780721ad41e08f5480c3017402686b50072394c7b782071ed5017e02e804d0d6a00e40308e531ede3dac02f8207b106112c7af405f80c2386c02e8f6b009a394c23c8039098612a473e805f1ec5018623c805d007216f410384bf095a125c7188fa100bf5194c5d806100be260a103c5bd00ba1ad41038fbd1d9a011c14f85c8840f1ad401c8207008a0f0477e420788f216f410386b500723b5c7338dfd312a5194a3388f100ca3a6c40a87351d79081e35a8039008e0f0474a8e372ca61784396820700ca3be4152830f1f06599c45c87348b7b00e402e804d1cbe12fc1fe80471c8911e623c811d009a327223cc05d009a11e402680390b7a218c25f811d1cbd218e01d803907fa0a7c1e085c988963e4a1e0c5c9078116f602686b5023a398a23cc11d1ca50ff601c85c9009a1ad47318e5f07830f04c4a43e9807601146fb429fb11e230449f405d88b2393c026c039009a170c1fe805d0082624c1f489ed115623d4c4a829f1f16111c7d0429f87fa01740208039009a170c1f488a5102a27b42b985750ae20a7c23c84471d0a1d2c2de8f8f1b9a37142b484d3169916f62e189ed0b791d2e2b88d9a8b7b107c2088e2527da3dd223cc0410b860fa445588f5312a3d2a14fc039009a0ff402e80410b860fa44578863205622ac47a9895053e111c766429f8b8627b479e405d87fa013401c829f150a1114228805d027e1d2a02ec039009a0ff414f8a8508a211147c9989511ee24ec47a89210f362354742962100ba3e547608f8f055a11e42de474b9d823e4c74298950e9640aa46aca85053e0ff4026803915e63e2c75288d511e662542288f9295e71114542c29f1ebe0ff4c5c843931610a7e1fe8039009a0a7c79a455f9baa20dc593429f88a215dcb3a88c711ea625440e8ea51f423b342bb96751196218c415803f055a40ac9da962b1d1e0c3c0dd829e87fb013401c857707fa157c5428b911ed611147668af31f252a162af8039150a114479a4af3acea232c43185c3055a6262542c4b91e8d27be2b985750ae2379c2b38de08e6b15dc2ba971e8abf0ff47a58039009a157c28b84470e69254e5958853906e37a239ac5c328d63cd470b8f3d0082624cc548f41082a134c79c455f87fa013401c855f0de611442bb8ecd276a216c45896751d65157e02680390b860ff42bb8451088a3b340428f9287fb00e402685c30aee1e6c25f84a909860ff402e8f63088a3b140428f8a87fb12d425f879b0b8615dc7b384451d9202147c7405d809a00e43cd85470b8602a42bb805d0abe1cd4733844507f91cd62bb84452da6167cb068ebd010a3dd22afc6b51eb63b6c230405d8f36151c2e18f35088a15dc02e8e6707fb3a14042c2ad26d101762bb85752c425b4c2ce859f28a253640428ec11da659d49b485df11860a9415588b31d420ff44a9805d1d3502162bb82ad26d23e541348eed2d4a09d4712404d8d6a00e42bb85730aea02147b7804d1f6a157c2288fbd0952130c7d38e952da61114b10859f1f2e3f0cb06809308623e0c46185df11660ff4b078057287238da2afc6b5009a3ed40428f6f0abe3e0c2228f9710a6024c35a80390aee15cc29784311d2a231c029881d26d63a942cf989c8abf1ad439a8fc3010a3dbc2288fbd1cca1ad401c85770ae615d42b880930a5e10c474a88c71186207447a88b31d4a157cb078fa7037662ec71b452f812615dc2b9852e8e6b1ad40428f6f0aee15ccb108e9508a23ef42228f97012614bec428af2809b1ad40428f6f007214bc0268f830e6a3f0c22285d313de3e5a39ac5750ae2105c39a8a852c5d39962228f968a5f1ad401c84b510a5013635a80851ede11147cb852f009a38da4f7c0930d6a02147b785770ae627ba297c0930d6a02147b785770ae614bc2118fc30ba627be21888c711ea5b4c74a8af310a711447de452f8d6a14bc2e98e651f8514be35a85750ae25b4c74a81870a2a238c458988a810b1ad401c85c9008214bc7da84b910a627b47e18f97010a27bc7c140858d6a00e425c8411010a229440a8a431dfb51ac71b49ef8aee4bc42348e37083e3632297c6b50a5e3e0c4f78fa709a6)))) (q (q (ReplayFast.packedGroup 6 0x2142578f4080df06d42b38457088e044404280390aee15d42b8847f00de30ec61685bd1866310c0b08475188207d425d81ef161a09a2037c039036a159c22385471c9e021402086e70fa21f343e4857100de62c46ec84751baa1e844aa891b1e7a0a7c4f685bf0d3d01be0da8457088e03e4727843d10c615dc2b8814b177a021425d81511c9e10f41ef81b50ace115c22385470fa21f342b8847708ea01bc0568b3111b62cba037c54708d614c407c808507ba393c01c90991172216c58688b131163e5c7ca806f1eea11b4269896f0a3511ae7278085008200e437387cd0aee07a40fb87c91d823b2476b985d161a4da476987a108424e5221ec1b508ae111c2b882ef02962ec2177c0f9010a393c7428e950b8a62a20dac08507ba06d423a80f905dd10e62ea87af0cb617c427a41b5836a03e404283dd08ee0bbe73c98b0836b02141ee847d0872118407c808507ba393c79e8c351cf214bc7a5411181f2442c0888475037602141ee80390ae615d42b881b5088e15a42b6989b1bc237a46f68dcd03ea12ec25781ef11be09a47e198c50826134c7c142699c9e021402086490d6a3e547c5806f314d07be727808500823ed40f78f8e83eb03e4727808500823a1474a81ef8c921ad20dac11108ee11d404283dd0fa215cc0f481f70f9215c4230843912a636aa0b4c7250ea61ecc273416181f202141ee80391d2a631425d84931f6a2e5c46f8f83025f104c7e141118ae615c42bb8dbb138203e60b4808507ba03e4230803903ea04bc36c9441087a11dc004826908ea1f440f481f70f9215c40f78c2315f220dc62040f9807205a40fa812f0db2510421e800902c21754c9a864b065e03e410281b508e6100408882ee81f300e40978161326a0cbc0fa816908ae10f400486d90baa192ca2081330c660ffc23980f903fe16e417742698db215a40d684610baa18cc9a5934707fe09a221ec161007204bc36c944103ea05a404283dd0dce1f342bb81e90ae2370421e94d908c25b9c3219935065e4e9c6948d63177a0dbc4a2443d8ae215dc0fa856903de30b20b0c039025e1b64a2081f502d202141ee85770ae251fc3c1856708c217543d786710cb61bc400487eb09ea3024708895f0c9662ec63a8a5f1b2104be09f816903ea10f404283dd007211acb42853d0a7e2ca423087df0faa1f84101812f0e12138c3ad816100960bba235c1f51c9e021402087d10f9a15dc2b8854708ae159c2b481ef186616f44f08c2d188611d4620846b11b61ad2235c08507be00e40fa81692a025b9c1e68f8b1f2e3c34250812b0da619147c788d910ae237c2ff8f9483df07d42b38547027e00e437387d10f9a15dc0f781e903ee1f242b881c5109e255c3d08dc108ee11d46d88b31106e37c221ec0390dce1f340f781e90f9215d42b88dc508d627bc2b4843c88d715c42ba80390dce1f340f781e90f925a145948de7087b31fc61d41f58ae615c46d585751bc200e4afb81691c9e37345ec81f50a0e4e5c7c78f9d269a10f2220c81d025507d627485730ae22f642bb8dbb027e07a40fa81f71b5611dc2488b2a887b3c3cc45843ba6e204aa177cf171d6209c470b4169888e04fc01c85770ae615c4220846b1b6e36ec21e843b05de34a42708bbd093a1c942a0964d02c6102c7d181ad31f205a440581330f6515062bb8571154604fc01c86e70f9a07bc0f487c912e21c0c2028dc1203231fc61644e18ae211ac2bb82ef1a5215cc6dd8449087a36dc2208d9109c2147c01c96950aee15c43ab8bbd06de3cbc78f806f1e5913862bb8571010a2ef42bb8571154604fc24e85070e4a3dec3e28415009638b224ec5710aee36fc01c86e703d21f244b5894685df11041778039274e1274b4a8888893b110423582ef1d9d11ae22080390ae615c4234846b087257dcae18d3488d700e423584392bed11ae2348447088204fc235843909d204fc2b981e903ea07dc2b884771b562cac2488bd888d700e4373857303d21f242b884df31ae13843ef82030a8237346f5849d17b111062b985750ae245a421c8de085df111c01c934d2dce0bbc2b9857508d6579c37284411b4511ae01c85770ae257dc21c8d9085df158c01c808507ba5b9c19686db269a08fc4b3801500960bbc393861f0e221e144058e1d0c6e11ac2d889c50bce600c2248b248c3f00e42ea85d11f86108471b42ef865a1b6c30f951d05de1754c888b248ac700e422396e7269a15cc2ba85710ac6579c37284692b863782372c5770ae615c46dd45638072111c32195f70a6a10e401c832d02c600e44b3804b065a1b942bb85712bda2ef423e98b11ac62c8c676850700fa41a41bb8e2d27d6383a220c4692b8501be72780850082104c03740859c9e021479a844100721114229856307da00e4b6a872d10c73a1474a843f887e399a396c4510e5a2a0413a8ecd0a5e3b02396c0390bb24dac00c872d1f263b3421f8fbc8e5b00e425b84ab0e5a22dc36c943d1172134c431841b317e10fc71248b99f1e10fc7da48b79f1610fc7d348639f0610fc7ba472d807237f47648ec508361b64a1e84d31d79158e7ca8fc3087e3b4a220cf35088a11047aa84531e69110679a80851c9e00e4b6a84511e7a00e42bb85730ae259d421f88c71cce3b3447a81bf0a5e158c25b879311be3b2221fc5772cea22c448e88cb1056) (q (ReplayFast.packedGroup 6 0x18638080090df60b5c2d8805f0e922f443b7875b241a1c0ca35838b22361e7c5f68061193e035c23d81630aa23ea4887866c80c311ec3818701101e002437d805f0eb61d242d8838b0ede0b5c88d80d7045e11d41d3405fa8d6402a02ec7a9152d013697c9125071500e61c5800b80120cdc08d80c12031000e3fa886a800300041fe80028003000479c40038002000c7c0855d0099000e01c804d00e6000c2e68f2c8007000c13a804c8007081c001805d009a01bc2bb85730aea3b4c7628ecd0842002c2538e67009e36345468d971b3210042348fac800700e402680031da609dc75540038006013403980391fda26bc058405d809a07dc71d8f6c80730134001803911f23eca01cd6950071013670b806f0232022a005c4af310e2582001c00b0006011425d804d083e15d42b881870a2a239c45583e70b8a0174037845b1dad013602e804d1bf9017602e804d0072018471a85d100be383c36087a704ca380202fc05f00c3000c00584bb083e061c0f7405f80ba013401c8e8d1c690176026800300ba061c70b405d8006002c25d80450aea15c420e88e500b901360378e1f00020134a358e20809b0004001800b0976107c0c381ef1d79002e000806f009a07dc037800b1c3e386a005c1f70072017c7b68eb700161d641388f1a801700e4360800a80bf07dc71d400380de00e4001805f1a3e39f202fc00300c201bc0e8805f00710186001806f00c203049b940618072018402fd6d5007201bc027937500ca3d8c196805e80cb01bc027954711923d8c02fcf090876017a030c06100de013c2bb857103aa002443f95471c06125c7b18f6b08de127c6db4061800201bc026c4551eb5000e001804d00de013c030806503a24dd2030c06f001204cc0278001012e03f401898b100d212cc030406580de013c03281cd26e9019601c86d92882000410a84dd1e710136037811d290601346fb841f00ca000474080390aee15cc2b88d911b5611b45e880030a6202143a540659bee15c473a818d176101360008e81009201ba001c00100de000c74081110092000c74484a10aea15c41f48df7009a107c74981b515f6144a026c0031bee0fa474484a1083a04bc026818d1ce9013601c85730aea258445288d3091204ac0918e7115220d1c0f4400b8ba2002a001c06f023a000a005c5ed0c29000e0058009007201342e8800300ca063420f80ad00de013c00085730aea15c48a088a5115622c446988e711ea144c399809b1ef217b4036924d036236aa04dc00100de15dc2b985750912121c00781230b261b1421b809b1e3e3c842f6806d2499026e03780390ae615c41978eef267a52ac0dd87930ac21722026c00300ca063420f80ad01f201bc01c85730aea3e9479684a1065e450445288d3009a1222032c0f9015a04440058047000201bc0328e351c4217b4036924d1c4a0a7c22d8e3680db007c03640658002519403282691ef1000e05680f909d2000c20f800b03ea026c1348e34813701bc08e800100de00e41348e2102be007c04e809b2c123894702939731464d3446384411c11057e0008e210bda002401c85d100de013c2b9857100da49340d88bd880db0024027802100da01a406c82a505de64040af42ef80da008402781cd03a234c2134c00900de013c9d0800100de15dc2b985750896594445288b111a612240078123086200c40328f7483eb01bc02780011ef258c47144003815a011c037812f000607be2ba857111ca4502097c5750ae212840da8514815b03e400085750ae23b4c75e8ec50bda12840978dfd0076107c0da85150a26063439980ad290a207476b88ab127d06d62b9857511c6239c46988ab090e163c1f3412f800201bc08c924b1d7903e6a35841d00de00e42b9857501f238a42508dfd2282229446984890256048c704832d1c8103e620e85bf0aea15c401d800b07ce229445588d311ce14540c68275015b01bc01c85730aea3b147558489065e01360918e40801701bc2508003896611647d04001809a07dc037845900023d9c7b5805f118622cc39a81f51dd239f41e081ee800301bc225845901f2013400088b5118a000c2088fb5311e3e3a001c815114a000c0058f8e800722d446285770ae6000c2c6842e80173e5c7c985c509660f82000c06f089601342bb85730aea290c39a80ad08220fdc1fa800b0002162c1f288a5116210c471285e11dd9044608e806e809b06d4177806f009a116c0fb812e809b0f7c0fb81111ebe0134134411180de0bbc20a83df08263e54c4788c311661cd40884415887a104c20a8e34887b07dc6e9412f825e3dba02fc06f08b6112c02f8f6e85df0bbc0fb806f0072116c2258f6f1ebe623c46188b30e6a58bc774937b1ed90bbe17788b5102a23144528ec301f23b5cc478ec31d820f7e225806e85df01bc2bb857507ee015c9d485770aea0fd42ee80391282123a134c7351dd201bc2bb8f6d2cee07ba103c45900dd07de22a806e83eb1cd4774820700de10640f7c5e11c3507a61378e6a836b00e40b0c7570a3d04462f08ef681f3116c03740ad80de38b42f08ef2810b12ec2598e8e80df01bc2b985711b5615dc6dd8477165607a40fb87d10f9211d4429406f8fa215dc0f481f70f9215c40378db708ee11d42af8d9a80df06d422b844701f2393c0378e851d2a10fc177406f80de) (ReplayFast.packedGroup 6 0xabc36080c301aa035c225845500921aec407847b001201842ed8efb0ece1d9411785171542351c9ba8a2f04d10186360847b00c2022cbfd40618d661b0422a8459009200c416b825d0b36178440789bd00c2035c152847b045e0c041c6871113ae0cc21c6c75b0716327c71c830f00ca06363f1915e818b203c26580630d7611ec12c822f00ce0314aba8c9f1362019441040c580123a743d18b4a80cf1aec004818c806311ec23a86bb05ae019c06180d501ae116440780090062031412d834d068e08bc51d88a70e3e06360c687be818b0b5c06280610186035440786b318f2096c9ef87df0c2e63e2033c06722290e1636085e120150d2e9c28c4a86071d9c56282ef8e4e3f3a14ec02113a109a619b88470715012614e804904d21d3c3ad876308aa11d41a5802124720bbc202838b0d76203c00484850d6627442ed8df885df145c134429d809209a43a7875b0ec6115423a834b0042002428b8405053a0bbc4eb429d8d7664a44078389066e0a7435988dc853b00242d8904484d309a423a9239053a0c0c70f873c869750dc70f82e2809311d491c847b009229ca181ce1f09d20c0c134c47504d10c0e23a9239053a0b8e91c97fa853f1acc265429d8eb25a3453942698d823b82132d20b2069090e8688c8c84833b641c64087995a021c58e4207a21213148f241f78f364aba0fac3fb104a58aa0f7c7ef1a26279c52a84d50a71075602780d72f8d03c69d589ce800f0cac1c9832b01e21b6c380874903de075423d80070e2903c619586db0e021d240f7838b068e0b54025816310160754a35823f1a020abc27a805503ea5b143c2864d0be203c20fac02706060a8a0f7c80b047e07bc1a392f9023203cc4c282d30f0a5e1c14d41ef861240bc0138dd683ab0cac84a880b03aa0e2a0f4c911157107561a5832b0bb21b6c11f936b00325b143c284cb0bce4be433884512fc506d6c6f817683632d1c59c8379166d063603087271365057e2e8895f0c31044e02586db0226174438385d902be5b9c9e7830b060e06342b6859d004e05d401282a10362554c0ef835b0bc20b9c28f847520be4e5c93790b309f231c20d8c4e90e5d0636089870700960e4a0afc1ab17fe044c383804b0db613340128d0b05ce4be41628a732e0e4534184411382262034025856d2aa641a4aa596e712e61e340af961b2c46524c1958027004a375c8a6899502ee4d54c00415f8ada044c406954b2dce25cc36d823f2aa627ac025870f065604be1ad80250bed044e02586db0e1e0cac01282e682031ed43d787a90baa027426586630ce2116c0ef81010db65b9c08c943305c50406025809d0f6a116c0ef934b025e044c080412f801217543d487af0f6a1b6428f94411c2261c44f5411380961ea43d7809d099619c42ea8b7d072651ac0c741018f520274338866305c24d643d487af013a132c2ea86710cc609043da845b03be4d1c9a5804b0f2606ec08c82cd0d2a1bfca9889931f620e341b384531a0d027604e87b508b64d1c0ef86bb0daa1f9c00486711cba070c9a69597020250b44c541018f6a116c9a380090daa1ea421c87e708e65adc04ec7b508b64d1c0ef809d0daa1f9c00485d50f52190c025822d014219c40ee81a90cb610e40e187eb05a61aacb6a851d1352047c64f8242813b012c00485d50cb61fac6f2404b8e0204043d480090096195c34286628097040400487a91016012c4bb84ca8097040400487a90f6a1bec380870310160464333804b0ce20b82025c7e7023224c40048e110c5618bc1168671019a63ccaf6934b18024dbc089964d035a0d74029804b0b02027464f87e321be26a47ed412b801216c208cc2b701b6179a089c0171e390446164829c8203202c080856d2a95040608898f3020204444058703132615b43de96d510f21e5a080c101004904460808111004a07440e68113022e20ea089c1d1009e1c0c0bb875700c20b9c0898e02822304442f08101004a047409541118222040400486fb0e020464012812b08f64be42f38b80825730fc03082e6823304440808025022e15b43c689948223002438082af1c9216942b68cfc82031d643a4880b00121bec38087030222046403081010bce1654783811b871609545c0411982224be43a480090df61c04381880b0bce132c2ca87ab03be5b9c4c98a1b071504463a480090df61c04381880b01ae04642f384cb0b2a0e2c3d582550221046606b87030232264c15a8d010545046606b98f28223077c9a596e706b9040608087590f561c0c97c811105ca01840ef89932a990446381822d01962144aa6410190165802000c0010f2903f6000937e81f3000441140b18002243a056c38518bd027623d897d0dba514204dc46f0429025e7458cc112b223a48b0408589d2407a039cac518f101be10d8a192a36357c589958f12ba23fc0f6955680db36c458e8c231ab231b43fe88cf03da2522032c0651b62308c2ad8d9a80cb30a47b48da080c31aec407847b00121bec38187010b62017c3ad874917a248343c1806100ca013c26889932bee59340e8908108ea04047018409059617ea032c47b0e02002437d85b100be1d24030870317a21d6c906806d04161e34b60922f08ea451c03285f5081101b638086fb00be1d24030870308f600242d8880f0b2a1dbc78380650bf22652032c04d0b29))) (q (ReplayFast.packedGroup 6 0x105c16c44cd823e3aba262c0531c7912ee7e98ffd055a416a18ec31d0af50de6b88920f16f60de45f044af85022852256cb4706ee305a153d0f9054e490a250c6390c7a1bb224ec6250a09125e23b8f72892712d4877403b807653fc7ff8035214912460448c5e891f166c2d38723240912260b1822d1c05121e6d884831abd11b6a418e0d0fc511ae2f1880b0e061f7c2f5865c889f1c9c34044418dba126a21ec7fb061e10f4554843e887b0c3c554850d087a143411294291202210ca9d8ea91e22065221ec43d18c211ec57e443daeca10f221fc50d19625c5a21ecb0108f631f221dcc7318da16bc62b41818ab2060221bc1a12b0510c609f8547037e3742217cc472f4e0c74189919280d358342d396ff2c1601a459643558bda5bfa18fca2b1505070e4de81c285671ea41aa426386be4044138900b0bde2b0c826831f0d6e4fec22b8431056605dc4fa8263171a1eea18fd01104e20d7c805905b087610f49b18ac3209a17bc82e831f2e2634342178c47095a415c8cc80eb20a604cc21b443da0b60a9492082ad058a3f4c4d1975511da0fccb91443b86be10e6360900a886f599c42d88b12cae126c8288521016a58b47e988ed204110c680585ef2fe609c482b8fd3201617bc82d82ad085e0c7c82e85d10c3110be68684bf096641744a09054883b40448fd441583fa082c9a58e3c88273a1c623440582c6449c200c1db24510ff628f923c87f733b45028d0287ef058c743912684375e3c10d8c1283d71f8c937418183d6060433f43f5a8d605da1f4ca6308f90f9e5fe83e182c6311a1efd41312bd0f66a8d8b6924fa2f6a1e0cbd709e62f7a1b6c47b1715051601e814506d90ede09883292b41045e08b897483b340640ec413b82765cfa001c30f00062aba185d5b904bd0b0618582c087370e6c4cb8c7a874f28bc19b438d89c6137c0bd9436870b14c42998cb309bd0d66c748ee483eb00f40df81f4821b4ec408693fe86ab1ebc265434d849625443e783448077010401d80471f95076e0bf81db16750cf62f785cf15990176004833d22ba01740cc433d80121adc6ab409d867a369c19e866b0cb6199404e804b06be0d54050800915fe2f343d38b80867b027415dc56d025f012c3df409d86be0d544a68f530ada0024c27809d05761d0430b95ed01824d2c0ef94a906b204bc19682e70cb263d204ed553013a0822192c7ab0f62132a15dc015003e3fdc340405d8d1a195c33085a700ba2bfa14bc6492a490a56726892b2b8909a614682e684b3200c288955c84631264b8393c081b71a3c34982b701b61f4c69585d517dd07ee15880a1119900ae0158cde83b7052c0a88b72826b04d4a219061097641f20bfc14b029a2fda09acfe51fd612847f440d980821714430885d105222b448f844f127e156caa440c59d6a11f2026d779129d012623d8049023a031450080d93036013408f817706be03ee7ed901b0102415206cc04d018a11ec500811d0bd25fcc86a9024818b0134a88406197522ec45d9899f1731012623d8477023a0a6403091eb0092518423d8a0109d217a415b97f3018a11ec2f497f3023e4044aad9225233624e486140c58cea0c3c08f85fd08f603148c297bd076e3182062c47b1de213f480d90e714f6317a030c3d9053211ec15d85e90fb21f9c026946100c2147c06285cf0e750316bc0847b05760a64090811d009a518403083392c420454062821503a606a40d6977c818b5e0423d82bb05320474026946100c20ce428b815d07b24d2c22386f708ee2802030d78121b62abc99f8993131248d4192404d88ee012623d82d523d500e66258ceb0c92339a018d8d70db25cd2005c0490d76203c23d800908aa116401886c100161ab401c835f0eb6013464f87050dfa16c45e88061086a0cf4062406181b2409492089db00c228a206cd0b31fb500e63568038809b012422a845900621b0400586ad2ff64be4162875b193e1d241af86bb08f601344d881fb2482276c51490b300c312cc61b400b88f6022c0058039870a29ca005c6c10092115422c844b00621acc030833d0d76203c01c85db001603145c298a1193e1b5a005c6bb101e11ec00485db07124be477d899523fe08140ff80fb001623741868ef5245d00e6024845508b2112c01886c125f21acc030833d0d76203c23d80090bb61edc01c80d91df626546ee8e07040a07fc0ed8a3c81b3002446e84f5018a0a5c3f840398d7600242ed92f901b2082c16380fb1ce600e206cc6bb101e11ec2ed833d132a481c062c0090fbe0a54783406186be012422a844b00621b0440786bb0bb64be416582c51df61d942748061069a0e241a38ac124c621ac32981d10a11018640786c10d76115401885db0896012422c847b0d664be41628efb0eca132c16580090716018411888dd1f22031410a822f01a60304517925c818b1efc1af813500d625cc0bf896309ae0f6c4ff89db253101860058337003e01ac06c40318d82018439380312d120314033d46b2ff500c622c806100ce035406180090a5a203c35989850e4e1b0406b82690eb61a0401885e1004209641d387050f460e321d3d58b071b0f6c48c426988b2018403387270d661b0406b845500921aec40780090bb61d9ca3580c51bba28f2062c0610e4e0abc35986c101ae112c22c845500920314018406185ae) (q (ReplayFast.packedGroup 6 0xe24a3582bd1a5e2f246e683db1e9201ec1798777028e580c80242bd912e4f9c44f8835113622141af83891a5e2f240b6807b069a4f4c2a7427d9ade07641348d4d1866535c44b888b113e213c1738703034219c4c1b8acb0a8e1dc4a458355073909a66cd81d91ade201c5938227057a27e45b38db704d2092413e8bc886d7058c64c43618a2e49ba1aac2e9134d0d3e0b18e4b224d0c7e2b6987d009613720eccbcb06d635c20bdcac9177203b45d5847b179617f416f893311a252f45e2872512524f9ca9e82810cfa119c1f78465085626d408e8121057213a41b88af517922224c2989dd06be5ac41b0820302f6005c2a385e303b23d5a15ccac9007a1b042fe831f17960b7c499890505722f2218fc03d0d820c7c80e8dd4863f00f456485fd0cfa29ea01ec6c1007a2c542fe8d71173a2b2433e8d551ade0c46112850d230900f65ce81030d820b9c360847d2bf21a5407f831f0d820a9403d946b0bfa00f41af920122e60e046b88d6f1aaa2014213850d2e2e0fbc48083e911763a4421485171a1a400a01ec47d054a088403d85fd06220d3c403850f144e283c52c889b113e22740f880dd049222ec432884f123628b4134827f0d46171c1aa84e900790d5605485fd07de2e2c23484610a8e4b1472b84251a9a343487e848c807b0d3c23e80ff0d2a01ec2fe80c50f821574222803d258a41bc842841120c90d3e6ea8a331b3900f615b822100f6201c287852f14f6289c5078a59112e04fc01e87cb0cee06fc66381ed0492222c13481df073e301a188cd71173a35bc402843f1aa90c0615a82e0842726b41e0821314c1082626982088567003426842618ec220420bfcb99111a2e4a096c79d2cc62f5208dc3470601029e33480a7119904060068162819b5b4c0ef40a788f63d1422b847b01420d545c087f308f651ac053861d0722386428f90a6814f0334053847b01420d545c0824928d60d7c1c49355023604046fa87bb170a60ec1be9781214e3fbc1f18a13135a3ea41e185591b49040623d8355023602845c080cd0712029ca35847b13ea4be415b8009159205fc2d3983b12f21e140808f193089040697c82b715920284080812c82ff1f543ef800904c21cec4eb85d7066e4cc44ff411b8ce62f42066c47b01420d545c0838b069e033415989f0819b4be415b80cd0236114c15d411b819a11ec050835517020e2c1a380a7188e21ac97c811b2fe60e4c15b800928d62e143188ad30bae0c444d78ac116e605fc56440cd82c6029e23d80a106aa2e0497c82b728d6033422b95ed08a6077c0d680a722ce23ac203838b07261e1c1a78e6d1f521d84564945107e1101e23d80a711d6459c97c946b08ae57b40d680cd03be114c15b832f15920406a2882da814f033497c80f308ae077c0508449014e11ec1aa8b810012040433584072032095c12991c50721101e97c8393023647121aacbcd25f20b3403342bb812e2b2211bc077046d00ae6d38159158e1efc3c286a509d203ac22c80c508a20d5420382b5058a1c6475c829509f2058c289912f0055056606885790575032606482ad02b109a61348fcc88e7182c4a5409f986e020403f8aec80df027c052847280db0194036982700de395c605455fab724d54a718c3d272d1576225847288df0e346a840d18cca0aea05fc0d1017e43fa10ec21d0a9a592a207c7210b6a167c2d3915d0b2a2f345684409802a007c1298680880f134cc4b960a877b147c04b43a7922239248594335931a4392167d65f066906260c48ace852b40fc183423f88f62e8c60a814919ad082620384090b4e625a0fcc20908ae06620e8c47b2681073609895a083872d6c6448c6f0a1a4074630412da5f20adc23d90f31702070c8c083a70621045e33d82948183261c86a409b929a0e449374099865204c41de823e801b047406b804f08b60264006809b03a2073408b8e97290607e44d282cf0e790036005800d0aba11f2006c0c1013200240e681d1009e21fc0068e971c82380caa3812d08de5f7c20794752bb60e2a04dc0c1013200240e681d1009e64543a6855f0f8a14a404d8cb28abf645400581cd03a211f4684855d81ae112c3e092f883f3520c8598ae520a9026604c81f90016146a0fcc11d01ae0b9a04cc009009e026406085288133035c0e681d1009e085404c813303f24be204cc04f03a20264004855d1542147a2aec04f039a3a5c0e88099001221fc10a98db090a0e2a1dacfeb04ea44221acd2190569044e089870c8553471c01d83b5143a0d6491042a794820a9c15482ad217d15463c2845920d1150619f8e9f01050eaec9c83aa8a5f0e042974431815210c20e1c7af0385036615580d88423080c10840e7846a039a28ac7d50a2909f61c0827c834f080c0d340b983fa02e2089c101022514fe2ec8742803b11ec00e4539801229b2299c4e90b3108fe11f8e0685370f3c40b423d847a0a6a298cbeb099513663f384d880031a74000452f8446307a28ac7e11665069e0d481a68a270d7c66140b9841602e2284cbe92d051416274900689fb338c5ab44f9861e43aa27acd49155909961328c76862327fc18844e1a3e6609226fc2c905421e0426544dd8ce20094065946d268e4d2cc9687b889af01f44fd81f117811356c398b08843f087c2ac86491e261f2ca1242d98cfa088c51b83cb113e) (ReplayFast.packedGroup 6 0x19ec2bf91f6873f313c8b6439dad2a114c08f90bc872b19ec33e8cae870b493c931435b9b3e00748e34355a60a128c1568a02855342bc28291e0839f1bac1c941ab9bca49ba017c47b03863f6c80d802f0921036e154822d25f203cc1aa811d06b648e455b81a9039e06b40d580490a3e036c3e996d503fd06ae154822d25f20474079835b156e06b40d581cf035248e423d8b811e9a18b42ce96d303fd0d6e23b82a886ab0aa411692f901e611dc28b84db042a06b40d49695014e1ee40e9800d06be4fb4274923903fe5b4c2ce95b521aa3f6c80d839b0102415a0ffc46103fe52ba163c761014e0e2cad08dc685530b9c97c869906aa0a6400680a727da06ec1ad934731b60b1c22890d505510d6e359893d06aa0a6400680a70a3e4cac28b84d309b60564b3c93ed03a611d491c89950c7a0d6c22283b71652121412f91d707350d6e58b93c30f110d569f682e714e611d491c434d8a4257da198c5d328f10cb6109951b0a962ebc27b8da886430ad400f95328637118c8c142478b8e091a186c4c318710bfe11184e085e3321488184bd23910a46a35903d27f20a448e842d38d060b5c74c42cfa40248c2149c4a105410a264e98082840b311c50f83231ff907fe31f89c283d70ddc1b28c0283633d940d8837f095905fe0bf8bb6803b6454360801c836b2e9c5a7821f167106be75f8b988313199c2ca415f8ffa0f2444e891b24fa4d9433d8b648297263c27640bbaeea052c0a68bfa80a315542ac850d167d007602882e5023e02ec9be8e8d02c2174430c85ed003a114c51a911728e100762e88051031202ec172801d0c3203ac3a8815f019e06bc0f58e8d292a15140da41eb99ee52520dad6d5066263e20d7c05105ca17440c480bb003a18642f684770ea2057c0b080cf023e1d147468121035e11843d583df070a28d488b81ea835f007402882e50312063606796450569031e5b781ea803b1d442e8861902be1e14c7c875102be1e142e886190bda1d1452e93c300120144172811f0176062474681610062031c00e82af07320a4c1d283312daa11dcb638121022a11844f2856f002a063488b846d24dd06360a98b6e818f1d443a285d114ba4f0c30c85ed02c200c4187815f0f0a0144172811f03120a940da81af104e031c0c641b58ba218642f681610ea21d1452e93c300620c3c0af878500a20b9408f80bb03120a949a6853b023a063615a84530ade0f6c51a818c83133a340b081b481773a343a2975702c2014437787510ba217f4a3587a70c32057c8cc80eb02ee21c41ad85ed040605e40ba81ff040a1c0c17c832d059e1e4417280bb2d0601542278a452f02151c0c442059d1a17443d3861910e21d440af88810f0a63e20c4c189146a0f645cc41ff8e8a3a342e887a706b605d40bc887102c251ac0bb875102be5d5c02881ff11020e941728453051107feb6a8e8d02c251ac0bb875102be01444f99495002e114ca9988ee80a31d143a88e8d02c2174402881ff0bca26f4a3587a70c3246640bb8eaf10e20d6c2f6820b05a60a34440870307d21e420ffc119059a266a028ce8d02c251ac0bb85d10c323abc3a8815f0f4e2974186828d0f1e0b4c10281ff04164d5c73d934d2d260bfc746816102ee0d340289627056a117417842ff9d1a05840bb9357269a0a342e8892505fe0c84028845305690c36746816128d6174430c85ed1d5e03ac18d934d061a588c00c9495069a28d488b434d9d1a058481d8867013d0c6ea3585d10f4e0c6c746946b0ba21e9ca38431b8ba218642f68e8d02c2445c28983312daa28d2178d26f2116284a14bc861048d0a2605d82b484fb0abc3c441f58cf607d2134c67b27c6539a127d5530fd107d63ff86a68383049c0fa41478b9e051c2ce81c129da007c36082a311dd07062e782c5056a11643df41478bde1e142e7859d136e291c30e402b85aa00aa06fc0090d52179206ec5a70b5a167c55d8ed480f301e40ac8d6f164e37641ca889f106a2f2406f80dd1ade2c9c1348d4d1bb20e5444c8915112e222c3bc807903b2577c174814703821b9c19b800d0665070652580d718f5051e1348d4d1bb235bc5938395112e222caef82e901ba226c42180790e6607640a3813f03822f249a585651a5e3d440b68a3e838335343bc8395112e222c1cf95df061e226448a93e7113e2254403822715622ad42a382972bde507c9e286450d961be42b4893725464de433c890b125e093c4a841479ade2c9c1ca88971116577c1748899122a1de40ec81df0a8e5734a0f40dd979203746b78b2703b204fc29740dd99ea35bc59382691a9a376403c81d9072a226448a88971116227c41a8779188e037418d95df01bf07b4a7740dd900e292c3d08c7b0a8e271a03cc1d9164e35bc619807919ea2f240a4852e80f335bc0ec82691a9a2c9c61994d71132245444b888b113e20d442781a1044e2ac455a827d1bb21de4a9595e105d203740e0813f024a0cdc3738a4b250e191403c40dd986609a46a68d6f03b22c9ca6b8897111609f46ec95e105d21de444c8915044e2b8406e82f1250e151c3738147066503765708c7b015230cc1348d4d1ade0764a6b8897111609f46ec84af2a5501e640395f129fa042c06e80df051201e4a6442bd8d9e55ba0a3cc3329ae225c4458dd92a560a04af0830f113224540d082270e66))))) (q (q (q (ReplayFast.packedGroup 6 0x20a0b8c121022a020c187802d08ee5a54a938161002a145c0b8817ba0be05f46ef821482e3047c84e411b88f6070c041830f005a13a41ee8aa91fb6406c3058081085222fc45e88a1120628dc62f82252851020e041802d09d2114422a811f03be07cca34930f019a0d7c13882770672058472140cda03602047ed408385aa033409c802d2d2a05943b080cd0242047c04197fb02360cda09cc11f20150336016847b003a3f8419c8083805a13a423d90db0106340c6728cd51926182c93e408388f65ef466b8b71191e332a019c395152500b623b8171005a0124b108e8d06da47bc376874d00660e34444838b26620cda028d27d007900ce0b8802d1d1a0334bc086bd292a0064b1080490bfa0d7c228847b1a26020c56481d90cfa0f2c1f191851add00b6019845508a6047c0288139006600b400a811f05aa096cbfd4051805a014c229845508a200cc00a811f03d2283439e4033805a014c0b8845108aa1114229847b020600cc18783892906077c8678c27210500ce028802d07d605c423b847b02f600cc386875505aa18ea019c2a500a200b4019817106be018422a844508ee047c23d81030f26001c18f8edd2f0206bc3f1814b09e22e7c0e5c473159106be99481af2702248c414967d05b105ee016805308a211540bd9025157106be15f91d282f7014401683eb144205c4030845508ee0e4c3aa817b000e1bec76e8c45077e4be20bdc47b0e2218ec97689bc80a300b4029817100c211442298477023e05948c5985700a20e2c0d7817b073a4e5c76e8a0b2ff505ee2288171005a014c0b284532316615c0d78f25023e01441c5806108ee045409082d5039631140bd87e30f3613f20d7c17100a20e2c0168053058229241a3859682f706bc0bd41cba72e3b740be8b54835f05c408f8051071600b4029845104be0c2c1a38889175a41fa0bdc05108a205c4229835f08aa111423d810321ee47d430585b680a305c4016805302ca0e242288453023e115402881e90273475c8124051805a014c229845502e2114409081df066e05941c4918b30ae006400b8445056a0b5409c91d51706150ca5380510936020a0b2c11f039d00b60bd816526d6166c0b8811f2a4e11442228477231600b41c481af0e4a61341be948110be1cf412f84b7096a44fa0d7c11f08ee111422881712a4e4dac0b2918b005a0c3c2cf806108aa114c0818e2b02962d4c84181af1a4a12a4633402d8b3e166c1c58727039638ac041964d005a122407993de83974e5c76e923f309905969b5859f0b3605c408f952706be1144222847715920adc1e0923927be09743ed888900420d1c0bd918b1e16241cb9581650eea072c1d9417b82e20d7c22a844508a611ec081948302f60e4a1e0c11f26da047ca93936b0b3e166c2288455088a114c23b918b30ae014411683c129d2514453b8c4500e10f06a93845108a6462cc2b805108ee4dac2cd847b0b3a2b2415b869708aa38bc4e3918f1701014623d817103b22b241af8451023e5e042cb825f1e4a019402884731add0b7e5db8b3b173216bc5d842bf857e4c5a16ccfd9215209d487842c188aa1114229811f0206420c1608fd904ea42a2160c45308aa1114081908302e20d7c23b811f0582498c85792390e790b060308445023e040c52782bf84ea41da0d7d31923ca293c87a417b861e424a0b8c17124de11dc0bd845f07c613b415f87e282f705c4937845508a605ec0d782b520490afe115847b09fe2b2423981d8835f05c493782c1057e06bc2818f26835f05c493781af05810afe160828102e208ac40482d9099a11dc1e38897113a4f9c48d82df057e2d8a16fc47b05be2dac8a18b6485bf11eca9e8473177d0b660b8926f05821434281880904560a0423b83c7112e4f9c16c42bf88ee11eca9e8d931a4232a412582be85b33634a9e8ac885830a040b8926f08ee11ec16084cd05be0a242838db715920b640ec439f89f636e465a82d91bc50b7e160817124de35642838d6e85830a040b8926f08ee047c5de8bb11d5e11ec5ed8ba116d254f443b93e711a224a4a82841705bd0a2623d8bb11ab232b46d68d912b3a28da0bdc11f24b105c60b8811f1d5e0a2400a825b02f50a260b8894d124a5254819417b82e2047c846911722e613fc773417188a2111423b847b08be05c416085d31ae62a5410181fd041600743528543073e014c144803d070205ea1cfd49505810e7623d90251bf6084a160c11f02ee05c43b596d50e4e11dc22f993b2842114422a844508a6045409089d92cbe14f41608fc907b6047c2288918858327643b596d52476085436d8a71058240cc4e38d8082e311ec30e847720be386422a844508a611ec08191a507063d4c305830f21050186030835f08a6047c23d8a8900c2114c08f8bb5023e114c030827304ee4022030c39d00c211542228453023e11ec081839f24420f048488fdd201241ec04983d902e20c3cb50903087b30a944c38a6a8783114c8dc8453073e09d496a40cd8ba6114422a80cc876f11ecc078d5a873f11ec6b98453023e556a1cec453023e11ec1ce8a89253d0e7608f845315490186229811f00c2412400e8a7d253d018623d8e83073a5b5408f8453073e416c23b8453023e488491c847b030e0edc988841900c10ede228845308ee11ec211827517662ea45d88b9923d2) (ReplayFast.packedGroup 6 0x19ec33e80a105aa32da050c38707ae144408d408f88f60282038c47b011e01c4050cdf1005a31045ed82191b061ff41e4889b10860e0408f8dad010202840598d37019b0e2481d40b38b52141c0ec40a188f62f6c6d68081070200b46208219023e37bc0e8861d0c1a1cfc12c90470dce04fc375408f80e200b400dc47b08ee023c00d867b0142182c94d8a7b29862d0a00dc01b18e9023e23b9781011e201c1e49825113a19ec48d97e91b21023e08f847b174235643058081011e60ecbf99058811f35645d08081023e416a038c0b3005a04ec047821f0ab2546c23d978308f604ec059802d011e087c2ac951b00e2356cac789011086454c68d80f7036e3502047c47b011e3054065c6490199023ebc0847b08ee032c04780708197192407740b3805a02cc0ab8b4918320e04b618503187102ce23d8d8b0166032a0abc02d2f023c8c23d82830b12240c484891b1142535c6af860b129e19ec23b8d68827704ec6328b5f07025b0c2868c72827700b40f9847b0386563c2ac89091142516423b8c5718b2182c4bf40f7849a563c47f884b0ab25cb4155889281df03dc07789e92f7a2cf42868c1a81ef27a4bde8bc30a1a3652077c55909c103360da978108ee03bc07b821f1abe03346b440f798ae033462c40ef981a302c066c50d15bd032e23d8db5011e2eca059c47b17c6408c6c540a1971231b2047d7bd2a3614342ac8c2480e311ec5a28bdb2a062e8a034c47b03b21fdc564402d80d200b408e815300e2023c08f817709d2054c116800308f6070c0668fdb0c160454823801d01d60ae4809813b153101c608f817709d211ec050851f1f12055c0e180cd1fb6351497b402d805a054c034822d0006047c08e96832b6e06b497c864f056e2b2403882992d2a4102038c0a7041a129444181351d1a09d4bee9025019900b60538069045a000c08f800d0012056c0ae80ef25f202cc01681dd00e206b40d481fe805b02cc016806925f20574004815b01de04fc053815303a605ac06583890a5a05f439580f71bca0e9c01740cb82ba00240ad80ef03a605ac0168069023e003497c82b715920cbc09f80a702a608b4001839102ca032c1aa89a10a2a0b241f941658ee602ce016806925f20adc564815d0012056c077813f014e054c11680030d5e268405980db83a605ac065d025005d02ce197815d001a077431a833f035a094c12b969706fa0e42016c47b00d2047c00692f9056e2b24197815d02b60024053822d00060a642ed80b3059a00b43df863505b6098412b81ee805b0574004815b01de00b2059c069023e003406d815d0012056c077822d005a01c2034c0cb00d233c429d81650166032c001811f00d2311c01b853b05aa0a940dd830f0206054c0b883592c8a06ba0b8d2732076430c0b89266835f5f9c0e781b9239d02ce065910b00d3040c08f8003019601a40598153035d02ce15281bb061e029c8e3803b2fce073c05981b910520a5c8db41cfa1962af45a041b9816620a44308247235605c47fe41af80d2047c06582a50376000c939903b034f499c861810302e363b45dd4069823e032c15281bb0006040c0a9817100d2430a016c02d03a501a6933801d24ee02cc41588af050e49c422b927724ce0a1c9388069088e49aa034d27524ee170c9338093137e123421683a116fe3fc40348adc82e311ec8cc861d0092054c00e8115019608b416a80031fc20d643768cfb0a2a151c19a847b007a0764564837108e64b120b2c47b2332047c00180cb21d208b416a85090d62069cbf988ee823711dc6c840c9a1e6055c5c28003014e55d40b289bb02360e243b1880b0e06047c08a812109ea410409f8121023a029c1af84e9023e145c3f68d4702d60b540644165a1e6055c5c287850f06029c08d874f000655d43b1880b0e06047c08a8121001213d454f8cd11fe64b2c2778ab731ea4dcc0dc4157901643cc381847b03f229fc26580eb0f06145c08a8121026e202c879870303f2132c3c28497207d046e23d81d9159219f41af870309d21efc2a3811b009a35bc1b883ca8237182c41e408f82a62932016c15d0a2e14a4047817d09b60c3c0dd84e9027e11ec0168fe1014e0d7c0b58121023a000c08f810302360a9416a8211238e488450e8157237a10b48bc411b823a047c064d1d7005d00b60ae85170a3e04740168049003a278c0be84151d72111c76386f6805b145c0be815d023a047c20a84470dee3fd41018121058a2e0a001c47708a61154228802d00065b5402996d30a3e145c08a8121098a2944c7a84150912168c2cf859d08f608540d681a902761e44550923905da036c81f82d52efe2e12041c0490fa5018623d820f1aca359c2858d52803736f43248dc0800700b422a8453023e000c04180c902c2190400180830192006c016851f0ea6549c00b85d9054a01844b789bd0c7a1c4485b82a080c30a944c4401b805a147c3a996792a4e006c00b85d9054a018422a96330df660a411e878503c20464bbd40f397be5ef45d340c98106000c030845108aa114c08f847b149a2abc19c87bf097615f44c0408380060a9497c811f08aa1144030802d00060a64b4a81650ec2048407982b71592032427a82c9059a4632001c11b05aa046c041830f005a11542298115024205c40d7816507161d8443582b51992000a0d7c171155e)) (q (ReplayFast.packedGroup 6 0xc019811d08c211dc01e8a4d006626840289188807b00bc23d81c303e6025c00d97bd0b5e090a017c039007a00bc493839b204a4a6480d8071829a311a017c03d022a04740198003027e00bc06d8460805f00f40388089085604fc01e902508f600f40e184770376047401c800320364acc017843d0ff207c462f8c752aba069c1344089888e00f423b8003023e11ecaf680a3035a06a4c9c8c6b277616946fa812d01662b0201ec11d0066000c01e806988c24d2c0908115006621d4a1689a0807b048408a803908f6151c2b4803d10ea074c62380890506395c03481e50b0e23fc48a809b05fa34f41dd864903b1026e79280f3029a35d2044c0891bb205345ef408981721bcc0a68d2d174100f62b4854708ee048401c802d0006047c23d816b04060284034803d011202e4379809b17b6045c5de40b988f62b240ec8d6f0c92281a04dc14d0de6449c89f8e8d31f20804641408988f63c946c38dd91be22f7c0a6808880d311dc23d82831cae02e40348f2501e635d40a6809a80d311ec0348ba3173a2e6c32484ff31c501a623d82252db60764324806881731dd46be8d5e8143080c0b58547023a00e4019802d027e264c52689a1131202f405c803d1cae028201ec47b091600f205cc003023e030456040a18066000c08f847b0506026c0508ba31732192477140a1abd65b6c28692c481373c94af580f2812f10ec0f94071a04a3f7a01cc11d014200b423d80970136260401c8033023e02e48f7874d07160144038865501021c6a060c121022a11dc001811f156e2f5205cc02d08f6026c01c80970006047c5ea84e92e06192488c8cda816711ec13084d90995028604b8033023a293204dc02d21b611ec23b809b01420fec66a40a188ee00b486d847b25ba5b0c5478cd6813733946658ce713d2337204bc02d20d9023e21e97e480e300cc23d80c106b901460908115006600b41c583a3134100f623d8bb11ab236c417f8dac8067029c0198138806f05ec28b876b091e41cc902403388ae00740248121022a00cc0168003006e058cbc0803d09d21d7427a89ff057100f600e85fd000611ec15d809700a2076201bc4490092048408a811d006600dc4f194e900e200f409b89d30fae4d2c272403d809211ec0388033022a048401b89e3003a17f42a098d71592076415c803d24ca13b2038c47b145500de00e80a708f61f7c3ea86a50a2e13d405c8a2b09cd00ce053802d2906147c7a9926e805b00cc01b8e8d06be00b4381847b2c66520c55f92c8806f00b40199633005a00cc3818003023e11eca41861d247a023c04d4033823e00cc1af8071006e0a64050902501f502860168033014e11ec01b861d15961e141c480710532466400490f301ba04743df819921aa0a4c5828121002e2a74303856b08ee0e32038c033014e04740168121022a0b5415a81990f7e43cc23d80370c3a46646fa8fe107121e1428a847708dd00de01980a7023a00b401b819906be01c4064890680e30c3c23d81032906147c8494037805a00cc05384470f7d00ce01b80330006047c23d861d00e248f44a6808f8706327c23b905e80e300dc019851e806f00b408f81770192147a019c02d0192103c235802d01924a52016c07105aa00cc01680b3006e0e040478b6d2a062cd2047c037011e00b4019951b24ca182c0324037816600b4bc0808f006600dc06684770142156433e88050b0e5ac447e826d0c164f9c7948d52819b2e9c16e8368806f02cc1af802d2f02023c0198003023e2fc46538b6106de325401b8c971e0206dc6508ca309022b2201bd58f11fe24544258559049a26643bc81a10b0a5224a0f86470152069401b9416816700b4bc0808f006602cc03280cd1372072a066c0a10ab2155c6ba40b38066023c402802d2f02161c481891b1cae028405982df1abe5dc496240b3900a295c5b08ac9010233ba050cb3917e20b74605408f806600b423d8283014202cc066808f1cae020460a8cef03b10336019847b050600b4bc080a10166161c47f884b2a36362c5d18c15076e06040e381d8816711ec86380b30702453c5a240b39466023a050c47b1b6a30945d98d5b070216ba047c47b168a2f8c2d78ba2806711dc04780331b0e1fe45d0802d182602840388d630cf602cc32180a71ab2182c040869f125a24a445d93e71116496c6bb80cd05aa299a066d945274e41e469f40b38066358c0478d870ff22e84050807105aa3294059835f211a3564305808127ae24b449488bb27ce496c79488411aed02ce6b18ca5023a2e84187811f0166033482480811ab1033607687f91742047c0818d590c1602049eb82691fa224b452798f68167358c65280ed0cf61fe453c8ba114ea00b4609978100060e241ad8d1914ce06f40b68d05049621cc43b93e70c4a56cc44288d11252067c0d19797068a0af4353403380e20b54019808f17be00b4bc08381197211cc6d8403388ee023c01680b3011e143c44e891b112e4f9c1c08071054a03340198d90819b023c050802d2f02047c33d9143079603bc6568f591e52349c13780cc81df0b5403840b39686516423b889d176232fc5de40a1811e00b4bc080a117422f74511867b08ee2ef2050c08f01423614304811f08f618746ac97c30102421a050c02d011e01c41c3978108f602841e5860b1c150286bc083872f32) (q (ReplayFast.packedGroup 6 0x75c01682cf0036000c08f92968063000c106802d059e00a60168163188e025c74384770051006e01680370726001c16a880b000e00cc00d84470f7a1e140c6401b8012006c01b87490df61c0401e83250c96006c025802d02c600dc1af854700a21d24192875b0df63a343c98007054a00cc001811f0ace5f5c0188c830fc63fac8a29165093a4552028c0971cae3a1a01ec033000604742304037805a00dc7a98007004a00b404d83f70073520cb61403780361bec380803902321f9c0038025005a0454090801d007a2494bab8667006d00e600d86fb1016001c012802d0006047c08e811502420b5400e803909961e14687803d124a4e9cc9d403d90161db4274803d2d86026a01cc1630df6202c39387470e4a24945298ce924de449c04d83f710ce395c61781bf04d5006e00d802d124a00cc0cc801b06be00b401c880b07521da428b8477105d00e600d802d1ea500a60168163000e033c01980031cae5b0c99c854709d23d8444f84612e720aea00dc00730fa00b401981630f7e151c00d8e570825006e016801b012e0f8200dd87d000f00a400d802d08ee014401c835f2d8601c4034804b000e0902034c051005200e41af8e570a8e01a2038c051005200e41af8e570a8e006c01987bf0052014401c835f2d8611dc00d802d000e090401c8e8d005a006c014805106be5b0c72b84e90006047c405874902c601c4265878317aa311c0ed8b1080e3006c37d870102324be201cc0510052047c01c4051805211ec0388bdb044601440168d030786226c4218dad03b2141c0a68081032901c623b801b005a000c0388089101646fc27485172cf2023c0418d8f09961e1441789cd013608b42b68115057213d42d0409b82c6025c893408f80e246fc28b802d011211dc00d847b0096058c0478097224e273482f882f2e0e3a44168887a812f02ec451408f805a01c48df801b0112012c0b196790a2e202c23b84cb0f0a311c417961b220a02ec4e69247028233d41758d2e811347b41fe4071805a0e4c00d802d0006047c0448e8d2d2a2f540258163176233940388d9a811300cc00d835f0052201c034856d2f020f1c44f884f158e00b40b1854700361e1462391050176050467a8c3321fa2f22034c0330f7e006a014c02918be006c0198003011204742b68068811300b40b1802919aa2e840388d6e8053006c0168003023e11ec0148ba3100a11dc5cc8b9b0cf602245ce84ff012e5e0459c8e87230a155c0f185fd011d025e2b690ba811300b40148f0308f62e8c23b8b9b0cf62e644028b4f003600cc001811f173a058c27f856d2866532c230942d1266253c2fe8eea805300b423d82250052335c402808917ea333c0b18e870f8623fc425855708f600b466b88050006047c23b8ccb199a19ecc3c85fd038a023e64181ed24ad022600d8115013a08b423d802d0052335c4028225199e140c3e18901108602242a48cd3035a249c10a813f011d02260168029003604746248033000615b4a198461285a0a9a014c01b011215b401980290111023e0b58192811300b4030c163082500a600d812f0052006c016847b00c20de46c496f7120223840448d7f011e305407481d8811f11ec1169359035a045423f8215099e05f46bc408988f601846c496f71202250c0168379005202246bc81e703b1022600d847b1b125c6c0448477005a50cc1c9882e811300b423d8c15047e25a2030d7c30052089400d802d285224044218061010202241af809d06fe06c423b8149032205bc28f845f1af502260308081044a2014016850b174a33e2030c2252852240c48d847b08ee35746a990a103e900be28f8c9e8053089423d802f2e4a00a423b80610cf642848c240299b1200a468d402f805a047c01784e9021d00be016838b003600b4017926f013a0d940f5808902c634542b38ea2805f00bc00d802d0006047c23d808f013a0d940f58cc50112058c7438d15100a155c0f1819b3242159c28b90df09a63202047c01b101600cc01683f7045a012cb37811d022a38547c483150096202cb37811109de1ee44c9964d033214c426f9532811300b423d809d06ca07ac66292c11a2d00be23d81c3100a00bc629836502da405c75495ea807b457402583f6805f405c0168aa908f6070c62b802f0cea182c188402f98ae11ec0e18225285223f4445890110ca00bc402801b1c3a3c443c187850c1609fc67c8c5d18aa0c5c9e4402f88f6070c112802d16ba318c2858c568037006c0a9801b005a00bc01e8c4918be2d3c632843d069500f6017802d003600f4628837716b100be016801b005e3bc2028c02d08f64982017c02f007b006c08f835f00731f74bde402f805a006c1af80330006047c23d802f139a35646c38d8308ee192482f92b7255900be016847b005e0f9c5d1402f805e00b400d821f036a0dec66d402f88f6025a00dc47b007200bc01e854700a2006c044808f012f30540658c18811f11ec141808f1746362c7238d5a811f087c0da8dc91abd02260168c1306d62e8200dc02f007a151c72b801b005a11ec1f38bda80a300f42a3802f007211ec0e1809700a2395c00d405198be023c632403d88ee00bc08e80390066000c230803d00a207cc04b8c5f18ca156404740518242045408e8033005a29341c589a1014a5b1c3c5942d074614dc29a83ae807b) (ReplayFast.packedGroup 6 0x16c11c9790810740e40ef8c47236a029c8cd8185167e311c2608453235501de86a82b50861010e8da81df207202146234023801e008c21086e904ea461c162800f177609d4454891f0b76111c97c91af054a4eca011c04107ba02a425d802303860ad4c578ac1072e18942239050804702a425d804107ba111c23a9051247218945608396801f019ca359059236e08cc01180a9014649cc05392d52fba003c9678043255601041e6808d010601dca0e8d0d020e229445788a9116220ac48f84472576024c76896752c5656f4409867b0112050a046c0a324e6019ca359059004602a405392d52fba46dc00792cf00864aac020809100fe01dc38e980d114a22bc046882b2c56025a048d46b2ff6020e01180a9014649cc05392d52fba010c95580410106024495d96ed11950246a359059004602a40519273014e4b54bee80432556171404192bb012659d489484631b850236a3590590046041c082830f236e08cc0078043255601041e680a324e63d3c0dd80ab02a2204c6238123033a050c0b388491c4e03e409492528107003c22392ce801f010c95580a324e651ac00792d72d2a020c25992c8801f010c9558023014649cc05392d528d602a4bee97fb001e48ccc578ac10e3a22a448f82c5000652842634083a0b20116001809e801f51ac0078c47004602a40519273014e4b54bee804325565fec82c91b7008217141e680910ef6036496b93b52d2a5b949648bd524a612cc38e912910d208dc452400f8a8e028c93980a725aa008c02192ab008217140548b7709825074457883f10565f74246938f001e055403d946b20b1010e01180a9014649cc05392d508a24b3c0228c4703be32f402192d70f7e1e6c1864043804611449678045197a311c222946b20b202a40519273014e4b54041830f0656223c8db97dd24a6171c092807b0085020e0519273014e008c22892cf088a4aec0228c4701064b0c65e80a903be51ac82c853f0eb64b24042c1871411020e05484ab25e60702022c0452daa4b5a022c0230152028c93980a725aa5f748db84452576189422892cf0b861e6ca6d9381061e24743e388b111f64b0a011d0d30896008c22a92aa8047028c9398003004646dc0428c4728d601140414085801a0232022d46b0109008e9198459008a311c8db92cf07ba028c93980a72576008ca3597fb2d2a5b945ea82f7069a0ee2022d2cf2466028c93980a725aa4aec7a78045098224fc45288a91162247cb20962d0a4e14947a19379012a17143128ed12b7a0a2c497867b0f3203b49b280fd126624a446893e71116541416195df0d9e039a051d46b201d0286c8c8ac0812f111c95d408f830e311a044c84d26c9021680597fb014e4b5497984351e85020e05392d5055e115495580470896116495d92cf09823b44bfd8699130d008e96a92bb0c4a4b3c00183dd25ae0eb43cd91b7008e008c038869924662674033407181e224fa026c4ed029632ac3f14049814e05da01ec027002e289414782e6806f2c4c1c08aea80630ab405a402d80060b92014c2f1040e470200dc3390461001e003801b009a356200dc007173235640c596b0800f5f541e540038062147c01681150242001c23b803700920b5408f801b0716000cb26825b28e1000e003802d00360e2c01b8115024211dc024811d054a000c08f8103005206ec29d8927007a05c2014c02d00360e2c0188037022a048423b804909d211ec1fb834f2a76026a00dc031006e00b408a812108ee012408e817d02f65c140388029003600c423d802d0242045401b847702f6098400382d5023a14ec49395b719c211047eb4071842a264c277816303a606b4163404986be05ec492403d8062006c23d991501d64664024879113c500de28b803080670ed48b14031806e00c400e811f007a001c16a8033005a11ec38a900b07260e2c680875515b617cc23b869680d31004623403d8062007400382d50242045408f8215006e08448054037806200743b9403180e2048408a800705aa01a41088215005a0e2cc568889023e000c01b8c9f0062277c019803d023a006c15287150502020c0b393df0d421694800868308ee0f8cc64832d0511020e43a81d3080501c608f80372ff501a60168037007a0214937403d86be1dac7a94037800e0b54016847b0c3a00dc01e835f124a144c3938be6807b00dc003802d05aa00f44b6838b00d2000c08f8adc80d300b400382d5006e00f44b6838b08f617f499f8ce719ca332c9328c90807b00dc23d80070c3a1ccc024811f023a000c016803100760b54152803d24de0e2c3af874d081a0e146e595772dae0fe43708334807b00dc003802d0bfa0b54001811f08f60f8c3f1803d08ee633c1cf853316f100f600d821307c6001c16a847b045614342798bd308ee057a01bc47b000e03ac01680310242045408e80330006047cb648d0f14e208540be83491a12031c0908007005a00c408e803308f603ac08a8d0f14e25b2410a817d05aa184408f86bf1d4e2dd4778403180065594016847b03b22b24167867d1e660dc41e58007005a0b3c018853b005100c601682cf005217f4018800705aa048408a802d08f6373c3b5838b2236249c4e940318006083401b85fd006100de23d81d9159219f401682cf003634cc353893511425aac7994031800608340188121023a)))) (q (q (ReplayFast.packedGroup 6 0x25e00186990152190c14082b505cd0256313800f209a16fc0208ee5072e24740508ac111624144b3f923880033ff480597fb014e416c000808d012a0adc16290210c4e24e47e9845505ea011c8264095814e416c046800f1ffa1704adc80951fa64ed442e891f276641442228ac120290256adc8091014e416c0468455202902468278455016d023605384bb086a3cea000d00b014e416c0078ffd0b825fec80680030d3218043048217248240840468091056e0b3404a8b0f013a000404b9123013e41441e6844520990006053905b0d3a1a6c2e08e1301621dc45e8905d158e1b1c0008a31013d0276001882d112e042cb558b06812f1b3c366902d1416414a04ad00b001e4034bfd8ffd0b821a6430580a720b61a6c34e86010c12024415b8003042e02347e99021248202541c49355209e0f3c04f809d012e1b3c816409f8c4e08cc485885910b621bc46b8246812f003c053905b0d3a1a6c709809d205a1b4c368809720a602c41798251112e5aac69c409da0420ca41958c4720ba27dc43e904d089a414204bc389001e029c82d869d0d36384c36880b1112e5aac6884095856e000c053905b0d32085c0468fd32042384c1c88347205a025404b86d10d9e02c204bd1230896414204ac003105a225c08596ab1631024600180a7042e23bc170408d8152190c8108301056e24e2045d46b01165a5482e408b861e51ac1918319188e07348164089919240b2041c80f02ee5a24a1082d705dd00be22c802e80eb176c29c402f8d761efc23d808b005e0074805402f8d5a115404186c100160e3c406847500ea1aec044859b2fc641a43c28025005e102c14e877c8113020c005880d0d765f8c52d408380ea002435d830f0e061c1c04186c1065611d497c82af08960a9406a80c328d63cdc0448e73072102265f692390a3e327ca41917081071c1c5f680090e0601d435d92f901aa030c83495530aa61b0423a808314e648e4238825b00d6147cc388c9f07061462041ce1f0bc21a1a03ac6bb101a01d43458455001626f400483930aa20cac3839069049e554c4f5827d281e0e4203ac2d700161ab40c740398452140464591f120363f9c04680ac804b0094041835f0072000c92884e91626356403a8b99013a01ec6af87fb2d360222012c08306be0e0c393803900062c4c6ac8075173208a4360802500f60b5cb448d5f193613a43fd80e12a1d020e03a803900062c4c6ac8083173201ec0468d5d01a2357c3fd84751aa65fbcb4d408d85f65bda03ac0030072086c5898b9900f601d49e9808988ea354a03ac0391732302c6ac8003162620c441988431206563cb7b8d5f1aba1b047118ccb2fde12c201cc003007201d41af808d15c62c745d8807b0d120222046c07506be00e40018b1d176201ec23a8d9101c62a6c4fd880101a236c203ac03900ea1ccc401838300062c741428bb10b5601ec507889b03e203844218197195a13a416b925081134f4c23a8d9080eb00e40018b1d00ea00e411380891b5e2ec4068838100f61b046d889fb2d121ff40f8909e811300e46d780750072023404484e90d822ec46118ce5070229fc6cd80652e2a121a046c30f13961012044c80f31a901d639383830e62146c3938731035500e604696c309d201d401c80890fc500e601c808d86be0e0c3608727011901d603a8383007101d6393807506be1b04046cc692d1101d60018809010a395c2aa869908ea01d40468d8c810b0214590408d82062a6c72b8555013d022606886c10e4a241cb4486b306be2f4472b87832f162c442a48c20810b089c5db836900f6283c1e381f11136210c792819680db11ec036408384422e62034c16300d101d602d847b1635016e02d81d91b5a2ecc28197ce80b72ecc1c08d5a80b3156c93840438d762a0a01ac2a3004e4dccbd6401b892a0ce2009c17f1675004600884532371004600891b328d63ff40098c4700a65b54a4a800f084611448dd8643003646d2009c011236600d48dd84bd027e114422a91b503be40e40094035806a11448da40358bb22fb409f8011236651ac7fe85470085006e3df84928027190c373879b0f7e30e2008c01108aa428a008c059001e13a4a358ffd08a6111422891b9235e46d42dd862500265b4cb6a859f23761efc3cd91db083646b4b0691b111f612a436488c70022244c30186f48027114c8dc8445235e189404983d108a246d4a358ffd006a02a462381df2072006c04291b1104a20e409388fb095602bc0aa88cb00fa01d44ea801280b35884054946b1ffa016422e808280b311140b091bb2372170cb108c470ba651ac7fe8035015246bc00d83d1012618948d880590c360cc487085dd22ee45ec11a940480b305848dd87330ec625948cd401ba37246bc851801b2cea0224231800f00061b0423e401b80b2428c8d78093027e46e401a88cb118622c4462886f1166247404681252326126426484d3235a583c00785d302c252548dd80150b86016c14c801a80b746e485192e50f4e461c15a847b0219016602c805b22ee26bc8d6408da35e0f4440d8235047245dc8c989af093246b4264960f1586003a044c62501260f442dd80352cea61ec231852104125e848d6919300b6177c11c8125103e0a6c42b84c906e50216312809307a200d445888fb2cea61ec8d884630a420824bd091ad2326) (q (ReplayFast.packedGroup 6 0x22544278701015617743c187a90f561e4c34c802f0166003c0308a6514d201dc69d8d6f1ada3044607832725122064968852b029e10ac312809318b616ec32880f105ae4edc23a891d001a0f4c0794061809600fc44588972f020dd41e1403f8e06012c08e870300960184381804b02c65e3c3c187850ee22024623803f023e0d7c3ad811b1c660f1cb6182e9113e2414090821d19322f1a090c7010156012c6178c0513223b7201fc163188e047c719811b007e2fcc5c3411f972a0524603403f85d20c4c9d3803e823b30cc0b18c991791046e21b958518610046008886c822f2acc07c40098e02002208ad8c90755044e0539574822307f4108410f854a475a039c80f00e504363d4954c821705a4c29410599fe3b52081c6bb162d03ee1c0921280fb01f40c140f396ce54146b040e18d860a7a069c0d321d1010e053804300bd031e01396c48173028c10a40438d7628ac01680430149012635d809d0ce21aec01685d50d7618a407d8049014e4e9c2ea80b90cbe031c11d94e304161c3435d80a7003a4c0407040b980921aec0538e6922ce02e44384049809203ccbca80a70612167c35d81050f4e1dac0818105009203cc18486df0b3e169c18293c10e52138cb1d8203058a0ec2082c04901e60c242d397950d76029c08297f30ed5041602480f30612169c053946b290a3fd2081c3670a3103ce08180210092096c07986bb014e51ac0bb828d01f5040e08182b1014e51ac7fa80490d76029c30e80eb003a1a948474103814e350c0bb40b98d76027408380b88093012435d80a7020619bc08287a7152a5c1c10181fd0416342475d8e7f01c1041602480a70ed60414337865f28d6029c2af8e191fd904160538fb6809351ac35d80a70baa007436d81050c521c2ca109301130a012405c81072e0e10cc6b5802c820f09540164105814e19c40bb4103814e0fd207ec6bb014903ee99d80a480871a5407f804281f300448d540f790161ef2079c3051f820c1a046cbb700f60232078c3ed08c10376bf180dc81df129409a827504ce376a001c003042d00e60018038810b000c04240878006021a021c003008500f6001803c806f000c01b400980120622076c00309a901e6001807881d3000c0ac40e7801239da062c0030189038e0048ad481c3000c54140dd801217ea06dc009203103660018aa681a3000c66c40cf8012353a066c009108d032e001890c8193002430940c780120d5a061c0030e71030600191f0817b000c6d340bb80062c7a05cc0090f4902de0018ae4816b00243d140b380121aa2058c0090ccd02be004864a815b000c79540ab8012154a052c00308f9028e001822e8143000c585409f80062b9a04bc003160502560018afc8123000c589408d80062c82045c003163902260018af680ef000c58a407180062bba027c00315e1011e0018ae8808300340078275002100fe026836080471e9c00e8146801b008c826800d08a6416a006c023209a1114828800d1fa6010482b80a5001e16ec32180031ffa12ec01f97fb008e311ca348077171e0b14a504047804641347fe844520a2010482b800d1fa6029480580010116415418797fb0c8612ec31287c720a6127c47d88c71162207448e96e9270e40b4b72905c8083027c011c00d004612ec0fd8f9e80470f740068fd3014a402cbfd8001014e0c3c82d802320ae011c04a902108c262bc162904f014202941ee800d1fa6029c82d80952042010400785bf07ca22944548815123e131c1cb865120ba16443c9860f0e6649a49ef825d00ae0d1c18d8916808f029480580a720b65fec0068fd30006011a011c00d1fa6029480580a720b65fec0018023008f1a6404b82172041008e0538022801b116c82d8ffd001a029402782a5055e408422c845520ae4134023808d20ba02246238263098250ec81d8071061e0c5cbfd8793190e40b2044cffd08b6416c02782af2042116482b8455209a023482e844b20a2029404484b3094e415482995f702662e5c2908091077102267fe845b20b6013c157902108b2415c22a904d011a417402382a5001a34340448070811b011c3cd84bf00e102261878478809f022400180a3245e11548268ffd011a013a051c04f061e028c05582b302ed02ae7fe804f061e00340018c4706460c5c82e811320590236623831d06460c5c81d905d011a40b2051c00d0a3d023605287132ff50226027830f1ffa029400782b304e640ea027c0a50001003605180a720b6002c052800300123ff4bfd8001133a02341878245204200340278c4706460c5c82e902d0eaa1d2436d83471f1a1814388404f814e416c31380a50896414422c845520ae41345ea83b9275a1484291879b20a657dc82e400d814a00041878ffd01461d6c82e83230632311c006804f0111028e0518ffc814b3ff400199150d82029482685d308aa114c228844504c63f4c82d84bb20ae414404e86192076189404982b51d1a1d7cafc828d20ba1efc1ef93870a42642a052d9151ffa0294055801d20ba64547fe90550972028c00e905d1ffa011c36087330006029cafc84bb013a0fe415a8d0d205a0b1407a82048157007482e8ffd008e645436087330156415425c82632076027415283f9205a34341878323188e0034bd140abb22a3ff4052c7630147098c81d409f88a2413204ec00305cd) (ReplayFast.packedGroup 6 0x48e400a80250d82001c015886b2d4a147c3f2402b88ea001c00586bb003e11840108a1721aa032a010c00b0d76008200fc6c1003d008616b91830569007e7bb80408033001c28f40158d82006400f82d70029007e00f880d00161aec7e7825b25f21e141904019800e0e3c00a82d70032007c013825d010201fc2d3926909f2027a00fc007071e3eda00cc01505ae001c1c78fb7049209742d3926909f2221a00ac007071e51ac1b3802b19763fd2003c6bb0016001c004d0d5056a51ac01f4007800e51ac360880f0d6611d4005805124720b140048077060625bc28b8015179e3a449d381df0f1e5b9a00ac25b04ba00542cd9527009d0026360880f0d66014416292f9054a11d406192390492001ca3580e900161aec34c835f02221f6c26587710c7a00248e3803b00aa0094018838b04b60974187992901a6015c00f80210b4e54cc1d293c3022a040c3ba849b1356074c06787ed00ba013444184a52d861ff40198233301a021c00c92e68013203c35987db0996001c23a92390d82002c22881df2daa014c8c596d30a2e166c78586e2800f014400384e908ea002c35d806505ae0b14017800921aa0184275402f805e1b0402886b300e6018c805402fa8d60d7c360806505ae0004017806c80cb11d402880070d821acc407800b0d764be403283030e9e044415a80c3073202e2032c0070d821d6c02f4061af0207cc030809718ea323462f807f27a61ff47dd4061af7a477cbde8583120620cc62c94f301290156360946b005d01463608066800f1b04a3597fb0d660154360800728d601dc5e8877106be0024373805108ea092491c8c9f004a00c403682d704ba0444c3885b300bb03946ac40558d82203c3b287230e42001ca3584751dc2327c3b5835f31420144359800b0d7600ec07385db258a188400586bb0d32559404c9441260a0d54501839710aa0bd2028c6ad0d761b042a3805508ea0b8c028405580122842028c6c1000e327c03240078d66203c0008055137a176438880552daa51ac02886c108a2002c35d83892a4e028c00a805d0e7a001c0f4405d8d821aec005810f009a4094bfd82d71c710156000946b0d821144222880f23161d94c508721009a5cac1ed907e80a31b04a358076809f203c4de800b0d76097412d85a5002a007c010806b019e042c4fe849a8097002c35d869921123f6483b90030c4a587a024c081008d00fe05b800c80171ab4360800a806b020403f804e8063357c6d888090109002e0058455006210e422c8475001a0e441c98025193e00d4194832b077a011201acedd1dbd00c6005851e805f045c007c00d04ea003a015c6bb001a3cfc05b4023805a027400dc2c514dd00669d990cd171e051448e401784ea4852003c2d704b5000600480170002017405e8ad9013a00ac01640018012029c3df8547158e1e043bf801715ae51ac1af8019061e1ccc3c980e90002462c06485fd005a0274152802300364d44157803b004e011422380a30a2a280c2519305276a536c018885d0b26188c48f85cb0ca24c6400392e8804f51ac0064007883e001a00dcfcd0149000600b80e90012029c56387810efe2b5ca358389061e1d8c00d802f004e00d486a80b7000100d60048017014e0e2456b8ac70efe1e040748763003600bc013880b08ea028cba880190d5e4d441698ab700e9009e16b80350569006e00b8009014e145c40580190ec63ab407480a3158e1dfc56b802d013a006c34880a48037272416580d51c7a181a00cc01700120064074801a8033002405390b8802f002407480bd158e1efc0cc97510f0a1dfc3c0946b002e1a948c580c901460e2c04e802d004600f422880a508b203fc687816300aa033200bc0270032027400b802c803303a400480bd0f7e2b1c562835f0031009e00480bd00ba0d7c3df80e90033058c2a38051188d005e00487630055002600e800900320292004c04300c21bec380880b0162005c3a3896f00121e1401392cb01ba01bc1629532804f005c058896f00860064380809d056a00b407f8fcd1376157200bc04300c2202c3de80190e021e14013801717da0274086870117da010c4e48066802f005ca934027a8421c04055878300920064a35803f0e06012c40580a3005a0e2c35c810701dd006603086bb10161ef423a8019005e00fc0418797002e009c54591470365020e38086fb0256037ca35804080331bec380812b0e8e1dbc4b7870300961d6c274802f0d76202c04496d326d6005c00c89d1010654cc16b823c8113202c37d8701025611d44b787830e8e1dbc3ad84e9005e1aec03087030096040c3cb8017004e2a2c4e88083a1aa0ad42178be480c31bec380880b0f56018409580df130a132c5e8896f0e4601dca248fb680ef020c53940618f56029405885e508a225bc381804b00d251ac5ea40498e06012c0b1403f8092151c01f880b00c21c0c5e8898500960d8c1fb8e5701350126381803f00c225bc02480f680c31c0437d80af01fa00fc40592030df61c0408c812b03b22d9c02580612f0201e406888052a5a0f12030c6fb0e0204ac0ec80af009602246078c2b1cb6307201fc703007e33d4381803f199e012c5fc878319e602842a69422807f012c38183e100965e0401f888b112e2244482878300c2076403c94d500ee3044a56406180961e1401f889111a2))) (q (ReplayFast.packedGroup 5 0x12400b801d061e0ba4c8a80011cfe1c9c204804300360034138803f011a004c02795a31bfd006e00d802b05d9007e0178017003a0ce400f830f322a000402a911700620e84c068290805f005c00e8339003e0c3c005946b322a0004017800d04e200fc04680d900b237fa017d9150e4e10243ae8019003a0ce400f80bf1a96014c15a82cd0679005e0118017005e017a007d46b001d00bea358716802f0064030802f00be0ca4195956500160124a35830f06be0ba4031803306e25e6444d888517aa4fcc00b82490e6e05cc1a08d22805f017ca35832900c213a4005804906560e440319041005d018e09e864f24be588a017c35f005d0186a35938900bd005e0308267002d0186a35897a80bb51ac422402f806654ec01740518016272400c402b80a20d4401580da80a70b1419c801f1a95013ea358bb100a6022a025c00b00322aac027402180320074c8a85d30096017422a83890042029c15a800b051a3c649b5405d95865884afe83dd007a311c07c80358646287a015c0350015007e02a800b0032007c021854709d204fc28b802b2e0e4e9c16281d5056900ae01c8049100e445c2418bb101f6022a00fc51f0016000428b801f01fe1a545c284510056044c26d83ff016a074c2b7405b8c1202ea02bc057001500b601680c120363f6c95984d700fa317a02bc2c51fe90156a35800d007f01fc040803e80a701ec006405182ea05e40718cf08093009c024809100f62e62024c07f0091013e00c991b001501364e4800a8097174cb698040808f0ccc99f803c80832abc19c803c807f01c402380ad2f7900f607680268077508400e86a480470a9400c4007800e008a001c007000500e6003805a806b001c01e4033800e0762017c00700f100b600381c28057001c0624025800e36ca010c00701d5007e00380a48033001c04e400b805a001e360800b0032001c4a6400b8016001c1fe40198032007c00580070a3211d422f401f8016001c23a905f1c32007c28f845e803f001ca35851d1d95002e003800b072100565a8808a8017001ca418019002a00941af800700161aeca35801f097600e43608475061e002c35d84bb0e7a012c1a38020803f020403f803500e25b440234015802a007c00383932e0e313200fc015000e11d400f802b06a60384017870d00161e140638796805700cc00a8007005500ce00f847524720054012802f28d61b04b828c9e805f001c35986c30f5a007a015d3a71899007e23a9239003e51ac2288015004a1b0400383d5193d007e23a9239002a009436186c100161aec015834706a60d44070801f08c22b0431b96fb1a86562c221402b88ea) (q (ReplayFast.packedGroup 4 0xe413c805b04f5000e00c946b2ff60024001803d065e0ca4002873307124d5415480f9236600348dd8f1523250016001803d065e0ca402a83910676002451c80f9236646ec8c984b90009000e00780032ff5003e004803d002e0cac00791c704ca002407c91b30022311c8c980131a39005e0068009001e00a4022400f88aa0ad2004c017014e0024007801d008d005e00c8009002e011c00e805e802f005c06b80a9054a00241af801b061e007c00097810092115402a8039301a00c4bcc889f109e003c7468337027e51ac00692ad01b207dc0e4401fb22a003a00dc017007a00240078e8d020221aa00bc00928d6005c02382b5003a015a00bc2a5056a015400d830f0006603400b805c80370024a35803d001e3a34006804d04ce256a004c009002f00840074013811e0032004c013002e002400d80170032002c009804313920074020813101ae4cf2004c013002e010c01e801d003e00ac07a8e6f001100aea358035188d007ea35841c80373e34c8940138046004c0248017003a0ca400d956506be17f400f824900660dc4022880714b1007e00b801d00260ca400d9565061e01549f9805c8037004c14c80168027008c009800b28d6007c0bb8017003a0ce4c8a81051cfe00ec14a97af0096275cc34401385f2002ca35801f02ee) (ReplayFast.packedGroup 3 0x6000402a838300726454013805b0011000602a8003009e003c0008031009200dc1c083432845000e053800328d6007414c800d0016001400384b90089002600491a6801f00248cd400b801246ea003c0092365001600480f8800751ac001800501d20d7c00380d700a25fea003c023204a00b2001c009022e000c1878068800b3e14001d46b2ff600640058003007a272422a800700120924024835f2f6200141c4800126aa46f401c979911362194007400580aa00140128108801f002402484e906be09e401f80d9011a5cdc00a40058012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36541 : (runProg 6 (evenMask 217) (s36541,get4 s36541 0) p36541).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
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
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h30 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36541 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3270 63),(R Z6755 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z746 79),(R Z4298 u112 112),Z7340,(R u79 Z746 79)⟩,⟨Z1809,Z5114,Z1809,Z1809⟩,⟨(R u20 Z2654 20),Z5967,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R u20 Z161 20),Z3566,Z6871,(R u20 Z161 20)⟩,⟨Z1023,(R Z4546 u96 96),Z7649,Z1023⟩,⟨Z2084,(R Z5402 u106 106),Z2084,Z2084⟩,⟨(R u63 Z2824 63),Z6135,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z349,Z3760,(R (R (R Z7042 u30 30) u82 82) u94 94),Z349⟩,⟨Z1268,(R Z4792 u106 106),Z7766,Z1268⟩,⟨Z2254,Z5579,Z2254,Z2254⟩,⟨Z3002,Z6312,Z3002,Z3002⟩⟩,⟨⟨Z568,(R Z4012 u100 100),(R Z7185 u82 82),Z568⟩,⟨(R u20 Z1411 20),(R (R Z4980 u76 76) u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R Z2475 u40 40),(R Z5746 u96 96),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3152 127),Z6591,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3326,(R (R Z6782 u30 30) u94 94),(R u65 Z25 65)⟩,⟨(R u15 Z763 15),Z4358,Z7395,(R u15 Z763 15)⟩,⟨Z1834,(R Z5152 u100 100),Z1834,Z1834⟩,⟨Z2700,Z5995,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),Z3619,(R Z6905 u82 82),(R u65 Z237 65)⟩,⟨Z1074,(R Z4624 u106 106),(R (R Z7688 u30 30) u94 94),Z1074⟩,⟨Z2138,(R Z5458 u96 96),Z2138,Z2138⟩,⟨(R Z2881 u24 24),(R Z6175 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3814,Z7098,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1304,(R Z4867 u100 100),Z7836,Z1304⟩,⟨Z2295,(R Z5609 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3045 127),Z6463,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4062 u76 76),(R Z7232 u82 82),(R u15 Z621 15)⟩,⟨Z1473,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1473,Z1473⟩,⟨(R u113 Z2528 113),(R (R Z5773 u100 100) u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R Z3200 u30 30),Z6659,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3432,Z6823,(R u1 Z42 1)⟩,⟨(R u20 Z875 20),Z4460,Z7481,(R u20 Z875 20)⟩,⟨Z1912,(R Z5187 u112 112),Z1912,Z1912⟩,⟨Z2750,Z6032,Z2750,Z2750⟩⟩,⟨⟨(R u102 Z282 102),Z3661,(R (R Z6960 u30 30) u94 94),(R u102 Z282 102)⟩,⟨(R Z1153 u24 24),(R Z4672 u106 106),(R (R Z7719 u30 30) u94 94),(R Z1153 u24 24)⟩,⟨Z2154,Z5515,Z2154,Z2154⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6203 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z460,Z3858,Z7128,Z460⟩,⟨Z1362,(R Z4915 u76 76),Z1362,Z1362⟩,⟨Z2344,(R Z5660 u96 96),Z2344,Z2344⟩,⟨Z3096,(R (R Z6511 u30 30) u94 94),Z3096,Z3096⟩⟩,⟨⟨(R Z692 u30 30),(R Z4110 u76 76),(R Z7252 u82 82),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5034 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2545 49),(R Z5834 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3229 u94 94),Z6700,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3495,Z6842,(R u65 Z116 65)⟩,⟨(R Z967 u84 84),(R Z4522 u96 96),Z7624,(R Z967 u84 84)⟩,⟨(R u102 Z1975 102),(R Z5370 u96 96),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2790,Z6091,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3719,Z6999,(R u15 Z308 15)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4726,Z7738,(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2237,(R Z5545 u100 100),Z2237,Z2237⟩,⟨(R u113 Z2955 113),Z6244,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3886,Z7163,(R (R Z507 u76 76) u106 106)⟩,⟨Z1395,(R (R Z4955 u76 76) u96 96),Z1395,Z1395⟩,⟨Z2371,(R (R Z5725 u96 96) u106 106),Z2371,Z2371⟩,⟨Z3116,Z6540,Z3116,Z3116⟩⟩,⟨⟨(R Z723 u94 94),(R Z4173 u112 112),(R Z7284 u82 82),(R Z723 u94 94)⟩,⟨(R Z1733 u38 38),(R Z5054 u76 76),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2598 49),(R Z5853 u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3254 127),Z6735,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u63 Z3274 63),(R Z6762 u82 82),(R u1 Z7 1)⟩,⟨(R u79 Z750 79),Z4314,(R (R Z7348 u30 30) u94 94),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5134 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2665 20),Z5979,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3579,Z6876,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1046,(R Z4558 u100 100),Z7657,Z1046⟩,⟨Z2105,(R Z5412 u112 112),Z2105,Z2105⟩,⟨(R u127 Z2840 127),Z6147,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3764,(R Z7048 u82 82),(R Z374 u24 24)⟩,⟨Z1285,(R Z4816 u100 100),Z7787,Z1285⟩,⟨Z2258,Z5584,Z2258,Z2258⟩,⟨(R Z3012 u106 106),Z6411,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z581,Z4026,(R Z7192 u82 82),Z581⟩,⟨Z1424,(R Z4985 u76 76),Z1424,Z1424⟩,⟨(R Z2479 u40 40),(R Z5750 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3378,Z6790,(R u65 Z29 65)⟩,⟨(R u15 Z767 15),(R Z4384 u100 100),Z7432,(R u15 Z767 15)⟩,⟨(R Z1844 u40 40),(R Z5156 u100 100),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2712 49),Z6007,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z247,Z3635,(R Z6912 u82 82),Z247⟩,⟨Z1083,Z4646,(R (R Z7693 u30 30) u94 94),Z1083⟩,⟨Z2142,(R Z5465 u100 100),Z2142,Z2142⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6186 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z420 1),Z3826,Z7108,(R u1 Z420 1)⟩,⟨Z1317,(R Z4888 u106 106),Z7842,Z1317⟩,⟨Z2313,(R Z5628 u112 112),Z2313,Z2313⟩,⟨(R u127 Z3056 127),Z6476,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4074 u76 76),(R Z7236 u82 82),(R u79 Z646 79)⟩,⟨Z1493,(R (R Z5013 u76 76) u100 100),Z1493,Z1493⟩,⟨(R u113 Z2532 113),(R Z5778 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3208,Z6668,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,Z6827,(R u65 Z62 65)⟩,⟨Z917,(R Z4474 u100 100),Z7573,Z917⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5329 u96 96),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2768,Z6040,Z2768,Z2768⟩⟩,⟨⟨(R u102 Z286 102),Z3668,Z6980,(R u102 Z286 102)⟩,⟨(R u88 Z1159 88),Z4686,(R (R Z7724 u30 30) u94 94),(R u88 Z1159 88)⟩,⟨Z2189,(R Z5528 u112 112),Z2189,Z2189⟩,⟨(R u49 Z2920 49),(R Z6215 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z471,Z3864,Z7134,Z471⟩,⟨Z1370,(R Z4920 u76 76),Z1370,Z1370⟩,⟨Z2349,(R Z5669 u100 100),Z2349,Z2349⟩,⟨Z3101,(R (R Z6516 u30 30) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z696 u30 30),Z4126,(R Z7256 u82 82),(R Z696 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2549 49),(R Z5841 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3235 63),Z6712,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,Z6846,(R u65 Z127 65)⟩,⟨(R u20 Z974 20),(R (R Z4527 u96 96) u106 106),(R (R Z7634 u30 30) u94 94),(R u20 Z974 20)⟩,⟨(R u104 Z2004 104),(R (R Z5375 u100 100) u106 106),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u102 Z2795 102),(R Z6104 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z317 15),Z3733,Z7022,(R u15 Z317 15)⟩,⟨Z1235,(R (R Z4740 u76 76) u96 96),Z7747,Z1235⟩,⟨Z2242,(R Z5549 u100 100),Z2242,Z2242⟩,⟨Z2971,Z6255,Z2971,Z2971⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z3930 u96 96),Z7167,(R (R Z511 u76 76) u106 106)⟩,⟨(R u20 Z1399 20),(R (R Z4962 u76 76) u112 112),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u102 Z2383 102),(R Z5731 u96 96),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3120,Z6552,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z730 15),Z4254,(R Z7288 u82 82),(R u15 Z730 15)⟩,⟨(R Z1737 u38 38),(R Z5078 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2621 113),(R Z5863 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3258 127),Z6742,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3316 u96 96) u112 112),(R (R Z6768 u30 30) u94 94),(R u1 Z15 1)⟩,⟨(R u79 Z754 79),(R Z4328 u96 96),(R (R Z7352 u30 30) u94 94),(R u79 Z754 79)⟩,⟨Z1820,(R Z5143 u96 96),Z1820,Z1820⟩,⟨Z2678,Z5984,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3595,Z6881,(R u1 Z200 1)⟩,⟨Z1053,(R Z4566 u100 100),Z7673,Z1053⟩,⟨Z2121,(R Z5421 u100 100),Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6156,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3773,(R Z7052 u82 82),(R (R Z379 u24 24) u40 40)⟩,⟨Z1290,(R Z4839 u100 100),Z7794,Z1290⟩,⟨Z2262,(R (R Z5598 u96 96) u100 100),Z2262,Z2262⟩,⟨(R Z3016 u106 106),Z6432,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z587,(R Z4036 u112 112),(R Z7199 u82 82),Z587⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z4990 u76 76),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2514 49),(R (R Z5764 u100 100) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3175,Z6612,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3394,Z6809,(R u65 Z34 65)⟩,⟨Z811,Z4419,(R (R Z7440 u30 30) u94 94),Z811⟩,⟨(R Z1893 u38 38),(R Z5173 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2731 113),Z6015,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3642,(R (R Z6921 u30 30) u94 94),(R Z270 u38 38)⟩,⟨(R u88 Z1106 88),(R (R Z4657 u106 106) u112 112),(R (R Z7700 u30 30) u94 94),(R u88 Z1106 88)⟩,⟨Z2146,(R (R Z5490 u106 106) u112 112),Z2146,Z2146⟩,⟨(R u88 Z2892 88),(R (R (R Z6191 u30 30) u82 82) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3830,(R (R Z7118 u30 30) u94 94),(R u65 Z440 65)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4900 u112 112),Z7847,(R (R Z1335 u82 82) u94 94)⟩,⟨Z2327,(R Z5636 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3063 127),Z6491,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4090 u76 76),(R (R (R Z7242 u30 30) u82 82) u94 94),(R u79 Z657 79)⟩,⟨(R Z1497 u94 94),(R (R (R Z5017 u76 76) u100 100) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z5785 u100 100) u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3215,Z6676,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3458,(R (R Z6831 u30 30) u94 94),(R u65 Z68 65)⟩,⟨(R u20 Z926 20),(R Z4488 u106 106),(R (R Z7584 u30 30) u94 94),(R u20 Z926 20)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5336 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R Z2777 u38 38),(R (R Z6060 u30 30) u94 94),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z290,Z3686,(R (R Z6988 u30 30) u94 94),Z290⟩,⟨Z1168,(R Z4696 u112 112),(R (R Z7728 u30 30) u94 94),Z1168⟩,⟨Z2214,(R Z5536 u96 96),Z2214,Z2214⟩,⟨(R u49 Z2930 49),(R Z6222 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z478,Z3874,Z7142,Z478⟩,⟨Z1381,(R (R Z4942 u76 76) u100 100),Z1381,Z1381⟩,⟨Z2355,(R Z5702 u112 112),Z2355,Z2355⟩,⟨Z3108,(R (R Z6522 u30 30) u94 94),Z3108,Z3108⟩⟩,⟨⟨Z708,(R Z4146 u96 96),(R Z7264 u82 82),Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5043 u76 76) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R Z5845 u106 106),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3244 63),Z6719,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z139,Z3536,Z6853,Z139⟩,⟨(R u20 Z984 20),(R Z4534 u96 96),(R (R Z7639 u30 30) u94 94),(R u20 Z984 20)⟩,⟨(R u104 Z2013 104),(R Z5380 u100 100),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u102 Z2799 102),Z6119,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3742,Z7028,(R u79 Z331 79)⟩,⟨Z1247,(R Z4749 u76 76),Z7757,Z1247⟩,⟨Z2246,(R Z5566 u106 106),Z2246,Z2246⟩,⟨Z2983,Z6272,Z2983,Z2983⟩⟩,⟨⟨(R u15 Z525 15),Z3978,(R Z7173 u82 82),(R u15 Z525 15)⟩,⟨(R u20 Z1403 20),(R (R Z4968 u76 76) u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5735 u96 96) u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3124,Z6567,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z735 15),(R Z4270 u96 96),(R Z7292 u82 82),(R u15 Z735 15)⟩,⟨Z1770,(R Z5091 u96 96),Z1770,Z1770⟩,⟨(R u113 Z2632 113),(R Z5870 u112 112),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 Z3262 127),Z6746,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z6774,(R u65 Z21 65)⟩,⟨(R u15 Z759 15),(R Z4344 u106 106),Z7385,(R u15 Z759 15)⟩,⟨Z1827,(R Z5147 u96 96),Z1827,Z1827⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R Z5988 u30 30) u94 94),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z225 65),Z3615,Z6891,(R u65 Z225 65)⟩,⟨Z1065,(R (R Z4576 u100 100) u112 112),Z7679,Z1065⟩,⟨(R Z2133 u106 106),(R Z5444 u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2859,Z6168,Z2859,Z2859⟩⟩,⟨⟨(R u104 Z392 104),Z3799,Z7065,(R u104 Z392 104)⟩,⟨Z1297,(R Z4857 u96 96),Z7811,Z1297⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5604 u96 96) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3025 63),(R (R Z6452 u30 30) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z591,(R Z4050 u76 76),(R Z7224 u82 82),Z591⟩,⟨Z1465,(R (R (R Z5002 u76 76) u96 96) u100 100),Z1465,Z1465⟩,⟨(R u49 Z2524 49),(R (R Z5769 u100 100) u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3191,Z6627,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3412,Z6817,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4444 u106 106),Z7450,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1899 102),(R Z5177 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2739 113),Z6024,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z275,Z3649,Z6936,Z275⟩,⟨Z1141,(R Z4662 u106 106),(R (R Z7707 u30 30) u94 94),Z1141⟩,⟨Z2150,(R Z5505 u112 112),Z2150,Z2150⟩,⟨(R u88 Z2900 88),(R Z6196 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3847,(R (R Z7124 u30 30) u94 94),(R u65 Z449 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z4910 u76 76) u96 96),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2340,(R (R Z5653 u96 96) u100 100),Z2340,Z2340⟩,⟨Z3087,(R (R Z6499 u30 30) u94 94),Z3087,Z3087⟩⟩,⟨⟨Z669,(R Z4098 u76 76),(R (R (R Z7246 u30 30) u82 82) u94 94),Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5029 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R Z5824 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R Z3225 u94 94),Z6687,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3467,(R (R Z6836 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z963,Z4502,Z7592,Z963⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5365 u96 96),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 Z2782 102),Z6079,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z294,Z3704,Z6992,Z294⟩,⟨(R u88 Z1218 88),(R Z4712 u112 112),(R (R Z7732 u30 30) u94 94),(R u88 Z1218 88)⟩,⟨Z2223,(R Z5540 u96 96),Z2223,Z2223⟩,⟨(R u113 Z2946 113),(R Z6228 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z484,Z3879,Z7159,Z484⟩,⟨Z1390,(R (R Z4948 u76 76) u112 112),Z1390,Z1390⟩,⟨Z2364,(R (R (R Z5713 u96 96) u100 100) u112 112),Z2364,Z2364⟩,⟨Z3112,(R (R Z6532 u30 30) u94 94),Z3112,Z3112⟩⟩,⟨⟨Z719,(R Z4162 u106 106),(R Z7279 u82 82),Z719⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5047 u76 76) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3250 127),Z6726,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3543,Z6860,(R u20 Z153 20)⟩,⟨(R (R u20 Z991 20) u24 24),(R (R Z4539 u96 96) u112 112),Z7643,(R (R u20 Z991 20) u24 24)⟩,⟨(R u104 Z2066 104),(R Z5398 u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z2811 63),(R (R Z6127 u30 30) u94 94),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3749,Z7032,(R u79 Z341 79)⟩,⟨Z1262,(R Z4764 u112 112),Z7761,Z1262⟩,⟨Z2250,(R Z5570 u106 106),Z2250,Z2250⟩,⟨Z2989,Z6287,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z555 79),Z4002,(R Z7178 u82 82),(R u79 Z555 79)⟩,⟨Z1407,(R (R Z4975 u76 76) u112 112),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5740 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3128 63),Z6579,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4282,(R (R Z7321 u30 30) u94 94),(R u15 Z741 15)⟩,⟨Z1788,(R Z5108 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2636 113),Z5960,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨(R u63 Z3266 63),(R Z6751 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3271 63),(R Z6759 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z747 79),(R Z4300 u112 112),Z7341,(R u79 Z747 79)⟩,⟨Z1810,(R Z5116 u96 96),Z1810,Z1810⟩,⟨Z2655,Z5968,Z2655,Z2655⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3572,Z6873,(R (R Z188 u76 76) u84 84)⟩,⟨Z1025,(R Z4548 u96 96),Z7650,Z1025⟩,⟨Z2096,(R Z5404 u112 112),Z2096,Z2096⟩,⟨(R u63 Z2826 63),Z6136,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3761,(R Z7043 u82 82),Z353⟩,⟨Z1273,(R Z4795 u112 112),Z7767,Z1273⟩,⟨Z2255,(R Z5581 u112 112),Z2255,Z2255⟩,⟨Z3004,Z6344,Z3004,Z3004⟩⟩,⟨⟨Z569,Z4018,(R Z7186 u82 82),Z569⟩,⟨(R u20 Z1412 20),(R (R Z4981 u76 76) u100 100),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2476 u40 40),(R (R Z5747 u96 96) u112 112),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3153 127),Z6595,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3327,Z6783,(R u65 Z26 65)⟩,⟨(R u15 Z764 15),Z4366,(R (R Z7412 u30 30) u94 94),(R u15 Z764 15)⟩,⟨Z1838,(R (R Z5153 u100 100) u112 112),Z1838,Z1838⟩,⟨(R u49 Z2701 49),Z5996,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3620,(R (R (R Z6906 u30 30) u82 82) u94 94),(R u65 Z238 65)⟩,⟨Z1075,(R Z4634 u112 112),(R (R Z7689 u30 30) u94 94),Z1075⟩,⟨Z2139,(R Z5459 u96 96),Z2139,Z2139⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6176 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3816,Z7102,Z406⟩,⟨Z1308,(R Z4879 u112 112),Z7837,Z1308⟩,⟨Z2300,(R (R Z5610 u100 100) u106 106),Z2300,Z2300⟩,⟨(R u127 Z3049 127),Z6464,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4064 u76 76),(R Z7233 u82 82),(R u15 Z622 15)⟩,⟨Z1490,(R (R Z5009 u76 76) u96 96),Z1490,Z1490⟩,⟨(R u113 Z2529 113),(R Z5774 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R Z3201 u30 30),Z6660,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3434,Z6824,(R u1 Z43 1)⟩,⟨(R u20 Z877 20),Z4466,Z7484,(R u20 Z877 20)⟩,⟨Z1923,(R Z5189 u112 112),Z1923,Z1923⟩,⟨Z2753,(R Z6034 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z283 102),Z3663,(R (R Z6971 u30 30) u94 94),(R u102 Z283 102)⟩,⟨(R Z1154 u24 24),(R Z4678 u112 112),(R (R Z7720 u30 30) u94 94),(R Z1154 u24 24)⟩,⟨Z2155,(R Z5517 u112 112),Z2155,Z2155⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6204 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z465,Z3860,Z7131,Z465⟩,⟨Z1364,(R (R Z4917 u76 76) u112 112),Z1364,Z1364⟩,⟨Z2345,(R Z5664 u100 100),Z2345,Z2345⟩,⟨Z3097,(R (R Z6512 u30 30) u94 94),Z3097,Z3097⟩⟩,⟨⟨Z693,(R Z4112 u76 76),(R Z7253 u82 82),Z693⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5035 u76 76),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2546 49),(R Z5838 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3232 63),Z6703,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,Z6843,(R u65 Z117 65)⟩,⟨Z969,(R Z4524 u96 96),Z7626,Z969⟩,⟨Z1977,(R Z5371 u96 96),Z1977,Z1977⟩,⟨(R u102 Z2791 102),Z6095,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3725,Z7000,(R u15 Z309 15)⟩,⟨(R (R u88 Z1232 88) u96 96),(R Z4733 u76 76),Z7739,(R (R u88 Z1232 88) u96 96)⟩,⟨Z2238,(R Z5546 u100 100),Z2238,Z2238⟩,⟨(R u113 Z2956 113),Z6248,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z3895,Z7164,(R (R Z508 u76 76) u106 106)⟩,⟨(R u20 Z1396 20),(R (R Z4956 u76 76) u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2372 u38 38),(R (R Z5728 u96 96) u112 112),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3117,Z6547,Z3117,Z3117⟩⟩,⟨⟨(R u15 Z726 15),(R Z4174 u112 112),(R Z7285 u82 82),(R u15 Z726 15)⟩,⟨(R Z1734 u38 38),(R Z5055 u76 76),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2608 49),(R Z5857 u112 112),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3255 127),(R (R Z6737 u30 30) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3291 127),(R Z6763 u82 82),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4318,(R (R Z7349 u30 30) u94 94),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R (R Z5138 u96 96) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2666 20),Z5980,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3589,Z6877,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1048,(R Z4560 u100 100),Z7661,Z1048⟩,⟨Z2107,(R Z5413 u112 112),Z2107,Z2107⟩,⟨(R u127 Z2841 127),Z6148,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3765,(R Z7049 u82 82),(R (R Z376 u24 24) u40 40)⟩,⟨Z1286,(R Z4819 u106 106),Z7788,Z1286⟩,⟨Z2259,Z5586,Z2259,Z2259⟩,⟨Z3013,Z6412,Z3013,Z3013⟩⟩,⟨⟨Z583,Z4030,(R Z7193 u82 82),Z583⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z4987 u76 76) u112 112),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2509 49),(R Z5751 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3164 127),Z6607,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3380,Z6791,(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4400,(R (R Z7434 u30 30) u94 94),(R u15 Z768 15)⟩,⟨Z1871,(R Z5165 u106 106),Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6008,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z249,Z3637,(R Z6913 u82 82),Z249⟩,⟨Z1086,(R Z4652 u106 106),(R (R Z7694 u30 30) u94 94),Z1086⟩,⟨Z2143,(R (R Z5466 u100 100) u106 106),Z2143,Z2143⟩,⟨Z2886,(R Z6187 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z426 1),Z3827,Z7112,(R u1 Z426 1)⟩,⟨Z1318,(R Z4894 u112 112),Z7843,Z1318⟩,⟨Z2318,Z5630,Z2318,Z2318⟩,⟨(R u127 Z3057 127),Z6480,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4078 u76 76) u96 96),(R (R (R Z7238 u30 30) u82 82) u94 94),(R u79 Z647 79)⟩,⟨(R Z1494 u94 94),(R (R (R Z5014 u76 76) u100 100) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),(R (R Z5779 u100 100) u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3209,Z6671,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,Z6828,(R u65 Z63 65)⟩,⟨(R u20 Z922 20),(R Z4476 u100 100),(R (R Z7578 u30 30) u94 94),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5330 u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2774 u38 38),Z6052,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z287,Z3670,(R (R Z6982 u30 30) u94 94),Z287⟩,⟨(R u88 Z1161 88),Z4688,(R (R Z7725 u30 30) u94 94),(R u88 Z1161 88)⟩,⟨Z2191,(R (R Z5532 u96 96) u100 100),Z2191,Z2191⟩,⟨(R u49 Z2921 49),(R Z6216 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z472,Z3866,Z7135,Z472⟩,⟨Z1371,(R Z4938 u76 76),Z1371,Z1371⟩,⟨Z2351,(R Z5687 u106 106),Z2351,Z2351⟩,⟨Z3105,(R (R Z6519 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z697 u30 30),Z4130,(R Z7260 u82 82),(R Z697 u30 30)⟩,⟨Z1659,(R (R Z5039 u76 76) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2550 49),(R Z5842 u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3238 63),(R Z6714 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,Z6847,(R u65 Z128 65)⟩,⟨(R u20 Z978 20),(R (R Z4528 u96 96) u106 106),(R (R Z7635 u30 30) u94 94),(R u20 Z978 20)⟩,⟨(R u104 Z2006 104),(R Z5377 u100 100),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u102 Z2796 102),Z6107,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3735,Z7023,(R u15 Z318 15)⟩,⟨Z1236,(R (R Z4741 u76 76) u100 100),Z7754,Z1236⟩,⟨Z2243,(R Z5550 u100 100),Z2243,Z2243⟩,⟨Z2972,Z6256,Z2972,Z2972⟩⟩,⟨⟨Z512,(R Z3931 u96 96),Z7169,Z512⟩,⟨Z1400,(R Z4963 u76 76),Z1400,Z1400⟩,⟨Z2384,(R (R Z5732 u96 96) u106 106),Z2384,Z2384⟩,⟨Z3121,Z6555,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z731 15),Z4258,(R Z7289 u82 82),(R u15 Z731 15)⟩,⟨(R u102 Z1757 102),(R Z5081 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2622 113),(R Z5864 u112 112),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3259 127),Z6743,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z6769,(R u1 Z18 1)⟩,⟨(R u79 Z755 79),(R Z4332 u100 100),Z7356,(R u79 Z755 79)⟩,⟨Z1821,(R (R Z5144 u96 96) u112 112),Z1821,Z1821⟩,⟨Z2684,(R (R Z5985 u30 30) u94 94),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z201 1),Z3596,Z6882,(R u1 Z201 1)⟩,⟨Z1057,(R Z4568 u100 100),Z7674,Z1057⟩,⟨Z2122,(R Z5427 u112 112),Z2122,Z2122⟩,⟨(R u127 Z2850 127),Z6159,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3774,(R (R Z7057 u30 30) u94 94),(R u88 Z382 88)⟩,⟨Z1291,(R (R Z4849 u96 96) u100 100),Z7795,Z1291⟩,⟨Z2263,(R Z5600 u96 96),Z2263,Z2263⟩,⟨(R Z3017 u106 106),Z6444,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z588,Z4038,(R (R (R Z7216 u30 30) u82 82) u94 94),Z588⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z4992 u76 76) u100 100),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2518 49),(R Z5765 u100 100),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3177,Z6615,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z35,Z3395,Z6813,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),Z4422,(R (R Z7441 u30 30) u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1894 u38 38),(R (R Z5174 u106 106) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2732 113),Z6018,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3644,Z6929,(R Z271 u38 38)⟩,⟨(R u88 Z1118 88),(R (R Z4658 u106 106) u112 112),(R (R Z7701 u30 30) u94 94),(R u88 Z1118 88)⟩,⟨Z2147,(R Z5491 u106 106),Z2147,Z2147⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R (R Z6192 u30 30) u82 82) u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z441 65),Z3831,(R (R Z7119 u30 30) u94 94),(R u65 Z441 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4905 u76 76),Z7848,(R (R Z1336 u82 82) u94 94)⟩,⟨Z2331,(R Z5637 u106 106),Z2331,Z2331⟩,⟨Z3071,(R (R Z6494 u30 30) u94 94),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),(R Z4092 u76 76),(R (R (R Z7243 u30 30) u82 82) u94 94),(R u79 Z658 79)⟩,⟨Z1499,(R (R Z5018 u76 76) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z5786 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3217,Z6679,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3460,(R (R Z6833 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z960,Z4494,(R (R Z7585 u30 30) u94 94),Z960⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5341 u96 96),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R Z2778 u38 38),Z6063,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u102 Z291 102),Z3697,(R (R Z6989 u30 30) u94 94),(R u102 Z291 102)⟩,⟨Z1181,Z4706,(R (R Z7729 u30 30) u94 94),Z1181⟩,⟨Z2217,(R Z5537 u96 96),Z2217,Z2217⟩,⟨(R u49 Z2932 49),(R Z6223 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z480,Z3875,Z7144,Z480⟩,⟨Z1382,(R Z4944 u76 76),Z1382,Z1382⟩,⟨Z2358,(R (R Z5709 u96 96) u100 100),Z2358,Z2358⟩,⟨Z3109,(R (R Z6524 u30 30) u94 94),Z3109,Z3109⟩⟩,⟨⟨Z710,(R Z4148 u96 96),(R Z7267 u82 82),Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R Z5846 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3247 63),(R (R Z6720 u30 30) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z141,Z3539,Z6854,Z141⟩,⟨(R u20 Z985 20),(R Z4536 u96 96),(R (R Z7640 u30 30) u94 94),(R u20 Z985 20)⟩,⟨Z2029,(R Z5381 u100 100),Z2029,Z2029⟩,⟨Z2801,Z6120,Z2801,Z2801⟩⟩,⟨⟨(R u79 Z334 79),Z3745,Z7029,(R u79 Z334 79)⟩,⟨Z1248,(R Z4757 u96 96),Z7758,Z1248⟩,⟨Z2247,(R Z5567 u106 106),Z2247,Z2247⟩,⟨Z2984,Z6275,Z2984,Z2984⟩⟩,⟨⟨(R u15 Z531 15),Z3980,(R Z7175 u82 82),(R u15 Z531 15)⟩,⟨Z1404,(R (R Z4969 u76 76) u100 100),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5736 u96 96) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3125 63),Z6568,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4272 u96 96),(R (R Z7296 u30 30) u94 94),(R u15 Z736 15)⟩,⟨Z1783,Z5102,Z1783,Z1783⟩,⟨(R u113 Z2633 113),Z5955,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 Z3263 127),Z6747,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,Z6775,(R u65 Z22 65)⟩,⟨(R u15 Z760 15),Z4350,Z7387,(R u15 Z760 15)⟩,⟨Z1828,(R Z5149 u100 100),Z1828,Z1828⟩,⟨(R (R Z2697 u84 84) u100 100),Z5991,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z226 65),Z3616,Z6895,(R u65 Z226 65)⟩,⟨Z1070,(R Z4580 u100 100),Z7682,Z1070⟩,⟨(R Z2134 u106 106),(R (R Z5454 u96 96) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2860,(R Z6171 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u88 Z393 88),Z3808,Z7067,(R u88 Z393 88)⟩,⟨Z1298,(R (R Z4861 u100 100) u106 106),Z7812,Z1298⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5605 u96 96),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨(R u63 Z3031 63),Z6455,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z618,(R Z4052 u76 76),(R (R (R Z7227 u30 30) u82 82) u94 94),Z618⟩,⟨(R Z1469 u30 30),(R (R Z5004 u76 76) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2525 113),(R (R (R Z5770 u100 100) u106 106) u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3194,Z6628,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z6818 u30 30) u94 94),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4450,Z7451,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1905 102),(R Z5179 u112 112),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2743 113),Z6027,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z276,Z3654,Z6937,Z276⟩,⟨Z1142,(R Z4664 u106 106),(R (R Z7709 u30 30) u94 94),Z1142⟩,⟨Z2151,(R Z5510 u96 96),Z2151,Z2151⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6198 u82 82),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3848,(R (R Z7125 u30 30) u94 94),(R u65 Z450 65)⟩,⟨Z1341,(R (R Z4911 u76 76) u100 100),Z1341,Z1341⟩,⟨Z2341,(R (R Z5656 u96 96) u106 106),Z2341,Z2341⟩,⟨Z3091,(R (R Z6500 u30 30) u94 94),Z3091,Z3091⟩⟩,⟨⟨Z671,(R Z4100 u76 76),(R (R (R Z7247 u30 30) u82 82) u94 94),Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5031 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z5828 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R Z3226 u94 94),Z6688,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3488,(R (R Z6837 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),Z4510,Z7600,(R Z964 u84 84)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5366 u96 96) u106 106),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u102 Z2787 102),Z6080,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z300,Z3710,Z6995,Z300⟩,⟨(R u88 Z1224 88),(R Z4714 u112 112),Z7733,(R u88 Z1224 88)⟩,⟨Z2224,(R Z5541 u96 96),Z2224,Z2224⟩,⟨(R u113 Z2947 113),(R Z6231 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z491,Z3880,Z7160,Z491⟩,⟨Z1392,(R Z4949 u76 76),Z1392,Z1392⟩,⟨Z2367,(R (R Z5714 u96 96) u100 100),Z2367,Z2367⟩,⟨Z3113,Z6535,Z3113,Z3113⟩⟩,⟨⟨(R Z720 u94 94),(R Z4164 u106 106),(R Z7280 u82 82),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5051 u76 76) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),(R Z5850 u106 106),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3251 127),Z6728,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3553,Z6861,(R u20 Z158 20)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R Z4540 u96 96) u112 112),Z7646,(R (R u20 Z992 20) u24 24)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R (R Z5399 u106 106) u112 112),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u63 Z2814 63),(R (R Z6128 u30 30) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3756,Z7033,(R u79 Z343 79)⟩,⟨Z1264,Z4785,Z7762,Z1264⟩,⟨Z2251,(R Z5571 u106 106),Z2251,Z2251⟩,⟨Z2992,Z6288,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),(R Z4006 u96 96),(R Z7179 u82 82),(R u79 Z556 79)⟩,⟨(R u20 Z1408 20),(R Z4976 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5741 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3138 63),Z6583,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4288 u106 106),(R (R Z7332 u30 30) u94 94),(R u79 Z742 79)⟩,⟨Z1789,(R Z5111 u112 112),Z1789,Z1789⟩,⟨Z2645,(R Z5962 u82 82),Z2645,Z2645⟩,⟨(R u63 Z3267 63),(R Z6752 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3272 63),(R Z6760 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z748 79),Z4302,(R (R Z7343 u30 30) u94 94),(R u79 Z748 79)⟩,⟨Z1811,(R Z5120 u106 106),Z1811,Z1811⟩,⟨(R u20 Z2660 20),Z5971,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3575,Z6874,(R (R Z189 u76 76) u100 100)⟩,⟨Z1037,(R Z4550 u96 96),Z7651,Z1037⟩,⟨Z2099,(R Z5408 u112 112),Z2099,Z2099⟩,⟨(R u127 Z2834 127),Z6139,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z354,Z3762,(R Z7044 u82 82),Z354⟩,⟨Z1282,Z4813,Z7768,Z1282⟩,⟨Z2256,(R Z5582 u112 112),Z2256,Z2256⟩,⟨Z3006,Z6347,Z3006,Z3006⟩⟩,⟨⟨Z579,(R Z4022 u106 106),(R Z7190 u82 82),Z579⟩,⟨Z1413,(R Z4983 u76 76),Z1413,Z1413⟩,⟨Z2477,(R (R Z5748 u96 96) u112 112),Z2477,Z2477⟩,⟨(R u127 Z3154 127),Z6596,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3372,Z6784,(R u65 Z27 65)⟩,⟨(R u15 Z765 15),Z4374,(R (R Z7423 u30 30) u94 94),(R u15 Z765 15)⟩,⟨(R Z1841 u40 40),(R Z5154 u100 100),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u49 Z2706 49),Z5999,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3632,(R Z6907 u82 82),(R u65 Z239 65)⟩,⟨Z1076,(R Z4636 u112 112),(R (R Z7691 u30 30) u94 94),Z1076⟩,⟨Z2140,(R (R Z5460 u96 96) u112 112),Z2140,Z2140⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6182 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3817,Z7104,(R u1 Z414 1)⟩,⟨(R Z1311 u30 30),(R Z4884 u106 106),Z7839,(R Z1311 u30 30)⟩,⟨Z2303,(R Z5611 u100 100),Z2303,Z2303⟩,⟨(R u127 Z3050 127),Z6472,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4068 u76 76),(R Z7234 u82 82),(R u15 Z634 15)⟩,⟨Z1491,(R (R Z5010 u76 76) u96 96),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R (R Z5775 u100 100) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R Z3202 u30 30),Z6663,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3436,Z6825,(R u1 Z44 1)⟩,⟨(R u20 Z878 20),(R Z4470 u96 96),Z7486,(R u20 Z878 20)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5190,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2755,(R Z6035 u82 82),Z2755,Z2755⟩⟩,⟨⟨Z284,Z3665,Z6973,Z284⟩,⟨(R u88 Z1156 88),(R Z4680 u112 112),(R (R Z7722 u30 30) u94 94),(R u88 Z1156 88)⟩,⟨Z2156,Z5518,Z2156,Z2156⟩,⟨Z2912,(R Z6211 u82 82),Z2912,Z2912⟩⟩,⟨⟨Z466,Z3861,Z7132,Z466⟩,⟨Z1366,(R Z4918 u76 76),Z1366,Z1366⟩,⟨Z2347,(R (R Z5665 u100 100) u106 106),Z2347,Z2347⟩,⟨Z3099,(R (R Z6514 u30 30) u94 94),Z3099,Z3099⟩⟩,⟨⟨(R Z694 u30 30),(R Z4114 u76 76),(R Z7254 u82 82),(R Z694 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5036 u76 76) u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z5839 u106 106) u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3233 63),Z6707,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,Z6844,(R u65 Z118 65)⟩,⟨(R u20 Z972 20),(R (R Z4525 u96 96) u106 106),Z7631,(R u20 Z972 20)⟩,⟨(R Z2001 u40 40),(R Z5372 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u102 Z2793 102),Z6099,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3726,Z7006,(R u15 Z314 15)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4735 u76 76),Z7740,(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2240,(R (R Z5547 u100 100) u112 112),Z2240,Z2240⟩,⟨(R u113 Z2958 113),(R (R Z6250 u30 30) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3903,Z7165,(R (R Z509 u76 76) u106 106)⟩,⟨Z1397,(R Z4958 u76 76),Z1397,Z1397⟩,⟨(R Z2373 u38 38),(R Z5729 u96 96),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3118,Z6548,Z3118,Z3118⟩⟩,⟨⟨(R u15 Z727 15),Z4178,(R Z7286 u82 82),(R u15 Z727 15)⟩,⟨(R Z1735 u38 38),Z5074,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2610 49),(R Z5858 u112 112),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3256 127),Z6738,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3292 127),Z6764,(R u1 Z9 1)⟩,⟨(R u79 Z752 79),Z4322,(R (R Z7350 u30 30) u94 94),(R u79 Z752 79)⟩,⟨(R Z1815 u100 100),(R Z5140 u96 96),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u20 Z2667 20),Z5982,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3591,Z6878,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1051,(R (R Z4562 u100 100) u106 106),Z7663,Z1051⟩,⟨Z2108,(R Z5414 u112 112),Z2108,Z2108⟩,⟨(R u127 Z2846 127),Z6152,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3769,(R Z7050 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1287,(R Z4822 u112 112),Z7790,Z1287⟩,⟨Z2260,(R Z5588 u100 100),Z2260,Z2260⟩,⟨(R Z3014 u106 106),Z6419,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z585,Z4032,(R Z7197 u82 82),Z585⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z4988 u76 76),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2510 49),(R (R Z5761 u100 100) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3165 127),Z6608,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3392,(R (R Z6807 u30 30) u94 94),(R u65 Z31 65)⟩,⟨(R u79 Z786 79),(R Z4408 u112 112),(R (R Z7435 u30 30) u94 94),(R u79 Z786 79)⟩,⟨Z1885,(R Z5168 u112 112),Z1885,Z1885⟩,⟨Z2724,Z6011,Z2724,Z2724⟩⟩,⟨⟨Z261,Z3639,(R Z6914 u82 82),Z261⟩,⟨Z1095,(R Z4654 u106 106),(R (R Z7695 u30 30) u94 94),Z1095⟩,⟨Z2144,(R (R Z5469 u100 100) u112 112),Z2144,Z2144⟩,⟨(R u88 Z2889 88),(R Z6188 u82 82),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3828,Z7113,(R u65 Z434 65)⟩,⟨Z1324,Z4897,Z7845,Z1324⟩,⟨Z2319,(R Z5632 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3061 127),Z6483,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4080 u76 76) u96 96),(R (R (R Z7239 u30 30) u82 82) u94 94),(R u79 Z648 79)⟩,⟨(R Z1495 u94 94),(R (R Z5015 u76 76) u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),(R (R Z5783 u100 100) u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3211,Z6672,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,(R (R Z6829 u30 30) u94 94),(R u65 Z65 65)⟩,⟨(R u20 Z923 20),Z4482,(R (R Z7580 u30 30) u94 94),(R u20 Z923 20)⟩,⟨(R u102 Z1957 102),Z5332,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2775,Z6056,Z2775,Z2775⟩⟩,⟨⟨(R u102 Z288 102),Z3680,(R (R Z6986 u30 30) u94 94),(R u102 Z288 102)⟩,⟨(R u88 Z1162 88),Z4690,(R (R Z7726 u30 30) u94 94),(R u88 Z1162 88)⟩,⟨Z2204,(R Z5534 u96 96),Z2204,Z2204⟩,⟨(R u49 Z2926 49),(R Z6219 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z475,Z3868,Z7136,Z475⟩,⟨Z1375,(R Z4939 u76 76),Z1375,Z1375⟩,⟨Z2352,(R (R Z5689 u106 106) u112 112),Z2352,Z2352⟩,⟨Z3106,(R (R Z6520 u30 30) u94 94),Z3106,Z3106⟩⟩,⟨⟨Z702,Z4138,(R Z7262 u82 82),Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5040 u76 76) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),(R (R Z5843 u106 106) u112 112),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3239 63),Z6715,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3524,Z6851,(R u65 Z129 65)⟩,⟨(R u20 Z979 20),(R Z4530 u96 96),(R (R Z7637 u30 30) u94 94),(R u20 Z979 20)⟩,⟨(R u104 Z2009 104),(R (R Z5378 u100 100) u112 112),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2797,Z6108,Z2797,Z2797⟩⟩,⟨⟨(R u15 Z320 15),Z3739,Z7026,(R u15 Z320 15)⟩,⟨Z1241,(R (R Z4744 u76 76) u106 106),Z7755,Z1241⟩,⟨Z2244,(R Z5562 u112 112),Z2244,Z2244⟩,⟨Z2977,Z6263,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z518 15),(R Z3959 u112 112),Z7170,(R u15 Z518 15)⟩,⟨Z1401,(R Z4965 u76 76),Z1401,Z1401⟩,⟨(R u102 Z2394 102),(R (R Z5733 u96 96) u106 106),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3122,Z6559,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z732 15),Z4262,(R Z7290 u82 82),(R u15 Z732 15)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5083,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2623 113),(R Z5865 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3260 127),Z6744,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,Z6770,(R u65 Z19 65)⟩,⟨(R u79 Z757 79),Z4338,Z7359,(R u79 Z757 79)⟩,⟨Z1822,(R Z5145 u96 96),Z1822,Z1822⟩,⟨(R Z2694 u100 100),(R (R Z5986 u30 30) u94 94),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z3613,Z6883,(R u1 Z213 1)⟩,⟨Z1063,(R Z4572 u100 100),Z7677,Z1063⟩,⟨(R Z2130 u106 106),(R Z5432 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z2852 127),Z6163,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3792,Z7058,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1292,(R (R Z4852 u96 96) u106 106),Z7808,Z1292⟩,⟨Z2264,(R (R Z5601 u96 96) u106 106),Z2264,Z2264⟩,⟨Z3018,Z6448,Z3018,Z3018⟩⟩,⟨⟨Z589,Z4042,(R Z7218 u82 82),Z589⟩,⟨Z1447,(R (R Z4995 u76 76) u106 106),Z1447,Z1447⟩,⟨(R u49 Z2520 49),(R Z5767 u100 100),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3182,Z6619,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3397,Z6815,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4426 u96 96),(R (R Z7442 u30 30) u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1896 u38 38),(R Z5175 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2733 113),Z6019,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3645,Z6934,(R Z272 u38 38)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4659 u106 106) u112 112),(R (R Z7702 u30 30) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2148,(R Z5495 u112 112),Z2148,Z2148⟩,⟨(R u104 Z2897 104),(R Z6194 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z446 65),Z3832,(R (R Z7120 u30 30) u94 94),(R u65 Z446 65)⟩,⟨(R Z1338 u82 82),(R Z4906 u76 76),Z7849,(R Z1338 u82 82)⟩,⟨Z2338,(R Z5643 u112 112),Z2338,Z2338⟩,⟨Z3085,(R (R Z6495 u30 30) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4094 u76 76) u106 106),(R (R (R Z7244 u30 30) u82 82) u94 94),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5019 u76 76) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R Z5787 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3220,Z6683,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3464,(R (R Z6834 u30 30) u94 94),(R Z87 u82 82)⟩,⟨Z961,(R Z4498 u112 112),(R (R Z7587 u30 30) u94 94),Z961⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5352 u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R Z2779 u38 38),Z6071,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z292 102),Z3701,(R (R Z6990 u30 30) u94 94),(R u102 Z292 102)⟩,⟨(R u88 Z1211 88),Z4708,(R (R Z7730 u30 30) u94 94),(R u88 Z1211 88)⟩,⟨Z2218,(R (R Z5538 u96 96) u112 112),Z2218,Z2218⟩,⟨(R u113 Z2940 113),(R Z6226 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z481,Z3877,Z7147,Z481⟩,⟨Z1388,(R (R Z4945 u76 76) u106 106),Z1388,Z1388⟩,⟨Z2360,(R (R (R Z5710 u96 96) u100 100) u106 106),Z2360,Z2360⟩,⟨Z3110,(R (R Z6527 u30 30) u94 94),Z3110,Z3110⟩⟩,⟨⟨Z715,(R Z4149 u100 100),(R Z7269 u82 82),Z715⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5045 u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3248 127),Z6721,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z146,Z3540,Z6855,Z146⟩,⟨(R u20 Z986 20),(R (R Z4537 u96 96) u112 112),(R (R Z7641 u30 30) u94 94),(R u20 Z986 20)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5393 u112 112),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2806,Z6123,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z335 79),Z3746,Z7030,(R u79 Z335 79)⟩,⟨Z1254,(R Z4758 u100 100),Z7759,Z1254⟩,⟨Z2248,(R (R Z5568 u106 106) u112 112),Z2248,Z2248⟩,⟨Z2986,Z6276,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z550 79),Z3986,(R Z7176 u82 82),(R u79 Z550 79)⟩,⟨(R u20 Z1405 20),(R (R Z4972 u76 76) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5737 u96 96) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3126 63),Z6571,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4274 u100 100),Z7299,(R u15 Z737 15)⟩,⟨Z1786,(R Z5104 u96 96),Z1786,Z1786⟩,⟨(R u113 Z2634 113),Z5956,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3264,(R Z6748 u82 82),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,Z6776,(R u65 Z23 65)⟩,⟨(R u15 Z761 15),(R Z4354 u112 112),Z7389,(R u15 Z761 15)⟩,⟨Z1832,(R (R Z5150 u100 100) u106 106),Z1832,Z1832⟩,⟨(R (R Z2698 u84 84) u100 100),Z5992,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z227 65),Z3617,Z6897,(R u65 Z227 65)⟩,⟨Z1071,(R Z4584 u100 100),Z7684,Z1071⟩,⟨Z2135,(R Z5456 u96 96),Z2135,Z2135⟩,⟨Z2870,(R Z6172 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3810,(R (R Z7071 u30 30) u94 94),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1302,(R (R Z4864 u100 100) u112 112),Z7833,Z1302⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5606 u96 96),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3036 63),Z6456,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4058 u76 76),(R Z7228 u82 82),(R u15 Z619 15)⟩,⟨(R Z1470 u30 30),(R (R (R Z5005 u76 76) u96 96) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R (R Z5771 u100 100) u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3198,Z6655,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3418,Z6819,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4454 u112 112),Z7458,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),(R Z5183 u112 112),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2744 113),Z6028,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3656,Z6941,(R u102 Z277 102)⟩,⟨Z1145,(R Z4668 u106 106),(R (R Z7711 u30 30) u94 94),Z1145⟩,⟨Z2152,(R Z5511 u100 100),Z2152,Z2152⟩,⟨(R u104 Z2902 104),(R Z6199 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3849,(R (R Z7126 u30 30) u94 94),(R u65 Z452 65)⟩,⟨Z1350,(R Z4913 u76 76),Z1350,Z1350⟩,⟨Z2342,(R Z5658 u96 96),Z2342,Z2342⟩,⟨Z3094,(R (R Z6503 u30 30) u94 94),Z3094,Z3094⟩⟩,⟨⟨Z686,(R (R Z4106 u76 76) u112 112),(R Z7248 u82 82),Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5032 u76 76) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5832 u112 112),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3227 u94 94),Z6695,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R (R Z6838 u30 30) u94 94),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),(R (R Z4514 u96 96) u100 100),Z7602,(R Z965 u84 84)⟩,⟨(R u102 Z1967 102),(R Z5368 u96 96),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2788,Z6084,Z2788,Z2788⟩⟩,⟨⟨(R u15 Z302 15),Z3716,Z6996,(R u15 Z302 15)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),(R Z4718 u112 112),Z7736,(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2230,(R Z5543 u100 100),Z2230,Z2230⟩,⟨(R u113 Z2952 113),(R Z6232 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z502,Z3881,Z7161,Z502⟩,⟨Z1393,(R Z4950 u76 76),Z1393,Z1393⟩,⟨(R Z2369 u38 38),(R (R Z5715 u96 96) u100 100),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3114,Z6536,Z3114,Z3114⟩⟩,⟨⟨(R Z721 u94 94),Z4166,(R Z7282 u82 82),(R Z721 u94 94)⟩,⟨Z1712,(R (R Z5052 u76 76) u112 112),Z1712,Z1712⟩,⟨Z2594,(R Z5851 u106 106),Z2594,Z2594⟩,⟨(R u127 Z3252 127),Z6729,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z159,Z3559,Z6869,Z159⟩,⟨(R (R u20 Z995 20) u24 24),(R Z4542 u96 96),Z7647,(R (R u20 Z995 20) u24 24)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5400 u106 106),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u63 Z2815 63),Z6131,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3758,Z7034,(R u79 Z344 79)⟩,⟨Z1265,(R Z4788 u96 96),Z7763,Z1265⟩,⟨Z2252,(R Z5573 u112 112),Z2252,Z2252⟩,⟨Z2995,Z6291,Z2995,Z2995⟩⟩,⟨⟨(R u79 Z557 79),(R Z4008 u96 96),(R Z7183 u82 82),(R u79 Z557 79)⟩,⟨(R u20 Z1409 20),(R Z4977 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5743 u96 96) u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3140 63),Z6584,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4290,Z7333,(R u79 Z743 79)⟩,⟨Z1791,Z5112,Z1791,Z1791⟩,⟨Z2647,(R Z5963 u82 82),Z2647,Z2647⟩,⟨(R u63 Z3268 63),(R (R (R Z6753 u30 30) u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3273 63),(R Z6761 u82 82),(R u1 Z6 1)⟩,⟨(R u79 Z749 79),Z4310,(R (R Z7345 u30 30) u94 94),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5131 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2664,Z5972,Z2664,Z2664⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3578,Z6875,(R (R Z190 u84 84) u100 100)⟩,⟨Z1038,(R Z4552 u96 96),Z7655,Z1038⟩,⟨Z2104,Z5411,Z2104,Z2104⟩,⟨(R u127 Z2837 127),Z6140,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z364,Z3763,(R Z7047 u82 82),Z364⟩,⟨Z1283,(R Z4815 u96 96),Z7783,Z1283⟩,⟨Z2257,(R Z5583 u112 112),Z2257,Z2257⟩,⟨Z3009,(R (R Z6408 u30 30) u94 94),Z3009,Z3009⟩⟩,⟨⟨Z580,(R Z4024 u106 106),(R (R (R Z7191 u30 30) u82 82) u94 94),Z580⟩,⟨(R u20 Z1414 20),(R (R Z4984 u76 76) u106 106),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2478 u40 40),(R (R Z5749 u96 96) u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3162 127),Z6599,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3375,Z6788,(R u65 Z28 65)⟩,⟨(R u15 Z766 15),(R Z4380 u96 96),Z7431,(R u15 Z766 15)⟩,⟨(R Z1843 u40 40),(R Z5155 u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2707 49),Z6000,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z244,Z3633,(R Z6908 u82 82),Z244⟩,⟨Z1082,Z4638,(R (R Z7692 u30 30) u94 94),Z1082⟩,⟨Z2141,(R Z5463 u96 96),Z2141,Z2141⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6184 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),Z3823,(R (R Z7107 u30 30) u94 94),(R u1 Z415 1)⟩,⟨(R Z1314 u30 30),(R (R Z4885 u106 106) u112 112),Z7841,(R Z1314 u30 30)⟩,⟨Z2304,(R (R Z5613 u100 100) u112 112),Z2304,Z2304⟩,⟨(R u127 Z3051 127),Z6474,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4072 u76 76),(R Z7235 u82 82),(R u79 Z645 79)⟩,⟨Z1492,(R (R Z5011 u76 76) u96 96),Z1492,Z1492⟩,⟨(R u113 Z2531 113),(R Z5777 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R Z3203 u30 30),Z6667,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,Z6826,(R u1 Z45 1)⟩,⟨Z889,(R Z4472 u96 96),(R (R Z7567 u30 30) u94 94),Z889⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5317 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2764,(R Z6036 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z285,Z3666,Z6979,Z285⟩,⟨(R u88 Z1158 88),Z4684,(R (R Z7723 u30 30) u94 94),(R u88 Z1158 88)⟩,⟨Z2159,Z5519,Z2159,Z2159⟩,⟨(R u49 Z2917 49),(R Z6212 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z470,Z3863,Z7133,Z470⟩,⟨Z1369,(R Z4919 u76 76),Z1369,Z1369⟩,⟨Z2348,(R (R Z5668 u100 100) u112 112),Z2348,Z2348⟩,⟨Z3100,(R (R Z6515 u30 30) u94 94),Z3100,Z3100⟩⟩,⟨⟨(R Z695 u30 30),(R Z4116 u76 76),(R Z7255 u82 82),(R Z695 u30 30)⟩,⟨(R Z1629 u30 30),(R (R Z5037 u76 76) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2548 49),(R Z5840 u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3234 63),Z6711,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3512,Z6845,(R u65 Z126 65)⟩,⟨(R u20 Z973 20),(R (R Z4526 u96 96) u106 106),(R (R Z7633 u30 30) u94 94),(R u20 Z973 20)⟩,⟨(R Z2002 u40 40),(R Z5374 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2794,(R Z6103 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u15 Z315 15),Z3729,Z7007,(R u15 Z315 15)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),(R Z4737 u76 76),Z7743,(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2241,(R Z5548 u100 100),Z2241,Z2241⟩,⟨Z2965,(R (R Z6252 u30 30) u94 94),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u106 106),Z3927,Z7166,(R Z510 u106 106)⟩,⟨Z1398,(R (R Z4959 u76 76) u106 106),Z1398,Z1398⟩,⟨(R u102 Z2382 102),(R Z5730 u96 96),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3119,Z6551,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z728 15),Z4186,(R Z7287 u82 82),(R u15 Z728 15)⟩,⟨Z1736,(R Z5077 u96 96),Z1736,Z1736⟩,⟨Z2619,(R Z5859 u112 112),Z2619,Z2619⟩,⟨(R u127 Z3257 127),Z6739,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3295 127),Z6767,(R u1 Z12 1)⟩,⟨(R u79 Z753 79),(R Z4326 u96 96),(R (R Z7351 u30 30) u94 94),(R u79 Z753 79)⟩,⟨Z1817,(R (R Z5141 u96 96) u106 106),Z1817,Z1817⟩,⟨Z2668,Z5983,Z2668,Z2668⟩⟩,⟨⟨Z194,Z3594,Z6880,Z194⟩,⟨Z1052,(R (R Z4564 u100 100) u106 106),Z7664,Z1052⟩,⟨Z2109,(R Z5420 u96 96),Z2109,Z2109⟩,⟨(R u127 Z2847 127),Z6155,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3771,(R Z7051 u82 82),(R (R Z378 u24 24) u40 40)⟩,⟨Z1288,Z4824,Z7793,Z1288⟩,⟨Z2261,(R Z5594 u112 112),Z2261,Z2261⟩,⟨(R Z3015 u106 106),Z6431,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z586,(R Z4034 u112 112),(R Z7198 u82 82),Z586⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z4989 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u49 Z2511 49),(R Z5763 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3166 127),Z6611,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3393,Z6808,(R u65 Z32 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4418,(R (R Z7439 u30 30) u94 94),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1892 u38 38),(R Z5172 u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2727 113),Z6012,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3641,Z6920,(R Z269 u38 38)⟩,⟨(R u88 Z1105 88),(R Z4656 u106 106),(R (R Z7696 u30 30) u94 94),(R u88 Z1105 88)⟩,⟨Z2145,(R Z5484 u112 112),Z2145,Z2145⟩,⟨(R u104 Z2891 104),(R (R (R Z6190 u30 30) u82 82) u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3829,Z7117,(R u65 Z437 65)⟩,⟨Z1330,(R Z4898 u112 112),Z7846,Z1330⟩,⟨Z2326,(R (R Z5634 u106 106) u112 112),Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6487,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4084 u76 76) u100 100),(R (R (R Z7240 u30 30) u82 82) u94 94),(R u79 Z656 79)⟩,⟨(R Z1496 u94 94),(R (R Z5016 u76 76) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z5784 u100 100) u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3214,Z6675,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R (R Z6830 u30 30) u94 94),(R u65 Z66 65)⟩,⟨(R u20 Z924 20),(R Z4486 u106 106),(R (R Z7583 u30 30) u94 94),(R u20 Z924 20)⟩,⟨(R u102 Z1958 102),(R Z5333 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2776 u38 38),(R (R Z6059 u30 30) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z289 102),Z3684,(R (R Z6987 u30 30) u94 94),(R u102 Z289 102)⟩,⟨Z1167,(R Z4694 u112 112),(R (R Z7727 u30 30) u94 94),Z1167⟩,⟨Z2212,(R (R Z5535 u96 96) u106 106),Z2212,Z2212⟩,⟨(R u49 Z2927 49),(R Z6220 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z476,Z3873,Z7141,Z476⟩,⟨Z1376,(R (R Z4941 u76 76) u96 96),Z1376,Z1376⟩,⟨Z2354,(R Z5698 u112 112),Z2354,Z2354⟩,⟨Z3107,(R (R Z6521 u30 30) u94 94),Z3107,Z3107⟩⟩,⟨⟨Z704,Z4142,(R Z7263 u82 82),Z704⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5041 u76 76) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R Z5844 u106 106),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3241 63),Z6716,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3525,Z6852,(R u65 Z130 65)⟩,⟨(R u20 Z980 20),(R Z4532 u96 96),(R (R Z7638 u30 30) u94 94),(R u20 Z980 20)⟩,⟨(R u104 Z2010 104),(R Z5379 u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u102 Z2798 102),Z6112,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3741,Z7027,(R u79 Z328 79)⟩,⟨Z1242,(R (R Z4747 u76 76) u112 112),Z7756,Z1242⟩,⟨Z2245,Z5564,Z2245,Z2245⟩,⟨Z2978,Z6264,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z519 15),(R Z3976 u76 76),Z7171,(R u15 Z519 15)⟩,⟨(R u20 Z1402 20),(R Z4966 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z5734 u96 96) u106 106) u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3123,Z6563,Z3123,Z3123⟩⟩,⟨⟨(R u15 Z734 15),Z4266,(R Z7291 u82 82),(R u15 Z734 15)⟩,⟨Z1765,(R Z5084 u112 112),Z1765,Z1765⟩,⟨(R u113 Z2624 113),(R Z5869 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3261 127),Z6745,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z6773,(R u65 Z20 65)⟩,⟨Z758,(R Z4342 u106 106),Z7361,Z758⟩,⟨Z1826,(R Z5146 u96 96),Z1826,Z1826⟩,⟨(R Z2695 u84 84),(R (R Z5987 u30 30) u94 94),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3614,(R (R Z6890 u30 30) u94 94),(R u65 Z221 65)⟩,⟨Z1064,(R (R Z4574 u100 100) u112 112),Z7678,Z1064⟩,⟨(R Z2131 u106 106),(R Z5443 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2855,Z6164,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z391 88),Z3794,Z7062,(R u88 Z391 88)⟩,⟨Z1296,(R (R Z4855 u96 96) u112 112),Z7809,Z1296⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R Z5603 u96 96),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3024 63),(R (R Z6451 u30 30) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z590,Z4046,(R Z7222 u82 82),Z590⟩,⟨Z1464,(R (R Z4998 u76 76) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2522 49),(R (R Z5768 u100 100) u106 106),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3189,Z6623,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3399,Z6816,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4428 u96 96),Z7444,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R Z5176 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2738 113),Z6023,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3647,(R (R Z6935 u30 30) u94 94),(R Z273 u38 38)⟩,⟨Z1129,(R (R Z4660 u106 106) u112 112),(R (R Z7703 u30 30) u94 94),Z1129⟩,⟨Z2149,(R Z5504 u112 112),Z2149,Z2149⟩,⟨(R u88 Z2898 88),(R Z6195 u82 82),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,(R (R Z7123 u30 30) u94 94),(R u65 Z447 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4907 u76 76),Z7850,(R (R Z1339 u82 82) u94 94)⟩,⟨Z2339,(R Z5647 u112 112),Z2339,Z2339⟩,⟨Z3086,(R (R Z6496 u30 30) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4096 u76 76) u106 106),(R (R (R Z7245 u30 30) u82 82) u94 94),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5020 u76 76) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3224,Z6684,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R (R Z6835 u30 30) u94 94),Z88⟩,⟨Z962,(R Z4500 u112 112),Z7588,Z962⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5363 u96 96) u100 100),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2781,Z6072,Z2781,Z2781⟩⟩,⟨⟨(R u102 Z293 102),Z3703,(R (R Z6991 u30 30) u94 94),(R u102 Z293 102)⟩,⟨(R u88 Z1212 88),(R Z4710 u112 112),(R (R Z7731 u30 30) u94 94),(R u88 Z1212 88)⟩,⟨Z2219,(R Z5539 u96 96),Z2219,Z2219⟩,⟨(R u113 Z2943 113),(R Z6227 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z483,Z3878,Z7158,Z483⟩,⟨Z1389,(R Z4946 u76 76),Z1389,Z1389⟩,⟨Z2361,(R (R Z5711 u96 96) u100 100),Z2361,Z2361⟩,⟨Z3111,(R (R Z6528 u30 30) u94 94),Z3111,Z3111⟩⟩,⟨⟨(R Z718 u94 94),Z4158,(R Z7278 u82 82),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5046 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3249 127),Z6722,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3542,Z6858,(R u20 Z147 20)⟩,⟨(R u20 Z990 20),(R (R Z4538 u96 96) u112 112),(R (R Z7642 u30 30) u94 94),(R u20 Z990 20)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z5397 u106 106),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u63 Z2808 63),Z6124,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3747,Z7031,(R u79 Z340 79)⟩,⟨Z1259,(R Z4761 u106 106),Z7760,Z1259⟩,⟨Z2249,(R Z5569 u106 106),Z2249,Z2249⟩,⟨Z2987,Z6283,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),Z3998,(R (R (R Z7177 u30 30) u82 82) u94 94),(R u79 Z551 79)⟩,⟨Z1406,(R Z4973 u76 76),Z1406,Z1406⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5739 u96 96) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3127 63),Z6572,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4276 u100 100),Z7304,(R u15 Z739 15)⟩,⟨Z1787,(R Z5105 u100 100),Z1787,Z1787⟩,⟨(R u113 Z2635 113),Z5959,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨(R u63 Z3265 63),(R Z6749 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,Z6777,(R u65 Z24 65)⟩,⟨(R u15 Z762 15),(R Z4356 u112 112),Z7392,(R u15 Z762 15)⟩,⟨Z1833,(R Z5151 u100 100),Z1833,Z1833⟩,⟨(R (R Z2699 u84 84) u100 100),Z5994,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u65 Z232 65),Z3618,(R Z6901 u82 82),(R u65 Z232 65)⟩,⟨Z1072,(R Z4586 u100 100),Z7685,Z1072⟩,⟨Z2137,(R (R Z5457 u96 96) u106 106),Z2137,Z2137⟩,⟨(R Z2880 u40 40),(R Z6174 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3813,(R (R Z7096 u30 30) u94 94),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1303,(R Z4866 u100 100),Z7835,Z1303⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R Z5607 u96 96),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3037 63),Z6459,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4060 u76 76),(R Z7229 u82 82),(R u15 Z620 15)⟩,⟨(R Z1471 u30 30),(R (R Z5006 u76 76) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z5772 u100 100) u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3199 u30 30),Z6656,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3420,Z6820,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4456 u112 112),Z7459,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1911,Z5186,Z1911,Z1911⟩,⟨(R u113 Z2745 113),Z6031,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z281,Z3660,Z6942,Z281⟩,⟨(R Z1151 u24 24),(R Z4670 u106 106),(R (R Z7718 u30 30) u94 94),(R Z1151 u24 24)⟩,⟨Z2153,(R Z5514 u106 106),Z2153,Z2153⟩,⟨(R u88 Z2903 88),(R Z6200 u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z459,Z3854,(R (R Z7127 u30 30) u94 94),Z459⟩,⟨Z1355,(R (R Z4914 u76 76) u106 106),Z1355,Z1355⟩,⟨Z2343,(R (R Z5659 u96 96) u112 112),Z2343,Z2343⟩,⟨Z3095,(R (R Z6504 u30 30) u94 94),Z3095,Z3095⟩⟩,⟨⟨Z689,(R (R Z4108 u76 76) u112 112),(R Z7251 u82 82),Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5033 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2544 49),(R Z5833 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3228 u94 94),Z6699,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3493,Z6839,(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R (R Z4516 u96 96) u100 100),Z7604,(R Z966 u84 84)⟩,⟨(R u102 Z1968 102),(R (R Z5369 u96 96) u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u102 Z2789 102),Z6087,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3718,Z6998,(R u15 Z305 15)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),(R Z4720 u112 112),Z7737,(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2236,(R (R Z5544 u100 100) u106 106),Z2236,Z2236⟩,⟨(R u113 Z2953 113),Z6236,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z506 u76 76),Z3885,Z7162,(R Z506 u76 76)⟩,⟨Z1394,(R Z4951 u76 76),Z1394,Z1394⟩,⟨(R Z2370 u38 38),(R (R Z5716 u96 96) u100 100),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3115,Z6539,Z3115,Z3115⟩⟩,⟨⟨(R Z722 u94 94),Z4170,(R Z7283 u82 82),(R Z722 u94 94)⟩,⟨Z1726,(R (R Z5053 u76 76) u112 112),Z1726,Z1726⟩,⟨(R u49 Z2597 49),(R Z5852 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3253 127),(R Z6731 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3560,Z6870,(R u20 Z160 20)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4544 u96 96),Z7648,(R (R u20 Z996 20) u24 24)⟩,⟨Z2083,(R Z5401 u106 106),Z2083,Z2083⟩,⟨(R u63 Z2820 63),Z6132,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3759,(R Z7041 u82 82),(R u79 Z346 79)⟩,⟨Z1267,(R Z4789 u100 100),Z7765,Z1267⟩,⟨Z2253,(R Z5577 u112 112),Z2253,Z2253⟩,⟨Z2998,Z6292,Z2998,Z2998⟩⟩,⟨⟨(R Z562 u76 76),(R Z4010 u100 100),(R Z7184 u82 82),(R Z562 u76 76)⟩,⟨Z1410,(R Z4978 u76 76),Z1410,Z1410⟩,⟨Z2467,(R Z5744 u96 96),Z2467,Z2467⟩,⟨(R u127 Z3151 127),Z6587,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4294,Z7338,(R u79 Z744 79)⟩,⟨Z1808,Z5113,Z1808,Z1808⟩,⟨Z2653,(R Z5964 u82 82),Z2653,Z2653⟩,⟨(R u63 Z3269 63),(R Z6754 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36541 ok36541)
