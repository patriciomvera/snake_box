import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 909830483788398628) (lf 57349)) (node (lf 51129505521685) (lf 1008926174237950042) (lf 51129505521685) (lf 51129505521685)) (node (lf 1441222253865320508) (lf 138552156323916) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 136355549880550) (lf 14966898758) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 13745036271623) (lf 3342675) (lf 1044926379995136038) (lf 13745036271623)) (node (lf 15100813457) (lf 102264782405656) (lf 15100813457) (lf 15100813457)) (node (lf 8634004080183119200394) (lf 8043708269816829296716) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16309182643) (lf 9127100424) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 3506557) (lf 1507420) (lf 1140973575)) (node (lf 16040452267) (lf 8043744272225569259548) (lf 16040452267) (lf 16040452267)) (node (lf 2040023) (lf 105012756447244) (lf 2040023) (lf 2040023)) (node (lf 8389615675) (lf 1044909887589253128) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876933) (lf 1335348) (lf 134154512400466) (lf 10268876933)) (node (lf 136902151184537) (lf 1080983764853276712) (lf 136902151184537) (lf 136902151184537)) (node (lf 942187) (lf 122607895920682) (lf 942187) (lf 942187)) (node (lf 17249050873) (lf 97866467393556) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1204359) (lf 3162419) (lf 108857825738788) (lf 1204359)) (node (lf 103914654638221) (lf 85771570872336) (lf 103914654638221) (lf 103914654638221)) (node (lf 1663171) (lf 138555109113976) (lf 1663171) (lf 1663171)) (node (lf 13429788193594314408036) (lf 1826908) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 684626317392527492) (lf 3375457) (lf 111062083518506) (lf 684626317392527492)) (node (lf 10773348927598900822020) (lf 9150593950447406153752) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713499443340) (lf 122606687084582) (lf 112713499443340) (lf 112713499443340)) (node (lf 16712114405) (lf 765686709618032648) (lf 16712114405) (lf 16712114405))) (node (node (lf 13892968591) (lf 89619861766160) (lf 909830484996472892) (lf 13892968591)) (node (lf 131954281660560) (lf 15033172008) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626072629275) (lf 12819005460) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727329366109) (lf 6936723446222775697420) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 14631329882) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 12482723892) (lf 138001394393267) (lf 138001394393267)) (node (lf 8929278100447367282850) (lf 11946156082) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 7453376399873705295892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 134148203970596) (lf 4630618117)) (node (lf 1319067) (lf 9664266256) (lf 1319067) (lf 1319067)) (node (lf 98531217821735768226848834) (lf 963882476215304244) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943823) (lf 134155384815724) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 3342697) (lf 846774592655032370) (lf 10403029131)) (node (lf 819750800901554310) (lf 10469572636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12470512453668972421186) (lf 122607895642120) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880279) (lf 101164197445640) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 107212584845336) (lf 9002902928456405270596) (lf 720655664502898824)) (node (lf 64325524299827) (lf 123151745187880) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718605853) (lf 14966784036) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 9395994636) (lf 1056887) (lf 1056887))) (node (node (lf 12416393367) (lf 112163272884276) (lf 12416393367) (lf 12416393367)) (node (lf 68723839311931) (lf 131953610063926) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 1827000) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 1044916484659019796) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 101166210711590) (lf 2617368583)) (node (lf 4362346525) (lf 702645109585575960) (lf 4362346525) (lf 4362346525)) (node (lf 1477220814650114056) (lf 7896125303430559924288) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140753663541480) (lf 7231790284410349322248) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887797112474236461060) (lf 3277173) (lf 12617973820) (lf 9887797112474236461060)) (node (lf 102816082649227) (lf 837755297430192156) (lf 102816082649227) (lf 102816082649227)) (node (lf 1613973) (lf 1099000913752653832) (lf 1613973) (lf 1613973)) (node (lf 16712130793) (lf 891787499184635912) (lf 16712130793) (lf 16712130793))) (node (node (lf 14161436819) (lf 918841536836894748) (lf 945864779573641286) (lf 14161436819)) (node (lf 101717107957911) (lf 117653516124200) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 134155384815652) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 81370034765844) (lf 2023615) (lf 2023615))) (node (node (lf 6107389979) (lf 113262784528456) (lf 6107389979) (lf 6107389979)) (node (lf 138551351550138) (lf 136352327729216) (lf 138551351550138) (lf 138551351550138)) (node (lf 66528037642343) (lf 1098983325056270396) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 101167015542820) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 90119) (lf 3162407) (lf 103361341259812) (lf 90119)) (node (lf 51131384569877) (lf 1080987066810892384) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559225) (lf 123159664394326) (lf 12953559225) (lf 12953559225)) (node (lf 7315742795) (lf 1099000917913403462) (lf 7315742795) (lf 7315742795))) (node (node (lf 13745036271621) (lf 3490135) (lf 9003056034351061729318) (lf 13745036271621)) (node (lf 319523) (lf 113259898847256) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 9150566957436944203852) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727597867061) (lf 1098953083654012936) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154239495) (lf 3408255) (lf 115461069832274) (lf 3154239495)) (node (lf 131403384971431) (lf 9298167905236374257692) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711868569) (lf 1004393986301149204) (lf 16711868569) (lf 16711868569)) (node (lf 16980599003) (lf 828743704692031500) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 12483584058) (lf 15570141288) (lf 1677910035)) (node (lf 136351858475160) (lf 1135030259721961512) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990885) (lf 14966669354) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 846777894948012052) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1335435) (lf 3424567) (lf 13556596772) (lf 1335435)) (node (lf 846764701413228692) (lf 9664004112) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 11953832472922519257092) (lf 837769590141796404) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13429788193594314358860) (lf 884831) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 83572548509830) (lf 3490145) (lf 127554758180906) (lf 83572548509830)) (node (lf 56628003282983) (lf 85766739132444) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758922892) (lf 1004379691844468744) (lf 13758922892) (lf 13758922892)) (node (lf 8121147507) (lf 828760197098258440) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143082815497) (lf 89619861930000) (lf 127555966140476) (lf 18143082815497)) (node (lf 32439150206995) (lf 95661001654312) (lf 32439150206995) (lf 32439150206995)) (node (lf 120410684874907) (lf 105013293318164) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419772) (lf 97865930522636) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1253401) (lf 16644333688) (lf 1253401) (lf 1253401)) (node (lf 102816351084699) (lf 13825065012) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 105015306584114) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 6936741474914936373286) (lf 9463472261)) (node (lf 1826977) (lf 123154966773776) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 1135019264605519924) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040714415) (lf 828739306377019400) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 3260781) (lf 882803389674061874) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 119857237147676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698602707) (lf 1004411577682149384) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 7453331357280361742344) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422724115) (lf 963859940656201752) (lf 127556503011396) (lf 3422724115)) (node (lf 33538661720085) (lf 102259413696552) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718491165) (lf 122608834625572) (lf 68725718491165) (lf 68725718491165)) (node (lf 115457138689183988937637950) (lf 945832894810177548) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101715094446217) (lf 131954482479156) (lf 101715094446217) (lf 101715094446217)) (node (lf 35738221977629) (lf 12482838586) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274535) (lf 127556168122472) (lf 7047274535) (lf 7047274535)) (node (lf 3375377) (lf 846767993437601828) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79187223900077411688054791) (lf 3342667) (lf 846767995585265702) (lf 79187223900077411688054791)) (node (lf 6509830169) (lf 83566373699608) (lf 6509830169) (lf 6509830169)) (node (lf 50033081294923) (lf 927853678659469384) (lf 50033081294923) (lf 50033081294923)) (node (lf 7852679219) (lf 666607517815701512) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 3375481) (lf 1098981675520393276) (lf 86321394720901)) (node (lf 1053937981793255562) (lf 981870486714122268) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1761367) (lf 860285394758287372) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 909801897694150664) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29138736029701) (lf 1080953531236483100) (lf 9003056051943247773766) (lf 29138736029701)) (node (lf 100617327796375) (lf 136347495497768) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457348640) (lf 1004406082137194534) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 9445859000902036996286) (lf 6567788569145960087572) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698127515) (lf 131954482479176) (lf 14698127515) (lf 14698127515)) (node (lf 138551351550108) (lf 14362001480) (lf 138551351550108) (lf 138551351550108)) (node (lf 66528037642313) (lf 13153894463) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522841) (lf 11945787428) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 286739) (lf 3162411) (lf 13153894436) (lf 286739)) (node (lf 85837127663781805736280076) (lf 1135030264486920288) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 17248559289) (lf 131956025983066) (lf 17248559289) (lf 17248559289)) (node (lf 16040943787) (lf 122609103372362) (lf 16040943787) (lf 16040943787))) (node (node (lf 40134926082057) (lf 3490139) (lf 882806693443436586) (lf 40134926082057)) (node (lf 1400995) (lf 136349643374616) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 9298140911126400680014) (lf 51132458688525) (lf 51132458688525)) (node (lf 13724918087124272316468) (lf 6936723444023752441864) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 9731956875) (lf 3539327) (lf 1099005864776204392) (lf 9731956875)) (node (lf 12953444497) (lf 12214255656) (lf 12953444497) (lf 12953444497)) (node (lf 16711950489) (lf 1004400583371014164) (lf 16711950489) (lf 16711950489)) (node (lf 16846250203) (lf 666609717912698892) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838659603) (lf 1335368) (lf 1098993765584699474) (lf 5838659603)) (node (lf 33539064487979) (lf 100067235512366) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990887) (lf 122607895986226) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 1098979474081218580) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 753700) (lf 7158066364012550996100)) (node (lf 270363) (lf 918813493921382416) (lf 270363) (lf 270363)) (node (lf 15369609413) (lf 1135007169977434164) (lf 15369609413) (lf 15369609413)) (node (lf 7584211023) (lf 16375513183) (lf 7584211023) (lf 7584211023))) (node (node (lf 2885787659) (lf 3228003) (lf 93465736871978) (lf 2885787659)) (node (lf 88858040197222780681601030) (lf 1080949679992406044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813078204559) (lf 1004384089891045384) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896983) (lf 801715507710803976) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224996691971784712) (lf 963877532305375248) (lf 9002956967253887303740) (lf 1224996691971784712)) (node (lf 133603213631667) (lf 100059182432296) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126021967331868826) (lf 122605479493652) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719037) (lf 101164465750028) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1261021641035644936) (lf 107214061076526) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 7010609527555859234970) (lf 16107044916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7315693605) (lf 1098983324385181746) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 115458653700116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 6936777503711955402790) (lf 13221601413)) (node (lf 1826971) (lf 79169669464080) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 1135030259721961524) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 70926084186217) (lf 8559919828922833928200) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 3375473) (lf 115460666966066) (lf 1155085)) (node (lf 57727112224777) (lf 138548935098396) (lf 57727112224777) (lf 57727112224777)) (node (lf 8929206034056095482002) (lf 945860934235734024) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926621122665) (lf 846751503984590856) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10134659219) (lf 107212853018652) (lf 1044942872938086468) (lf 10134659219)) (node (lf 11363716799950764785684) (lf 927847081589604392) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 105181121531399715726917660) (lf 1826852) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2105567) (lf 1044912086612508684) (lf 2105567) (lf 2105567))) (node (node (lf 10805780617) (lf 1080971125167358006) (lf 10805780617) (lf 10805780617)) (node (lf 11658900736126696767540) (lf 138550948364346) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15638257863) (lf 1004411581171810364) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 91266713174052) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 107763280150566) (lf 13355786375)) (node (lf 10805813401) (lf 963853888912687128) (lf 10805813401) (lf 10805813401)) (node (lf 99739700883462732043010058) (lf 1117004865827602504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7718199347) (lf 747672307484622856) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 3506553) (lf 107764488437828) (lf 702640716170477700)) (node (lf 25841409253391) (lf 1134992876326420508) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134471) (lf 882810539720867852) (lf 14430134471) (lf 14430134471)) (node (lf 17249018089) (lf 127552476479496) (lf 17249018089) (lf 17249018089))) (node (node (lf 10182836929063844724740) (lf 13086654504) (lf 127556905664586) (lf 10182836929063844724740)) (node (lf 7010591510958326464662) (lf 981896874993221672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140752589668512) (lf 12819152934) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067553) (lf 8560036929110215540756) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111115) (lf 1080976071694614604) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 16643981384) (lf 516151) (lf 516151)) (node (lf 108807456308923179341512744) (lf 945863686705791044) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522845) (lf 103366441533476) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 1098986069003108388) (lf 1204357)) (node (lf 103914386186389) (lf 684626311687372816) (lf 103914386186389) (lf 103914386186389)) (node (lf 614467) (lf 136354475212896) (lf 614467) (lf 614467)) (node (lf 1126030764498567338) (lf 14093639762) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 79791760605869319544422404) (lf 3277149) (lf 103365502009386) (lf 79791760605869319544422404)) (node (lf 10773132748219717271556) (lf 8265006119719660945432) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928551661581) (lf 122604673818632) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712114419) (lf 9002758780282980319240) (lf 16712114419) (lf 16712114419))) (node (node (lf 11745222795) (lf 734172510832263184) (lf 8560172059089269456956) (lf 11745222795)) (node (lf 12886327440) (lf 13690830888) (lf 12886327440) (lf 12886327440)) (node (lf 67626206978131) (lf 882810540257738772) (lf 67626206978131) (lf 67626206978131)) (node (lf 2072701) (lf 9395535884) (lf 2072701) (lf 2072701))) (node (node (lf 10268893319) (lf 13825761358) (lf 1099005860212703324) (lf 10268893319)) (node (lf 94905178124558541550665754) (lf 113261375242286) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925315) (lf 1004410480989077554) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 9002857866071852417044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 115454895603748) (lf 2483101701)) (node (lf 221207) (lf 9664102416) (lf 221207) (lf 221207)) (node (lf 1630279) (lf 119852807815220) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 12818677852) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885902347) (lf 3178857) (lf 101167015886898) (lf 2885902347)) (node (lf 100617059360903) (lf 10469408796) (lf 100617059360903) (lf 100617059360903)) (node (lf 1071978770998018190) (lf 1004393985495842824) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16712130803) (lf 891813890416492552) (lf 16712130803) (lf 16712130803))) (node (node (lf 88520417976457) (lf 10939990040) (lf 1044938474891575356) (lf 88520417976457)) (node (lf 1089973376418857106) (lf 112155286732840) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 68725987057755) (lf 105014769303588) (lf 68725987057755) (lf 68725987057755)) (node (lf 140754468946108) (lf 107761535320076) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 101715094462613) (lf 1008913530592428078) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227823600260169882) (lf 12214403126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443580645) (lf 107764958822468) (lf 16443580645) (lf 16443580645)) (node (lf 3457291) (lf 134150351650836) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 882806693175001126) (lf 1006706695)) (node (lf 8191210140627507527822) (lf 8855355968876922372112) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 918839882200711232) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200723048) (lf 6272559592575707807752) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 81000833945388945089052676) (lf 3506545) (lf 134152364916786) (lf 81000833945388945089052676)) (node (lf 58827831894059) (lf 85766739230748) (lf 58827831894059) (lf 58827831894059)) (node (lf 16443400389) (lf 122604674187272) (lf 16443400389) (lf 16443400389)) (node (lf 1693423836756623464) (lf 882780301003620360) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 12013723795) (lf 13087506460) (lf 13288308806) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 1116998268757737512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 778327) (lf 14966030372) (lf 778327) (lf 778327)) (node (lf 2056415) (lf 846758097832935444) (lf 2056415) (lf 2056415))) (node (node (lf 1269787) (lf 981890282822516800) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 117660629778496) (lf 139101174472891) (lf 139101174472891)) (node (lf 16577781959) (lf 1004418178241675324) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 909820588183601188) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 11140825126) (lf 13355901063)) (node (lf 10805780625) (lf 1134990677302902808) (lf 10805780625) (lf 10805780625)) (node (lf 120410282221707) (lf 1135026961187029064) (lf 120410282221707) (lf 120410282221707)) (node (lf 16577880275) (lf 846751500763168776) (lf 16577880275) (lf 16577880275))) (node (node (lf 918820095354028164) (lf 3375485) (lf 1044943977549987910) (lf 918820095354028164)) (node (lf 11142328850567594852366) (lf 8265060165114212745244) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211661586583) (lf 9396019212) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 945830695786921992) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10268876947) (lf 123158389325864) (lf 111057922916426) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 1135019264605519912) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 122606687322150) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 828760197903564820) (lf 8658034753) (lf 8658034753))) (node (node (lf 15944730714125) (lf 981897981551394894) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 119860458373196) (lf 1564855) (lf 1564855)) (node (lf 1117024664621465828) (lf 1098986074036666436) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 12348784676) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3260709) (lf 12616957988) (lf 90117)) (node (lf 51131384602653) (lf 1008926176385433690) (lf 51131384602653) (lf 51131384602653)) (node (lf 11806492703664705601568) (lf 123159127523406) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136355549880548) (lf 1004418178912763974) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 22541129293831) (lf 3359063) (lf 91266713616422) (lf 22541129293831)) (node (lf 15101075617) (lf 105563317338136) (lf 15101075617) (lf 15101075617)) (node (lf 8634058123378647646346) (lf 8265069198701746569292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 9224480056519836713138) (lf 74772964999176) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 3539325) (lf 15570763880) (lf 3154255887)) (node (lf 11745419407) (lf 8265105201110486532124) (lf 11745419407) (lf 11745419407)) (node (lf 1761433) (lf 1098983321835044876) (lf 1761433) (lf 1761433)) (node (lf 8255135803) (lf 9003056017858387312648) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312389) (lf 1597492) (lf 15570108508) (lf 10537312389)) (node (lf 105565532897432) (lf 1135026961187029032) (lf 105565532897432) (lf 105565532897432)) (node (lf 106994141370981130044981282) (lf 1004411579963850794) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 8560090972305744085012) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1335431) (lf 3227955) (lf 1044943972181000228) (lf 1335431)) (node (lf 103914386137229) (lf 7084252365015470014480) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 837765192095268910) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144652) (lf 15570108511) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 684626317392527492) (lf 3408225) (lf 9002920928561263624234) (lf 684626317392527492)) (node (lf 1368103) (lf 10469310492) (lf 1368103) (lf 1368103)) (node (lf 112713499443340) (lf 14966784063) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549861) (lf 8560054936911655288840) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842263877932630150) (lf 107212047810576) (lf 9002920938456868274236) (lf 7600842263877932630150)) (node (lf 16107700368) (lf 16107044904) (lf 16107700368) (lf 16107700368)) (node (lf 104576584825608357357961242) (lf 9932890132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 91268860657676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 15033720928) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 12885426228) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876069) (lf 14966734898) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 108861583835156) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 127550597431332) (lf 2483200005)) (node (lf 1319063) (lf 112159850332176) (lf 1319063) (lf 1319063)) (node (lf 98531217785703672605851654) (lf 981896874993221684) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 5460866824533992112136) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 3178861) (lf 8560136024794692288562) (lf 11476770955)) (node (lf 1035927981531652258) (lf 112160655638556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12470404365078690807826) (lf 1004406080123928584) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880247) (lf 1098979473275912200) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 918823944382414872) (lf 111063828348996) (lf 1204243)) (node (lf 29140480991253) (lf 131948911951912) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057741) (lf 122608163455012) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056879) (lf 127552744914956) (lf 1056879) (lf 1056879))) (node (node (lf 88520954912905) (lf 113262784528436) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064504349) (lf 136351656640566) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449944167) (lf 115461540216914) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 9003056024455457079316) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 1098979475289178150) (lf 4764852231)) (node (lf 6509830173) (lf 7526974227183351070744) (lf 6509830173) (lf 6509830173)) (node (lf 1477237857281687560) (lf 9150503900445091135552) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1990771) (lf 7305577260705321746440) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720907) (lf 3309941) (lf 103366441795644) (lf 86321394720907)) (node (lf 129205167055019) (lf 7527136358968959959068) (lf 129205167055019) (lf 129205167055019)) (node (lf 2007189) (lf 860268902083624972) (lf 2007189) (lf 2007189)) (node (lf 136905775456441) (lf 891787500258377736) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 7748434236364146507923) (lf 981891931620196380) (lf 945864780647383110) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 119852807815208) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 1004396186532397094) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 1044916484390027284) (lf 1958111) (lf 1958111))) (node (node (lf 10537361555) (lf 117660831105096) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730652) (lf 138551351017536) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66527500755017) (lf 1099000917242314812) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424537) (lf 846774590507466788) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3326247) (lf 1098981670956531748) (lf 155655)) (node (lf 51131384569869) (lf 1080987068958376032) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559201) (lf 131955757547606) (lf 12953559201) (lf 12953559201)) (node (lf 7315742763) (lf 13556768842) (lf 7315742763) (lf 7315742763))) (node (node (lf 22541666230281) (lf 3539287) (lf 6936777505910978658346) (lf 22541666230281)) (node (lf 352291) (lf 117657945423896) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 9298140910026889052236) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528306044981) (lf 6272640657369000624136) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5301723143) (lf 3441023) (lf 12348915804) (lf 5301723143)) (node (lf 131403384971407) (lf 9150666010240467468316) (lf 131403384971407) (lf 131403384971407)) (node (lf 2040033) (lf 860280997248581652) (lf 2040033) (lf 2040033)) (node (lf 16980598971) (lf 7231790286609372577804) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691192343) (lf 13087752250) (lf 134155988795496) (lf 3691192343)) (node (lf 1116998273120780440) (lf 1135039055815114792) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876163) (lf 105014769713194) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 12349243412) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1597579) (lf 3506487) (lf 111056849027108) (lf 1597579)) (node (lf 846764701413228684) (lf 79168327188496) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97926681079912863791333380) (lf 864791188308672564) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1957999) (lf 1826924) (lf 1957999) (lf 1957999))) (node (node (lf 83572548509828) (lf 3514795) (lf 11409391658) (lf 83572548509828)) (node (lf 56627600613383) (lf 963856087935942684) (lf 56627600613383) (lf 56627600613383)) (node (lf 12322920488879339945998) (lf 666607515869544456) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147495) (lf 7453286321284087955464) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035172900632860393480) (lf 107212047974416) (lf 12617351228) (lf 10035172900632860393480)) (node (lf 63225878454323) (lf 95662343831592) (lf 63225878454323) (lf 63225878454323)) (node (lf 138003407790235) (lf 122605479362580) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672658288700) (lf 846777894411141132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 13745439023113) (lf 16644595832) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001260109995) (lf 14362001460) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 1044940128856637490) (lf 7047258149) (lf 7047258149)) (node (lf 3408135) (lf 111060607123476) (lf 3408135) (lf 3408135)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 93469628776486) (lf 10000343173)) (node (lf 1269911) (lf 131951059927056) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 1008919572671742004) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855513644349823500462) (lf 7231754255613330292744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 3309933) (lf 9002893911361545863218) (lf 11476885643)) (node (lf 22542605918217) (lf 123155772080156) (lf 22542605918217) (lf 22542605918217)) (node (lf 16309248211) (lf 12818907144) (lf 16309248211) (lf 16309248211)) (node (lf 9150697582724241866934) (lf 103363220307976) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570207763) (lf 963877532842246168) (lf 13154222148) (lf 5570207763)) (node (lf 64325524299813) (lf 918836583665713192) (lf 64325524299813) (lf 64325524299813)) (node (lf 12839492374438441861196) (lf 122609103093796) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2105595) (lf 1044912086343974924) (lf 2105595) (lf 2105595))) (node (node (lf 10268876937) (lf 107214598111286) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311925) (lf 112162668904506) (lf 68723839311925) (lf 68723839311925)) (node (lf 6912794663) (lf 14966784108) (lf 6912794663) (lf 6912794663)) (node (lf 3408145) (lf 891803990382395428) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 8560136018197622521894) (lf 9597689991)) (node (lf 4362346513) (lf 864774695634141208) (lf 4362346513) (lf 4362346513)) (node (lf 58829979623499) (lf 981896874993221704) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986896979) (lf 8559955857719852957704) (lf 7986896979) (lf 7986896979))) (node (node (lf 112709673787525) (lf 3408249) (lf 891820490707484740) (lf 112709673787525)) (node (lf 1053944578863022218) (lf 1008892084880998428) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 47834326425623) (lf 1004400582834143244) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114409) (lf 9002920909869565952008) (lf 16712114409) (lf 16712114409))) (node (node (lf 83417800140907063963435012) (lf 1135014318951071772) (lf 1098987168515063878) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 138546787188776) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695200) (lf 1004410480183771174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 6936723450620822208532) (lf 2105473) (lf 2105473))) (node (node (lf 12550627475) (lf 927853684363739212) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 14630469704) (lf 1564735) (lf 1564735)) (node (lf 66528037642281) (lf 13154902084) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 1044932977064558628) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 107758314094628) (lf 77978150488493595035746308)) (node (lf 85837127663780156267462668) (lf 1117024662070427760) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9445602264933595545760) (lf 136354072559706) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187))) (node (node (lf 79790579942186610048679940) (lf 3539291) (lf 12349423658) (lf 79790579942186610048679940)) (node (lf 1466531) (lf 138548666662936) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 9298140915524447191126) (lf 59928551710733) (lf 59928551710733)) (node (lf 13724936101522781798452) (lf 91268592222216) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956871) (lf 1335363) (lf 134152767570028) (lf 9731956871)) (node (lf 16174817455) (lf 12482723880) (lf 16174817455) (lf 16174817455)) (node (lf 136354475983000) (lf 105015709696020) (lf 136354475983000) (lf 136354475983000)) (node (lf 16846250171) (lf 747674506507878412) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659591) (lf 1597512) (lf 1044950569519480914) (lf 5838659591)) (node (lf 33539064422427) (lf 105564793733166) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892547) (lf 860290894866645042) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 103364025614356) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1089541) (lf 3506491) (lf 15570108452) (lf 1089541)) (node (lf 270359) (lf 963849490866176016) (lf 270359) (lf 270359)) (node (lf 13758931077) (lf 102259413696564) (lf 13758931077) (lf 13758931077)) (node (lf 7584210991) (lf 16376389748) (lf 7584210991) (lf 7584210991))) (node (node (lf 5033271307) (lf 3260771) (lf 846777896961278002) (lf 5033271307)) (node (lf 88859811084653856798556166) (lf 1116978477548240924) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1071978770998051014) (lf 74771018842120) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986896951) (lf 9002812823478508863496) (lf 7986896951) (lf 7986896951))) (node (node (lf 1224996691971768328) (lf 1008895936393117712) (lf 1044938474623041596) (lf 1224996691971768328)) (node (lf 837769598262853778) (lf 102258474123304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1126021967331803290) (lf 1098983322371915796) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468946164) (lf 1044936278015803404) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1261025489527685128) (lf 878304193596047406) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9224227824150620029098) (lf 16643981364) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852564549) (lf 1099000916571226162) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 9932865556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 97867675353126) (lf 13221666949)) (node (lf 1237135) (lf 918813493921480720) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 918834384642572342) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13577380161132323242088) (lf 630578721870413832) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42333143932939) (lf 3441009) (lf 11946131506) (lf 42333143932939)) (node (lf 1333122667058085896) (lf 7527055294175667142684) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1728709) (lf 1004418174752014344) (lf 1728709) (lf 1728709)) (node (lf 13872528070710259515496) (lf 9002857859474782650376) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10403094675) (lf 10469269532) (lf 9003056050843736145988) (lf 10403094675)) (node (lf 1499191) (lf 963875879145439272) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 115461539381284) (lf 1826911) (lf 1826911)) (node (lf 2105535) (lf 1098955282677858316) (lf 2105535) (lf 2105535))) (node (node (lf 12416458905) (lf 927843788759089210) (lf 12416458905) (lf 12416458905)) (node (lf 11658900734477227950108) (lf 12885491776) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15638257831) (lf 12617244732) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 1098969576328445988) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 108862791794726) (lf 11208351879)) (node (lf 10805813393) (lf 981868287690604568) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 1135019264605519944) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577896691) (lf 765686706262540296) (lf 16577896691) (lf 16577896691))) (node (node (lf 7526974222789667537028) (lf 3539321) (lf 1098986073566904388) (lf 7526974222789667537028)) (node (lf 61026049810471) (lf 7600977378459460927516) (lf 61026049810471) (lf 61026049810471)) (node (lf 16577650887) (lf 1004410478438940684) (lf 16577650887) (lf 16577650887)) (node (lf 141303956185273) (lf 9127690248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10182836931262867980292) (lf 10939334696) (lf 13556875338) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 1008918473160097832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 11140849702) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 6936741465019331723284) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 1117004870861127756) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 16912449608) (lf 516143) (lf 516143)) (node (lf 108807751456828358694338600) (lf 1004418178778546244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359007) (lf 107764488110116) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3440943) (lf 909835981346619428) (lf 1335429)) (node (lf 103914386186381) (lf 7084234350616960499728) (lf 103914386186381) (lf 103914386186381)) (node (lf 680003) (lf 138553498501216) (lf 680003) (lf 680003)) (node (lf 68726792478797) (lf 14966997074) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79791760605869320014209028) (lf 3293533) (lf 8560136020396645777450) (lf 79791760605869320014209028)) (node (lf 10773348927599102173218) (lf 918817891968155672) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 59929625468941) (lf 105012488036360) (lf 59929625468941) (lf 59929625468941)) (node (lf 16980549875) (lf 828755799051681800) (lf 16980549875) (lf 16980549875))) (node (node (lf 13892706443) (lf 89619861667856) (lf 108864268189756) (lf 13892706443)) (node (lf 16107700398) (lf 13825065000) (lf 16107700398) (lf 16107700398)) (node (lf 51133398278171) (lf 1004410478975811604) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732084845) (lf 76971988254732) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282175639) (lf 14362632278) (lf 134148204101724) (lf 12282175639)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925283) (lf 1004411580500721714) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 107762072190996) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3375425) (lf 115455969345572) (lf 4630585349)) (node (lf 221199) (lf 100065222246416) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 131948912115764) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175194343) (lf 134153237332060) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 3211625) (lf 1044936280565940274) (lf 5033517067)) (node (lf 127005875364007) (lf 100066027552796) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 1004396184519131144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 12349145096) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 13087473688) (lf 1098981670956924988) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 113254932578344) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332555816989) (lf 122606955348004) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105000128700) (lf 108861046964236) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 10268893333) (lf 107214866432052) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 112162400469046) (lf 1548349) (lf 1548349)) (node (lf 15638241477) (lf 122608835559494) (lf 15638241477) (lf 15638241477)) (node (lf 3178765) (lf 945837291782946836) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 12349390886) (lf 1543577607)) (node (lf 1318945) (lf 702645107438092312) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 1080969471201968192) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657395039200706664) (lf 6567707497755597504520) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887797105876965343236) (lf 3539313) (lf 945853785531105330) (lf 9887797105876965343236)) (node (lf 10994736881380318601250) (lf 918820090991247388) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14161584277) (lf 1098953083654234120) (lf 14161584277) (lf 14161584277)) (node (lf 1693423836756607080) (lf 9002893888271801679880) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 14161207443) (lf 107212853116956) (lf 127556637229126) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 1135012667535654952) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 778319) (lf 12818677796) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 882786895388770324) (lf 2056383) (lf 2056383))) (node (node (lf 3959660571) (lf 1008911880586788928) (lf 3959660571) (lf 3959660571)) (node (lf 139100906021021) (lf 119859653066816) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577781927) (lf 103360267542588) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 11408850980) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 127554489745446) (lf 13356032135)) (node (lf 12953329817) (lf 95667712540696) (lf 12953329817) (lf 12953329817)) (node (lf 129207314800843) (lf 1080987063388209224) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880243) (lf 882780298319003656) (lf 16577880243) (lf 16577880243))) (node (node (lf 918820095555379332) (lf 3391869) (lf 1098987173078532166) (lf 918820095555379332)) (node (lf 11142328850567594819598) (lf 8855355975473992138780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 14966423564) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 1044909887320719368) (lf 2056315) (lf 2056315))) (node (node (lf 10537312403) (lf 136352529055784) (lf 14093615186) (lf 10537312403)) (node (lf 106115288719513) (lf 1080981565829988392) (lf 106115288719513) (lf 106115288719513)) (node (lf 942183) (lf 122606687453222) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 6936777493816350752788) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129237069845) (lf 1008919579315667022) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564847) (lf 123158993305676) (lf 1564847) (lf 1564847)) (node (lf 1117024664621465828) (lf 1099000917779185732) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522847) (lf 127555697704996) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 103360267517988) (lf 155653)) (node (lf 33537050976269) (lf 1080983768276009050) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705601568) (lf 136353267253326) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925227) (lf 122608834805830) (lf 1925227) (lf 1925227))) (node (node (lf 22541666164743) (lf 3424599) (lf 1098969576328888358) (lf 22541666164743)) (node (lf 8265006124671490523280) (lf 10201137176) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 8634058124478159274122) (lf 8043744298613848326220) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 1044909887320260616) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 3359103) (lf 1507436) (lf 5301739535)) (node (lf 16040452263) (lf 8265123215508996046876) (lf 16040452263) (lf 16040452263)) (node (lf 16711950551) (lf 122605478903828) (lf 16711950551) (lf 16711950551)) (node (lf 16980599027) (lf 1098953083654602760) (lf 16980599027) (lf 16980599027))) (node (node (lf 702645114753925252) (lf 12215148598) (lf 884828) (lf 702645114753925252)) (node (lf 136352328261814) (lf 1080987063388209192) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892581) (lf 12819185706) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 801722104780570644) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597575) (lf 3391797) (lf 108858899480612) (lf 1597575)) (node (lf 6936696433977169445004) (lf 702640711539064848) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 95662343880750) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408012) (lf 15571083368) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 79174032212100) (lf 3440993) (lf 115460130095146) (lf 79174032212100)) (node (lf 30239724216359) (lf 85765396955164) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758972044) (lf 107764958093380) (lf 13758972044) (lf 13758972044)) (node (lf 1135043461982863588) (lf 765686710691774472) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187857) (lf 837759150552727568) (lf 115461338054716) (lf 1187857)) (node (lf 1466419) (lf 16643981352) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 14966489108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 8560036924712169029644) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 15033983072) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 589876) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315726437) (lf 945860937054306354) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 891794096254402580) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 1099005860212703268) (lf 4630683653)) (node (lf 1319055) (lf 117657408552976) (lf 1319055) (lf 1319055)) (node (lf 98531217821732469624815622) (lf 1008918473160097844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911055) (lf 630578717038575624) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3195245) (lf 9002857882564526833714) (lf 13624254603)) (node (lf 1035923583015338118) (lf 113260167282716) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12470512451469747699730) (lf 882810539452432392) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 7231970428395444469768) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 918841536568459288) (lf 115461874925636) (lf 1543675923)) (node (lf 64324987412517) (lf 138546787024936) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332555702301) (lf 122608700391460) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 9396125708) (lf 1007735) (lf 1007735))) (node (node (lf 101715631349909) (lf 119859854393396) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570860085) (lf 138550679928886) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986815079) (lf 122609640865874) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 765703198936973348) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764917767) (lf 3260747) (lf 7453331373773036159014) (lf 4764917767)) (node (lf 2214797329) (lf 8264843990133075312664) (lf 2214797329) (lf 2214797329)) (node (lf 1477237857281671176) (lf 9298167925027583557696) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 8255348851) (lf 7453151213295266594824) (lf 8255348851) (lf 8255348851))) (node (node (lf 112709673787531) (lf 3342709) (lf 1044938479991849020) (lf 112709673787531)) (node (lf 837765199679471754) (lf 8265006121918684200988) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16443285653) (lf 122604942032908) (lf 16443285653) (lf 16443285653)) (node (lf 16712130745) (lf 9002902895471056437256) (lf 16712130745) (lf 16712130745))) (node (node (lf 1220629) (lf 1008895937198424092) (lf 1098987168514932806) (lf 1220629)) (node (lf 101717107859607) (lf 123151745351720) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843297) (lf 1004400584578973734) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 81371108507668) (lf 1958079) (lf 1958079))) (node (node (lf 10537361547) (lf 119859854393416) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 13690830920) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 66527500754985) (lf 1004411581708681284) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473689) (lf 882803388063301668) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 155659) (lf 3424553) (lf 891820483057057828) (lf 155659)) (node (lf 85835946946058649289785356) (lf 1117015865977405536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 17248559293) (lf 138552827412566) (lf 17248559293) (lf 17248559293)) (node (lf 7181262891) (lf 14966931530) (lf 7181262891) (lf 7181262891))) (node (node (lf 40133852274697) (lf 3359067) (lf 97867943788586) (lf 40133852274697)) (node (lf 417827) (lf 123155503644696) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 9298167931624653324364) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 6567788562548890320904) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5301985295) (lf 3473791) (lf 134152767570012) (lf 5301985295)) (node (lf 131403384938639) (lf 11677319208) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843353) (lf 1004396185324437524) (lf 1843353) (lf 1843353)) (node (lf 16846315739) (lf 81373255860236) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 12886237248) (lf 16375513196) (lf 5838675991)) (node (lf 136352328261784) (lf 1135043453861691432) (lf 136352328261784) (lf 136352328261784)) (node (lf 1876131) (lf 1098983323848310826) (lf 1876131) (lf 1876131)) (node (lf 17249018049) (lf 101165002620948) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335443) (lf 3359035) (lf 111057922768932) (lf 1335443)) (node (lf 846763051944411276) (lf 864770297587630096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940559313576148996) (lf 100060390408244) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211051) (lf 16375513151) (lf 7584211051) (lf 7584211051))) (node (node (lf 1138699) (lf 3539297) (lf 134151828045866) (lf 1138699)) (node (lf 56628540203047) (lf 981870486713860124) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339913230) (lf 860268901815189512) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147479) (lf 97865662087176) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224988445433233416) (lf 927831143100301328) (lf 134153036005436) (lf 1224988445433233416)) (node (lf 92487031301390908245950482) (lf 918829986595848232) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1126021967331868874) (lf 1044940126843371540) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 114852675792889672121417788) (lf 882806691430170636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 18143619751945) (lf 16912769148) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260109979) (lf 14630469684) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 105015306715186) (lf 7852630117) (lf 7852630117)) (node (lf 3457287) (lf 909808494763917332) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 8560054953404329705510) (lf 13221568645)) (node (lf 1269903) (lf 136349106503696) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 1008926169741606964) (lf 127007486173319) (lf 127007486173319)) (node (lf 1974385) (lf 76974940848136) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 3342701) (lf 108863597101106) (lf 13624369291)) (node (lf 57727112241189) (lf 131951865233436) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698569875) (lf 9127583752) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 846751502910849032) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 981891931351760920) (lf 134153572876356) (lf 5570256915)) (node (lf 64325524299797) (lf 105557948629032) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839366271999406604316) (lf 1564708) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105591) (lf 76973062455308) (lf 2105591) (lf 2105591))) (node (node (lf 12416393365) (lf 981891933365026870) (lf 12416393365) (lf 12416393365)) (node (lf 68723839311901) (lf 123157785346106) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040927463) (lf 134152767569983) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 11140382756) (lf 3440913) (lf 3440913)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 846767996659007526) (lf 10134560903)) (node (lf 6509830161) (lf 83567715876888) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 1008918473160097864) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 666607518889443336) (lf 8255332435) (lf 8255332435))) (node (node (lf 112710479126669) (lf 3424633) (lf 13154844740) (lf 112710479126669)) (node (lf 8633913991695749628042) (lf 1080949679992668188) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12618104422856248672278) (lf 122607895674892) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641238713) (lf 115457848393736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10182728842672787832836) (lf 1335336) (lf 115462277578826) (lf 10182728842672787832836)) (node (lf 135801968418967) (lf 927853678659469352) (lf 135801968418967) (lf 135801968418967)) (node (lf 12987084341976450695200) (lf 1004411579695415334) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 91269397528596) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 963882483530252364) (lf 14698111123) (lf 14698111123)) (node (lf 532543) (lf 15033172040) (lf 532543) (lf 532543)) (node (lf 62129453998121) (lf 13154115652) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440925) (lf 97863783039012) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 1044942872669356068) (lf 1106053)) (node (lf 85837127663781805736230924) (lf 5756068777307456864272) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 565315) (lf 138553095848026) (lf 565315) (lf 565315)) (node (lf 16846250155) (lf 14093533247) (lf 16846250155) (lf 16846250155))) (node (node (lf 79791760533807327459983364) (lf 3178845) (lf 1044936280029069354) (lf 79791760533807327459983364)) (node (lf 29139809902597) (lf 83567715975192) (lf 29139809902597) (lf 29139809902597)) (node (lf 59929625468997) (lf 9298167939321234718810) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724936103172250566708) (lf 747672311108517896) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 11745239183) (lf 734170311808974864) (lf 7305793462074738245692) (lf 11745239183)) (node (lf 16174669969) (lf 12885426216) (lf 16174669969) (lf 16174669969)) (node (lf 1794139) (lf 860290892853379092) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 101164465291276) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838921751) (lf 13691543628) (lf 1098993765584830546) (lf 5838921751)) (node (lf 32439015923739) (lf 11677532206) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 1004406082942500914) (lf 1892515) (lf 1892515)) (node (lf 9482761497348356702400) (lf 846758099980615700) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 872488965) (lf 3244349) (lf 884772) (lf 872488965)) (node (lf 270351) (lf 1008885487810969616) (lf 270351) (lf 270351)) (node (lf 15369543813) (lf 112155286896692) (lf 15369543813) (lf 15369543813)) (node (lf 7449927727) (lf 122609640243282) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885804043) (lf 3309923) (lf 882806693980307506) (lf 2885804043)) (node (lf 88859811120682653817520134) (lf 1134992876326158364) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999912930287337614) (lf 74773166325768) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986798679) (lf 846777894142705672) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731956877) (lf 1080971122617221136) (lf 103361341521980) (lf 9731956877)) (node (lf 1089973376620322978) (lf 105557411659816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9224371956382669815962) (lf 1099000914557960212) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1153060609606975676) (lf 1098979473544347660) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1261025489527668744) (lf 107214061240366) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 9224227824150620029082) (lf 16912449588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564517) (lf 105015978426428) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 127553281785876) (lf 3293449) (lf 3293449)))) (node (node (node (lf 882786900221427845) (lf 3162439) (lf 9002812839971183280166) (lf 882786900221427845)) (node (lf 1826967) (lf 1134986279256490000) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 918836583665827898) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657386792662171752) (lf 666607514057605128) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42333143965709) (lf 3457393) (lf 127555295051826) (lf 42333143965709)) (node (lf 1333122667058069512) (lf 819740897712701468) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 2007251) (lf 74772965220360) (lf 2007251) (lf 2007251)) (node (lf 1693423836756623476) (lf 7305793433487435923464) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12013707411) (lf 10940022812) (lf 111063962566726) (lf 12013707411)) (node (lf 30239992635415) (lf 981890277923356712) (lf 30239992635415) (lf 30239992635415)) (node (lf 794719) (lf 122609640030244) (lf 794719) (lf 794719)) (node (lf 2056439) (lf 801722100888141844) (lf 2056439) (lf 2056439))) (node (node (lf 12416393353) (lf 927848738104918074) (lf 12416393353) (lf 12416393353)) (node (lf 11658900736126696718364) (lf 112163071557696) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16040911047) (lf 14966816828) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 846770192460890148) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 111061815083046) (lf 13355835527)) (node (lf 12953329821) (lf 1080947480969150488) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233316286277107722) (lf 1008926169741606984) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846332147) (lf 801715503818375176) (lf 16846332147) (lf 16846332147))) (node (node (lf 918813498284261508) (lf 3187075) (lf 13289062470) (lf 918813498284261508)) (node (lf 61026049777679) (lf 7896125283639350624284) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430036119) (lf 1004411577950584844) (lf 14430036119) (lf 14430036119)) (node (lf 17249018041) (lf 134149546344456) (lf 17249018041) (lf 17249018041))) (node (node (lf 10182836931263069331460) (lf 112161125400616) (lf 134153975529546) (lf 10182836931263069331460)) (node (lf 9076653869361651925142) (lf 1080976068271767592) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 14966636582) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 7305676346494193844244) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 1135019264605519907) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 113263388508236) (lf 1581247) (lf 1581247)) (node (lf 136905372803303) (lf 107764958199876) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 111063023042596) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 13288128548) (lf 1597573)) (node (lf 88521223348365) (lf 7526956208386795044880) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 136355548954736) (lf 1614019) (lf 1614019)) (node (lf 68727060930637) (lf 753727) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 84122371432583) (lf 3342685) (lf 9002857878166480322602) (lf 84122371432583)) (node (lf 10773348921001831055364) (lf 8043699234030272217112) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713566560397) (lf 105012756471820) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104933028069) (lf 7453250292487068925960) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 10939924496) (lf 8560181066288524214332) (lf 11745222791)) (node (lf 16107552912) (lf 14362001448) (lf 16107552912) (lf 16107552912)) (node (lf 67626072694859) (lf 1004411578487455764) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558125) (lf 1044912086343516172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159251) (lf 14362894422) (lf 1099005860212736104) (lf 12282159251)) (node (lf 103916399648939) (lf 138550143057966) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990851) (lf 1004413779524010034) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 882786898073387028) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 127550328897572) (lf 1409392645)) (node (lf 188431) (lf 102264245534736) (lf 188431) (lf 188431)) (node (lf 56630687899719) (lf 138546787188788) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175194319) (lf 134155384815708) (lf 16175194319) (lf 16175194319))) (node (node (lf 80396297311661228071944203) (lf 3228009) (lf 1098979476094484530) (lf 80396297311661228071944203)) (node (lf 127005338427527) (lf 102265050841116) (lf 127005338427527) (lf 127005338427527)) (node (lf 1728595) (lf 1004400582565707784) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 101164197314568) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805715085) (lf 107212584681496) (lf 108864805060676) (lf 10805715085)) (node (lf 33538661834789) (lf 117653515960360) (lf 33538661834789) (lf 33538661834789)) (node (lf 68725718605901) (lf 122607492284452) (lf 68725718605901) (lf 68725718605901)) (node (lf 140754468896956) (lf 111060070252556) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 101715094462601) (lf 105564055535668) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738222026805) (lf 117659958689846) (lf 35738222026805) (lf 35738222026805)) (node (lf 16443547845) (lf 1564856) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 945837292856688660) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 101166210580518) (lf 2617319431)) (node (lf 2214830105) (lf 85772107743256) (lf 2214830105) (lf 2214830105)) (node (lf 57729259986953) (lf 1116998268757803072) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194345) (lf 828743704423596040) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797112474236461066) (lf 3178869) (lf 9003056040948131495986) (lf 9887797112474236461066)) (node (lf 10994736874783047434250) (lf 981870486713958428) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16443400341) (lf 1098983321566609416) (lf 16443400341) (lf 16443400341)) (node (lf 136905775554793) (lf 7453376393276635529224) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 864780749122306076) (lf 13288439878) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 112155286896680) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1843423) (lf 14966161444) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 891794094777729044) (lf 2023663) (lf 2023663))) (node (node (lf 6107144219) (lf 1080969474624847936) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472861) (lf 123158187999296) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 105015977672764) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 93464662720548) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7305658333200028598407) (lf 3277139) (lf 11140956198) (lf 7305658333200028598407)) (node (lf 15100813465) (lf 10200973336) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478226456770) (lf 1117015860944044104) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315731) (lf 891787497707962376) (lf 16846315731) (lf 16846315731))) (node (node (lf 1171471) (lf 3416479) (lf 13557497930) (lf 1171471)) (node (lf 11745452199) (lf 9150503880653881835548) (lf 11745452199) (lf 11745452199)) (node (lf 9076798001593970114710) (lf 945860934504169484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 74774039199752) (lf 8389615731) (lf 8389615731))) (node (node (lf 86321931657349) (lf 138551552344104) (lf 127557442535506) (lf 86321931657349)) (node (lf 136902151184567) (lf 1135024762163740712) (lf 136902151184567) (lf 136902151184567)) (node (lf 843843) (lf 1099000915765919782) (lf 843843) (lf 843843)) (node (lf 8657969217) (lf 7231925398996240449556) (lf 8657969217) (lf 8657969217))) (node (node (lf 18143888187405) (lf 981902379597906006) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 131955086458956) (lf 1581121) (lf 1581121)) (node (lf 131957033582820) (lf 1004413780866187334) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178789) (lf 12348915748) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 1044938474622779428) (lf 286725)) (node (lf 51129237020685) (lf 1135026965952036954) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441222253865320480) (lf 138552290541646) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7449976939) (lf 122608834936902) (lf 7449976939) (lf 7449976939))) (node (node (lf 40133852209159) (lf 3473751) (lf 1044926380263669798) (lf 40133852209159)) (node (lf 303139) (lf 112160387203096) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 8265123241897275113548) (lf 1679437) (lf 1679437)) (node (lf 68727597867123) (lf 74774038741000) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5301723147) (lf 3383707) (lf 16376070260) (lf 5301723147)) (node (lf 16040452239) (lf 9298140883638609985564) (lf 16040452239) (lf 16040452239)) (node (lf 15101255833) (lf 747678908379611156) (lf 15101255833) (lf 15101255833)) (node (lf 16980599019) (lf 666609713080860684) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 13087719478) (lf 16375513180) (lf 1237015)) (node (lf 1116998273120780440) (lf 1117015860944044072) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1925349) (lf 11409285162) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 9002812830075578630164) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1098987168514752548) (lf 1204363)) (node (lf 720662262378037388) (lf 7526974222785304559632) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953940561512800755778) (lf 918829986595897390) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13429788191944845590604) (lf 884799) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 83572078723204) (lf 3473761) (lf 11409260586) (lf 83572078723204)) (node (lf 25841275035655) (lf 864776894657396764) (lf 25841275035655) (lf 25841275035655)) (node (lf 112713499443340) (lf 122608834625599) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023543) (lf 9002776794681489833992) (lf 2023543) (lf 2023543))) (node (node (lf 9346855575561) (lf 864780748316999696) (lf 12617220156) (lf 9346855575561)) (node (lf 32439284441139) (lf 16912449576) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003407855819) (lf 1004418175557320724) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 828760197366693900) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7896026202252887867526) (lf 16107462768) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138001394393243) (lf 13690830900) (lf 138001394393243) (lf 138001394393243)) (node (lf 7852597349) (lf 1004418177570586674) (lf 7852597349) (lf 7852597349)) (node (lf 3326211) (lf 891794097328144404) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 134148204101668) (lf 4630814725)) (node (lf 1564833) (lf 119856431841296) (lf 1564833) (lf 1564833)) (node (lf 98531217821735768159698950) (lf 1080976068271767604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 6124949611188743929864) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3244397) (lf 107764085456946) (lf 11476787339)) (node (lf 1035927981061849222) (lf 117658213859356) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470512453668770955282) (lf 1004410478170505224) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 7305757404690416893960) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 927848735823216664) (lf 13154091076) (lf 1812111379)) (node (lf 64324987412501) (lf 918834384642424872) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 108864469516324) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 134149814779916) (lf 974959) (lf 974959))) (node (node (lf 10805780629) (lf 123158389325876) (lf 10805780629) (lf 10805780629)) (node (lf 68723570860061) (lf 105565599039546) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047274567) (lf 12819300444) (lf 7047274567) (lf 7047274567)) (node (lf 3162383) (lf 801731996492808228) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 103365233573926) (lf 4765048839)) (node (lf 4362346521) (lf 10200875032) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 9150666030031676768320) (lf 1663051) (lf 1663051)) (node (lf 7852679251) (lf 81372987424776) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093899) (lf 3252619) (lf 103366441926716) (lf 112710479093899)) (node (lf 1053944579064422562) (lf 918820090991411228) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 134154513055892) (lf 1004393985764278284) (lf 134154513055892) (lf 134154513055892)) (node (lf 141303956283625) (lf 111059801817096) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 29139004497941) (lf 1008913529384468508) (lf 1044943972449714246) (lf 29139004497941)) (node (lf 135802102669479) (lf 131948912115752) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337444088922204) (lf 122607895887910) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1827007) (lf 1098959680723779604) (lf 1827007) (lf 1827007))) (node (node (lf 12550643867) (lf 123158389325896) (lf 12550643867) (lf 12550643867)) (node (lf 138551150198940) (lf 13825065032) (lf 138551150198940) (lf 138551150198940)) (node (lf 57731273269289) (lf 1004413780731969604) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490073) (lf 891810587452260388) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548875) (lf 3506473) (lf 909834881834975268) (lf 548875)) (node (lf 85837127663781805736280084) (lf 1135030262339436640) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526433) (lf 123159932829786) (lf 12953526433) (lf 12953526433)) (node (lf 16040943819) (lf 1004418179181199434) (lf 16040943819) (lf 16040943819))) (node (node (lf 40134926016521) (lf 3391835) (lf 846777896424407082) (lf 40134926016521)) (node (lf 1368227) (lf 131951596797976) (lf 1368227) (lf 1368227)) (node (lf 59929625469003) (lf 9150666036628746534988) (lf 59929625469003) (lf 59929625469003)) (node (lf 13724936103172250681396) (lf 828753600028393480) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 127555697737832) (lf 81605370723237347941498886)) (node (lf 8781505959233624260750) (lf 426024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2039961) (lf 860285395295158292) (lf 2039961) (lf 2039961)) (node (lf 16846315707) (lf 666609716838957068) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175955) (lf 13087801408) (lf 115455969427538) (lf 3691175955)) (node (lf 1531963) (lf 11677368366) (lf 1531963) (lf 1531963)) (node (lf 1925351) (lf 105015709941810) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 1044936278552674324) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1597587) (lf 3391803) (lf 14093533220) (lf 1597587)) (node (lf 846764701413179532) (lf 79169669365776) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11953940561512599404548) (lf 918834384642424884) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211047) (lf 16376127604) (lf 7584211047) (lf 7584211047))) (node (node (lf 1006739467) (lf 3162467) (lf 945849386410852394) (lf 1006739467)) (node (lf 56628003266567) (lf 1008892084880736284) (lf 56628003266567) (lf 56628003266567)) (node (lf 131405532717255) (lf 666607518017028104) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 801715506637062152) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 927848735286345744) (lf 945859283089244220) (lf 1224996691971784716)) (node (lf 92487031319405306755432466) (lf 1135002771930857512) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999919527894007962) (lf 105013293449236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067245757) (lf 12349177868) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1261025489527685140) (lf 16913031292) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 138001260044443) (lf 15033172020) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 122607492759602) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 909808495837659156) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 828760199111524390) (lf 10000375941)) (node (lf 1564827) (lf 138548129792016) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 1135026961187029044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129856946281) (lf 630578720796672008) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624500363) (lf 3285391) (lf 9002902918560800620594) (lf 13624500363)) (node (lf 57727112241161) (lf 136349911810076) (lf 57727112241161) (lf 57727112241161)) (node (lf 133605092909203) (lf 14966390792) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528440393833) (lf 8560136001704948105224) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570453523) (lf 1080971123154092056) (lf 1098986069003305028) (lf 5570453523)) (node (lf 64324987297813) (lf 918839882200645672) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839492374438441861148) (lf 778276) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105583) (lf 1098955282677727244) (lf 2105583) (lf 2105583))) (node (node (lf 101715631349897) (lf 1008913531129298998) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570810909) (lf 131953878499386) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 1004410481660166204) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 91265639432228) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 9002857875967457067046) (lf 11208302727)) (node (lf 6510092321) (lf 918817891967893528) (lf 6510092321) (lf 6510092321)) (node (lf 58829174300683) (lf 1080976068271767624) (lf 58829174300683) (lf 58829174300683)) (node (lf 8255332403) (lf 9002677715489687502856) (lf 8255332403) (lf 8255332403))) (node (node (lf 112710479093893) (lf 3449251) (lf 1044942878038360132) (lf 112710479093893)) (node (lf 1433647) (lf 1116978477548503068) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 860290892316508172) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712114361) (lf 9127559176) (lf 16712114361) (lf 16712114361))) (node (node (lf 10182836931263069331474) (lf 10939170856) (lf 13556744266) (lf 10182836931263069331474)) (node (lf 135801968320663) (lf 963882476215304232) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585337444088922144) (lf 1004413778718703654) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067569) (lf 747678908178284564) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1008918479804039244) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 16107044936) (lf 516155) (lf 516155)) (node (lf 66527500509225) (lf 14966882372) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 1098976173398310948) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138821) (lf 3326251) (lf 107759387836452) (lf 1138821)) (node (lf 86322065875085) (lf 83572547584016) (lf 86322065875085) (lf 86322065875085)) (node (lf 581699) (lf 131956428636256) (lf 581699) (lf 581699)) (node (lf 15772246187) (lf 14094426194) (lf 15772246187) (lf 15772246187))) (node (node (lf 79791760605864921497911300) (lf 3244381) (lf 1098979475557613610) (lf 79791760605864921497911300)) (node (lf 55528894308389) (lf 918817891967991832) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132458639373) (lf 9150666047623862812768) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028083) (lf 747672312182259720) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892722831) (lf 878285499884830736) (lf 107764756545596) (lf 13892722831)) (node (lf 16174817425) (lf 589864) (lf 16174817425) (lf 16174817425)) (node (lf 51133398278219) (lf 1004406080929234964) (lf 51133398278219) (lf 51133398278219)) (node (lf 9298289549712696230074) (lf 882782497342259212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10268893331) (lf 13691805772) (lf 127550597431388) (lf 10268893331)) (node (lf 67623924949035) (lf 112161863598126) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 8560136008302017871892) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3277117) (lf 16375513124) (lf 1409359877)) (node (lf 516129) (lf 1134986279256391696) (lf 516129) (lf 516129)) (node (lf 1026932878448541828) (lf 117653516124212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449731119) (lf 1098993770618060882) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033287691) (lf 3342691) (lf 12349489202) (lf 5033287691)) (node (lf 88859811120685952352403462) (lf 95667980976156) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1071978770998050958) (lf 122604673597448) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986667575) (lf 882806691161735176) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956873) (lf 878287699444989976) (lf 1098981670956793916) (lf 9731956873)) (node (lf 1089971177395601554) (lf 4832264232) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332555817037) (lf 122606686879780) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606975676) (lf 103363488743436) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 84122774184073) (lf 981891932828155950) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 105565330604086) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6778560549) (lf 122608164470844) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 9932996628) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3211591) (lf 846777896155971622) (lf 1105927)) (node (lf 1564815) (lf 918813493921644560) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 1135009369000837178) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200723052) (lf 6124985639985762959368) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 11946262578) (lf 9887580933094851559428)) (node (lf 32438747488267) (lf 864776894657495068) (lf 32438747488267) (lf 32438747488267)) (node (lf 1728661) (lf 1044940126038065160) (lf 1728661) (lf 1728661)) (node (lf 1693419988264583272) (lf 107761266884616) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 14161191059) (lf 10469531676) (lf 115462009143366) (lf 14161191059)) (node (lf 65424633258023) (lf 1080969471201902632) (lf 65424633258023) (lf 65424633258023)) (node (lf 778331) (lf 12818546724) (lf 778331) (lf 778331)) (node (lf 2056431) (lf 101165002162196) (lf 2056431) (lf 2056431))) (node (node (lf 6789122479188201341064) (lf 918839888039215168) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557187741) (lf 113262583201856) (lf 106115557187741) (lf 106115557187741)) (node (lf 16040911015) (lf 945860937725395004) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 891806189405683748) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 115459861659686) (lf 11208417415)) (node (lf 15100813469) (lf 1116976278524985368) (lf 15100813469) (lf 15100813469)) (node (lf 120410416455883) (lf 1117012562409111624) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443662515) (lf 101164196855816) (lf 16443662515) (lf 16443662515))) (node (node (lf 918820095555379338) (lf 3219847) (lf 108863999934534) (lf 918820095555379338)) (node (lf 11142112669538808283150) (lf 8043699236229295472668) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16577650839) (lf 12818939916) (lf 16577650839) (lf 16577650839)) (node (lf 16712016057) (lf 945830694713180168) (lf 16712016057) (lf 16712016057))) (node (node (lf 86321931657363) (lf 119859854393384) (lf 945866978596896842) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 1117004865827602472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942181) (lf 1004418176765280294) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 93468420816916) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 963883583041880142) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 117661435084876) (lf 1564859) (lf 1564859)) (node (lf 136905372803301) (lf 122608700719172) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473695) (lf 1507364) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 945864778902454308) (lf 1138823)) (node (lf 103914654638229) (lf 702640709391581200) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 138554572243056) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630630988) (lf 778332) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 84122371432581) (lf 3318163) (lf 107763548586026) (lf 84122371432581)) (node (lf 88255274414891845003001860) (lf 8855355973274968883224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758972100) (lf 14965792804) (lf 13758972100) (lf 13758972100)) (node (lf 16980582645) (lf 93467615510536) (lf 16980582645) (lf 16980582645))) (node (node (lf 13892706439) (lf 13087408144) (lf 9002902924058358759484) (lf 13892706439)) (node (lf 131954281660560) (lf 14630469672) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626072694811) (lf 1004413777510744084) (lf 67626072694811) (lf 67626072694811)) (node (lf 70926889558109) (lf 76973061996556) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 14429642899) (lf 14631067738) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 12214255668) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990819) (lf 12819251250) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 9002893894868871446548) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 7248511012) (lf 2483134469)) (node (lf 86441664369572614215221262) (lf 105562780467216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687883271) (lf 927853678659469364) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194287) (lf 134153237332076) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 3309929) (lf 103366038880306) (lf 9597722763)) (node (lf 127005875298439) (lf 105563585773596) (lf 127005875298439) (lf 127005875298439)) (node (lf 63228026216531) (lf 105015709597704) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130743) (lf 1044936277747367944) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715081) (lf 878301993096364056) (lf 891820485607211076) (lf 10805715081)) (node (lf 33538661834773) (lf 119852807651368) (lf 33538661834773) (lf 33538661834773)) (node (lf 51133398229021) (lf 12819300388) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056891) (lf 115458116829196) (lf 1056891) (lf 1056891))) (node (node (lf 10268893321) (lf 13086818356) (lf 10268893321) (lf 10268893321)) (node (lf 35738222026781) (lf 123157516910646) (lf 35738222026781) (lf 35738222026781)) (node (lf 134155989721284) (lf 1507423) (lf 134155989721284) (lf 134155989721284)) (node (lf 3244301) (lf 81371108966420) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 1044936279760633894) (lf 4764803079)) (node (lf 2214830097) (lf 7084252369413516525592) (lf 2214830097) (lf 2214830097)) (node (lf 57729259970569) (lf 7600977398250670227520) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248952553) (lf 6936642379230459625480) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887797112474035109892) (lf 3228021) (lf 882808893406216252) (lf 9887797112474035109892)) (node (lf 10994736881380117200906) (lf 1134992876326256668) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 2007237) (lf 1098953083654496264) (lf 2007237) (lf 2007237)) (node (lf 136905775554745) (lf 108860778528776) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 107212853280796) (lf 134153707094086) (lf 14161240211)) (node (lf 101717107957927) (lf 113254932742184) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 134153237332004) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 9932406804) (lf 2023647) (lf 2023647))) (node (node (lf 3959644179) (lf 112163272884296) (lf 3959644179) (lf 3959644179)) (node (lf 105565801365660) (lf 131954281152576) (lf 105565801365660) (lf 105565801365660)) (node (lf 1908841) (lf 105015977803836) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 1044928579017981988) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3293523) (lf 134151559610406) (lf 1122313)) (node (lf 12953329809) (lf 100065759117336) (lf 12953329809) (lf 12953329809)) (node (lf 8043708269824413548682) (lf 1135030259721961544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315699) (lf 909801896485879816) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 3441021) (lf 14094368850) (lf 1140973579)) (node (lf 11745452175) (lf 9298077833243826683932) (lf 11745452175) (lf 11745452175)) (node (lf 1843415) (lf 1004418175020449804) (lf 1843415) (lf 1843415)) (node (lf 8389615707) (lf 1098953083654471688) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537345173) (lf 11678277678) (lf 14093746258) (lf 10537345173)) (node (lf 136901614297241) (lf 1008926169741606952) (lf 136901614297241) (lf 136901614297241)) (node (lf 843811) (lf 1004400584847409194) (lf 843811) (lf 843811)) (node (lf 8657838145) (lf 7305712375291212873748) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537319477269) (lf 1008923977362178134) (lf 33537319477269) (lf 33537319477269)) (node (lf 1441187619047702560) (lf 136353133035596) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 136355080093924) (lf 13288333382) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195173) (lf 134152767569956) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p34029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3602592c903094c2e0d79309914a1f8e47787e2858b17741625307808a10b2982c5910d492036477880c911322ac444482991de20a2981c691085a4c0642888e2a5ff052496852fd85fe031c17452fb8fb6238a97cc5db0ba61be2186c769061a096297bc07b0bba115a97ac2930e161c1419d4119823a0464018442d882a10b2979c593004a494a978c7090e6d4bbe0f8811104b14bb613188ad041e1fc642387f0a5d709bc91b52e984f2075a973c70b076515be2aa856ea5cb174c2ff52e38c7618e42d052e187f2066c1b852df83c600c296ec8a511db23bc47652db8ba617ea96cc06f25af012c05052d585fa0b9a969c74d0eaa1cca968c415008a05c494a842ca59f1e0c91792c30b4148de2aa877f0ad648dc20252cd809e02aa1dac3f707694b2e120824b03ad205e41c8816a593008405052c78e9e1ce2962c06f058d4b0e2ed85d70ed10cb6146832ca5831c2c1da522f8f0648ba95fc78708254af604c88bf917e1ed644f87b4a577012c0e580a6a5730ddc0cd81a1014d4ade20f85d108a5234614785d3058520664688818a56b040c17d43b787ee0eda959c3f70e160eda958c1e704554abe30b80cf05d54ab63b686890e55190e32386430b414aae14580b105bd4aa622f85a908594a9e8e287baa54b1dbc39552a3808210ba950c28b01760b7a217c5af085d1e6624c85af0c16105414580b100821e62428c89f10a14a7e0a58043069e479494ed1dd02e11f6e44f87daa537197c32e8768a5330a4c0cc8159058e164419b5297882a125c10391eb24524a5642987dd90721f72949c58f0b221c5a948c5870b121c5a8d5c5dd23550af63ad8757057a0c3a947c3f50f260a0c209528d8f2615c2945c7870e714a2631983f302060be2201c77308054a1e2d6803924014a162d687230c4d4a0e2d8860b051602c490482dd250347143fe527f8cd205240b8832d10421f5293ed2550f021da293dc41f0ac6158422b52798dc61bcc3b4527781760b72410c8f5104149d65fd861d183549ce13c9271822e050282cd05905963fca937d26f229616cc8c6526f8b5a16bc8a6526d82c213421adc3f106b549ae3d8884aa46b0fb491a5269807610aa162c28f00f60c14162526786be46aa932c0c508fd498e0f481e508fd49862b091b70062078c12c525f907649764838818a4b7091c12b8140a4b3228c92bc8fd0fd5495638387050b4103ee29d8bf881ef03dc00b80faa4a70a3c1625251818a12028d5c28f2355491e928914b248e450a928d251091a122c7a25251a2e6126479e524f859640d2926c5b90dda17ea11dc23b025d492e3848738a493077429252478926122c79c52458c661962921c633054a0bea25bc563024212da920c0c5090548fe76b8ef30932393291ed23d2296125c7a2523d892a126c79c523b9e82461424c9146a473155413792350ada48de42188a9915622a291ac26f080d48ce38181e1073148c61fb8713245f18e43b4522d8abe0fdc38a8768a4571a7c39b422f8d02058419b422d845a0904117520d8b0648343135229868e05240b952278b560a7a912c5cb00ce1112911c2cb24430a7490fc09711ef1ffc3d8c8f70f6148760d48098a4371c2c3b452198f061cca90bc8c710014856168829ca4271c8424d8626a42321544244427882a109a907c583241b230c47a88aea4171c843495209850e00fc15052078c12188a902c049027603d2901c1f702e5480614391ff86960a828fec415085d47ee3058622a3f303c410b821d04b147de215862723eb2134463c8e7118d47ce326831c8273088409c80f0a3e30d2c8f6c7230d2520468f688108f431e8447086928f330b7c4088799109210ba8f7c6c9034a0dd2430c86123db23d442441c3840e037a0dbc1c3036e09628f5c5b3008a10ba8f4c67f0e2a0ce28f3c14b02e547962da834f0541478e131823f0ad61fcc48388a0a3c3106c333814b098d477e0b991dd90061f6646787d88dcf1b743738768a3b7014421b51d9840e126c07051d7831a1ab40d986d923ab1f9c45588f0a3a70fc40c586af06ba474636c8827120e23a28e7c7090a6102ae06180f0815302ac00a80a88c531b8437887688c4b174c1b28077058d15d631485750c49471e304848f0c4d202606182fd05d1054e0c2802702a204f4078415182a6054412c473da38e202225bc649096d1cee39d874b0e79468e14991a29017158c25b47a98f52202a8e6c2fd0639219e4338810a3971d2432c890511a3241c46851c991ea218242ac79910a9471e47a88b89fb3182c3048fd8a38b23d440851c388120e32003c0070006182c16e487d8f4221f245dc5c708851e763ce88ba90af1e7442b51c18f4a20528dfc86110cf23d446147a58f4a219a8dec7750da946ee47a88089047208c409c8e7102546e645387cf91ae1f3a8dbc19f034600c28dac1a1033a00c28d9c55f022e044c01884cd0a6214bc3098480a36306640cb8030a35f1c240f48530a35b040c09851ab80f60b1a8d4c55f08ee12da202c3ed0809469e0aa8336a34b125477751a382aa19dc19b51a18486092c115519f83ca07a4241429d850e0a7285ed19f217a0d041a58fe0a17b3ffc19e90bca33f3fc4859834521d13c1e85b8ff7067a4382214c4150851390e8cf8e43006a00e47834e43a33e395401f8e42a33f00dc01e80431c89) (ReplayFast.packedGroup 6 0x20f242fc85f114d4e360be817700614e2e3fd9389910a13ba9c3c78526354e1604681308f7b1e743de523784de0eec91b538384da02349c0c56f261206ca9bfc0ef0306089a9bec79d11894dee3c29322a6f31f8c3e65377853e4dd64038852a6430234990537384a6075a9b8c70308d214929b7c405263206ca9b6d1b506ed4dae08684aca6d309842a392368a6b1c5429a53678d6e0654277536583360dd2481c405267604ba3f8c7f112054d8e34d8732a6c3066c1bb535f8ba64d760379252a6b71e3c99153598c7e19829abc5d324a54d560ea80a8a6a706340d9535183d214ca9a7c08f02614d362ee8454a69709340a0534985a23bca9a3c5b1268b4c3c9a1d2170c4d4d06138817f044d224e23b84b68fd34c7432b465b8fd2224a32ac65b0e86195299fc261267b1df4202533b8fa2210a99cc26f266f1dfc202933590864cce454856ea6631dfc202532f8d461cca996c7cf02614cae2dc85fea653233c32c5327818a03e2992c21124b215aa46dc84511b54c8e14085708fc3495c3f0532182664c7e3e788a70add4c7698a856ea63709dc2b853198fce210a98bd29f01494c5645488d8a4ff49fc098531390d61f22988c63705f54bbe098927f0cb14b5643e884e8a471bfc29152cf916e228a95cd1b902614ad640b87f2a5531fe445052a38f56228294fc06b00da096294cc7a30fd508ee11d8210a52f08fc457528d825e195c93fc7d311b549de31e84b8a4d3007c050524981ce00c291ec63d0cc148ee0828130a4731dc4917c5470ad548ae0b08681067148a614792cea36704448d94153809e054a186c3fb061947e602791f8a3c715548f151f7882a47da913c3f92571488e146927ea42700e491151d9807a4762905c5ad241547c62da91f0a40316b490951e587da48e2488d23d2475243e2af92ee921b1264951490b80764aa2484c707245d241e14792d4920b0fcc95a48fd8aba4a3247dc19b2531100e1f6840291eb0a1c94f442f882a10ba477c41524d1239e022929691c3183493b48d78aae492245dc4171175235602191e4915716d4900489f850e489a09cc049027122460229228908f1e0491548098522202214cc2870531101e1f6840685f30fcc17c42db85160b6a16fc28b05bd0b7614582dc8883105c2204445882e11121aec3f106b90ad614482b485670a2415942b185120ac215bc289056d0bee1f982fa85ef0fcc17b4473883211ca1acc3f106b10a7e143829e85370a1c14d42a1850e0a82197c28d065d10061f6840087ff0fb41ff442b882a10aa262c41b0989110e20b8442888f105c22344c188361302261c41b098514962ab85248957156c25547b9908e1ee2422c84710891fa642387e88fa7211c3e9423f915608fa3f7c8ab0fdd21ce4558872907322ac44847d191561f423f3c8ab0fcd004e41c8012900f20e440347c590721f123dbc8390f6d1e8e44f87a29137227c44d47c3913e1f0a43fc89f10fd02f646b80bc8f4f235c3d348cf91ae2352438c8d710e1217e46b885e903b235c40e488591de221242ec8ef10b922de47e88fa911f23f4447482f91fa20ba412c8fd10491fe648387f88f57241c3d5488d920e2232441c907110521ae483886a905b241c4164827920e209a45ac8cf11c122664678898906f233c41b489791ce225a431c8e710c520d647388348f7f239c3df47f591ea1fd2087c8f5021d1e5e47a879690ef23d443b4749921a1d22459c9110e9122c64848748915f243c3a447fb92161d223fcc9050e91160e45985828fef22c42c147f5915e160a3f9c8b70b051fae45a8582847f1fe411f47c78fee08fa3dcc7fb047d1eb63fa823e8f571fcc11f410f8f8e043a05ec7b9017901a63d580688f4f1eb403440138f4e004a3d1c7a300251e7e3cf80128f371e6c00947978f2e004a2b6c2630aaa15b445188fd0fd6076c10788fb0e021cac4508907105a0d1c1cc52fd8952120a8ffc2870b5a47fa1ccc3ef07310e6e1f7839a8a47155c29144ed8ab213b2277c55909dd12b62ad84ac88e310642384475883211d2263c41b098d15ae2aa856a8acf15542b345698aaa15a2973c29125f94b1e1fb92e6a39f157c8e752bf87ea4afa962c757258d4b0614792c4a5430fdc96052678bba499a91ac77f24690af630692a0823b047415e52638842498a932c42124c949b6340926ca483108492051eb882a47aa987c5b1241147a614991e8a4670fbc919525188424942912c4172449476e20e91da861f0fec18744bb8ac612ea172c29105c90ba614882e885cf0a441734437883a10da296c55f0a591216210848488ff108423f447d884211f28d3c293234d12d62b184b48967158c25944b98ac612e21b9c3f906e50dde1fc837686f30fe41bc43b987ee0ee21d9c3f707650ec61fb83b0858f0a3c16342c3851e0b0a164c28f05910bae14882ea86670a4c199433785260cda268c42309a10b0614782c088ab107c22a44fd8ac213f21b8c3f906e10dd61fc837486770a4c19d433585260cd219cc29306710bb614882ec88af107c22b4453883e114a227c41f089d114620f84508903108424044838842120a209c3f5082546a631e91a88a6b157c29a45318abe14c2297c55f0a5d14ce2af8532a33f10848cf45718aba15c297bc41f25ed4abe14892ae845f0a4c11751ef87f247ba312c28f0c49)) (q (ReplayFast.packedGroup 6 0xc946fc4cc5827633126c2c34f1bf1332e33391ec8cb70fdc1fc93fe88d70fdc1fc93ff1a4237ac02384151ae2172416694a70512363444f87fd100a200c3ed8851116a332c8f5890b1c2e21dc0a5866723ce05c43fa84c5098e1a4c12e818d08d61bfc29f88d70cb606ca665ccf71996522c6c24ccb808e35c4166889f100a21443ed8e3f1c6e050c20a817323fa242c0fb8487199538fe40288510fb610546b885c907ee0fe40a5817323fa242c0fb84871c7e0cec665c019004e03cc09d8cca9c7f198c33b8e3e9b1b37ac0238d710b920b341fb83f907f60d3c1998335004e198c2cb867705da363414e8e3f882a35c414487fd0fea182c71f54fd8c164802a7dc51708e953e614d9475a42e188a6b8c7650ea635c4a3a54f781be15048e354f5812e22fc2f854f38b8e17c2a78d49311ef20543e19494853323dc14c54ef8e4e52d2a76c22301f138de1fb83f9294e0cec33b8e36a9d7144ca74c6670d9a1a4242cc7a110b1539e30692b5057953960698796a9c720a43d654e187f60fd418c54df831a50c4a6ed1d5035d536e02f8098a9b3165c35254878352521aa6ac04729a9535e1fb83f907f6534aa6ad3c5053d534e19a83330b2200841644df987ee0fe46fc94991b2d534605880daa99f1e742f854cda78a0a72a65c3f707f6185c06782eca97752ec26254c9a8ee482aa63d39f0be152de30587f49ae352dc6b854c5802a10daa61c6cd070e363a999d333105553062d593a1113d52fe47b829ca97b156c086823ea91305241a19488a97721fc40254b98eb6093c2698530a96f0fe41fd88d0a96b16c41509217238d52ce40287c301bd11062e38440a96301c422a54af8176183423a54ad8166037aa50c1f7294152ae1028172a9530f1c5e3547587f60fd4a3a54a787ee0fe4a52c1610d020ceaa51c04d086d528638c83e4a93f16ec8ed549d918e1882a4dd48f01b5522e1fb83fb2915526633b8334a92f4ed406f54958162037aa49c3912923182c955548f8f7e2002a46c6ef070d522e06182e4a91305c48ee889ea90f1b341c3548588ba171c02f8444a907010c0b891dd053d520626f86f8a887011ca21547f8ba21152a3ed479053d51ee15094798d2251de45a8802a8eb198418d54738a1e0e0aa38c06f058151be1f787010ff151b6413883a920709ac4814c3395b230f41e38c32a8d7011c2139469a6ea0a72267c59108a6133c27e53a78cfe4e9aa33cf8b220e0d3c7fb54658d12441a14cc0430531518e34d86a30c851b4e35686d2a75304349d4540d84da0414a06856ea8c303b4a2fc2730455517602e803b013249ac214545b83e61c5429852cf8ee24b3aa2cc111022600c20f1c1e503c6515e04f809d0061515613e93daa8a74cec20354518d8e0de29e3c26d278d513e136856ea89b1adc0ca835ca897063435684eca89320a44185447905e22c2a22c8070fe5510e2db842ca8831b643a38652a4eb49d460b532584c6077429d9324873720b41cd543f83161abc1ae543d8bd6443a5c2c5e9170950ee356943111e222a4444856f046613b2a1cd437182a14ec56854378a72151c5644b8d8bd22e32a1ac1a509f950ce13481b2a8631ab436a4bbd831606345de415f831650b20adc15f02b60962a17c5ed08c52c1e2a185450a6e2c1aa16c777270309a49c0542b84ce50a61e58402a84f0fdc0f38258a84b079c1db40ef81de10cc254537fa6fe501c01854238c92048425c53fb832a4fea9dec3db27794cc613793308c0318042c286028477097c3e887ef047548e6082825f247250868dc812ea83f065435b823f10560d6aa0ec179030200c2447c88f025d506e136931fa63e04c2a0cc04901e14a8e2aa818d254615baa07d40f03da0ccaa0bc05d0569505604681b2a81f08bca078334a8271854175541182ce0974107540f8cfe14c2a06c4ab281721c4453540986e21b0c19c540783c605ec1135405831a08faa01c327246550061938398a7ff055419952cf8ad64b3c39553fd89a2139a946c2652519492621184210a5d065e1258199032e4d049bf9248a7f71adc1ad53f9804206129f9d3f303651f863f0820ca7134e2443753f783da09629fac533049a202a3f8c7f104214fce3f187aca7e3013c078456d8a8e15b29f7c80d05a54fb606d93eb8f8a214a9f4c79d10954f4e07693d2a7cf012c94f8030a7cb4a7c05053e38fc64f8641f8406a7bf176422a48fd850623f28f2c77f23c94f76272873aa7b71e142b853d98e0e0baa9ebc7830e714f567788e81059a3a4a9e9c22d0e76139425453d184ee4e4a9e7c265011604c29e6c405279708449e4c7ef10854f1e082812ea78b4dd4216528d8c620414946526181d24982921c6332486206432b53c383c6079401853c183d208aa9dfc25906d20c3a447c7cf0f8d21b6447886ca5df17b404792eea6f34de409853bd83ce4aca9ddc1e302f608a29dcc56f261206d29dbc74d0eaa1ce29dac7c511994bc697884dd04514ece28680a8a7631dcc1e08902a75f1c2c39c53ad8d821da29d5c469275318dc25553a78cf61da29d2c63705f14e8e13a92b0a74317cc9cfc79d0ffd4e7602080dea737076c1df8210a6274c4c09753998eba0c3a9cbc7710ad54e5645388cf0f9e228492e81030c66491448282cf02610e6e0ed870107354e4e3c78570a7231014396938f916e) (q (ReplayFast.packedGroup 6 0x39dc40a835f10fe1e8c73884c500ce13a466fc4551cf9337630b86130c1e163c3028287069e16d46588e6d1cb23974a48835f1026395c3fb85c9253a39aa47cc433086a013402980330032005c00a8e6f1d12338466e814b11f23bac78285b11b2e3b4c66f87fd261e33bc1a18f031d663b0c66d8e2f0b1e183c309929c9c5f33746708481090618f48f492790bfe16442e783390cbe48b266fc04d0066014c737814b1d123c142d88d971da623e477584330032005c8e2887719be0d0c75992a50906145426386631c5d4a962cb861706723a9c1c7949099bf013401980531cde052c7448f0519be375a47cc04d11f23c1294ed2790bfd392e059814b040e124428b81730faa472443b84751c7f160426348f9816601340298e6f02963a2421a8033003200542d884931b2e23e406f8cdf840e3bfa66dc5fd0c0616442e68339074249e247cc4930c1216c4059828719b6337c20d87bb0f8a1f0c8e488cd100a33a423a86230c4e33bc28b851d0c9a1dbc31892a51e0617f447c85c10ff219ac3f54e2f86720e3c1ce94911d4d37e62cb82ea9beb1e9c3e34dd7a3be4c3a6e3c6670296081c28b91e7098e36d643b87d49a2b16b41a38e7506720e3c1ce8e730516345246fc5b50bfe1b3434688df118e15d432685fc9b631d5c2964dad88aa398a6d5c75d0cc136a620483e09b4b16d41a594b30541367e384852c99df16ac150829d06860b347598ec31d320d7c6778591058d365e1a4820523be0a826c9c34f050e081c8f387d9100623526a6c617090534ce059849301b534be0e981c104b134a61ce833899d302cc3048ce89a330ce41c7839d2922396268ac60b256a5242689c5c708ba017c2214d0f869a332c10288e30fb6479a685c35f058d340e2e494168f531ea43f94d018b8e11742f94cef866e0d7c7614ce9892611ca671c35f066d33163ee817096674a749874ad5893210aa41ac6c928690f4e15083d3106a2002123c03f0072392a05bcd4d016e331402385b71a262ccc1238ce919c633bc1a18149054220143ed817304123402123cad5048e0cf41a18d14848f2b542db8047048e345415081490ffa201443b87db10a205cc8fe84d51bae365c6ee424795aa16dc02383f907ea0a843fe880510ee1f6c42891fd048e340c0a4817302e206a4a468d9e9a0735c41fb83fb2916342c1c88df495ab16dc0238d0f1b260d2415088050fb634cc6d24247848e093c56a4b338b6e011c6978d03166636c4150880510061f6c45a8d1895ab08a456a4d199a52364c6878d191a6708246d44d199b26343c123824f07ea05d468c822915ad34660d483f907ea0f0468c4d2987ee2e8268cd4c30d292cce2db8047166634cc6f08149054220143ed8173041238ea599cd7107ee0fe41fd8d191a2a522c5998d0a9a3319a42db804707f20fd40a48d190542201440187db116a05c434881a90d9a0e1c6da4d19829219a42db80471a320a82681cd2f0b6e011c6748ce319de340c0a482a10cd234663fe8805100620843ed88b5065e22441e386929a2733146a680b71a32344c69785b7008e370c40287db10a247f43ad83f70ea60fd4694873307c607dc0b981491b5212546d64d139a2616dc0238dc3100a21448fe8d29008e370c40287db07ee0fd46d58da503ee0f7a6d2c173029613546d24dc38b6e36e602382a09b5705242db80470ffa201443b87db10a205cc8fe8d9f89aa370c6e38d978a7e34b268ccd4d198a02dc68c4d8f8ef21014690cc230da934666908d971a5e367c71781490b6e011c68c4d2f9b56343c1a78db09a27344c69783431b59344e2db80471b7247f442988071b1e344a6dccd291b1f0d0c6c74d299a5212546974d9787ee0fe41fa83e10d3e0e12662cd4d016e331268cc2a10cd238fa662cd971a3236e41a180431bf233141504df99b2e34640a48343008620143ed8171035237e28f6c261279938fe1fb83f5100a200c3ed88b502e652843494dab868a0d0c6994d2d829e38fa689c5b7008e35c41fc83f5053a0b3468983850dda34b26c7c5b7008e35c41fc83f51b5212548fe8853100e0a741668d8f070a1bb46d54e3f8ce2131a156c2ad0fe938de05682ec9c2f00341974c2987822e8a611c84511e52cce1c88c23166630a26fcc3f907ea0e0a6facc2316670a945994df1916a23226f5c779080d30ae1e68bd095ab0fdc1fc83f5185230ac1df8ad49b1b145c2634d85839602a267ec26b276102f605e87c699e31ea442940b7816e353266bc1f701f133468dd82b2816f02dc2db8cc58b6237d205bc0b729c1329600c802701e9327600f80f49937006401380f288d747f48fa862287d7006401380f8816f0fac32d846b1936011ca538d21193a385c1a7829f0ffa21dc0a580b70cce15642624c9d994a38ba05bc34f016e0a7a64dcd710596326c671813b1959326e6b88047294e0a2464d8c9d19fa3294681834f016e2352652c3f707f2526264dcd71059632941a78c9a994b04ec1fc83f5197e337466b86ed0709326e6b882cb008e529c150813b193602dc66843eb8cb611aca5383251ae232946788df11a32010c6c294e11b1a02dc14f82cb198902de333814b083635c414483eb0ffa201440188770fb622d426284c723ce05c434886930d5a063437f854103ba09743b686d923ae23c402e8839047e1e5c05b85249b1b) (ReplayFast.packedGroup 6 0x7c2424cb38eb21d443994caf873a0f7a656c53b153932ae023946923f92cce24b91fc91ff0de41c448f98596517246fd2fb0d2522c608693a4906715842af85390a8e2c02417c40907d1208e94a816c902f1df4318826b0f3f1e7c20347f3a62a19623ebc703288e500a3d3c2330add1e7e99488408e5b4e3c395443f90a61edc21f94da8d6b055c26846038ac2157c0a1814b029233fc675868109a11496211926c88d70d3c14f443f90961e7442987b7109221542e38d1300be17c49468096886b33d497b8ce6886701c4228439b8d5a06343bc8407107e1f8c44288ed036613bc22e86d8855f1c540f983b685571dcc37f9390832716bc235414f80f64d320a6c783243501a69f485f080c709049a54033809a3a0447c814d00d2018c1a7804d0066375c1038eee80c700cc0a688f90b6a01a46cb834f050e199c026841b11aa23d43fe8805100621dc3ed88b5098e13148f386930d22155c0c681fd03f2081c3b686ff0d5a1cb447f8901110a20e4277852501661e8c0318cd5047d034e1c782ea80d3053447c85b500d2199c219804d00a600cc00b80d319de053a069c04d00a6034c72e414f829e0a82069c01700a60134034814d11f216d43338433086a00cc00d8019002a1074069829d029f1ff443b84c70a2a120c73285171cd1034e6588cad01a6168433f8d0b0326395a069c5b50cce106c2c880d3090639942e08591196232b41438339066e0e3c1b1835f29ce395c72c82cd075639ac2e692790ed2197c30140d38cce1454263888110ee205c46e80d31cd9053647c85b5050e01a43338433086a013402980330032005c00a841b001a053c0a5814d1cb60aac3dd87fd11860a8414e834b1cbe39741578481090647a4736839b0b22170468c833910260e743fb860b1cb10e6e6588cad073639ac1668d0b1cad0e6e2fe85ff0c7a49e2157c5b5054239741a5829d1cca39b472f8cb1195a18242498d332402188c06f825f0c9a083c66d92571cd6102441e85ed267e3162155c01700a60134034814b029e396c00588f9086600648e291bb239221dc157834b1cbe39747368d190b220e6c2418e650c120aaa1cdc667086a01340298019002a12f428a84c109d211547318e6928b61c8424d833311be0d4c1af8e6b1cae171c16682b4855f199c2da803300a601340a582a1100622d42da86931cda1c8473440d3a3e2346472f406991f210d402680530066006430282af00d2053c0a58e5b1caa399406987fd23920aae0848e6881a716d46588cad0b2e163c069834b06720cdc72f8e5d07420d7c72b829d03270b3473585ff0bfa197493c406991f20abc2cb86050cce013402980330032005420d80691caa399414385b50166064c3fe80d319de0d2c19c83371cbe39741c7839d06be396472b92ab053a539c40a82ab0f45064e2c78605083621dc3fa8797098a13a421f8dac81a74c3c7364069809a3a0447c8069068e0a3430286670066106c2da8d9701a64c3c6eb8b330ffa200c0fe882110ee1fd445a832f065a131c26286930e0606542ab871d03661ad41cd87de81a700cc47c804d1b263bf2034c79f032616d41a7804d00d2034c2c786050cce10d420d888111ca1fcc26286910d9a1e9c2e385ff1e011e9e00a858f09d211540268ee28f3f064c026806901a6201c46a463585fa494a0c9c04d00d23a1a084c0b3092253ea069c2871d0d01a615785970cce01340198019083616b46878069050e15fc73f8e791a2a0422034c5ad0c0a199c20d806901a61fd2034c069006616b46878597009a00643fe88d51ce639d46948e788213392c74140d380d200cc2d68d0f055e163c3338433009a005420d8877098e131427484550212034c3cb843f1cfa3b741a78dc71dc1034e0598e7f1d563b2474e8edd069e375c1ce843d01a63152084c55723920fbc919870303c220cc41c81090f2e02cc73f8525069e081c6eb4109832610fc73e8edd069e375c67481fd021608fa034c0330b5a343c302866708360a2c08480690fe9042614586050ffa2354084406981620a2c8e292ab00d20b72157c6050cce01340298033002a106c30b879f064a18d472a8e871ce6052c2d6828b0162343c66f92ab05ba042403487f48213013446187d680d3106c43b8797098e13140c98109055e10fc919882f00d118d63cf8325002a00640198053009a10d466e86170c0a199c20d82870b6a1e9c150814b029a1ff44018caf195639b472c91c50fea22d48f8928325561a4c34886350e021db435588b1105e0e623cfc04d00a61e7c3d3814f0296396a3d3c5b5002a00640198053009a10d466e86670c2e0a8440188b50d221a4c3b68801118e0a1c302841b0ffa1fd443b858f098e13142ab84e90dfe115441192011d421ad635a828701624a0c3cb83f30c6a064c08482af087e1e9c3a448239d4a3b8c058843f0f2d1e7e00a80190066014c026843519ba185c3028667196a39546598e871ce639d40a585ad051602c4411839519be0b743cf88c70faf4804741479f8296199c20d887b0fae1fdc3cf84c523ce064c08482af087e07f46fa4cdf8b1e181420d8815102621fc3d187f7098a13a421f8cde90470cbc411949099bb3374677ccef068a0d1c72a4cef9cb60d3c73a4cdd8c2e165c2c7866708360ce419b838f07ee337472a8e871ce6052c14580b12922)))) (q (q (ReplayFast.packedGroup 6 0x1f6c45a8d6f09a6380a6b7c14b098a05c426386910d26063436886ff2715329e10487251be9312e23884df1d91179e168829e88e34c0c02285c70b9232842e285730af615f42bf85c10ac2154c2b185e71afa35bc216884910a621dc3ee8ca725ee49ec238805719724ddc6b28cd51c06052c26384c525a205cc3cb81dd031a13bc0d68c4b020e36b2653d303008a15cc98a85c70b92179c6be8d6f085a212441085c50af617046b68ca7258232e49bb8d9b0cee0cdc01082c6a6ef0114216884910ee20840a492d1065a06ac1ae882b09aa222470184ef0989329e1a9835f1b36052419645e7a60601142f38cba994315842b18ca725ee32822f3c5730af6179a981c5c70b9215cc2bd8d251976138c0238d7d0bcf179c981842d0bca4dda2f3c5730af6178c2f3947ca74b51dc14f53919ada4e3e0378d0aa69b010c0b8534b909a4cfe463861ea653366c97b8d64a62b17242e38d669c0715842b18d7725ee380a625c55d0ac6312c29d8d78a5f701240534cb98ac2158c66492f7197136ee2b08563089d359e2b085631b764bdc6b344358ac2158c21a5213a3761eba71ec2cd05a232e265dc5610ac632ea6fec0c305d120be111882e9bc7138c692485b8f6e216a6eac35f0669360e2af8563018a1212695c6090fe9345e14585a5296d21867208e3d0e4e378a3afc1af263210120c8c75f032233ac6868dd51c4a34ac24d80d104920944113860b0c1a16946c18d3509be346c02088610f3247dc1c787190e4e0f9c68b4d838936182c1458dfd0e42346c2698d270836484a3afcdd50ebe06447128ceb1a7635646c184e11a89360e24d860b0162169420a80411bfa358426b8d55121a1e644248853109a0e3c43b87c5118e3a8406f86271a7a15046964d639b064bdc6b152d98e421a3290dc4e31af9484e333920c9bfb1054a7e91f5121937563af8d5c9b47199c348475f8ebe38aa6c4c05d24251d7e3af8d2490c3218422c8d1c8ebf36240c8875f1b45369642987c529a1368e2af856308fa163c23f8027003e005c6758e250ec61d443308da3093638826d1c03f0b56368c40287c310a252546fe92fb1bde36946ea4da38c1600fc2d5829d242a0b346d180b11186232c8e287c305ba525417781f724a6061465c81c91acd368e0688759049209443138ccf1b8235d438c81c924a6342c0c292d906220ee41f0822a8ebf362401f8e250b56121c3af81f7292a1f0c402829d242a0b346678dc11d4a35d23afc4871b12182c0c8803f1c4a16ac6d1875f292a1eec3e291c5119a5244313838f0e32375468a8dc08ebf06443af8d889b4b182c058803f1c42486c46188cb238a1f0c6d2521ba9fa13947194da585ba534417781251b821024190475f9b4638946ea84870c1616ac3af86271b4a38823afc60b016200fc2d5875904aa1d443af88c3119a4714403949105ba0a7490a838f05de0b341ef83e708121ccc6b38cc11d4201bc90d4da58aba157c2a09437181d368e2438ceb0eb209441dd83b7016200fc97d8da529e238cc7508da2a5f7082c7104d89832233ac6c452c982aa061295ad3e908594aae9f580dea54b117c477529d8b92017416782b2a42b16ac90a52958b560a72936c1c90141486e1ba82c09bfb10ac6b7c45f08b238042388cce997717242e38d3725ee352254ed3eb085527d6204832290cb075428948618ac2158c22f845100e232c20c8c1911a4918362b085630b92171c68492f71a391246577853b18f906462708e210922034471287590ea2135c43284150b52010424b81910c1a383c709866723fa212438f87f50e66129c708872113e91c7e2b085630b92171c6b792f71bf9183671285a90c1a125c020810910c247f2306c4d71c35064626b81911c1e182471a419183223832238c5610ac610ca0c8c4910c1239042c084911c42219424b80411c4a16a48fe884910ee145c26384c10322050c00591c9016611c4738860d10961e744278899116a214c3e286050af2354454e921b0d1a1c94936928d197a330c65d871f073a005c175528d8b52117c16885f2a4db38943a8875f0abe073437c8cc108be31da90dc5a923fa214c3db921b03520734660845f05a2026290dc6cd1dbb15742b08512953b02cc068855d0abe01fc02581cb0e3e1284643942d15391c7e346871f030a07dc06c854d1d570414a0d486589ae38946f38dfb1be6169c3338ec91d56004628b8419021221943d2887d0fd600442634ec98ac2158c2e485c71ad64bdc6f24eab8c1237da752c04b0392381603780a69afb15842b18d7d25ee382235ac5610abe1ad26bcc5610ac617242e38d7925ee3812248c4e31a56347c2488d309ce3145c69644918166124471285a50c123a9469384d91a3601048fe884910a621348e487c5118e39c423a4ea58c12106408491c91092243426f8d1a9d4319dc74ec155067139c605994f69cbf0d7c8d14e5980324b22725d49527d610ba717c8ed0ff5110e03385cb088537d633388df23cd375e13487770ad6371e96e86d89b5b22143d64d938d9a144a699c07124f534663d0884e95b7311456d853b1885345620483e49a1f052c0b64cf5a3fa4dd46dc4cc5998a214a675c55f0ac633a606786170909337e33b833899bb007c078410b820e042c3cb4cdb873a0f8266ac5610abe149265ac5610abe158c22784510b1e) (ReplayFast.packedGroup 6 0x4ca6023842aa64f171c2e49072a62b0a4c14883e107d2079c1dc52a58b524a92983c051093a4c9a67ac5b719e94c0e058860b05b94aee03892baa5ef16e437592e4a5a317342e787688c6b174c31a521b8b76528a1adc6af06b5477e0f48530a19f0244a194fc3890a127a7d4c5930b1617e27bfc07908a13b761258243044d133e010819f099d3b5630784849d9317542294e3f80ea09626ddc273022609626dcce3f1b7236ec22e91489b7336e476b4e3f9c7e36e476a4e3f9b7644f2701c459203937668af84592315374674f8e4d1de64a0c74042b38b920aca6e5cdcb06860d3c86c4dcb9f720d147c04dc99b920d141a18fa89b933dfc1a790ce9b8b371486e834f1f0537161a283431f8536ee22f845b22b536e677884591dbd36de6b882cd1b91024e16594bf012536b6128824f1b4f4e9c19c4d978ac6045c12c4d9584ce06ba6c8c4d52869252e29d856a929325244a585a0942b098413582671429363644b887a9b033ecc818834f230d35f632085a09af3041431884ac99eb011c67a4d6781860baa6acc74f0eae1cca487c279121e3564a2b4d6383b60f0c3bb82630a7615ac45288a1114623b441692570db648cc1a3820e9ab3157c9fb4d3384e603b49384ced84ea104a66cc263041d3306130939a81b7041408587bb01b532ee3bb94309947010c1a78df4865b19a41964c858aba157c63a8ae90a8e31e2625c34f068e34f2580c459260d2bd62b0855f0a8a14ec642466d8aba15842af8af5160214dc581466b82963632328c877098910fe0a4834325a10ede33b86a4817b010c8ef829e80cb019426f8dee812b088c9664065876e025430684590b5235d421f80650dde138c6928045029610b442987dd017a358c335838d03520754968816d0ca20b441a18cbc8cd7019420480bc8ca333941038d58817b01942718d25008a183422c85a9085a214c40387dd076e1bbc04a8d751896194405e8db88ca3052c0228ce51a8602f4a5540659a82177c04a8ced032200f430684590b5210b442688c710a6201c3e28849238a0edc0a58ca3087e35d420b80590aa60a1c1688d97198236dc6e5930f09320d0c6c88cbb1b02345c30580b10f325344a4a866b0cda188c16e879703b607f4328864f0206019494b4cbb85fa0e749ae858f05cd327e02394cc887f3544023860d08b216a4a6643b7812a183422c85a909aa35d42ef8cff032200f42168853100e371437783b7087e35523dbc88311d110fe2ef8191007a10fc14f43b78dde177c0c885a909aa35541688cd303aa470c6ec83491b71025630680951bc6011422c85a9085a214c4038d7509aa371437783b71aaa179c21fc3431896369a1dbcdc50a36334a04acde3012a183422c85a91aea011421688530fba0edc6ae82d11a66372a1dbc0d10c1a116402c85a9008a10b4425879d0be617c43ba86cd10a6201c6ba8d5d053e0d0c21f8dcb1b5e0edc66c446d8fea18146c144458eee4c9204accbb09c63494022860d08b216a42168853100e1f740a586ef01a235d469980950352470c62580bd02e6179c6ac82091a8502f605e8d3d0692365205ec343067e350a04ac60d00b2011422c85a9085a212442a805f088a13ac68988530f6e1f7443b814b1aea105c2a994db02da0254168825f020a327c6258d3d051a19c469687970fea345c23681dd0179312e3ac82510cee0d7c2f28337066a10240108c4a9a67146c2718d2502961bbc65b8d3303524d341a48343198632f46b1c4090bc934ce3778edc8a37012428d4cbb997635d46a082d1198215ce024806f0ae532ee30684590b52138c6928045085a214c403829d1aa1042628b8e3f0211004630480109973009c00c80f0994f0a1c46a928111c10ede3ac825100de0d7c68583850582164419a8409076d3286204838498970b041dbc2fd076d2a861a68ca68e3f0f6c39b460d8ac2158c6ba92f71c0117961af83848aff010c6cb457d84464fc2069c821051a1fd4197860501a515ee02485738276029228dc06f08e304ec05ac1d5014101662e085c90b8e11c402c8cb91a66146c6928cbb0ae602d41a2921a8ae717042e485c700b232e46b38d332721146e2e485c700b232e423885c11ada32ec1a180b5271e359a21ac35f066e0084685405988e2171c2e485c10bbe4c5402c8d7d0a3606446928435197607340278345069602d40aa8185044636ec6e8451b8b8e172402c8c4b1af902d62b08563265101662e385c926063b2422f803b194217142b9857b0afa15fc2b085530ac6138c30684d5085a35e47018849029621dc26284c70a2e146c38f8ceb0bca06b40d584ef11161ee402c8797016a358a2f2d3770b92171c26a8e031af215ec98a84e30c1a052c9818ec908be00ec2b9842d109221dc263851b098a214c3db87dd0dde32842e2855d0aa605b429d8dad0bca2a829bbc5c90b8e13547018d790af64c54271860d02964c0c764845f007615cc216884910ee131c28d84c510a61edc3ee86ef194217142ae8553035205b40fb8dad0bca12426d6c09b0132097c02d80591b5a13ba981d2c10b8e172462584df1af9312e238834f197511c62e385c90b824c542388ec91b7635b493d8cb918964b062708d24a4f707546b7c04d1c09312e2e385c9189635f42388ec9194217142e185730af6154c01b8cbb0bce1ff4402880310ee)) (q (ReplayFast.packedGroup 6 0x56de4c989910b41502e21d940b0add56d62e685fca817502c9b555b38046114aad8c26107921012ad7c1031731192e2c885970c9556b65d48469175950aead68ab9077e2e82914c7650eae1d8c3ae92e324520a44149942aab5b0f241de8abcab570dd41b981a124a556a60f782e8ab4f1dc40b385472a7154d6a9a87aca857569c1bc4d21a8561a2469048b78eda098c45b5309a61215aaad3c24b077156960278184ab4703b411655a1851e0a4c1b9559f8c2237f2aced2dd0dad566e3ab874f0e6922de1e788b6aa7309742b588a511461f8c92b9539035d22de2a38689116e15aa6bec039243e4852290c6451af912ae29084aaab330f3c55f44cb8996477aacbd1d51b295646ac89568ab2b099caca49878846107c4ce8835130d56560b383c90ebd54c6a9888e8a94f529c0705593927224ec2d049ab935226ac2d049a5934626942d05023a046116c80a55918d5a220c47486d88d6f041435b46db8bd217bc59146d78db61d0436b558f82460962956c6af01c20c9c6e388e90466209c1ad48b7914a228c47688b70daa1d149565371818e0ba2436d37110da4dda867c18b219d15a6134818b0ad14e2608686b7832a1ada7f3c18d1fcd1ca647688b70d121ca235bc43b0d6e4e22264c4c90a2556360c59588ab170634ac4c7712701561e88190f508b243b2ac2c14b0179560e26984fc8993132441a5581a9ba1b52abfc39d05cd1f5e2ab87d6aafb1ddc2b7557b81aa2b02985c0270042048a2b4d30b0ad155e6854845f213d55de0d28378aae70a0c9ed4dc59b8a372422e8214aa47022c0af54a7a94e539a3ebc3f10fad4bb6976856a9ebb0df437c4a3584d2099451a4dc59b8a3d74ab9904490b7372c81b8f5f068e3fa204bc05f290a216c04b4215842a548a3f0c18d0fc11ca639487450da955d67268f4308be3ce2ab9c347069e3faaab8c3d906714e269c484ac9c07380c819556f8a8e0f34975556d82ca139a329c7750ca537666ec914c9c07380c808556b83164e02ab4c18d2ac9559e12583788f63062c1ad479b812e1ec43cd47e182ce1f82ab2c43b2ac71ab427748eb916e23aaab0c2692665557e3bd856e9ebb37147b14dc99b923d723f0c25d0fc206ba96fc0c10b1a162c07492de86bb20a41ae543f847a12b2999d333287d403622f845d20195576740901108be40caaadc04723f922fe02f88bf29e55136a268ef2aab305440d355578efe4e02aaac15d04b1554e3bd9380aaa31c9c391910caa9f1324289554d87924baa223c5cb088d552e01c921508ba017c90f55498eee06cc8ea86d4aa8f06941bb5545808e0a7a668ccd10ff9550e779918908ba45728b3cf0122a2116c8b3554187b61ce2a4ed49d1001001e46188cd238a201c003829ca89b452c22d915ca3a34744a26553fa1da3aeca9ec45b21e954ee413835c9cdf0574a8d4cef807e000ca47829c8b7f1bdc2df42318dee180210accef1cde0d0c7594213842608c410a41b580860a720d8c1b5046606c2a9cc239041d54de1a78cf4aa6b20a41ad55338d9a18022b6c7710ad954c6413944caa5f1de47f3552d8ef64c929b7c077058d3f9e133936e9ebb409c7ae83471fcd542e060950aaa5701b427e55298eee371a816c1f30771037606e902d202e122481f552780f6494a935c6ef0719026e935809aaa0f01dca8355258b924a7439ec73d0be1548e6778e88a8db1de4133946caa43099c772cee50809540e740950320213b9661186d89db73b9478184591db5547e0f981e907cd547603c84f508a9546e1cf8338aa3309a4357818b0eee15bc45295178fc620a44769516a94f00dca53551786b606bc1a386d4aa2b1db434486d4aa27005c00f80a68b7f1bbc2df551180de01b41bc550f8eee5436134856e99bb005466e550b843603c2807c04f201d54268fa842eaa0f0d9416355058182086c07c5269802e49a2a81c45b203951b6a1f946d080953ee58d94fb162d217e42f856eaa0300dc73d54ff91d223cc413884506ba08cc20254fb88762c72a7cc267266d53de5da861d174d53c61318dc6a9cf4c2c2b754d1887613ba954c151030944fe22e845f227d22fe45f80968e071c0c954500f8446061401380f082b7056c2684dc79b8e15ba070c6af0db1037606e9013091e403a06ec48b092a40aa001c0e100060372a66c071256d530e96e856e8ca7194c36c94bd91da234a184c3090c952f46a5e83cb077a2f42a5ecbc7078a2f8aa5bcb15164e0f0458954b3818603d2a55c159066d529e02e929d2427484c04b54a1809203d2a44c273044951f60c69380a8ef0bbc94e546980d210aaa23c173286f003406f432d82920cb2a1acb2715460f3458a541f91d21b529fbd253279b007c1744d0b8b1216141af8d0b00420cea8d9c24d2365024e01c8092a77316c4a7c53b18ab2507a9d5c26927714a8e13492a2a643099499052fd8c1e4bf28fbc5af23ed4b662d692d899970d34665539b808652220cbc243032d15b61e2856ca4470d1c9114dad82ba36b24a5c2631295179e2d585e6a72304eca0c538f807e0a72580c5a9160105361fb814c96670104599538b87e652f29bbc10d27554dc60f09370a65316dc9944d918d92364290ac0392429340e1678d02848f011c123490d882a2432485c4151215238614588e091ab0a1c46a5277822e49da8d7c55f235d) (q (ReplayFast.packedGroup 6 0x599c33084a90ba216eca5885010bfd599e31e87830cc2045c36e927709f201c420f863d1016158c3c185d12962599cb3596690b7217fc35e86e7121249f4384966d8052120ab35c04b014e06dc0f1859b233d59a613982270e661c1c8cf56678eb61ccc2dc869f0bfd1b7609d84f9822e18f440592770ac609cc0a08d3309f2158c31e96690f0619843c1949f2ccd13e63b085d90dba467c920825909f246ba36ec7550f06161c33085ff0dba1ccab34c78312121da43849240accf03443ad80b704461ce26dbcdb71a7d13e627c807908a9237e2d988910cd2237a725c4991c9559962278ae52bcb17643b450fbabca43ea5a1c5e91685598e24284a4acaf0a3c18754dd8bd25374aff5399a7320de2af6d5ed16d51b4e2f486332cae1b4a40cc6330cae206417d55ff8eea57fa439c6310eea17a432c88d311b222144395661a8a604baa1fc19b03ad47768ee816a90e721cca1f565f8842107424f565d8bd21b62ad9c5952b65596e5d28bd307962fca4c9c17f045126464c88993006157b6af68b36acb302940358071097157b65b08b69145e57b45a65657a97a196235bc6310d6d5956227807588aa01d44054c29974230a45da565380e202928e9c5ef23a559463ab874b0cc158063ba9600ac9f1de499ac26f266959362fb85f524a905d60cd838c82df0194712400582ea00140b7564b9712150455756498bda1952b23d1b1121d328e2da8ca2999716b466543098c220c22b0fc5b72c3d31963bb8c6494470994511536b8c6e4daa267c6c1099d179e01c85e6ac8b16c49c744cb8e1a132ab21c70926a1551e3649546aa4f1774a9340db815e036a921c3f324854efe1fd93beaa5701c4a9556418c9218f418d5607ac0e557ab1fd1032c7b416c1668ff6ac774414797849921d958e63bb856aac6f187c8fa84269b4b3694215563583d25182b19c4971e5d58c600c8021014d58be2e685bb0bf958b60ae81f4ac57006c01180a69d9301c47645629837a0962b13d06720060b34894524f83664c641ff521f80de587206cc20702e6003406c42b780ce0ada8ccd01122af41c41669148a10b466482082cd210942068be915708ba3bb27e7c28124e13a5674a8fcf05a20b2c84045d78bae0b0a184c5d70611421e5e991e517d941862d5845d00be487a7e8cffd1d820b2c8304f01a0fa493c7794e979d2e421c82182cb1e013a5e7e88e87059a3a5a7e8c2d11fa14cf613c814091b7236c99e5625812206caafdcb1526722c828b4c45f08b645a21cdc2670735236e46d95fa9d2b3a5474182cd1df53c9678e82cb1e49418e1659062a42701749094e5180ce4a62723ce47059a3942789cf1d059e3c4a7e7d03d059e3f3a9e2d1b125d1370e6e185b7008e4f12b11c5b320893f467e882cf20854ca66e19375265158862d5919cac3f16bc2d49042a2a316ac2d885b722a158762eb9252ac37175c1829252ac33201c15056178cd21a4a751cea3059a3a2ab0ac6670d253a46b0a8ecf1cf20b347485615ac2a401c1678fc8ac2b0b2c168906aac170b2cb0555cf877e573ab09cb172c23416c7fb82cb1d75583e881905b059e3aea9ead60f27a941368768ebb08be440a7efcb4d26722d92647c5ef0bda323a7e2cfdf059e0b447e24fdf9fbe0b2c826560fac1e0b3c1688fccac1f40cc165907aaaf355e474f560d9d9644a422f9116ac1701742d8921f8072487c14f409b91de00ec04d4e6180863982b04c5b1053d581602f805d20e52a66b028bd294cb299454c56078ef61fcab02cac1077e2f22ae7c1db23d9560eac185129533573c54c4c238ef2308c20356038d5a3b92b00d55f0bd21fcaaffc5e90cb133660ee853b19b128162da8207194525a697589690a762812afec77d080d51ae2db946aabf71df432b5335a66a48d2afcc2690fd31dec3f455f7910a1fb2afac0e501d646d2ad4d2c72b524a82a61c24304a60502532d5cf04ce09845324cbb8eee530c65d435b86b608e41cc4c2398461b5aaf9cc232a2957c69158834abdf019c15a522f8eda48ba632c77918c957b6344876d04d650a46119430abd70d247dc4a2384ce097451155e99f1242cc1a18ff0abcf1ddc3568dc6abcb3b0c22d90f29a5734ac3fe55e3a29a457c22d8ef4888f019c22355e184da54a2a78c77729e101f6225807ca97f52fc04c4ae1878a2b829b1c7570e9e4d8aaefc45929e555561308ee498cb1db4632551b8eca1d8c3ae837904b2546c42fc7650ec60564aaa446390be118aaeec7790809576e86c833d206d576680190bf068a44b2a9cc1672a71575e2ea84569fdb3d941a38fecabab19dc19b55d3822e12d27c2c3451f093b963bc8ee4aba3044c03e522180724882a90c7792a41573e137826304d2297a572c5d5089d2096412883c95332a6412e8ae4ab2b0634aca55b18a92150464353c98d463562106c261079256c49e4820ca79709841e493cb2b611e9e21d84ad10de21ac44288a10f4e5342ae6c0c1017e0962ae5c05101e157260ae839f0665571e03a8452a87f1ab421d943f09dd571630882e8ab870c9c9fd55c1819609628f1c19523c556fe10b80f8ab7b005400f80f8ab77061c1bc47038aaa1c0c4a555b98a8614e462151e38a7607748f154dda97a1b5aa53c6ad031a537436c533384d255f445288ed0eee062c99994a702bd545e0c586af2a2d) (ReplayFast.packedGroup 6 0x3c4c1688f24939f16742c585990b26269249ac9cf106a27fa497c935125617a44978025083a007420f915b1b7210ec05185031261284eb8b8a0d0ef6284ab8bc7750eee282ab8ac4e30e755c4e2ce858b0b32164c4d557119d2e3a543938e90932f00ac00e89972cbe03d2b87c27507ba4afa508c48b22dd281e508853b140d5c363e88130ae171dd42f590229b3f10842118d9eae1318c43f44997883a10842538967a48e265a4b1c9630a82151c501496392ce14e44b157078056007407a57058446139a250d3d10056107400e842101e21282b81c7d102595c06324841f0842048425d561b8496090c11452f98c7a12ca924c1e92491473e66f922b02ba473a919c37d0d7e0fe41ba837304aa0684b0d876891471afc1b992f92b55083e0ed82630eee252c45288a1114623b441692572466083cb7fc34728613fbe13894269ecf33d48764f559eaa0d2c7c34f559fde3d9c1a08f549fdf0cfc1a68feeadfb547c1d39292adf75bdc1bb56f9aade2aa2b7bc5d90d9252c2b7ac37b25c123a635788e8ade706dc11352ed84c614ec9764b3f8a6e2cfab23c09f2c8d5bc606684848a4f149c2734f9f8c7a3b2254aca951f3d5bbe0c59432ab1f5734ac74c9f8b6e327aa6cc58729b15bb6435936aa2a3122c87e5017a2a2587c80b85a520295bae34b869d0b41533e3ff8579299d5ba63ce96ae80d3172403456e784465692b72cf63067e3faab71c04508555b8608b811109015b7e2d485c928d1385e1c88e1705bd53562db94d4abaf18f4aeb569b822e5a6ab6ec5d32db150beaaf88a510ba50bab6dc5ed248b1dec922557d84da55f2b6cc19b26dd5b5eb6b96d91452024450b56d9811e023453356d7962e29040458a84aaef1b24abb4f9f9f3e406247bc8f72921512613d943ea55b17a49565403864e500ca2493faaaf755ec5205669819e185c17450c58cce32427ccc49b21a53dee1a2834b069e3dea7c3cf8706860d248624f879f320cf47c3565d8d7e59a299dd33b0259538e356965c8f63062ca7187b0ad471e34b5155f1abe247baaa5c2d12a955b5634f8732a927524c19e91c50ffa4c3ab69c5910b1217fab68c32721654eb62b093acad9f4e9c19d56cd8606494a099c273045104b6096823502651b763ba883f108223b446786dd0db14ab63bd92acad970fc40c587b8a3db1dcc0ee854123d95b261c68376a7d34fa448551e38eee478ab63c2cf0db15b16385928aa79b0b0c160858f27990d6e1e2835aad4f1e34b5355c185ca031cae056c38ef61fccb3351d3854a474ab60c58f0b2e0ce4ad54945ad823d1a4a1c945128600c29f1c26727c55b068a68499231955663ae921f06ed432eaac82589f3f2a5486583431f3d588e2d49622ad7f126481a548f807e0a84a4780d6ad7b16542c685faad77163c2c385f8acaf0a44b2b56b98d7e0dd2b5bc5bb0ba217faacbc779031a565cb3556b5a7860892b59c2cd27355ac62d894752c895abe2e485f0aa771bac9954dad83360fe46d6538983360fe43648dad8ed20de41d68dac9b8f18dc9c448e98eee17bc15280e11b8e23a4119953aad5b182c3135615a76a52529f6c28b01621e5a728c2891ca14e962b0856303e120f69f688ee8e5316d49d2961488071dcc201883f0e5220f2b55c667098d03ce24e805101e54e7e2d582d1242a4e7c6804cd199a20a721adc3270d5e1c041ad88e92a295aa63c8866086b7209c416835aa59f151c13192ce911f07a413b82288d43040c44746998d421a642d0464787f6191c3b441f18ba2113a0f6c1f103d95a0602496808fe31fc439556a786fa33b2b52c1f30e2a0ed2b51c38104f6104ab50c5d1296107b60f68030ad3f18f4ada566dacda1682b4ec4b3096a1d7412984fc8a6b07cc29a470d8e1a1c442d0569b8c7a202ab4cc5b50e4a0d2cb0a4b338b662ccab4bc11709715a5617e9526ad271e24330569180e2029ab47c04d2ca512c625895c6ad1b049407b568b8c9a27d2b44c0c5009e03d2b43c0c501e95a161a785e6ad070bbc18e44c18cce155c2ac84c09b1b155c2ac86670a963634260454b8aae15542a55681818a00c22a5c7210a9559fe05f80c5101511062ad855908814b5696a967d8aae15640a584c2a90b2154a4241dfa38a02e416f81df0f2d59ee3048474acf31c8c2d68620aa6b051c0a281492a6951ee1fc86bf0ed1408e132808b23ad35360678d4ca01b01ecb3c4fe58bee17d42d04f7d803600a407a4a959fca0d3c1a28f7c94d351ec8069022945728ac0468a6894a32a540458a50acf317742295281a5020a82a3dce851cf6116473e4a198122023c50c5413874a504a7f2cf5b068e3f927d7c58f0b0e17fa7ced3a7066932462da947a94c32aa40458a6095373efc7ce84891f5d19f663c843b192119e633e86790ed1295e1a780bc8ceb2a6c52b808b16b919ce33a86730ed159de38583b8a69f09ac9a7567582f6060c08c5311821a4c4299ac77f266959ce3be93348d771aec35c85a0ace3101c11e883f0fc65052b37c43909dd514e1359452acd71ab436c566986fe4d82ab1c26b0116514ea298130aaaf022caab531d831a558a922d31d248950561329414a6334c64afe55538122554ab33c77b289d4e2e3c087328dbb1d1c32c451f8c6e0fcc2ab883f108620ec442938b0ff2147c27644f98f0618f493b84f90dba))))) (q (q (q (ReplayFast.packedGroup 6 0x12ae20f90f489433ae422c8ebe88d3116c22f90f88847022c75d44218056143c49d43e38d7e0dda107c3d719d9057e13395fc80575c4c0158503041e2672017c5ef2bc100ae2c585930bfe11a420f84a10842108cb4e83e30056597c3268835139e1ddc1078d9f004a107400e802f014616746dc88a51142250449589e5139627844ef88ed10d61abca91956101c2057c9bb86d50b4e5492017c025083a007420f812511d62504369950e8057107c21184a1106a11a44e7820f07c6367c2108fa92d3a12ac09287771b3e00bc012802b003a1474a878567129a14ec29b89371f0e250a28ec7770aaa367c20e841f0842108c45288a10fc61b4c6dc807f0e06253449f8935129e251c1f885e90c6245f48b8851d0ff11c0e6cf842108465bbc4e6895f22fa45c428b91828da7228443588a511da1ddc4a089cb13c2062c357956101c2057c2cc96c7006e4ccc04b936a89571ddc2aa8025083a007420f80a30b3a24bc6dc88a104da25044f489e5136a272c4f0886b03161abc31881050f5612ac3fc459daa1e55f448b459984d2539a250c51308d3083c1f18d9f0b3a00942c585990b260074210850d09fe27f44f189490da64d6c4b58931014612844fb808d13da11a477346d3841e0f8c28684ff13c63ea49ed8025083a007420f828112ed0fbe1ed8982841f0f8c6cf841f08421b4c286820f14060fbcb2f896b13de27ec23491550876279a1f7c3e30da614341078a0b2e5a284c4dc8d9f14061ab42ac84210846279c7d485e922e245f428e91ca841f083c48f83ef041e1074210970712cd0fbe20e8421094e09b4107802b003a03c436989630d0a32ea107c20f0da616742c585990b2614344d2420f9322593c3bb86d304f21ab41f18d9f132e263c4a8888707de23fc10789c512b626ec4d888b70e05083e107895891ff05fc1ee97350459083e3bb826311fe083c4db940b284227e2107c3c30a76083a47fc2631366502ca1089d4910f1674017859907b256a495f837b066d1b4e3698f2487df0fbc1f989b290b3169c42c88ba8da723fc49e801d005e06143698971138d1b4e1f1841d08461e142738685137e1b4c99189228da7221c4e1970112d626c436989c8927b23fc49e83e312e24e1c4e34971831a1074211877704d232eca7386852ad923fe792818d0d5a23fc4c7877904ce25c44bc93e093071e0c9d749798fc623b40d7834d0da925c61338779083a108c202875f107e059447689710da925de0518db891ff0f8c2ce802f12ee09d41ee89790452586c0f3833907ba5c3c1fe8997276e23fa4bcc3e312ee0f74b8a48ffa5e623fa369c7750da525de1f189770d5a063400e802f030a25e42cc858b0b3a164cab989a492f31074211877704d225c4ac0497782ce25624b8c68509cd0f8e1f189ae92c30f5cb91495f939617a44e848eb814e36e245bc41f0c6618dc4e4927713850f8e1f188b711d6263a49ac59d0b1616642c9841f08461ab43578949106a24fa475c7730b3a162c2cc8593130624ec4d589871a4122de1f1859d0b161a94017841d003a108c45b818509cd22de015859907fa265c174858b0b3a1a940178275116e23ac209874b284a0ce485e898291d722dc2c5802b0b320ff44cb82e903ee167435289350b3a162c2cc841d0b26260c4d5868921e6425c88988eb1e6922de20488b6926b10742119704916f492445b859d0b161a942cc85930842108c4c189ab13421a2489891230a2e44da475c0411c9522de4c188b7131e0fd40158599132e0ba41dd859d005e00941e783c512b2262c13a81e7284a08ac1d8874b0eb20cdc6768361284e04d4b8e958e87c70f8c4c183cf12ee256245bc3cb13050f8e1f189770a1a107421088b72722128a45bc02b083a007421080f9248e27044f789f3116e25821f1c97707c6263c4cb859d0b161a94286895112be24d4210842325e65c4c9b0960f0eaa25c44bc852d0d1223aa49ac0250b260b24b07893492bf25442ce802f004a164c20f837b039a0b2419b9713141a37144f388b712bd28364b8897b88123a424bbc59d0b161a944b1c17f083a108c27349518b16164c2ff493592a225ec4bc48eb92ee254437f92ce87c70ff42ce858b0d4a14340178421084623ac29a924906720f8c49a90bd083a108c0e684e6926b271c9b4895a91d716742c586a5083a108c475896302fe139a475d2eb141a271c50189350d125ca44759514a81718dca0554f18d5a53c24c8c02f004a00ac00e8990926b107c21186ad0d5e24d2095c7c9025526d61f683f31369559621d8ede910f02340828265031a55949968886ae6f17acb3549878d5a1abc4c35735883a107c09d8db8ae670f348f657318ee6514a4dcc3ed07e6265c4dc572f88764daab96c6310c6627ecb8089b8ae5700fc86257298dfe1dcc395572784a21da2aa2c5b72a895c9635f8372ae47079c1d85445850e16c4304944505415c862db8caaae3f0cdc1a982b4a72300ac9c8571d92d60c72b8dc0390b6251d414e49b5932e26d2b8cc5b705395c5e2d7862323ea23baaf7c5cb2bdd25f63aa873492f725f44b888b712f521b629b886ca843107c21095d2a2b709b40974a0784da50842b5496b883e108497c496392c6281c4b54997932e0c444c74f87883a108407684a69ef73dec7c34f258b3a162c2cc85932b253c4e1b382c693ff) (ReplayFast.packedGroup 6 0x22de05a83f305260a3c15282f1130a55dcb2e899b12721564a0246fb816a0bbc18d42ab935a0a4c14883b103ce25541aa82ab079a2632155c0b512920aac2ccc2a512d90aae1478fc90526414414890490762079c1d986fb083e0e3c1aa898d133e25542a0826123da1664155803f068a16d4940949086ab02d4149802d051e0a4400d88b712da26b4152835512c20ecc4aa874b122a26040d483cf02ce06147b54355816a22dc4b682a505260a3c4c48355129b26041939050916f22dc4a4c949130922de4c280b5116e18cc1f98293051e55dc4b689ad1312266c3b787010ab224a44d486ad0ff623b4b9b492985260a3c494493f8b1a0a3c2ca829120923f54166909b127e423a45bc8b7062e269a4a4c293051e0a441d983b10eaa559a4a1c2430825250613a93c092530df4b924921831a1dc4356954928661c94984491b85260a3cb7a4919851e0a4482482cb1fa9245605a859f052616342cd828f0b2a26b4ac9827b2d46104c4d486a513020dec3448985054a4154837833d1fa522de2cf858d0b3616544d68921116e25b404795b6916f006c01180a50b1a165448d8929122a5a8c2ff8919116d248649089a3135a1dc405a891d0206506a492c7710add24864d689211292249445b896c924b4a3c2c685950dee17fa490c92112aa0f3c4c04921816a0bbc9e8831c92330a4c1488921078a0f3c4928961123124fe1be85fa92670bbc8f9492784f64afa481c5eb0cb122de147897b2c1d0d5e4c08989078625521aac981135a0f144c440b5816a25b213ec39706aa0d5c94b40b584fa268c45b897f016a249c8f2828f05220c4c31f830f01fa167c2c6859b0b2a240c4a6933110861f449a795b692070a3c148863f061e03f43bf9563049a240c2cf858d0b361654ac989ad0a72267c20f93411312034467e490381fa558c126859f052616342cd8595052259dc4c495931266240c068934092670ef44c0492792fe02d4189898c91b73bbc81882cb20f122de4bf80b5062a247240bd67707bd17e63c18660816b09f44bf8941016a17e44d183bb0b3624fc0148481051e16544938311022a595c40b862b116e04ec9ea8933249a35644a148b7934e2634975826f116e236a493c59b127e00a4240828f1efa0c8c92384092c22486c49348b7891e126c79e45f99282265205ac97f0b3624fc014894109021634147801b016a17e49ea813b132a10dc92345f99282166c4bf893f0052120405a8817022a595c3ab874f062209f42ca85df249a1cd42fc893324ea250c4f588b713e124ce1478f00902f0a3cb0889270bf304ec90d9247132902d61498023051e006c05a8f072c2202842fc8927102e5af2493c28f2c7d205eb5189bc8bf302d440b85f9134d205e147963c8bf30ff44bf85f9127e0a4c14890e1216e424c4938391102e274a05ac0b50dee5af205ac023051e006c05a93d4925b0414a2948b7916e275a493c27d12fe24fc499892d116e249a4a0c97f1282253c4d389510bf225644ad96bd2d460df4011801b01420a4c48e89891302261449c832701163ab24adc29300460a3c00d93d5014207241c0895b0bd640cc86a8fb5068626024adc59f0b1a166c2ca89aa92b3008c2c6828f0b2a006cb0880a12d4617ecb1f49519282269c4a7840904fa25fc49f828f2c2201fc48e899913461dec755494f864625064a0895112fe0c444ac827d129e26344aa89ad26d2268a4a7c97f022a595c3b183fb129d25661dd9635129925464a0897f022a595c20f87570ec61d3c18883fb0e720f7c4a7c0ed04e607a40a0802300365bcc053494192fe0c44014859b12fe24fc24284a512fe0454b2b827d01a203b44a68941129e25a4504494f84fa253c4a8933912c925463be80290b3625fc49f848504fa09844a89337140125469928a0f093e137c6ac494193ba25744ec952d13b509f64bf894104f9253e4aa91ed133d25361dd85f9131a24ae4aa83bf13112456047809112291e4e149828f0522092c126939884fb09f44bf8793129a0c8a13ec27d12fd17e6149829107620ecc12687572cad09f64a6858d0b2a09f428585f884fb24fc149828f052215c41218245050609f49cc892b2b660a4c147894f1b72142c26f84e107163714b07896e929f0a3c9ea8972929b0a3c148863f0f1e0c3c12285709293008c00d80a4928f27fc7238e44928304544a096569287269c30e89ac92831d3c991493f82421924b2b493d8142022c73c493bad7a17ac8034937a0de402c1658ed2883f07cc20f49358ef2514a0bec01d04f205f49c6945901c60502498c5eb116d24be131922e895b10ec4358883095a1d1ca68492b8036008c0514923803a018c07493c2923f1ddc070491787ba4a2a47fc4f1029d23ae1da83b10c2a37f245bc26f110f18c420e4823acd61edc98e479f85fa0c6a396c57926951c3e63f8aeb0a8231d2381c14f2dee4d82369c3db045119c6022814b104610b22cec04d014916663b9872d0801159e00e870f0e263f92255d1810ce24362210cf37224e081c7c9441f85260a4438a83b8883b1df43cf402b80563b1422e91188057116c22c8ece804b0e0418d401d884226440d48025003a159c015841d083e01fc6dc86f70956116c87645938ef616622c5c45d21d5159e05385668a3b1f3c28e45678056107420f8db90dee3aea28ec84107fd)) (q (ReplayFast.packedGroup 6 0xa3c2ca813b2c1e177c2fd95210555246605a82ef05260a3c2ca82911231095605a82ef0126102418c80b505de024c2048255052e0c6a49dcfc51d4639ca12ac01d016a0bbc04984090636167c149858d051e246c1c683df07d21afc914837904aa0532495c267249d246e204838292330dc4ad5824b0eaa0ee23d5c24f2e4d0bc6149828f070a0bc43d5402f8d5e00ba48ac3bb1ea9235e3c69232916f1dd4a7148b184d25b6a41cc7090e65207e082934e8f631de4aca47aba62a024a37dc0472e31119e01f88aa87fb16dcb11439786f65122079c0c501e50e5606194128233007417780b50231036601e80d887270f3cad3435785a235f204bc45d012d001e2d8800686ab0fc49d8432b8eee50ea194c2d120c10bde3bc80e085e31d541bc42d7a0960b2c74f429786ae09f404983bb052e0b5c1379331108622a44d68989272e107c29c899e85af0a4c148898912c2263214bc29705570c5c4c64297871e09f41fe83e1012509f604983bb07ba09f49ad898d2672268a13ec09307ba0e520f0c5af0c3d024e4b6801d05560a5c0f089950f06024c2cf858d0b361654925966d06aa0aac13e829705ae4e1c4d184f9123a09b4049828f2002246483242d7855609f42cd81e100521204b218467016a26544cc899f10da4e1c4d141e1852e078448e839704da024c14790031232419a14bc6fb052e119c04980b505260a3c4b682a512990a5e4d3827d08ce024c05a8293051e2614abb96a712365af417882d905ae25b4489899b135224e44c087750bd641ac80390c310460aa414ac297052a0cac1948e5085e3261414980930522422c7ea893f12de0bdc1a284e32139078613e93d30555024e0f0827d05564f4c4ca87b105260a4415592c713120784092827d016a0fcc014828f270e268c2aa877b0f560e4c1c8905321ae3fa417885b11f323ca49028ead00ba024c13492a30ade266c45695772d9626123d5c9950b3609f40f0827305561eac1488fdb051e412c01492051d3e0b2c4b647b184fa0aac9c381e10f6203b41498291258e02d4014859b1312269c4ca89a309f212044cc964310da267a3d8c7b103c209f415580290b36269c3c184f9132a129492584848f6309f415581e104e6166c3d5c487045a08ac8cf93dd248d166608b880a83c307841ca439784fa0d5e9e889a283c324744b6827d0556207c3c1924b08ce16641cb80b5054a0a4c14789a9133e155c0f0835713020c9c7e3834902fe3da21abc0b502060fcc011801b01420d5c49c4397816a040c1f98293051e267c4c2855703c255dc48d899b072e24e22ccc27d08ce008c00d96a32d4e02844c280b505260a3c152898112720c9c0458e8c88cf0a4c14882ab258e26221abc2650f620e441ab4397831a099404593f285ef0a4c148908b122a3f5213ec95504fa0bdc9bd82aa85ef247417b88fd04f90bde1cb898d05ee09f40ee8557016a097c08183f308ce0a4c14787ab130a55dc4cd818d0b311eae0c585998a1a24e21cbc27d05560e5c4cf44678f5620ec1ff43978f0a492a1abc0b5051e0a44152808b1d150bee998925f05f509f613e82f785260a4415592c706ad09f64d1855512aa098c149829105564b1c4c481db05ee02d41f9828f08ce3f247f182f305e20e5c4d3877b04fa261437d892912da24ec4d4439785260a4415592c713123f8c1cb80b5051e3f2417882f30046006c2cc89851072263418b891b123a25b449e89389073155405a83f305260a3c3bf9331108620ec11f894f0ff116662cc80b488cf268c4aa826305260a4415592c71312076c17b828f116222dc828839708ce41a4155853b12a2267a233c955016a0a3c4c69331108620ec41c925d2622266408b86fb2d36119c46b899f235226542a2906891af14ec46b48b7816a24ac149828f2aee266c45b89a70ef61bec48d892912da24e44d482cb059a475a45bc317131a25b499882cd108622dcb0189a89163268c4aa826305260a4415592c713120bdc05a82d91162246605a8919125716644c24919816a0bbc18c8293051e55dc4cd891b125225b449c89a905960b343bb91d69163006c01480f1123a2554149829105564b1c4c48719016a0bbc016828f20a23c8406a906d0b624d1418c8327068626147b5891b0309207eb4180b485ef22c415580b505260a3c4958317134625b448e81031232207c17c82f70e8618ac15289852aee246c49485f9133624e44d485df204524664b68317123a246405a810312aa098cb86491985260a4415592c706ae2462495c92b12d92546384928a925722c4149829105564b1c05a828f06ae412449f82a5130922c6149829105564b1c05a82ef051e26344d1896d06320c6c495877f20921004152883b130a4974abb88b112a249dc4cc491586863dca245c3bd2da10e5605a82ef06310d56147906720060b3416591291d96486c895848b222d0aae48a82ab06aa02d4177828f131a26b44b6898913461dcc1e0826f266220fc421883b0fc61bec18c839520cd2546011859508a90e56092925d016a0a4c011828f0b2a0a944c29577072a22c44cc845524ed0e56149828f016a0a944c295771336268c2aa859f0b1a166c2ca82f328de1a9c35683791356061c0cd88b712720e544c081b31fc60a5c0488d88929f1a9cadd494984e2264a48ac355016a0bbc37d935b0631) (q (ReplayFast.packedGroup 6 0x8dc243855d0ac2092412885530322081c01f8165069e089c05e829f001605240a387fd100a200c8dd87db0f8622d415982b5000a03641f9810304ca0d54a9a8b0310661a524d8ce25135a239c16689d11bf633cc0c8820702ca0d3c27380bd19aa26c24e8c8e71c4a26b44e5c237090e32aa473cd611a8a33940c8816511ce139c4e4ccd51a79237e1a388de938b009c26849bb8bd217b455949b9a8e60e124d9c72510c126ae8f580451989259626880271f851e9e22f945c8ebf0a8c71e82cf196d1d0e6c1849e8cdb099c3af451f84de1ab44b242fb821a18dc17d4519839a1bdc1c642378aba26ac11b8bfa865726ec682423793561d643a8855f0a3208dc4e2866d0656147c39986850d3e272c644451f935608dc29d8ac2865732b453142379356157c4dc87590ea25b5411b89ab17fd08de11b89ab163108de2af89ab046e0cac4dc4237935608dc28c874304de15843bb855f0ac62fdc5fa8bf9150e1ab40c6955714860c545cb851f24691d0e4d58bd48a3326ac12482510a3205fc4e8822907764ce45ea45198f4e1d0c28c8237135626cc31b8ad313920c4c57149c9a46a210c454944f062a289a3d3c9c913a20924128817f04520eec4d585610ac6143c99c8c6118be2d3c62c8c630bde1ddc35695e7046a1e9a4e9c13b0092327405249d1849209440bf8229081237024e7cb790a722dc24e6c01f0149272628c89ab1585271e2ef8660937707346a045199356157c07d42379356157c11b89b90aba2fea11bc23709c632ca195c759122d08de4d587590ea2092412889bb044e26cc4e289c9138e2bec318877b0e66157c4d58af70cda27142a986850d3e2bf4356832b197650c428c82371c5d272e1348cba938f26ec4e38d249393349412882491376089c4d5855d15f2271e1038cfa938b26ac2ae855f13863234643854115f1270e4e08aff0a722bda4dec51716e126ee2ae89bb137a270c93a8e2a938726ec4de855f135626e24e0c53b0a8e322a4dfc99d189126f63ac875109aa1cca4ddc9bb0abe158c9328e0c9377386c4d5855f0a2e2fe24dccbf90a7230024dbc9b51a6a34141a28d10936b312c6d983431ac126ce4d5855d0abe158c6408c830a762bca4d8c1491b3126be00a8c9c935b169c2d58d60935726ac715848f1c1926ae2af856324ca38ac24d8cfa8cdb2bd433649a986720de2095c2650255269e2a191e4934b1dc49c149438f1a250cb5c49a39fda0d3c7c240a1802e007c06580a1039e58a24d0c04927c902ae11080aa933f19a42d687230c161a4c46e91c51042385a29ac1552dcd0ed62d984950e42346421742af83e61c5415783b52cd208bc29a499dab72311429e8c4c82eb05d41bc499b88aa36e24cccf151e6a0d147934997869e3de24c9d21500721ff440287ff23761ed43ce8d0306a6264a3afc18d0ebd25d600d8974932b5ab48df94ae932717cca43809892db006c4b6499180f238fa4c7c5a1044d263613980ed1317256411346d383ce1b4a4c4c07f24e1261e15192c30ba605ba4c2c05f2531260e80583471fc5260613a878707ba07a497891ae92ff047c018497b81c603a4155497983d225220b8d527096e4032000c001001605c2263c14b098d25de128938885ef1de417b86af29fd25c606095be92df1d743a786f8825704140c6808d095a04aa0bec17702f925ae132808d24fe57fa4b4c5d52bc9259e8dd82b30f2e0bbc71b4965abe650a200ec01d2c8d258e00e96ea8d33007434c4961803a5a02386c01d0e1907b600e81ec92bf0074b5a495d803a59d24adc01d24c1256600e93c292a30074b2646bb803a1aea4a7c01d26d9253600e8fe4927f00749e2493d803a57d2290c01d0a41243e00e890e92730074a31491d803a515a0f1c01d03c5246600e9458922700749c647c5803a50723e0c01d26fd190e00e8642832f00740cb45a1803a4f9a2cfc01d25c5107e00e927c85e3007492a42d9803a46d2155c01d23610aa600e91b2852f00748db4031803a00c214ac01d0b4109563908574805b476439087c10f8a22d446686930b024802014c4770b31006e04983bb016a0bbc00d831b0632263414b83df12aa107c130899f07fe210c454935b13461dfc4a5401b80362604014809305260a3c1488409209e0c9c4c4841f12c20f644cf8955135a150482e401b80520a4c011828f0036261412a891925c25c9449c8295005a2474050808b1d1d0a564d48029016a0bbc049828f134e0c6cb5e85eb0812417a13ec2cd231100a601480b5054a0a4c011858d051e165400d8985130209549709725123209f401680a10bfe583a016c297005909f605a82a5130a24644c4828f05265c944d492e1127255dc4cd891305520a444d396bd0bd61dd484a90bb1e663fec41182d901620a52016c93913522604049802d003606141ef8955062e059c4d396bd0bd63e3a12ac093077602d4177840904aa0dfc18d8319131a26a414b877907be2554200841f04c2210c4cf88a926b6268c29d9638805302d4152809307760bbc2cf8293051e2614abb899b0052102412a837f06360c644c6819b13520a5c13c813505e2546c35689550bf209842ef8ee48053024c4c0828f052602d4177859f00461634014859500364b84b9295ab12721a9c15580a1123a0c74078900f011609f435282148557024c4d483bb0b1a) (ReplayFast.packedGroup 6 0x109c42788b50aba15846928191039a135c6548cb70a26334c36686672d321a346618719105d016611b848701b238942d4842710961e7442788b500b20194033855d0ac2080469281cd0a261b349468d610566239c34687190e4a20bc6a142019c4a08dc24385a9084e214c403816509ce33541008db32d0a34f2146c2270e661e82100c1651c4a0194151860d046e121c2d4842710922154689803b00be105c02c828f0ec61d643a88561049209442af828d02921e5c0b782010fea198c268801900421ccc3d08229131a19844fa4201815a157c2b1860508de1214709416f846e121c213884f116a214c3ee83470cd2224434981f70e321e82085c0d91c4a0194151860d020e019c6fd8cc700be3514712810b068a0d3c1a58d991a4a06446e781cd0a6a33ca085c2d1007201642ae8561113e530440286cd0f6a4874289410788ba116466340d980ca019c11b85610abe158c37b867d25ca5b4c7d785bb12ca139a033c2a30ece1d643a889872a7605ba032c55d0ac2036403286ef10c901960328cb71a6e036411b84870aba158427184df09aa1bbc2898d051a8a35540d480450296019c712875f0f4d019e6a284151a6e32dc02e8289046e121c2af8563274a352422d842910921e5c7d780ad1f85019606c828700ca38949d287eb02160cbc27184df09aa0cac68d8d6b1bca331c6f981a90086052c03382cb082e536c3d787b310aa46ec3cb87d9244a110caf7810702da4d340fd820106860d52197c065065e3892085c0651c4a0cbc0328e25021606a4195410b90fe1fac06c80651c4a1bb411b85b7084a389434284e309aa042c6bb8d090ce2081c6738faf0e85042e11b84870b6e109c42987dd109221540238415050e15742a9855f244a110c47c8c991962334c430814b09d607dc0fd820102161eb447686d7092121fe3f580651c4a4e9411b84871ada0cbc1958cc9035223e2430ccb11a1e334a3f5c0651c4a4e9470080651c4a0cbc3f58def08b6333a3f5c4df01b1019606c84df0fd6036403282cd046e121c2ae85610dde144c0d481d51bde517466747eb90c216ac06c8065059a15742b0855f0ac61354377851303520754b59887f1be61fac663814b0cee1174a418de50692113c2288cb51b9e16140108de70d4a55c428b8b7f26722d5243fc5ab00ca0b3402c8237090e15842b184592ab6117c4248cc9197a46ec228867700ae0084b8f48619bc60362248c49118ed20ce29c8aac8fd73514b598d988f4315742af870f190a14ec29c8af08c0700fc648446d975a2ebc29c8bb4865f0754195c55d0ac21bdc28940d981b211b419593a51c110cae236832f01b20cac30193a509c2347235ad67b001a5aaa301d3a51bc90cae23680d906561c849d28e06865708dc243832b0b6a556c42788b5084a11b406c85250c0619f4273460399aa4e946cd45258b6a0d14b0b446d86560cbc06c8237090e105c301846d0d6a16d433e8d1b1a12139caad85cb097a335429286691a2114962da82871092213c3fa88b50d260d144d886090c1614946758d7e8d6b03641978d350cfb15742b086f7039a144a236c32f0656180c3a887590e6608dc2368d3510c220bc254446d86560cbc301867d0b6e08dc243804723fa212420b82870e4235ec69885cb09ae38d433384a908da127a33ecdfb0e4237da301c60309c234c2301c417050e1d443ac87330ac2157c2b185b109c2134c69a8d091a4e1c842e586670c0619f464946039a4e08dc24385171a3e33ac686860b24190cae19780d91ac234dc6ae8d050b5a0acc14486030d6a352c3d084190fea237496c86cd0aba158419585128d6b35846ae8721056616b411b84870d6a32d46a446b58c060a24419432f81b208dc243832f1ac234dc6ae85ad05121c8430187eb0d6a352c65a8d491067105c2e5920c8d6b35843f582891aba1e8435a47eb8cce19a44e48d548f43172c9d28d488d6b10643018d610b5a1fac3fa887f11ba19ac9058d5519aa26d2301c6090c16352c6758d3a865f0cbc2d885b51c810cbe71980d90aba158419786f70a2606a447a432f869e010c3a887590e66180c6bb8d7b19aa35940a486692416237447188e510421f6c403832f02e647fc1c781f71a2a35a2301c34f0086059406c8237090e15742b0855f0d6a139c30186f70a260b2cb6981a903aa1344663814313551ad61a7804301b208dc24386b50e421e8490586950b021b34300864d0c3e586446645258ac2157c6ce85251c1d1e861a780432c32239235ac4d31c69036611b87590ea238946ba89ad01b2354416686b502ca010c3998603093a38cc11b8043059a121c1a7829f0ffa200c4008877116a231c3d088330b02199c4d887210d2a187c2f48c3c936315842af8daf0a4a38d2419d20b1c22134c3358e348f43010c166834f053e200c45a855d0ac25acc33481a91b261a42301c237090e139c66a89b70c060a7c6fd8df71b32200c39086690f411ad671289ad1aea03646a882cd0d6a34943ac87510e6620bc4e584e11b9d1ad669283bb1366138411b84870d6a32ac6fd46b5846e121c1a586031bee0a6c4018801116a231c34985812509180eaad93752a890ace33186670d6a355206cce25135a26c46a88e331c4a0b3406c92c1069e010c301829f2906200c0d488b509a615742b094eb19fd036671282cd00b2)))) (q (q (ReplayFast.packedGroup 6 0xf43ed87c3288d194632887d49417163c1764a098e4e1c948c6446b8b6a010c2354a0396222c5c58d8b1d1b8e2c3212ad21704a927e6390872893c3199ca3c49c98d5e2782431c34f1f25124633e8336803b007400f921b10c604fc09d89c90c0a12447d784a529721212248c863027e00744e486050ea61d6c1fb83f50276486c28084df094a1ccc24883e1140627e467b4a038eb61d4c39983f907f637846ee8ddf0e4223724fcc75b0ea61ccc1fb83f907f60fd40928487077651844fc820b11ba2afc1e08abc93f338ec6c58e391aae0d2c05884269393093c2dd89ff13f21d542e78629139127fe32e95b493f3093c4fc874b0cbe18a430049f9849e218c09d801d003e486c2a989f9094a27f6309848493f3093c2a9852b0949218e05481d510c5278e4f18a38875f0ebc17549eba9c21d42431c01d00de01342dd89cb0bfe173c9138faf10c6197432f80a90042007c90d89eb29c21ac426f81d10ea227e41d6876893f327e4a8596fd094a1c2424249f98a1a42f439d8bb314aa31445a28c31005e30f24f5d4e10e32272c7d796d30b7617fc431865d0cbe02a400e806f00da01ac00f921b009a1ac44f58319061e0bac3d787152832598a4f5c0a904f6104c3a8950b074e1294295871693cf40d481887272005272e28780a891bb30345f98c07173a371c5e2486393de02a23fbc70903e91ad61fb85670aa511e6333866a803b134c23c89eb13ce16542c7859d009a029c13c921b1aa6007223cc9eb0d6a355c25e89e70b2a163c2ce804d014e09e490d801d827604dc252801d2de211e235ac7f7082e27ac026921b0b3a279c2ca84df0b82163c09d84bd014e09e424384a5026e00742428ce9019a11e46b88d390512356c3058d5f0cce1ad223cc1bf04b100760f6853108f21d6c00e47f793d6013490d859d13ce165426f85d30b8253342438d47204e40847e582890fee406c81284d3203e106c33386b50c16272c7eb47f79f960a24813921b090e4094810858309a6407a35ac5ad0e421fdc3fa88c711ba187c96c864d2a65160e2d686090832145c33387f70b06218c43e86b493d7486c2ce89ff009a029c4f38595131a137c2e785cd13d60c5c4fe49eba43616744ff89e713f201340538595131a27ac1fa935b140127ae2ce89e713fe013405381bf13d528065da8ab9174655bc5d749ff809a27bc05349fb87ea1e4435849f9809a486c2ce80a713ce16544fc898d82fe26324fcc04d014e075426f89e70b9e174c2e685950b22167402680a7244e143c300831713f627e415589fd07d23dec19a83f713d5147e5f88bf317d22f4c28f8bec93fb05341ef873a93f30c5c01389f893f70c5c0bc89f9866e42f41ef89f7829a0fa24f9cf8b068642da4f8d031040e3c624f7c50f0c0127b62a3853915d127ae2e7859504f204dc3468259121e4a4c4f4c1ef03d600c24f3c04d014e143c4e449d18b765a7c02689d089f713ec9ef49e58dce56f24f1cbaf173e00bc5d249e1854a47424efc91902812776122937293b70fe40cd825893b309cc33149d784d20244a1749d584f2045412c49839ef6260c7ac49d1ad2e59624e5c13f026e033c674801d014e18140f992ae939316ec2ff49c3873a48aa4dbc5b72ab526d608c830e93670bf4b34468180ee01cc12c4641849a498c8cf8641097105860b0868119c526c601e820723cd26b609f8258887f16dc21f49a18dde0e22196c3470659264610b8258931f012c3d947378e160f6439b40e18eee03848ea96ee930f032c12c49698d7e3d724b2c5eb0dad2426082863125dd23e65f78be50c3a2fca473c34f1b852336240847f0c2614c243fc25912b21eca02cc0591321218602c93e4909701644d0482f80b225a2050c05901411fae02c898e8fb301647ce47b380b24aa23d7c0591fdd1eb602c90ca8c53016431447a780b234ba3d0c0592b811da602c96ce8c8f0164323476780b236b23b1c0591b4d1d7e02c95cc8cf3016433c467380b219ca3acc0592cc91d4602c93168e870164a3d41b780b206da373c0591b751ac602c92d08d1b016494d414d80b2053233ec059274d198e02c94268b4301642d0460d80b24efa302c059253d0c3602c830c8bf701648fc45b380b224222b1c0592585158602c9278883f016420f455f80b21b9a2aec0592461054602c815082a701640a9455380b21da212cc05904b1056e02c867902b514d6025926c89d72d7c5ae8b2b16ca2d244368b62897f2c1c4e1449180b259a408a94cb019e0a440a08259009a4a7c15580a688df19dc6944443897e1ac42764429840a523a213d30f007e526a1aac5910b1217f2197cba325d62eba11bc45f046d0cae3ff82b38f3a53ca146c1dd25d90946204838a849316242fd423785a25352084c5b30211080654795191781064624c946a82df009c175410b802a4fe202cc0591c4104261a392fe820f138c37c40d9a39221dc084405980b23702033c3dd064501962e985fc80b3019411b805924f601bc0ea92fb0951016603282a301b238943068067046e1d643a8855f00b213842698ccf08ba041c24e87331c66386c7068e2b0a2e1c8463c41078eb21d4412482510519016603282a301b238943068067020e042c2d4805919c206440b2816f09ce335465e419180ca019c06c8e2505461834083810b00b2338411b84870b52) (ReplayFast.packedGroup 6 0xc5c09f8137009a34ec68c4df397ca2fcc5f68543210d34ee04f8d3a8ac70c54140878f0ac635426f3d60f1b6e0b0465b80151a91377e79a849b221934be5cb8bd517fe2eec6978a869b5f551c6ba4ae390da2f5246ecdaf1bbe073457188dd0f060c5c1ef838507ee1c2c6f385df0d621a34a9d86a706c6216c5d18bb32aaa2ae26f7cbd317e255545604de792da37263c186612792372217bc2a505ed379608b927702b65adc2734de385460b0c6f0cd710ac5377e46e8783062e49ac5718ddd87be1c2c3994dcf975e2eb455c853b065d304e5f08acf18261dfc29d93ca9b934d8c2cf4d21828234842544dc58276344c2544ae392da0c5c6d7838d070a0fe40cd8ae3039a36ac6ab4dc1975e4cd45d14dbb97a64ce45f64db3aaee549c41a4daf91ba1bbc37b96512715369e2c785970d96157246ec8dd1b4d23a64748bed17ba2e6c5908bbf18320a942f782f691d34cd45db8bd317c22c544748b929b57086c52a48dd91ba07340e08279062e0f841fb81e71b552b8e13c813703c62b8a6cdc82f1979237618b83e91b3623744b687c09b5b2fcc5e98ac12e662faa6cdc3171b360e326d5ca55044d366e6cd8da7862e0fa26cfc4192889367654180911629284e50983e09b37237437b82730f120c5c18a86610ea618ec6a8850b27aa57ea46ec96d062e23741c58d9b009a344c68ccd311a31237646e9513027604fc18b87891b3601346a380a724ee00743a9860507d207a46c184a49b3723746ccc13b0951360e330923d1da923764b683171b06486c0268d3111ba34641c548dd827e360c90d8753009a029c3028d4724ee34c403f8317062a142c28083e1073e544446e8a0f177a56244958bdc9b271e2432e86e30d69360e18b8d830719362e5ea933917f5360e28086e50dee1e2418b9513027601fc6ba8d7f24ee0f842ae8481248d35fe7cf86609af7018c6bd84a49afb0c5c1c64d7bacd20ee26bbca8717aa54845ff4d75950e2fdc0c68a8712562f5249ec2a31ae204f452a893d196d27b622e8e808e1f1c3c4f68af10a7631e26b6c281028135ae82b82cd21c927a605389e9156535a60f6852e9acb401476682d12265248e04989230451358607180e91abd352e2a18d4a92e325c4581433b875a057419d4d5f87f20b64018825902ba0de26aec0e51ab7530c97447c181da09cc92d94c300c6050437387c09aaf018c65a4b078c0a2c1a6aac7792b9d354e49e94c29aa3494c00a8d490d01352e2a48aae9a935414031497192e2018a6a3c04d2d21351699185129a8758cc8804d41831a54ba17dc2a505f534f631f921e9a770f944ed4d3987ee096269bc69f271534d63c187658cc21d5c39c4759a47a1d623a9c7530eca198239ec5c90e7a340a698c74d1b5534be152946c88af163c22b4d2989d2364a693c0470b920b345754d2586524622569c2cf15a5348602989189a33381468c43e5813a078c4f483e49a3f129421b4d1d893a527a68dc5af0e4258da68cd51305b25b22173c61505cd344e00e96b713a12db61fc82950d8619f4ad54b3b8c2a154a598cb4d266a2d92594cb3d16622ca46e38b3a968f2e2499c8b5a965b2d1c5b68b2d1b8e2dba688cb7326722d3a687c5850b0e4fda686c44f08a21614a624d09ac1e36dc2b182c29a0b2dcc99a8b4e99ff173c3654cfd857200c267dc7830e6933de3af857c99e71b0c1ba49fb8f220fd4a9d8ce30e5e27ea675c39d066a165c6b34ce98d860de2673c5030d9619e6339867899cb032c17540eb8eea1b62072c0eb01ca24fa671c5b90ce61a9254acdc9152a116c10a4ce1873a08bc466861899ab059c7c64971809e25c23e0c1110f81334e3aa8cd298eb31d43d0495b81c6256a662c6151989334e30c86c2999f1c54816484b8092542c4254cc98ebe03e2663c361066d33161d282e69987074c0e6822692d31e344b44cbd80b2115265bc681058132d6139822699671d541d083789963233492343479ffe3f841a38f56995b01642284cab969a2dacb7c8b6499531e043a14c9d8ac60b1a64cc3670aa51b169d686c5052919e633c84e699270bac641c58f1905322ea118ce8991320bc2294c879d76440c22e90f48d871b1c361829485570bbc05a83fb05c20e8c15582588a6707b42994c858c26154a3c5c78b0ae1320e2cb86ca99031dd43bb8c7a8dbf1b7c374855298ff0d1479444f789ee144a63bc3a307bd31d61d18258834f13dc0d344fb8dca1bd42a9407980f213ea631c271044931860208aea98bf445c8948459223531368b3913f1db211647714c4b9d96312c8944b038376071c12c402b80562c0c88a4c4b88ba446a069c0ad01a523ae06188eb05c9176e2ed8f1298931e0439a4c31858e256416c8258980f3ebc1754bc58a02053a5afc24d048a08a25a2c7550e961be2595c0c30c2e4abca2d8484960f069c12c4a578296295a581d11d08be3b1a57fd0e9069e3e2257ec1550921218e431912c95f7446c765845b222d1aee35d841e95ef0aac3d74af58b564fa4a794af3806e2a82575c5a928d106f60e781bd0ebd2b8e0de825895a701742e494f4956706fc0e88258955b1d7c07a4a6382aa00c252ac13d026a09623f8c1dd0dfe1fc2513ca271e3e169478e4a278b5616c47a84a1384e6079c1134a0f94fe29ec5428a891b8e2a2a3eac7d510092836386852c8fab)) (q (ReplayFast.packedGroup 6 0x3b40a043b98a020c5c1dc868b24ee4cd45e98d9d17b255945eb46bd97e60f34560468b8f121d4c34543b9862e0c5403f83b924ee4cd45e98a8317262f645eb82690d33063408681b3095a1f7a345d6510eb119b61e583c915a114a660d83cb175d0bdeaeb8660820f14a418b82f7162a041c2ef868b164a1de4336883f11da1a6436c86ad163a4ce42838b208d330c5c1c6868b8dee041e17b8107164a1a2c18b82f70acf593c58a41078d320dfc17b851116420c5c58a8b11266220fc4428567020e2c5c625843926ce142458e4699862e0bdc58a8a670d322c943bc868b062e0bdc58a826707fe210c454950c8d330bdc53386990d4f142c5904699862e0bdca7c8b148d174d6c59045678a52075403f831705ee2c545338d7d1256063499c8b1d0a0a2c8217bc2f70a53041c870451fa1ca3fc41688eb485f735ac7f842f785ee041c18b83150ace0bec34c82f705f61a2c2b386bd039a1434281852903360fe432f865d0bbe041c18b851f0eaa1d9c52a94890d4e2bec26f873b14021b0c63286c711e223cc45488450cda2f745f1892f157d1b1e36c86d70d5a1a2460646c397c24ce460c46a797e237bc3568be88a3f0fe47d7865f12da1a3435886c32a7616ec67d8afb0a3d14a60cd83f90cbe197413c85d10bfe14a4364957712ee1a3402c86a68a531744a9d96b70cbe19742278cbd2d36139c2948de48a3f147c5d246bd85ee0c5c34583150a1a23a2353c279256e5a6c9398d972cfe14ac96f83ad2c590bee2b382f7020e0c5c18a86a70546549c93b8c4b05f51a9e2b381071d211a66151952725ca49dc2dd8afb05f51a2e18b82f7071919b63bc84008acf0bdc18b81d507190bee5f88bd3172a2f9c3bc931124be100217bc107062e0c5417b837f0a221bdc0ea82fb2a4e3a4217dd27718960bea1dcc7891afd0cc60f5891c85ef1bdc17b42fb97a62e545dc8bed05f62f9a17bc10705ee3a440838317062a0a8ca9392771896384217bc789020e0c54330921f2c4d05a633086390c761a62083c10702d20c5c58a850d03e505a60838b0f062e2c5446e864d024a299c13383ff107e20ec92e833105ee2c943bc951702d236ba17bc10705ed0cc618a8e07161905a63bc826707fe20fc4768885073619b4a18931d2cd63f9c0b4868b117d0bde18b8b150a1607ce99a8b20820f23744b68317020e0cc432e865f05ee07cc1dc8d5d0ace0fa41ef814d0e16173c99785fe877307cc13c88dd06620bdc65f8315077250fc4b8811326ae58420f9c3310cba177c08388dd12da0c5c18a86bd07721b1c3e080d1127a03b40ec83e907be4dec0a681f314ca1a9c3648dcf0fc23b946098c188fc32f6454187e1157d1f0618a833111ba041c17b86bd07721b1c9ab896d1aa60c5c65f865d00c61b9c1f483df029a1c2c1b58d7a8d8f197caa38d448d7b0c5c08388dd06620bdc65f865f0cba177c18a83b92c224d5c2e98015034235446a489e504e60fa41ef814d0e161a9c3998d770ac7137cb1d43b985ee0cc446e83151a7d0bde19885df020e237418b8315027e04ec09b8d1326be0ee4b6983e51b8a0bda1f2c9db1cde4b821dcc331062a4d7c0838d13027601fc46e83172c763714697433191ba25b418b8315077209e41f28db72c1e1af42b18d5d03361b1c2fc875d2c3a159c9b2868107be0cc473746c787d20f840be81130f5d1af6b078db704f225b418b83151bce35440cd943f0b0a163c2c8863b0d8e0afc0be8cf313ee3a721f2c3b911ba0f9409b827912da0c5c18a819b1a7655642fc43b98f820ee44b68dc90d79158e18b83150582175c03b85f907d20f840f386e687731f0418b88dd12da0c546db960f2a4e1fac1dc87830cc25944698863b2b56354409e82731c1e0f7c198859f0b7a1cca1dcc315062e23743e087eb2c1e36dc08383e907c209cc0f396511aa2158c2c788171bfa36ac1b483b8902f0c54b079527298637dc70747ebac1e0b041618de7003e00842c78591048209cc1748337102e0fa23e0c8dd062a04ec6db87c107ca1fac2fc875d243e12a402692268fd704dc09d813f12da0c5c1f483e103ce198c0ce95130fd50f9646e831507c91f0646e83150f821e0c3308b07a43e58fa3e0c8dd026e04ec09f807f062e041c18a83e907c2198c1f281a51aea3464b1d43e5a8e258fa083c8dd07ca32fc083456784f203b40bb8d20820f159c08346bd92da0c5c3e083e88acf19744b686bd0cba25b418b83e10ace18a21f2c10711ba143c1f246bd92a218a21f2c5f50bee19743c4896d062a58c41f286bf16da1ad4b6043e59b7a58c409b813f0bea17dc32e896d062e0f944a8841f0abe4b4a1f2c78907d20f840f386b50d7a2c1a083c78911ba36dc704827907ca342435f8107287d0f9604f81370f1225b418b8d310cc21be431c863b1566258c1f24e0991ba1e2418b83151c12583c151952724ee342435f86f91c22137c6dc4e1197a62e545428be704ce4c4492f83fe9a131e2418a96511a11382646e8e110f123822708c13b09521e243308f9f1c1f58ecac38be49c1b25bc3304e099a625202703c2a32a4e4c4493b8b1a9c0b491c2518b189b5f2c74aa38b1093d30fdc4f44d3f91a2584217bd63b172e2f545ff82f7177534be6d78d2e997f35c465f82cb1a7d380627f8b1c9bf7549cb7d4df78a261b24ac14d1992da) (q (ReplayFast.packedGroup 6 0x2e1a69fd0d5068640ca677ccef08a9149e05480711a8e10cc22a8527105d34ee85f83431f2509f613e907c96970d2caf5486390c6400a1e0c3c11695348669090129a7316d48ce495992b2517a697d14d068a431a690d14f068a432268ccf6d1f6a0b347af4d13859a44ca65fccbf06453426083831a99f70d841cf8258930724544c14cf393ee401a541ca83054133be949882e99a7353425b4cbfa6b20c62647c72f0d613216110821b04b131963ae8cd298c716149824c558672192c3b1486d82b221b2629cbaf17562ed4ac58a7c976f07a465a4a6594ca2eda61dcb1717e217ac5f74c2b9f1e3fec1a190ba985316ac9d0829c9847183c23e4b35966a4cd45a04c13abaa19dc5bac15d02b234e419a4b4397662d0c59b85eb18752d0e2f78b4295af2b5c6478b750bd22dda606c60f09052fa680896bf1e311d4e3c3875297b7192c339460f8c1e32125ecd21f2d2d2f5e948829497a33fdca338f66979b0d041a58fe8891b452424691708c8f351c00e4433886652c43228598861b191ca83830c978f2f945fd8bfd150e22c45cb469d8d3a107a5dec6150c221b7a541c047150529962f78a6518cd2ede5328b568d7b1af45e94b93a24e3d041028fb2891b12347a14a83807e010c78547c18f822a0a5acc8b11781221e13388868d071d743ab86830a4109262c88248961716ac6774afb8c6657e24ddc9bb161617bc5584ae38a4212e256bcb5d18e217ac6374a658bda17a45ac49f793ee0d2419e8f8293ef430c1a18f9693b323848e094ae93ab0d2c99446b58f121ad2214c349085126a60cd89a8933f0d044cf4971893225c24afc09312bd27462d896ac938315144e044f98cfe13e200ec9d1003927361fd89d48e6f1e1c39b494386fa250a19dc67f067525de1518de0907b00ec41e49718c165c5a0efc28b03bd0fc61f891e2929f0b3ca92494ba64e17c249ec34906963e42497cbff17f6290c5fb826d2bcd24ae8a891048143031c0504921802e273248ec3770dee5b22479d5111abd23c60ed941091d333cc147837091bb081456b48bfab42253a446d10521da1254880486d82ba096242fcc3518e23154639835b18a5133e19984cf066920ee351859e902f3bbc8a3845f23051fae1e58b268d8b1b142a947678cda28023acc9510ac10ee65da83b917451bb65e88c288dab3474273466d8cda56645f1440384ce0f2c20146c790be0cca361d06720060b2c7654699809e53b2294cbed266a2f4a27cc3a10669118e3409252877b1c8c77a435981c603a401843178a26135c41a431587421d8a157c3e913b20f820c4c2a5173d05f65df82a51735041e9ad810716420c5c99a8b14820f06242868189020e0eec18b8315077a2f742318be10eee2e8c2948783055e0fe41ac817d157e0f0c5e3870b0d6254ec67d417d87f21e0c18a83171726041c1dd896d09f205f49258bd7049a078c0f38bdb0d862b8c5e34359862a0c5c0838189077a118c5ee8be10eee1d6429442af862a0c5c0838189077a118c5ee8be10eee14a45d18b9307762edc1528359103622949888bd709f22afc1e1894b178e0abc5ed43598d5e20a4476835906821b5234bc21700c514a65d183bb12da2f8c5e883cf07ee2afc0f3852902fb09e40cd89db0dce295409b817d18c514a65f08ba317c61a245c985290a062f62294cbe10d5a2edc36a82a52a610ef608386970cbe14a434c870b266a2ebc1de8bcc8d330eec39c46978eb214a608383170a5219b450045298312041c1dd831702fe25e434b91e50a511a5e1dd846d0266079c5e84523959e0f3461043bf877e30aa231c50f03110ee61e68ab883134d6c1dc865d0bbe041c1dd896d062e0c543768a8317262f74134818917c62f4c6ce876717c21ddc8e991d7176e2f64364814d178e118c55f83c31745118e376831703122f8c1dc8bdd12da041c1dd865d0ece2f843bb831517262f4c54191d3176e0fe41348d9d0bbe475c5ec86c90d1a1c245ed814d178e069427c8bd710da1a645ea824d1b8a1b0a0c4c3170dda062434b8abe83130c5c3768bd31b3a2f741398771150609a418a8b930772177c08383bb08c62f840c491d323ae2edc5ec83f9034a148a231c77104d20c5418b8b9308c62f5c37b86c688c71dc42ef92770872118a3f0c70b19f51d9e4a886eb19f51bb63b383b9020e0eec32e85df12da1bb43e08267266a306461186850e751bb64a88cfb0abf1bb46de855e8ea71c242a943b9a6b60ee234bc317020e0f3c5d143b9862e1f845e983b912da1d4c34b87eb17c11d4e18b87e115062f741348bd31b3a0c545c983b9020e2f8c3b886c717ae49dc40b952717c2474c4908bb72a8e2f62363c269281654345ec88a10ea61b1a40bc7e1062e2f8c5ee8bd31b3a2a0c280958b17b11f869ad87e08fd717bc88147e1820e0eec69a87668f834cd454646978f1234c437c86970d3a167c3304767820e4cd42944759820e0eec69a475385460a94aa38bb68db32ef40d7469984e6148e52a822a8313024413485ef0eee475c0ec81e917b614e49cb8dd7114a228435487e3101a23b4446943303620b5436b8523031252ec46a43b9877235f2345c7790ee630821dcc68b062e0ee42858bdc8d171404345927707720c542858bed151a02445f68b9b151a302460182670d311a2e280868a8d8f497498846c384e6) (ReplayFast.packedGroup 6 0x4ffc8d3867f2849391e12c83ad11e5390616c83788dbb1b740af4e3f87fa16d42d591529c770cf41a58eb305a2437271bc50508a138be1688eca971b2e345c54e2ba3d2477a706c5eb0ca931464ce8c5099ff07a42974ceda9ae33b267bc70b0fb133b61618cb7067625da65ece89208a0b3c7e94caf9d120d0473a46a187e61a82647c3350c961f625e6c0411e312dd65e695da8d8b1d543ae87610d892dbe5ba833696db508c8d58dae90c7218c5a59037069a3d7a309c61324a11fde10e8aac8ed338bc31143af858625dc38582a31ae20b0c1608cb712ee007c01087f687573b6c8b4914108ba454a0b7c0cb075d05a630a83ab02de1da2034c0690a1e05a254ac65d0d6928d6a8e8db884af093412b8d9a93f701742e48e2a832f2a9c06a8a2c80d3065cb07864d00d1261e647953a925f0bc439a419782d214340cb4859aa1215d236acbff17f6593c5ea458b818e261a2b3d33f1001065e2b3816904f6379c1fa85df020e065caa3943f0336223467b892e832f065c0b483131bce197c32e81070a06216413d83f501ee22340bf83dd041e086c4ee885f197a12e4b088b2c832f5b4c0b48de70cbe1974083819707ba27ec41c85030952127c06280f127e2006426886d4832f197c32e83f519c65b4c0b4827b1bce25b42818cff0d1a13e40cb858b0951065e0bf819703ad162e1fa81691bce09ec3468503020e0f9c1d38cbd0b1625360dd84a08b17584c54a8e3889431d7c9f8446982aa1d8a1b8d57b17c90a0e2c584690941078639081e082d305a41418df311fa0aba141c2830a1605a2141c169050658441b893d109fe041c07b891116ee2d3c5378b5d07362dba1b8c2832c2205a43c78571048a090c25484ff27a21974b698faf055e0c3c6b3894d07d232bc0a6837119fd25364a693b7029925363f590e090b35844b1d8b18850705a43c782830ae10cbe920892a82d328d419787891c1a28d4197878912da05a23f5cb0f0fd62c5238bc66710b11c365f1933518351836aa891130e4a442a2fac3ab0e2d107e91d95af0261068e3c4896d0d6a1d8a03ec1a300f90cbe51a86e10cba1e244b683190aa62db4157832f2e4a0f8c33e824b0486094c4a686150c190cbe5b68a350bee25b42fa865d0f121b8418c85530e1a107c35a86eb07c21f6485e86ed08da0cba5b6ca350cba25b437086b50f120c4c2fb85f519da0f8c5b6819d2d8133b651a865d020e25b437086b50f120c642a9831305ce1bac3268e3b2c7638dcb6b8e491cee3b0474d8ced008238f63058e249c7728d43c4865d0632041c4b686e10d6a1f642fb85f50aa61c3420f86eb1c76263c8078e3d194a19e6280867927f938f63c486e112da127c3078679129938ee1f390bd1c7358445874e37adae3ada217d10521c2554460041938932064a0f0c1e1085d01f608f807c9677522c59d8d6680d3413488190ed20b63aec2d48069121538d651f93351491162e877858b1d6d064e02081929c67182c0c94a35946a159eb088566946b0c4c0839611146938be8fa842a87832d3c5bc942507812bae122895d044d01660bd821700b200c2266c4cd23bd1cb6215872d15d507868fa81e0925f12a449741f383e62c52419c547106538ae95e85f09937326cad2469b8d361a8c14a4e258b6251d41504e219d860d3c72e4255a16a3fcc1a290f283e316c412a829c80eb01d40f84e1ba1fa441424791009c2f527414e492b925643b2709c5ed183938465918b270c3a2c62707c49321f91c5e30a871688c725dc2314e09855e35b608a8d6c8bb340342ec4e0790da0cda6f9c78f26b137be64f90de99df33bc85b448b962a2c44587848b1625379e13d87910825159e59085671649379631e81072cfe4fc26f0c2b9055d375e30596b0997b174465e4a35adae2c845338a29146a2c94586950f02064ae26e7c51713b1371625c811f26ad36f684992831e5d36de11180f68bb3551c2278f7f0bb20dda6d7c64902420c3a6bfc49f018a27f26bec68f27e120be17e93cc8d97154c41786ca9af70abc1918115061d35dead588d09aeb0fec18e41099f1e43bc8888109217535ae1d481f48d2b030c07c468f818a127a2bbc6950aee1a3a6afc3132a4d35768818ebb05a23fda6a8c34b21c1054e09a81529a9335e408293129a8b030c684c3012b8933be88383451fed0a963ec82a5064e413a676ce771d860d141a78ea915fa397262ed0631ffd0c661fa831898a718cc3f44aff8ba217f2500caff1fe1263e3c88cec91e721b419c48b78f1a33b2382c0911671149ea2d822f2d490fee13f878d08250c6e29084b281df03bc18cc3fb055f342418c40ef81de0e320adc8ed116d03be29380ef0f021a7c1c180a9020e0c6c09f81372c62544cb1588391ab214043c0869f0d7e32a40ad870528260abc187927b09cd149e07784338d3e1cea157c04b131e3a9447993bd067103be054813f026e04ecb1895132c5603bc1f482af0496168465a40ef870602a42858107063604dc37786f50a02314c0388c5d257635142198527014e33bc3a18d4d01de0eac4c18a0098a71bbc285813b00fe314c270822d14021d9c4314c538a021bdc37784a91be6314c62f8dd90696380a6a2c4390706041c187926706ca0abc4c18ba517622c3c53e89d7175d3176b208ec898b71c2c6544b8798ba17ac62d4b85970a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c62640558382143c28685030182015413c81071ad608c418c8f5506f60c44031825901fa0aa415583f083df0b0c1d78c6283d70f7c1d181eb03de0e7c67e9398963b093c1268c4a954b2d0455294f116790fc65518b11163a2c9459083f1163d35ae06084a8989721b4aea4b35974a2ea45d58b9f1b8e2e3a296c2b928a2312a0b1c3f913b621b429640c189a613840b1850f0182137c59a4b6396c62d9259ac1071e7a06a408394671669257e41c951e82c7030426f81a9020e143c27084d30c023d5c6ae8f4a8183058c09d8163013e09e4060817f013a257ca51858d1315263618c825892bf09e40bf895f131a02d44bdc40905de0aba0b1c0c102fe09e46b580ed02c60a4c4bd91db0b1204d410dc7af043608a412788f28437086c4ed833492f310241574163818235ac076817f09be09e428681c109a6476c2c3858d02c608a44bc89830e76079c4ce8d67133d058e074821b02c62464767c319190935ae0608d5782fe355a625c44f2ba1303e2d585a70b4a411a4e6d5bd1ad11d9e18c8cc88e23303c7678bfa81830734060452d819635aa218d45b255e0bac388852c8183134c28784df0352041c1188f6701810aae03181ed996e4f52060c2ab020e08c426981d50382143428189b91eb2006c26f8279055e04544e681410182014498380f90e7610c43b38e911aca053c0f68c4b0e1d3d6615589b903aa070426f801b04f2041c1578115139a05040288f588557041c11884d30a1e137c0d482ab1ecf10244318b3596863d5a155c4d303aa070428684df055626e24fcc86316690aae13c82af022a27340a080c100a20aac39d876713f10aae3c983e907be356415581eb19fa0c3a4fcc8631f263b2c8969003224a449c895803713f13d767c9912920064e6c85f4a0194024cd45c34f5987d20f7c6ac82ab03d607bc67e8d7a9eaf462c8be903311ea3ed27aac2791d5f3d540a04b8794ca2e1a500cc7b1d5e280263dc5ef0bd631ea7aac115055d2ca65948b36805b16b40164b85a66a2e127a5cb250db62c5a7a2cb670c3a2daa69cc29f2c1234e25fbcbf717fe2f945fe887317e93cf62dd8aff00393c96a1c8f249d3734ec7f48e9b20053cae8938fb3069240c2198c1ef06613c4e5f28beb0a7a2fca757c5ed18f92d8e5b1853b1551320e0f2919f190630326becb270a8e2c82412c82507fd326e1118c9a9a973c4c5514c59a45a0d8cb5241938c16064a0bec17d1641314658f8b210a722c9a627cd7d01ed2c2613286a0960b3d147db82052255267e8939187230a434c4cf90a695f33c647a3834f1e1927164e28482892331642484adb95b62eba3fbc0f7009e1fda21fd03321aa10fc7da4a5f9e96393c1688f1a942b285452f49bf9d063bfc1a28eae933b267462842c992ee0b224cec9bf133a14dc62749c19a963cac55a44bf938212fc57c8b090a7a2c12795c5451711344e8348d13200903260648ae29327264c7ca4c8d913e16aca634993a00a0d0c86047b58b56264a005c7b5001602624f2c9e5135d160e247858295eb116457a49c19382323218ac74b06293c9e1eb93a28ea70fd43a9430b8c220c2a531c29314c533861cf8ce099cf1d346734993859e264a4b3c28912cd30c61478c309ac309cc6b04cb1890e32c2491c27312451fc62a087f095eb0b4457a43158eae0c5268dc4951a3518be316862f0fe93c9660d8c0f0a822b2a5cccc532e122e62784cee3041608247844f218162525495382dc9e3b39341688f429e270f3c5934f0b9a12154a783c18302f600c25c9ccb92b4910862108b929dc73e2487182071e553b6e7fb932921d93b4e13b895e9d9f14fc5654cd381aa2c620b4c1690aa5315e6698dae824319240908c56992f0cdc19a815d25652376a1588dc86170c2c9b84c67860e0c7a500cc97266a319a49eca01127a3ffc1a68f568d8b1d343624ec980824aaa763d031230e3d04b95917a9b8740dc6e1914c9aa3441c6a88ff69bdf37bc7f84ec590da0cca329c5eb0ca53236ad88c8c86830d047484e9d9c9a00cc7764257848a095a71fc45d22b12b767ca9005069e44da56dcadb0a6e151456e44b5901612d43228454941b01bc2ce47b7896e549c74e42279cde089a01ec7b7007a010c78c47b79ebe00fc78644218f6e108215fd16f2062429c8c38ca71f6507b6506852f057e07b2697c21f043218121fece3f07fa40642d3901498db0d8c1d0855292ff25fc25c4c699a5e404262cc3f7066524c66368c6f18e231645ae893118d132b66cb8cac9d7f29a40154c959f363ed422f8e668fbb1f740024059843a0162646cc8d0a7e32523dbc20904163c320cac6af032a13bc3db891e9a7734ec1a4833d1f013ae613a895e9d6f48ac2734ea9a7d64a92752c03b008a3952751c35f29a53a7625a84b3023e5872678ccf11a0539e62f48655297a03aa723c36106c6315e72387ab04b130ce73c8e9c95c330cc62b8ae115e1315e1e783c318ad3a761a58e999e060b2c8444e79869638ee16882cd1d310d0673c8e3b068232bc7e382cf1fd5395e1668e569d370cfc7af444b8a26135c22584fc92ff046c4bf4e8f9dea0b2c83f4e8da316453422f8ef49d17218c74e8b7492fb1d344be417582ea0e12534c3ab069629a273cce911c7632f273ac1b904b12dd65ba95d89cbb404483882cb1dad39462e48cd09c97) (ReplayFast.packedGroup 6 0x580227ac4f50a2504261b3810882a7006c0a947ab933e2dd44ce47a78b0e12022fac7770be91e6e27084a8894f1384253479380a610da381c0931e0d1b1631994dc8cf71854174466d8a9214f4574464b9d5a435422f90c68c4f024c3c2892e8beb1dec60e45d5985e30fc6208dc7184d166e3a39528886f16ec21b452d8f02566c67b8c4889d70d2c7b0445b9f6a462c1a7903288af03b4112c27300c60892227cef5231611748af444588ba3cea21fc4ff1a190ff65d78ba3174e269c5da40b786c202dc12c43f98a2e123c4ec43e5850e171c2c1437f8a2e123c62143798a8a1c42089c113022e115cb70435b974a2fcc5dc835b17910c2633e85f50aa50ad6a548be28557105c02f879a84f30a2c2c1421b8b920ad20f7c2191ce907ae157837b0585076650081d91661078e672830e81d71644737945081bb4b7407540cd819a03743d541d994ca28045c241d793762aa457785eb15d906662f486d6832b2ecc5d78bad088a2ae20c0d1831dde4564194903082f345747798d2520690396375860081bb14ac24140cb8842218c55c40c1860a326205bc0cb075237e4479409b8d8a13f203cc677192d0156436864a8037006c18c813700aa2acc4b681e28037143c02a807901c603a413c817f0a060304083809b03ae24fc0cc85952d7a006c4cd8972813709e402a817f0a06143c03c80ed0182034405b813503821e9c0f48c85124605e41bd841119061ebc1888ec5020e08c428681a9013636e40f78d3b2066037456b409b83d210e48d5809b03de03940c0880b0eae245c42f88f901ba0d2454d4181a7aa13aa04dc09b0db62eac5d78bb3032a2e7a0bcc1c100f204d4287805501da09e40bf8503070a0abc15c95d118ae14b42278591043501e66ab805580aa04ec03c41098612154a04ed1291c5e400a03cc50f020e180403c819b013a166c2c68293016a024c4bd88e8813b01e413c809d02f2060448c89db033601541fc875f0f8a0344060810906f6058c03d8db91aba2c5a0b1c37b25c24d843a6867b07ca104a084c50d03b206040b2819b055e0ae40f5816302120734b074163ac1a0734271820312fa4d8204ec07903360fe402a839714aa0abc3c9807904f21434a1f837f0a060e5c06081a9020e058c2f2814f1b720274598416382c601e41cb82af033601541fc8a55026a09e428685030ebe03041558db927aa2cc2155c4550556163ca2883a905d5058e03c8397055e066c02a83f914aa04d413c850d0a06030400a82b92b7a07acae882ab02c6080cb068e911955058e0cd873b276e127c26a8379165611dc0b1407980aa04ec03c43f787523b121f8c45b1f450ee61a49482874f16b431391f523d50836657833d06963aca101c66d077106fe385884682132d3459b8b6515521dfc10640e59d223d7203cc07901ca073428780c1020e18048268ba509c607346a840e58a1e143403c809300aa03440608279020e02dc300810901ca4ba496583eb209a06fc95f831111f22c5c65b8fd0837f4b2c30083f10d7a2a6495088fb2baa583c4fc4109821226e40e080c100aa034405b850f0a1a140c03c82790352041c1888a55082206fc0f7cb4317662cdc6128c2d186e32044e441bf837e07bc6768982837f180443193d50d0a2c747958b6516d22aa45b08cbb04063d72084c1c10a1e030402a850d0a0601e413c80d1016e041c3008a551b7246ac04d8b4317664f54552409bac1a55744318349067a2c747c0407980aa04ec08483f500f205e40c081bf00aa030413c81a9020e143428781bb09c633243af84870c020fdc1fe83f5024a0c442068a552b92257c0fa83d9074e1c3c6f18e9501362cda1fbc1070c024132084c1bf07760304083850d0a1e0fda03cc055027606fc28785030212015406081070c024ba40cc92cb13ba0fd413c8311081a32dcb07807901ca165451a897280f301e46dc8b1680f30fd403c8f7f2a3a366c25a85d5018a30343a9871507cd0fde300904d07e335747ef410980aa04ec1f483df0e160fdc28681bf00aa030413c81070a062774965850f055e1804177904d021202d439880e5127222346cd84b9126104260df80c1020e143c300904d0a1a06a4084822f09cd04261dd810886633bd474083451d59026e4df809b1a4106fe20489b8813b280421f914880ab01541988093013a094c08881130f8a04dc974409f9f6a02c4214409d80aa140c99e81bf0e060fe404f8331012602744f4850f018209e408383f108260c443a6922726ca4d742c888f287e30abca1184a912222fda0dfd33d013e041c2878331012602744f481bf0396143402a80c104f20c644878ec511ba0c441f848dd8c021b6c7c790e51e6630ac46e464b9c0e192c24847d793e63fda198c7d7066204dc18c8ab28faf0cc406082791ad60c643eb818102f206ec26b8b031b2e044448c8cb112e92b0e5b28c7b18f904263008fdf140204223ebc0551ab50cc628683308db73d2c61d86db1c250cc6031896d06620f9c28780630496093c126890f0fae0f646b580c1020e244456b8ba717fe2fe45e58ac31ac62fea3ebc06307be0abc19882ef016901560ea80548d5f27dcb728cf287e324442548ba707e22fea02ac1cd00a90fc65cb8bfd15862ffc5dd8bcb17f218cc3bd86af07861f5a155c14f061e36bc572405580aa02d44bd80928553)) (q (ReplayFast.packedGroup 6 0x63e07f818e83bf4cd455f40ff9582077c56687bd159608e4568877104d25434456884501fe2a8c45884070d2e2ada07fca21011a1ef4565823915a21dc40ef8acd2a1a229c46787cf114a217455185ed279e19549908465121a03fc30e8ec888871dc43e689a483bf1ef40838a21159608e4568877104d215bc45387cf1546022c99a8abf0626077a11cc7bd159609a45518ac1012208e40838a2108862b3c3bb950f2702229c11e932c8887110c2808ac68887255404482390f7a2b2c5519335157e1a7c21e8abb158209a43e287df104e1cdc55e95c3157110f6654895112d108e65518ac101221ef4565871904d202244ab8953159a1dec45889d70bda557c55b88a5114e22b43f1885d110a1f3c4678845219e11942038abb157e08e456786bf06221d4c2808a2115922b1cb24812d2c0e063421e85af093218b4221920c84731ef4565826915461decaaf88ad108a101c55f8ac1114a17b4048885d08ca228441688ed0e3254a40cc955327561d14342823911be1cdc39d8abd07760e623f2d42d0f9b08f4a0d47bd95821ef455b87cd14420234081826509fe2b1c0c6937928291f4e081863312d51f3655187cd0a162b3a3e6c107159a17b427f8ac701121dd4ac88823158a10e4b4b47bd8f9a28843de8abf04ce13fc563818d15462b04a0a87df0fca1f8c44187cf107e207c2038ac50e8259bca1147cd8f7a2afc13384ff158e041c5668aa302be20fc3f18ac10f8b0634b1247bd8f7a0c4c566850b159e13fc563970b15451ef61888a208d2f0c4455f41dfa35a2ada0adc265011a1de4b38945281132b040ef8acf02b62b34083863d14422b1434b8a5d01120234132923b0f9a2214ab484ff158d1a5e0ad8acd0c7e2adc31e8ac5020e28840ef8acf15821ef45658507158e1ab421d972f10de21d444287d309de08cc34b923a8f7b056c566863d158a041c51081df159e2b043bb8eab0d2f023c551415b83be2b3c560862b2bfe2364454869714421ef452e815b10e62b1c283966715951ef634b8a2103be2b3c3158ac12bfe23643e8808d04ca25ac91d81030f891a5e34b81df159e18ac56095ff11a617a400d8a5d101a1f8c551809105aa06c41a78ab88d2f077c567862b158257fc46988ed12ca2a8a0efc1df0a162b2a256c105247612b43e445f38bda024477841df8aca02240c7c50f14b9022656585f303be2b340c780891441077e56581070c7a077a2f9cacb0be62b3431e8697158917ce134862b2c022b020adcac514ba056c2f98aca82b718f4566862b0a0e2b0456395ff02b6234a2f9cac50c922adc31e8acd0eea09b4abe93951545077e5108ac51582023475587770ee22b3c568869f1ab1063e5518107159a1dec3158ac12a1a17b43f9408984d21dec315895712a6599c3f488a1114e22b492e886b0f9e233c32c85a512b2063c55b8649158a3aaca068d79278e022424980b31a021ef406f418f8b4a09a42aa83f302062414944915b026201742e4860b006a02c404685f3117246ec3cb81df282e063c3dc4959914e1f3c045939524761f1655b864915891a5e0838a210eee3aac0458aa28283006c510826d154617ac0a04593956e040c0abc131011e2b020a0d5e70a062b1a088c79b0222008c18888fd09c2491c12c41118126014c0a0824d0222045c0ab414180a6024c2c9827f0281164e13f83f5003604dcb189513014e1ecc2d080710c81055e48c81571199112e5d785371759096600d8107178d05ee12c813b0812024c029895902f60964208831104fe0fd4302806d03ce1404225425980a61024049817b04fe096407189de84b3014c204809302f6246413f83f5052e1a5c12c444b8036041c1c484ff0d92135c2258c551b65008e0118b16830723f4590402391fa060c00d81070622008c300851309c236e427a952700a609fc1fa801b071255dc1498155259224644c889de8047060c029827f07ea006c1be86f709c214046dc85930046008408589df003e01622c9c27f07ea006c228811724e21ecc10b87ac8307102495d864709c2138c62f8e031bb20d2c587405383061024025804f0622014c00a81650036041c1188a6716462c3458b8b0f0c661f141be86ef1622062c2c98b211f9e38dc75f47c5962e041c591801b14ce2c9436d899b0f8a2c824cdc10716461dd400d8a671f9e2c6cac88e008dcb0d845b742c18cf6154a0c1c18300960c44a93810704624f520c1c04f0096530c08382310812012c027831100a6005400d86e512e6144c0c184e306fa0b044a38e911d2a082c4438a69158125ce20893228dcb13fc204804b0622005400d895f06fa1b9437782c109fa08bc1a0888692bf0c5c1c448878036041c4b946478c8e5a8408385010c0106265c78189161d191e00d810712be08c4323813b0bbe58ec4cd82af2846221a4cfd4131e15266e083801b0c020c445fe8a8716322f945cb88b112fb142c5fd48878036041c5fa8bfd150e221c5ea497b881203ba4bac041153a4e724b9ca7d161e2e945c78bb111622eba4afc13b0036191c254493fa296450c247914692631254508492381fa12e248bd1b90259243e2a983630fb11ebe01c94be82330bac17481190f5d23ee0ea80ee91d3006401080a491bb2bc43368ae680673bdc0198e4e90bf0d9c16145db8d02176a423c7210aee37c48e347c584d2) (q (ReplayFast.packedGroup 6 0x256e08381250c8a2c845868afb1645096612c8b1892a7006c1c4840901260fd40298111129b038c10b82d914a924be08383332b92323c0ac8d9692071dd448142f185e21ce232cc0b10b5e105430581fd03f200d48fb869711de20f43b78849024e471498186330cb2236411f814500b64fb2434c35f2ba9208e7a1849b23051fde2d896191101002e021846b2906002c40247afa2e2123c8c147aba3c222043c5c80711a9196e32d8afc849f093412747618632208a2edc5a92bbd092e3b085da81d7092c075416384f6058a3b4c75d12a5028e02680a28eb701ccb66474b87b25b1218ac75b06291cb632380a8809f013c0788713843a0c644c841538632054a388c71319c11b1e2878ce68d83169439646b78e62261a34bc5af0ed11a0e139895a89430c6425041e1892a078203ac5d100e919e6049892e8c8b299c00d8a288c1b0a043c545fb8b160ba22dfcb3914a630bc0178c4488fb02246698a288193120c064847c8b43097412f82611435166681989ed2039142600d838289fb076488144fb9e123b8c79882051f19132e138898a889b00e40218e6685ef12dc32284b3089211342cc85d1063a0bdc3c882ae896b14240a7446d8a2e123c4ca44518b5621a48e4880711864a542f69206888b0b4402f80390f5e0a74910939f065609943fe877529be521200ec647003910be0249686879339342228f4286f31724646434192c201a218bc69f0cf103ee044871106f203ea03ecf2f040e3e2a02cc4e1189e138c111873b085e0c6410e821712da0d040738f070d02013c02c8223277616840bf84e109ae01f4034849f12be1e2437b923d062e198214bc29701350c5e3ab91df1da901f61a084e1093e10bc18c821d042e25b40738f070d02013c02c82232776168427184d700fa0c5ca11897f08da59a43ab85fb284a068436386830b7e22dc30643178a0225b418b945b1c56132c2988e8b0eaa390435b43179daa27f431484fb1b7222dcb2d90e080fb0d04270849f085e0c6410e821712da039c7838681009e016411193bb0b4205fc27184d70a260c5c03e8297165617ec27e89b912ba1b0474583c8885f0c6410e821712da0d040738f070d02013c02c82232776168427084d70a1613fc47e931b270e4f443a5874f23be25fc21796bb1f8510be6dc965b1d2257b21a0c04f01ea05fc93480c512da135c4d78d6906321fdca59821d0446138c270873b06824f443d58e4b129a0da4034434189c6088c39d804f01ea03144b684d7135e35a4a5983190fee0d0427f81a51c961eaa1a0c4e30446013c07a80c506321fdc12989af043a05fc10b84e10f5a27641a0850b071a10ba1a0c4e304461cec02780f502fe49a4062896d09ae26bc6b484e1068235444ce91851dde451c49894f70d2e23e21a0c17f0a26088c4d7821d0632085c3fb82530f5a013c07a80c5096a1144271926912da135c6b484e10dee25341b28db906822c5a4ecd6a711fa144a306c60d0e1910be39d892b085d11b64b68319048a094c05f811f1e0e12821a0c73b1d2a0d04236435b86b62fc24ebc5432e41273e19182af0c7e0c3a306c60d21d2438c39090e68d6f2e945d48a39173e2ec435b8baa864f0c9c58949c985fe25e24e3c9c7171214f45b949c78a6e273a4dfd2070166525a063c0c7061619ec2b049b983ce392c1d846e18dc22a52127c24b049e31d24d6c01b071926963c3899b84fe104a4b5c421011108e633e823892b3182c90791fa92af337c49e4955a20a383c797485f8eaa1d344bb885e92a71d341b18490929b1d7c06183611c95247e3bb808f263d0b86013801705c226d2482c06f009a029246fc06f014922c61028088915b18049728068915300dc1a7889185a21ca2051c0710145220e72c897e90eb191cb2948738c8e4d52411c1c710450cae2d582d1242a117419548358b560cac0da482d8b560b4422e805f0f5d054e0a98b92904f088c0a9900e9047006c4a640a786fa0aba052c0a50036029a409c6471b0906f60de9268803b5a3c00e47bf826e26b21e3c49d23b5037e05888130f7e231ca4880df078e5ab240fc5a50be24df48fd47f38c16182485147518092542c49081390ea11fa61c28835245655da267d22b106a133a3efd5472a4e57c23e9c34901791f36ace950e8f7b017416587ae8f67041c9728745815201a23a1c08d146117562ea8c348e0716c470b46b592da00640108ca513151a763859540844f089c116469794b2023454f46558b760192115c22b03ca1c0a316cb450e65164e2ec883488cb52549da96ac887b2244736443594722e940478b0e87932ecc53e8bb1174a2e3c3e98a38875f0fd400d80530f650a961e4808883c709340f381e28473391c5b741df8b12161421a418f845e516ca07415792da1b8c3ac86b507c105061518d71051e1a7207fc01b0645022607f8a5d0a1a2b2c0ef80ff14ba006c510826d01122b4449288a70f9e050456683130b262a8a044c141159a03fc52e801b144209b404489550f062a8c0c79335157e09ec1bd841306262adc0818239159e55f445387cf02ad08e63c187430e5e10f20c7cabb02822b343c180ff14ba006c5108089266a2afc0c78acf2afa229447689c7123d063e07f8a5d04f60fd45518abb15721e0c04483812d460c4c1ec8ab7075e0a9455e4141831e2b3c07f814114b9) (ReplayFast.packedGroup 6 0x190c30c44fb89f60222314c4df0c51227e44f8d38932f35642fc4347868e265c7dc834321b1265e1a289968733076c1cc4629a70e55cc3c284eb9bba1cea130c08904c2097c51f40cbac7e00a631488fb03aa10444bd887326aa0c4404b884701964c8cad18a2309a6351c26f80292d2e4b1479288871a2642141a684ea9447032c6cc9354929b218c44340cb91f607549aa831112f604ec314822d129a137c065494d91fa244412c43198632253240cc319103124be18c892e862f0c6418b41bd863206f2510c3191a5d209e18c88268f7f0c643df41578632055a4cfc319133d14b618c852c921f0c6448740b7863202da11cc3190471287618c8cfa87ef0c641fb40c18632030250dc3191d89285618c8c6c82430c640904a11863232b235bc3190d6d283e18c8aac88c70c6423146cb86321b2a479c31911e521b618c886c8d070c643414a0186323152307c3190c1d27e618c8c228eb30c643ac49f3863236aa363c3190d8d279618c8ce290970c6442549df863232224edc31919391b7e18c86de8d770c6435d468186321a024e4c31913c9258618c8c3090ff0c6452a47d9863221fa050c31901411eb618c87d88f530c643d647a186321e823b1c3190ec51d7e18c875e8ce70c6433941b7863206da373c3190dcd1ac618c86b08d1b0c64346467d863219f2302c3190c0916ce18c85b28ac30c642b04151863205422a9c3190aa51bce182921e8c5323ec0ea897b0152104409d89608b170c643c187090d6111a6038857a877f0c6466f930b04710eae1329384874b006c18e430b85760aba15ac60b0f510aa604483bf056900ae1d582a900550c265c38a65169907be18c862882d30c6420489c902d227e4650838d03de31dc4ed4169863210244a982910dc61bcc2b08157133e0e941ca8323002e009c1ef821f13bd031e18c81550ed20c2c37980c7058205a42b0846906120d8465940c7861618441808dfd2afe031a184c3190de61584234870b063205543b4865b08d23164184430b82aa1da44fc830b13e610441c2430b86320d8405b858b25ce0bfc185865f2d7527e620781c50719068e18c865d0345031e18c86f305220abc063837d081e25847628d93063927ce8d3865b0cba09222cdd6010bd2166a4f6c5ab1ca11f9e34d873a8db31f9c36c475186321d424f4c04d013d04361a684990e4604321e9c34900860f4a4ecc33d241124c64989173091246124dcc63d284637124d7c49d2d0d0b0618c863505fa007c42f82c08fc31f84603499d829a2cea4cdc5bb15fd0fc618c83f0932b0c149ab424f86320bf466282af0816103412784628bf70c642fd4477807e16c42324029805211dc6d8499184ca4c64a0a498788be4622185c31906160b02303c60705f125ce9f18d9492cb16d4005c34f001516862d08a231429257e165972092a7072407749198596234e2db8047053a2014428890c90d7174c6bb48618c8e58fa423d52717b120be3c4935890370e445d0481981de103c430416da86e05b23a0c675011e024450e4739820e006c53a46d7872228f4540808b16251a4e1048efc8caf124c90342cf88be0b3cb6f4653971a2daa1fac5ad108d0e9e1308dea821b04342c083a687e3481409d81bc86bb0c8c00d80ee85cf298451242358e4a3efa0f6c40f24e2025a0c2c3f11ccd04362d6869326022432084d2af2cd25a94645409f80e2029204bc311012e07b40868886812f05f40c280550812024c208831104fe006c08383f50db60e248949033231216c404b90a9013e4f54778835f0122435419e8a7c813f10248948411024a04ec4b0809f1e85025e08386db231259a404b8d090cf604243d7855327aa1b2409d84a517ed04260838097105e19ec0844185862225cc4af8ba5021b1bbc086417d820e08c204bc01b002e009ca8980c313bd015604b805500461024208831104fe041c1fa8b0f021a3a6c5ed817d25ce2ef4a6c417d816e2dba04bc40908220c4439c874b05ce015602a8b1b11fa008c09d817b020e2c8c1888b0d024a025a0bdc44d1ebe00dc740405580460c440838125161a2c6c591803d00aa025e5908b170c8a09a43bd863128165804a869607164a22841be886b16224dac04b956a80ab10240118107024a015411881ed0db644a48548f431f6a40cc05885b10851044604882d280ab04440bd8055030505ee08388fd182d015647e8054821b10240c24055803604440bd817d071210241888baf1736300c60c8633021a1dd470686531032234c35682a311da30244b295770d0a01520bec31106fa07b45cd8c0302fa2efc08693111032062c1ae41ed86fa102418885050dde2cd40c2cb7500ab0154431417b8622006c0838125151a19145478a890c6205ec548837d0a0a283a0bdc6530d5a13fc545411188120c4400d856512b604443bd8b99046a09a41318a8914f6022431892430cae29fc469837d11da29f454885eb0ca61b5c3568685151605ec4314111820e006c54784091762044402a88630dde1a1460e86db0f990156204809308220c4413f801b020e0fd40aa8053123206144b0894d00a904462048093062209fc00d83f51d36014c088813b02a6085c4a689530dee07b2088c40902210d7640d874106b925fe5d383cf18012586088899a92bf006c0838bed150a2fbc5ca86db04d249124aecb591721)))) (q (q (ReplayFast.packedGroup 6 0x39bc4798019033a21fc05546a193ba1384034469d89f2572451a4659808200ec0238e448c87388473b4113893a0144062807b0bba0a3c98380f50d0604f408989608c33461439191868bfb041c2dd87448b435b5c6e845938f021ccc316896d12a20c8a2b3c9f3033a0d622aec015003e378445f422b84e64eec0498359045608b22a5c783249514864a881ee836f041452940bf8096209c09d857d2a1602fc0db400b8b4e0b4400542b78b960ada27dcc1726722f7a265c26b1b1d110648b957c870f150c5bf4377908a152a1a8c5c71dc1013e934844125ae01ac02743418b6211ac3908566863f1c84381431b892a40c2185c0391cc10c1e893912d224a071c80142f190ee11e20e3c043038d036606c87bb29590b2677a87211de507d678f8f111ea6390c7a481c788d620143ed87fd10ee0d3c39491e10a82479a0ddc931127d01ce0dd81c70ebe25b43b0804f00e6244a08cc6eb0b725b4c35284df10e616e437587b303a254ec2e7863b1f5e138c08387830d6e162c0a686b1124e07d41168119055d07d608388e9124207d44f5804909f508be061941881f71ddc04587e480fb19dc73787310e5e0eec149822f00fa006c99186a301f61b240d2846710fe148426f84d5095224442c984091b1503ee69b851280fb048c16483df239e3a8426f82f1045e01f41ef88fd095224442048089150e2e9c07d8cd480fb0dec03e80888593137c17881230d0a0f64254891107760b242868d8a85930f641dd83250b4202245438ba717aa059c4128350845f0b24183822e85930b24a4c83d907b6063c39893230112137c254891101f62fec5d3954d17a90b2633b94ab1cde21fc178422f8cee52641ec82930d4608bc49c8658845f0b241859499073a19dc19b80211cde009c11788cd0e5e1cc414986a30c320f642338711061e1a6c3588d31063d0c2e33b8e6f05e20cdc013822f09be32c4a4c83d90e620eec12285711b150b2633b83370042009ca4c83d9031e468c26f87310e5e0a4c351869f0a42119c185942306360b24241858f0d8e0c7c72c838700d10c2e27986ca860f137c17884a880fb01f488042f185e20f6419182f10e620a4c18384670aba18ec34d430782461cbc39882f119ba32e46988677066e0e7414985b90cba1a3450a836b18ca4c1c1a042f18cee048c65c8338844f1ac42fe41238cee0bc41ee872f0e620f6c19c8335004e00840ce8307044e3294767849d0246119c487836b06461d44034422785e20f6c18392af0cee0ce401383351d42473c1ee8227048a0c2c233836b139d0c2e33b829325fa3b542de8520860f0bc41ed87310e5e0f74185890f064619dc149883a82470c1c0918c66861719dc17883db066a0ce40ce83dd0616119c1bb8305055d0c2e17883db0cee0ce40138335033a0c2c76782e505261a8c63242e585fe0b92185c2f107b63a8433b83390032008414984cb066a06741ee86a306160dac1918e590b3f137c034430b8cee0a4c23383770b3e190a178c6a305e1048e31e812285e31c4c3c1869d29321c4c3c1869d1d422d7cb0d867705264edc17886a10d3e23cc138838d06160dda389c3230d4319dc13a874b27760ce2341c1350d0519662cf831e80e301c432c457380e22c222acc0710d41155e03891ca8aab01c43fd455180e21f1a11fc071047d153e03887b88a9b01c43a4454b80e222ca26ec071115d11c603887f888cf1cc4397855288b31c2c38f4447ab5a2e9a220c06d25ad0e2e8868ff9068a42e2060c0c107150476524801b15190466024857b124223a4054806d023a046466e42958b7219cc14a407180e21374233820b8ba254ea038c44700e2119c71184591a4615342a540719b7e33342208dff041601240388470888f111c6f6454da5aa242a272c04910e913762208dfe89b700e4165829c8883119c220854a898715cc06544418882111e26f8466888337b4220967d08b2348a220c87910ae1104534844708ce388c97b84e31a0d1106220887910ae111c2338d7325ee388a105ce2909b6109470f8a7b09ca348c67c8467121a213c44c820b1ba6130c26e8e188987136c67c890d109221dc23385570ab2130c69681431b42337c237838f0f32361a272c46709ca152e26a8e1889cb33e426d967d10fa213c4868e2889b737b467c846709ca348c70f8e29040e126c2ab85550a9a119c44a88772cfa136470c420b8aae155410587270aa111662718466888311642208b00898301b4035871288cf38c47148e1f08ce37b424a854b1132213c4db8d4e88cf38c42338d230aae353c3d584d31c31119e2338cf900a2387c7148e310e42155c2aa84db1c3236342608487091e21ec7058897018a335c2a744679c6238a470f84671a9d156e10388d5069e1f52233c55b1c3229fc44e88991136201c46488e308ce53f452e8dd31b0e270c6d0455b9c3e126c6c644478ab615642234a7f8936152a53dccf91c3e125c6f64441a4221102534c4590881299602085af15a929862f283050ac1297639085248d6b204c456417784e2006c0bb86b494b3079c1eb822894ab010c8ee82a094a709acb3043b187621bb24cfcc93133d1fc612f87f08367023413288a5114e1f8c3e781b3047a0eaa51ac68113b52896344911091e30f0c4784a23873a243a4bbc5b126860a72321c305063d18664bb82c9052a) (ReplayFast.packedGroup 6 0x7dc06f81f522c6464c77c845d0e7601ea06fc9f30442283a03dc07b03ea463c8ca903b23263be439282d116d5028e028816d01ed01ee0af913a8023004446e85410a7e31ca008cc6b0cda31e2002c4df000a134c270875f002201448ed85850b461634a8e811b023e037c05181f503ee01ec07984df000a134c270875f002201448ed85a30236028c2c2951d01be07d40fb816d827a1d9a051c0a3002101ee03d919b1f7244ec104816c80f7057c0f881f900f63d94104903e83f31a4c736407b82be0d2c333873b007201ec44f87290ffa08d443b814b0e220ee203dce9705a201ec8cb8d69097d07d60b681f102bf402489c8ed105a2057a0f8c1f106960d347b241f183e23f047b28e6d046a00e444841f183e240fc5798e8683e3052c02180bd1542465c1688efc82db3c14823919d1f7244ec168814b0fa5057e89a87011f25047e21f801123b6161427f8455023e007ca8e858700a2138407c8ecf04ee223c2b892410f55046e002810f89a645fa008c4d3000a45fc0029035000a00443dc875f029e3a5c39540118ebe138400884d3000a137c4f49035021e3d4472982d103e9043e26f80050022138427489e90ebe40d4087918905a21caa087ce6d1e0a0d3c0a586670ca226c2008c4d3000a137c7a6903f2336463c33384e10ebe3efc8cb834f0296004427484c51102201c2f3846b1dfa00a488540118296106c81f803f050e053c3dc90831d2a3bf402e846b0ffa21dc9f6879723c242c405985151a9a45e2002c9e909be001481b8005206200448ed85852a3a014406f84d30022001481791db0b4613840bd8f5f1542400a06fd505139221fc22980f501ee046c76740058022476c2c2951d0ebe138426984df0009036e20d82870cce02bc7c98ecd224235948998ddb02965a1430488a90ffa200c3fa871d0e3621dc45a85c30b8a13142aa888515ba520c98e8da2815f47c44728807250e2354734408180860d24a77400581023ec48c08e151dda45ec8be834f0e425a1416887fd100a200c40090ff23761f6c45a8837118e482c2bb85250b021aa433286d121a202bc18382092cf20f54002864f06ee057a057d17b1dda499c83b80db1a0645b41a9848f19d627448524081889a476c2c385a301a210e404080af1f72462c77a814b05a2037c14f80bd0ffa082443b912d021e12ac33584c722ea1454920410fa3b6162473780db22ea14bc1bf40dfa3b616244318dcb1cde036c8ba852f091e26f206dd1db0b0a036a057c43901a2476c2d18081089a0a1c2c28721015e399c7da82d11f161ca44318dcb24ce1a442e485831f56036e2588ecf260d02be0e38ca327aa07dc9838170810311348c18d811dde461c7d982d1053e22a4333814b017a1ff440187232906097443b88b523c213146d181dd263a57dc10840118ebe138426984df0872390c301855b083600448c18d8120623bbc8c38f411f663874607921505a20a1c454866702961ff405e88f51d8e1c7438d887703f207f40d586cf098a13bc274888b110a053c2a7855520f2049c057806101b60bd408740118022186c7a140119c8602042d686670e4203648198f5f13e205b4b4a80df1f9a40a42e4801082db11947ed40df819e10c46a640d98e42199c5028e6703e23ed2040c41b1c8640dc7dc918b1dea037c2d8814b040e485416890ad01b22c2c2bf80bd0ffa20148ba912d1b965a540b68617073a41fc040896683e34854168880303e222d436392d889bb222426e455b89a645ec26f84d309c2180c79f8fb1205e156c8c0460389a6180c8bd849b1e7d180e26f875f09c2390c20d87bb0c0613fc0a78e951e8240c414396450ffa20143ed90791b023bbc7d991e700ba052ca7247bb9046126c30dcf0d1e8e3c640e382d11c99180e26f875f1046303c2708e430f76461c8188d811dde199c30186cd050e106c27082d1242a1ff443b87c709d2053c394861b0fea144c2e485e3035225947b747c7898a052c7d947bb981e390c7878f4f14be3c6c0a58667069e520c3fb8711992206a438847b9a9461614a5847ab8e9e202a051d1db0b0a52c4281813b01451d7e2dd85d1086e17fc00a850128fd1d268ce81c71f811cae26f918d230a134c270917f038e3eda348cfcd1eda41fc0e39076854f01444d740759a3a16ecb4f82a700ea1404b5b45778b5a15dc34887210cce45ea380d009038e44ba11acf930e4608d2259d12b084f1c8489342a7ad3e12ca0dac4d3230105b63e187db040e126c0b640df9c5a016c0da838f0e91016e0a5841b0c1616c4058803f05424a0c9a38e25084e1ff4402880102061dbc8e293ed0f86037ca4894950e02081c0fe81f90e5624043e8823f00b604c20dac1650c1616c401f946710c60a9c0da8977100a1c643e1949503ee3452153c1651b96519c3af914d0296106c2d8803f0f560bbc1538ea327da41fc3fe82cd09b6462c00e8ef48f57059443194670c1600fc9818f21238a07dc46189d10e3234523afc14b0836059401f8799121a5c8467a838f1092519c6e591c527da4c0c153c2ef054e3a8c83f4749a31a00fc47b8207230d1d161268aea8e6329e453a861d14dd1c7eb0a91fa89273ff47fa84931e291c4e88581c71ff91c4669484c48d9747ec49993028d8f17a45f246a38b62136a172c27514b102ae1ce8d67018633ac2cb82e50672)) (q (ReplayFast.packedGroup 6 0x6740d093811ac226245004111820e09a42b282a3029e43d4088895b29f638444238d32822302443e282d30bda302a070d50d114a203402981070aca06a4289954705461b6c0888258812f047c1c980890ee215940d481b1020e543445287e311da03840ed80971786433c12c40e180a6041c13a878d07f60c4410780e1216e0bdc4ae8b1085ef433c19341b18ee207b451d81a92dae563208fc77103da09a42b282f72abe59cc4538e35119e047c5ea861d2c9207ca08fc2692abe22943f196730726022438c81a9023e36740d8411f81da059408f42f784020f2c99c420197be041c51f41ed8366513a0edcc17183a08045d841999e8a2d72070c92f022a286a04bc6890331024e0ed940080a723f408381ed0c02006c0708387012e045c188825905ee014c04942f783da0964083860101c2102418882f68127024c9ea42f78036041c36d83870712221c357835f27a9096600d810716422c5c5338b25164609a42cd41ed8a16025c08b831106fa024c070801b070e102408382310dde25349ea802281c3038428581ed01c20c44443840900521bbc011886281c309640f688fd01c20bdc43240e18036041c36d807f0052038217bc01b03da23f41888097108e544c08b841104fe55dc0d28239095e13246fb92fc84b3006c0f6872d012e0c4408395d305ee27a4a5885010db6123427f84a304b1024ea9385d70971014e204809304fe014c18c83ae870f04ec05443078626103c1bd837d0f22041c289869b1b22135422483bf1b650bee0ea9355012e03ba037c4df09a613847c9801d009a029403782fb060d087604992cd0186085c10e8a63006223ac17f815086ff171c6144377893a190217dc02905f50dbe4f0846a86af046407243518dee07f21a6c1df25b50cde2e8951c865333c448542f98aa2207417c42f5808e431216ccae128b61c3a070ca6716422c940708b10858f36bcae342ab98ae0bf45b6429990b62eca13bd6a9055d08d635486fd0d0e1db4238941e83fb16ec97241f58ba6547403b81fd058e069408396dd03ea061c4dc96d714fa28e45d58ba51752099425641fdadba1cb42e9951d2dba07d403b8625051e18040fe9423060a0b1c0f78a7d161e108c51c8d5329860044309892b174d07f603b935683f30d1cb7390bc83eb18947fb85d300ee0b1c1b4836f26ae189418281f50b72138c3758f8b25b60d0c1a4865f0d1a42cc39789e483eb174c03b82c706d2189467741f18432087c4c641ad808e3a920c0c045008654020b6c6750e821d0c537415f84d21ddc2b788a5110a4c743f186ad26a61174a9441458d6217fa08fca130459046e50c8a2a8133010c14c809881f3532423540df81c60b6476740db943a23ca05dcb7714de056c5a740af9dde38fc8c140a3938e2dc41c38b82810f3bd48af9037088a462a008c9d30021017e2a983a10ec5004600291db09a6161c008805f19fe477c06284810eae5a5c153405f89be13842698011293e017c0fb91db0b463bbc8bd8fb3230640c48c382d114ad01ee893917b2062461c33380ae80bf476c2c39241000a137c27084d30022017c03d949f03ee3c4c8408599089e1c8460a8ca30a2e3eaa02fd1db0b12161c0288d590e7646bc1ed938707ba0eec11080df2482094c25d88f310b6017c2258d8a80bf111c8b74011a3b6162426984e109be527c028800500221cec07b950507d64c1c092937b0a5e21fc02f8adb0301017e42d8cc728cd004698391db0b1a134c02889cd00a201ec8ed85a309a6138426f949f000a021c008805f1dee028c77f811b1d05017e008811f00be3ee47dd8fa51ec23eb4333841b0b8e48541438d2a80bf004434a80d1006e02ec06d9161232242bc8bb805f01f2002c1ab8145028e06b42ac8ca6823f1ebc5f240db829600dc00880d101f2459487b80db081236b207cc2d1050e03e4056968d055502ee01b9039208240f48158fdd1fb2408420d814b0cce171c05d828b1309021e03d91db0b46134c27084df293e014400290810d2a021c051811f1d063a147448e7f1ce639f42e38278823f010c08d8eff1dd63c0c75380bb091e145c228967a8237010c333834f02363bec77483511b3d046e1a7866724161e2c47240a39f7239547348e651cd60f9473140878d2a03e40568599089e021c0518fa11f4a3dd4390846c814711747da40878836052c1a78287006e0a843fe88050f2e1f6c043800080f7138426f949f000a01ec07b812502f23edc81a834f231901ee03d82530486476c2c485a309a6138426f949f03ee586c08f80a302361c641ed88f302f6216c7db8df52319047ea4f80052a85046e270807b03ee476c2c485a30b0a134c26f949f0146046c7368f051d0e295c74b95071d81046ea4f84df09c2134c8ed85a30b1201ec0fb80a30b0a046c82191970e923a5ca83910e8237527c26f84e109a6476c2d1858900f607dc051858502363a5c16895071ff9046e27082530486476c2c484d309be001408f904723363ee48b5811b22260d0c37290d8823f1384b0d84d3000a047c7b2903f0e2636a4a2d8f12823f07dc129824323b616242d18a571f7e3e9c08d89a310da0cdc1b08f8a82370ca461a8c3d024a14f41538cff1871028e8ca903b1f7a464c77c834f05a2442405e81430292331c86d407ba3b6168c26984e109be527c02880050146) (q (ReplayFast.packedGroup 6 0x6c08382ef016a4edc11592c5002a007c0a68383057235ec05b8e40829b038406a822b003e04049db82af090e04ac2ae814d0556004423f90ed091243f20a6c0e101aa08ac08093b70aba09cc11692b127fe122a099c0d502024e1c59f8b4081c30354080813301c205342b182af05de02d4191819901c21d1431f812b03d20abc17780b51b920c8a0f4c783090e58ecb5b895525a612e44fc41998d3e164a0a6c10102660abc19182ef016a0662070c2af06460bbc05a8487025632940a68c9b01c2066611e838c81c308841f2863f270e121c00880e100d20c0c76784f7090e16cc197414d80b2329415783230c7e4edc0a68783088e1d8c5af89cf03320e0c24541998b660bbc05a82bb0fcd04ce08080d504e205fc369848702ee0abc191863f0f061d8c22880d502020eec9c395fa8257590c09583db255e0abc17780b5235e04cc0cc89391ab1066613981e9055e041c17780b50e1213348d78d7b0d020d6426b8bb682671c2419184d5243104ae8d7812b0a960c8a095c1e909ae04ca080c10111fa04aa080c101025704ac593410182020c8c9e880d4832f09d40f48941034208a2080c4870202065c5c4801b14f209a40838b8b033238446298311165d06663f58b46832f0404095c5431641040647e801b020e142c5928101171629e45ad86530db9040606a850b164a23f400d810703ee121c29e810103fa0c2427f87eb087620fc3f1888511da04ac0cc8b6116ce100c0c686ad1a82512c8de8d95006e479c6da91e0825710ec41f88850bd22dec6a0845d263904062858b2511fa006c0838101170229cc36e8b548203142c59288fd0036041c24384ff0fd604ac0808a710e6229b43568e790e7104063b6843b020220fc4208b7b11da233c30e94408257041c3008b570c3a4622080c6ad04ce565c77281650776223a06ac12b13820354083801b11fa04042a48ab114b62a9c554860d13761b7459241018256270406a88fd0036041c55a8b8b14f22d6c3be825d08ca183459286ad0ca63b9410494a681ab04ac4e080d511fa08ca06ac12b1382152451b846501aa142c51b8b2511fa14345ad943514f21de40c6810112e607ec0cb410184be1ec40804233954e143452d850b08e22c941cd8aa882030404082843b0d5a350441f884309963b94046888504661c5c98e4197831a0fb412f823f108610ec2858b24825711ec0958b2082b71e1c41c412b8f0a4c8c47e84810a7e0c8c58f815b145a2d340cb850d09fe29ac5a9812b072a2d420adc15b0a1a299a0adc4ff0a162c940ad8a33073628ba0adc4ff0a162c940ad8b610f622cda240c47b155e12049bd88fd164a2aa450f850d14b6056c553448188f6142c557447b8a8a0222238c4ff1555119627f8b7c88c7104407741c58dd654ec63185cf0b9a119a0dcc01b038a06e4250423d8d3e48644a88996846722243e884ed047a08cc0974217896644b20d0c0590446085ca30822b13920684230c0530a1111566ef91128863172421844538cc6286a228ce9b161d112ea04936088934b4c0a644478f062672222c7090a961adc90c43b59a3616041da430d820a09b448f424b84960c32049c3c3012501ce00d8072887f16c48fd42cf80760b3a066c60f01990ebe1d780ee862f005c18b43b780fa0eda185c047061510ee13395dc837b04ec0de43cb849a0f2a08fc107023d10c602e87b488470a2c4ac43f78f661802186c30d08c50fae3c0862c87cf0b344f643e58276212a1eac13b0ea10f2e12083f687930f9ca2d8f24877f12441b5805e86db0db44c643b9a20e43b4a9b8ff6875f014c05443958e1218f49fa921908f625b434d858b1b910e1e2048f3285d70c0417587070aa50dce0469731047a26420feca7514ee17a4536411b8236294459b419d8c0a029205dc7870e6e4f6439a40a3814a530a019c033033a028c5ae8107146223f428680ba833b067400e80a30f1e19849ac8b068147041c0518d0503fa0074506963e83fb028c682819d806603660ce8d5c8147028c01980d916321e44330819d83fa584206cc791033a028e32e863f0c7a18ec3ab875d12da041c2698dc9014601349ae859d2a56489cb1f8b2d16b9028e8808d5d007b2dcc5bc80a30a8e477c04440338022138426f803d243610dc269850f28ce2a5c61a870500663bb47408ef51cce39341648a04807b25f401e850f0a02528c2c6804d00fe137c4b784e1000a1094b49946718822a5c61a8c4704d2557c452885d08c210ec61f9697110500f626f801109c20014269803d17ca42041e4844f2a86166406c9100864f08b44b54319a8260e5400b80cf819e347a18bc027018626d217bc5b50b62463210ed3870a2605fc5af4095809208bc04a84c104390a5630886150ac1096632389ca84a7197414a4247848e011c01f8f38848f2f34808420f8cb2091c73d80351e2d076e00d805301dd06c627583e8833b007433041878ede1fc209cc6bf117d047e31f863d2615044600f8015027204eca85860481c31e0418b40978e321dc408f83930112025c07081ed145204441be8a4d0d1217bc3e6411183525b5c3b881ed14520444aa382a3030e292ca8685ed27de22920c3c7910626083c3ef411183525b5c3b8947d14890386029810704ea543445287e3101a03843c686bf12520c4410787df02220f8c1b9818704a6) (ReplayFast.packedGroup 6 0x954326871903ee0fbc0f18d67070a26340648daf0fd2087422282a5090a4b4c4d48175028605dc27384870b7617fc2e082bf028a0bdc0ca918d22ea460423690ac832b06547d8834f14a9065620d8ca30cce3edc2118f76828b3f6c8149035206e09e481740eb997203dcae580eb023325b42908faf0f0616e40f6820b028a162c24f942313f903ae41c829909cd039e4b68521071901d6019807506ae0f5439d4075806619744b685211f5e03443c18069293e137c2dd80752d6e014422492d30e7620e426986290e66359c1dd80eb0a26560c2678297033e07e4073819481d701a427093610d42140c27c830f10b6036459440c98ba2041c15782c7139d00ce4b6865d0a42041c07580330b7601a447485fd0cba0464152896d04aa1e0c06488390533140c26840c981d600cc2dd80691026197408c82a509cd00ce08c80330952197415280eb09c20074a338e38806717fc2e881190f06051438487551f5e197415280eb020e25b412a80c9006601a448883f70d6a23a4286936125ea519c2df82988067255401942a58f0616e4146872f02890466075873b0232167a146c96d12a2157a075c28d01d61974083896d0eb21e0c9aa82ab086e134c969873b1d3a0eec20482a51c6a023cafd42ab851a03ac32e896d0eb23ebc12a87830e664b4c39d870908120a9428c865d020e0aac2e884e709e22714b2a42aba6aa578c20483bb1222540c6888e5d2a6e0612152c50d0ae20e24121891c851b19744b687590f0616e40a2872f04d3138c19340eb8952137c32e896d0eb21e0c25485bb0bfe1cec2048385071a03ac66184ea82eb48ac0ba426792c64caa12ac5910b2e162435d96d284a709a4b03423f869e0de211ed033231645f40e391828473400c7659067225200e402e83e68467134c817422b9e8e31fc78c4229a29241c494e8ed6837306840dc815284430d7c6764219838e3cfa10ad02905a245c20fed183015e53cc8ac41fb881e0a120f6c65f04a507a67408ef5069e0cc48d38e6680cf06fc34f80670e750796b6b821483b31d8c6ea80272826273a0dfc96d047906be1648eee834f508c27f814e823f073403cc50d037e1e441bd838104f601e4631932b034e5754609811f0cc1069e1c0837b0812006c74d81ae80f307041c0850300360dec0d781bf062610243c8827b034e01e474d41bf88120dec00d83810a1a218c0d7cbb313c62c3a0d3c7a11b4e17ea0cccf291f32435a0cbc40f047106364f7872c82df352c58740979642299c5878b27012e2c5a0b1d645242a46220afc14d26aa36e2027c1cb009d056e6dc80932b0d05366dc81db2b0d04cea9389b8825706f4a0c411583424fc207fc61502dd012e02580a51442042a07ec5b12c41038e6ae80652c2103860f8810a812707541d7402f812600bc54780e3182e0384605815f17dd024e60e80fd022a307c0498bcf07b206fa049cbb1183a03fc04480e1181600bc54780e3182e09a40c6816701261f8c0d74093983a03fc04483c3005e2a3c0b3812b0e7e045460f80fd01c6305c3f6883119b2024c1cc8c1117820c9438488d68257045460f8c1d01fe022407e878d005e2a3c0718c1717621a7c095853b10723042095c2690ad649644784115983a03fc04480e3182e2ec40178393151d03fe5d880e3182e03fc60f802f151e025c5f740ff81fe03f45d8878d01c2302c34f970f130211641be8c11179e500c5e040ff81fa2ec43c680e1181600bc54780e3182e09a41dd88b72d4e2f0407f8c1f0d3e1164acd8bcf0f5a570c48a882b02ca1b6207fc3c5179e0b940d08f2681fb0454071cbef005e2a3c0708c0b11fa2f7c1cd850b183900be2868bb101fe305c00d8a4b0a1e30740178c1701c2302c2878c1d0bea03fc071801b149609b4a2788a5114e203441488ed0f9e04ac5e0839700fe04c407e816305462c8c36d82d282573e2cb7f93fa805f0dec5918bc1005e2fba071c17f01122ec4071827b02560eec1e78c1f039a4afa095c0e3176205fc0448165182e143c26b84e30bea0a34608945b179e15b40ad8c1e81c705fc5d88bdf054a13ea070c0e10a062a3a070c0e10a02038c5ef80530db6180488140e389fe038a08acbdf01c74cd460b40e189fe292c60b85010bea07b45f740d5a06a3c647ed9031206e4c0c43394fc816b0d7c27c8a6081473a6465e401581aa040400a83dd2e1e065c9c38b1f0a6e2c8200ac48701aa040409582af01c209cc08a801507b604cc0a680a31436066407180b5068e1a644cc849709c2095205ac2ef016a24e423340e384e6005c00f80e3014a3aba0ccc0a3055e0454139801b0332007c01381e5034e26320ccc75d0eaa1d3405183db020e0abc17780b5090e04ac0cc89db1af6353469b899f0d0625520ccc755014634dc1ed82af022a09cc50d801b020e4e1c30081d909ee30ac10c86e68147006c9c380a30d7e1b2428940a3855e0454139801b05de02d4095855d0ace066400b898b01461f620ccc2730ace501c1ed84871e0e32d476e8f8b06ea337c737859708aa120c1a78492829b0f6c15782730036041c17780b512360e3435f87810d3e07a41758199029a159ca0341e9803603bc13980e31d5d066600d838d0d3e1e0435f80ef055e09cc08382ef016a0bac0a683591d5d053615782b91ab235ea00ac0d502020abc070811504e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0a04cd14b0136453400c89790b0e445c33c8723164d007e32f865d0136002484f82fd0c6a093c16082af003e445c4c780bb02dd01d6004909f1cba0b0487640198012427cb348dfd1c0900268a590ed00ea3b5c00c813b001207240d0930c8033026488b8009003240442d88f39048e5244a4991c5218e1ff414e91ff229a43b404d8e5f2331026603a8ed70012012c0e490ec80eb43b4004807503723ce203ad0110072002400c85b1292247143fe921509b64c3c8a490710136174c876914d18d222ac0aa835f222e0c54161840914c1003e083802e801343b47cd80bd2292027c76b901105a2485400c860b0ffa471416f800905b60bbc05c800f2922200446385b11bd225e488b834900ea45343778b250132056c2f186c52a4e345c310907105e608d204cc099244206ac2b9407580ea4a1205ec0190c1640442d885df013645341a788d50ffa200c40091c5106e231c16d82ef12f2445c391967907a60f4431981ff0839027e8088f9b0086006430585b121da02f488b834905421ff44028803100247143ed8837118e0b7c16d800d05de027c2ef809b26be453483887232cf24d340b982f307a2097420e409f8032404402185b1017a445c1a482a10ffa4714a488f390092182c16d82df001e002415e91bb10aa4524014851b20e20bcc2e4821b1a2e027c35991492022010c6f4913d02ea056c45d9225106a1dd49d4886f10e220a42a6866f27f502f68088043003216c4204897b039e02f479c9491238a1ff446a829d261e45340ca83430136431c8cc83a1073e1794374824a817b25ec00d860b009206f44fa897901ea1934177848705b6219c21f4019a1da006479c81b902ba453405e838f202216c47cd834f11aa200c45a819f02ee52940d394e9228905de3fe882102ee46644398e5c834f404446a8803116a52948a288f5199606a41289116833f3e6c0ae914d017a00641c7819f245645120cfd01111aa200c45a88050fb60d3c02185b11996071c8f38da3222e35542048ba282bb02f400c8f39071e40442d8809b1d4219dc8a48f9b008643b46ea8339066a41c48cc815902ba0d4c14e887f0ffa46ec68188e91dad060626a9144817b0e3c80890c70722445c05e8f9b068605248769011008616c415088050fb6102490183de817b006479c8391222e088c1c783df0722445c20490ec80b7050c05e4019a1da06048a680b101a20e3c80885b11bd2065488b8391218e3a849158cdf1f36451400c8021069210a4458805b1da63ae40928123090e0ff20cad14d013645240589011081206541779303102a47143e187fd242a3b5c4a9819f1f3506568a680b1202200fc2d881951f3606cc75190c70686069c15041b3813602c480891992c8a069e40287c3033f404401f80d1228e24440e1419589c645320c0c38f202206547cd8181218e0554876876906724ffc2c885890cfe0d4c1af9071033e445c20489531dae1a8c3fe91bb1a0645243468354833f1a141dd834b0e462ed43138679082237020c0d011007e16c41a281810541065680888d50303200446394fd228d05de1a9835f065a431a0bad13d2292056c1bf4153847a3ed208ccecb1cce22c472641158dee0454b5183fb06261e34209825b251e046404d893d174a00bc51c8baf14fa06ccaaf41158f1a1bdc2098243022a0f8cb5c86bf0ba6494c01081a30dee35d208ad6a30dee1cb41fd8115028b2344034831c8267022c58c411981361bdcb5188b702a6046408a891109522e9a08cc6f71aa1045637b96a307f6026c00e84e1127a3e2c08d809b1d863ad445b8ebd0e4a082439d8ade81d73ebc17440a5803e005c05240e782224bea072c26b04de2922064c1811eb5026e4b686eb013616442cb81ed0491026e37585b90d4a026c26f84a9093e03141ab809b0dd616e47d7860113fe22b40648119055d026e04d810701c9026e0e280e72a7617342ca86eb1f5e138c116961b0ba6082c26f85b901d6494426a809b18c64e1c09185131d3633a40dd894903c61752075d53b0b2a164410585b915c6138c5af40e781ee09a2066d1a51de501d600a9146806700cc2e9807512da099c9958639051901d601985d3019a1d6c03a824326de5b640d293db0a2503364b689510cba07ba03ac033020e01d4066878301ee4b942dd80e71372379447f84e681cf20e46bf8732819b00cc97285bb095203344c6873b00664b942dd8075020e102c157891101ce053c80681a70a060a12073c1071372290c5fa8bff16322f5404781051269033632e844904821e0c01992e50b7619747d78075020e339406693db01cd033609989b9096e2db40a786c90199039e488808914862fd45ff8b1917f6097c082891e80eb00cc2e981070e3206fc9c38faf25ca4cac3ad85bb07de241c0fa807501d6039c138898d022a12a48cf87b714862fd45ff8b19061a2fea08ac487233e491a073c5bb0b4607dc083864d0152083cb6b80e71a16079491f8115054239ec42c8e86822b201440087db118e15d47588ed9087a3c12075c1f10e75039e88290931c9258ec23b8e7680eb3b3c39d403392da19742908faf00ea00cc064c40f0812047c4b693db27ae1cec3858307071100ce0838075006619744b682550f060abc18b811501ce03ac08380330cba25b42908faf00ea039c0e981c103520abc18b811505de) (ReplayFast.packedGroup 6 0x285401396b707c20bac80e8fdb0b960ad415b40838812328427c85090dc61a344fa402d881202d2000ce8102f60bbc9ea82fd1fb60004041802d205e40d404281df23b6121c24e90311b9e40a2042c85b0b7a40c41e383f92051020e7ed828b206a3d7c78c9303016220543e1802d205e106c0a587a3010627c406b402d82c2136442d4001a7aa0bf47ed828b1d0240d47af817b05de00b404f8f19260602c440a8001205e02bc042814302923fa443480d4810b1f6c04287a2815f4f5420b88ff2039021604289f102d500063ed8e810836052c3d180850001027e7ed9035206616940088487093a40c481488e1238a230c8e392072d16279a016c311020e4f5417e8fdb206a40cc2d282ef005e17ac2f6802d013e0f1c81488e1102a47143d288c30022121c07696ad295e40c42a08088813f3abc13989f1011100b61888125206a16142de9507206e027c78c8d6d005a421a04fc87f20620fd4814930702260dda012c17b002e0bbc004809f27aa0bf403280a10b62182c05c802500360c4405d82d1017a0a8494187fd1e3a471447082dd015e085205ec34307060d7c86a40bb81760d0c1c1835f1d5902ee17e82ef054237443fe91c511c20b7477380af815a127408994230f4e476a012c17b01724f5417e8065014216c418282ef0176009477a85bd015e0a846e887fd054e47144708ee6817705ec05c80a127aa0bf403282ef05a202ec1a48343225243542048323105e116c0ef83b6817716c415092830ffa3c748e282a711c2085205cce6705a23ed2057c34906863b2c756835f076e13e436f40a1a692462204fc6f70012005c1a88f0100ae026c17780a10462041c05782d701720b2c04f40b9a0fe0d3c653928320ea0a9c79140af85de026c1a88231020e197c31f96b700ae0bdc2dd828702f60bfc05c8e9320e641fcb028417069e23543fe80bd0176414c05785c10bfd02f683f8f010d860c9c39180c30fc22ed205dc67d073a076451140b9ad6e0b2c77a8edf11aa1ff48dd80b9056d02be0a4866901a61e5a050c017062608c204fc0251de902560cc90d7087e4232012c34f1d3e374465382a71dcd005e0048017004a013446f801d01290266127809592f258fa018d0a9059a412a012c009002e0094018407d9aba026c8834065a1520b4474f4025804a25e46ae886b11a21afc06c4025804a35749ab88d100420dac2dd806500ef197432f805e804b10241af85e5070623442eb9693004900c6018801680af399c7af82cb1ed900c64bc9610802f0024018805700fa4f54687807700fa4f5442f80170132137c04a40999a8a0abc33d84110aa5025639d886300fa4f54b4a809d045a108456c8adf089e1c94057407d8b7601f400bc0170186033a03ec0eb00ee0a541744077ac22357431a88d10b76008403b865525ca5ae435f81a280af00c4004805700fa026c6ae407da20a4384883886302f601f4269807b9ebe16b40bd902f154201ea03ec5ad0542200c7c588b51996134c87f40578062015c03e86c31e02026c43180950e4608c45d2803317690256747903680fb0d440044079803e0aba02bd3d500ae0184157407580c20d7c2eb82210cc204f4190406186be103c2088cec80af015c030831d00a60aba030ce9b013a041cb2883b300b75b5c74f881b1d5900c6018800880af0e9403c82ae806300a400e89052c7d006615787911a121982004d0110032452400482d11dae00a48764009961e452c80880311e7259143fe91bb00324524004909f00b6445c1a4834b067a43b47cd914d218e3a841d48677234e397c1a9836120e2340c10d8ed700ae1efc29a405ba1da0184204835d055e00640048075213d00c6004909f202200c403e91170156431c1a1805a80fb40441a4805ba1da06e47cd40318012427c01890110032452476b85e70ffa46ec02d8617012a200c45a914b228e01f48a6920b0cd202ac863407d8012427c01890110032452476b85e70ffa46ec02d8617012a127c8a39143202200648a48ed70bce1ff443b809900fa431c738818081330184708914a812b40448a5911700623b5c01c914329de451a02dc0190012427c6fe8809013100c6004909f018604ec11794a1012a07dc7cd8031222e127c808914b0032405c004909f255e451c1c7872707a500c6004909f027602547cd822f03ee030c0248019202e0a44808811100b600c204cc2ef0451018604f9011003245240308ed705a21934004909f055e59a43c880991a8a198204fd011003245240308ed705a200e480b8009213e0bbc17e90710b9201746684061820e1934004909f00c24abc04f80990186127ca50409f8032002484f919921da0bf49ae80a11415018603f8019020e002484f8291013e0bbc41782fd06020bfc17182e1062641c48cc8b2500c2012411781e315ee20648764061803245248088247162a28a41f380611269027e32680190012427cb3482af0f2219846a28d3d233202668a591430c12404479c92472d6101d617782fd0451006687686f70031007e2048114803343b44399011013645342da8ed70072007c2c785c10ba2174cb0290711cba00641778cd0803f404476b80392296026c8a68009213e1804326865d0cbe01d400f907100d2017404c82ef0626027c88b81691f3611ac3fe91bb056202e61a98384813f16d43918cd10af2)) (q (ReplayFast.packedGroup 6 0x441a03bc021084a010407580771aba021c0c884e32319025604a80ea80ef00842128041016a03ac03b808789c63a3203bc1650b6e193403b8095010e4f540508e5f14ca064c4298065100e093c04e89d9219a43541958eac8043109402080b501d600840538d5d00d2549c0ad81912209029e21280210b6e010405a80eb014e056ca9393d5271e20144288b33102d029e3268077012a028424c89d5004d02562db864d271e06443ff91890566457203bc5b70872549c9ea938f03221ffc8c496e901d900862128079084a244467a84250d0a008404a96d306960d14053807712be414a03bc04101d6469c0aa836300ee1b0c469912a814f010419881e91d9605541b18076812b010405a810711a20d7c0e684a902da0cc4053403f80421a142db80eb007e010405a864d021a10aca35932913aa21341a288c7029223441af90bf049e02520a4cf0123f6031c16b410d884a2442010c425008202d4034935700420434b1d868513aa1094034932921c233bc32e865f077d043605a8425008201a4a93953e8083010440981a3020e010405481a904b23ebc490801d048e002404d80b501d606ac0868cf51ebd04363268cf5206a40dc08689ab200638cc0a48fdb1fd20e7417641ab8082041c474809b28ce218c42d83150ed21a320d1c041003a2442063c97910c6031c5ba4041808202d40d0c2af020e047c054407b8b5601ea020c0b50082068469880090346041c00093b300fe041c5148b25164209b4abe88a70f9e107c098863d1245068e3c49480834327a40044041816a0104212815b1f3e09da020c0411a8602660008b16808302d4075804103423fdca359329013258fc6a886f326ba17e4b498c62834319340048001034240cc8c496b10c1259a48b841a1834216ac01f929510021ffc463879d2d5e17c42bc85c10c464d7483e41a1a06a16940d088c50f3a53cc4f4901c834340d4903819facd240a2020c0b50c9a03ac0cf803f008240cc7ed80010341067e0cf800103463f6c85590a90b564a54a6796b0834706848198dd7231106860d09035103e17042e4935d1f9906862d5938f10021ffc463879d23f653ccb5780ec833f587c215884d118e424c8fd9104833b12644b893291fb50666326918d1dea25c485640b5833202d40ce819900f21094000896d0dc20c4c31f81ef12a252dc2fb819f063243820cfc1990c7e067412c81ef013601e4212802d28ce00044b686e106262544a5b82ef03421444afd4199833a0664592819f01362c5c0198b2728ca2c3a0ccc19d03460004212819f013606644098bd083470004212819f033a026c31f81072c22197c0b48435014d067e0cf8001084a12a40d141a7811e38d20d1c1a303320c4c36a419f833e068e28683130719068608385a0833f2c941898b152c9e2c820cec19d1be60c4c0f9419d9be620bc0cc83130002109425486d4833318fc1898199033a17e40cf80eb00025afc24c80a111f644120cec199090e0c4c48884250f26000400a819c833f2c5459089a7164d06761938b15246e2c820ccc48701d62444083842500024f4423e40a7814e00220cac64d220a3fdc71e909280f325b412c80790c7e1b840f789510626041c28786ed07c25b5c76540a7a47e05da03cc259014e234403c806882ef33d474040a7814e1afc2fb8259013601a40bb93570042068a0bbc069115a23443c488a281d703ac0ca8e4c81d703ac7a3807f033103ae0c081771e3210941238685032a39340ce834b15f208ac7978f3702aa1da40cf8853100e01dc78e80ea833f3c640bb8425033d06760bb8f19084a06744028851033f24444db419d82ee3c642db8425048e0a820ccc177084a026caba8e4d03323c6403f809b1e39066664f8f18830306640ca8f2f0dee06020ccc6010db63d0a0cac0931e5d060678c8177084a55d478e8f1902ee1094488946a82ef3ce426f8f191e8e3ce42708f0d00023ce426982191e8105d6212800082e70fcc17c416b9242506201ec015007905a6a338cef1aa205541df4163abd23e2c1a4833f1fc105762dd86f1044d055e7d99187206245ec2da836e81fb16d407e414b9a7e3ed2005c5a70296199c168834f2d0a22a4005836f0ffa1ffc3b681ab0d9e21dc3ce96ab098a17c437f84ef0b8613720a1c04d0339044ea9e800082233edc8bf81c7230903d678c9035093640c2076d15d2a4e41f2075c29d02c6289a06cc42524de16bc2d4809b2311035e0208da481ab261c77940638502018ca6184ff1421034e05d8ac2819f080c0f386ec80073aa400140bd8a2a592c419853b156902ee2f485ed164902d637b882e815f027c213912c813f282430c40858e424402041c71b0aad01ee2d2903480030004016c4e10011009e4bc809c804b40dc8c582d11de9005e77983bd1d9500060048001009a237c0048001003a032a000c01705de00240bd80012c22357403e82fd01364414a338ff7004a424c2d682ef05421ff48e288e121fa127400840259b7a4412000c017001200941198001013640d47af817b097a009c016903700f6400a016c6f7005a3fa4204809b206e32841c683530352488a016c409206a026c81b85ad010608c431f865f142a0f7c1f081f70e3237d2013c001013640dc333841b206a16b4177885b10c610240168fcd0512020c1a98363046218fc32f807702ae) (q (ReplayFast.packedGroup 6 0x177c03d938f0ffe1e7401f8008800b000c00980eb0042000403d8005271e20044638009001619348fd8575214e1c8426f90ac8033177c69a8003001601ecb2881070c9a006421f80f3093a0f0484c4013800a000c2ef9651020e19340188165006a004c9ea8d5d055e0184a938979023e0ecc74d805b004d004e01a801300120014001800b0bbe193437d880510a200dc24a94430bbe205a01bc6fb1002231ca35843f2af100d62ef80d100fe004c01a80090c9a000c37d87ff0f3a176c08382af14522c343c8812d247a1f24b768b1a806b0abc3c886610de6032a018c0030bbe00c415787910cc200d405c86f31a3100d601a81b91ab900d6083804e8063004c00480050006002c2ef81070c9a1bec40088c7006251ac21f9579009e3dda018c009020e121c24a81bb2d123eca009c4df002500964b6853326a2337200cd207087e4282009c0050006002c083864d004a004c15380310c1600d401b80bf003100de0378b4b0372354201ac4250002015c9dc4031884a0004001800b0c9a00b401b4013804a004c00480310012000c083946b090e10bc0dd40318006011c0128013000a002c2ef864d055e1e4433086f3006258fc30583f1090e1a5a012c013000a000c2ef8035008a002464f82d1004a02e40669536808b00d40bd80030016041c3268425054e000401b860b0e0606bc02b971a806f3ddc85690a7214218242478340806b00b4001800b0bbe1934023803505a201940128eef0c16078201ac003008e002c083864d006a182ca358703090e36dc0574035a15a429c24a87210d81004e002810700260a9c01a8425005a05ec00080030016193401b804522ea461c77a87f3091e5c6a022c42500020d3c02290a71c7a015e2438010808b0d3c18f858101f100de0bd8003001619347dc8fab1f66182418f4035800a004c212802d020e0a9c00c81a11f16000c0218e1b03290066a33897910c5004e2ef815b001611a4abc860b00060024023800b0bbe193474681e1102d00162ef800501860062002d66900060084326807b001603ac000938f1002231c32b800900823b9c1959155094a0012001c5df006e010402280090006166400284a50bbe00dc02080030b3201140048e81000a121c0168f5f01d600d405a800b00f61934b3489f10e3e3f6a001c03701ea000c022802d1ebe000401b80eb00823a0401a80b5001601ec32680751172230445e91c9118e47ec7ed824f2cd23f34814828900ba2b4c39e894f13f61064059860908e6004c0948127031618dc0a38172808b000c01b80411d0203ac005864d2d7e117c16789711f9a093c7ed4003806e03ac2ef80411d0200d4005807b0c9a400c02b8f5f040a0254b5f845f2dc60b3c001869710a63f342bc8c611aba022c33887dd008a40ba04ac5df200600dc07580571ebe08140208e81006a02d4005807b0c9a002404a8599000a121c38f89bf033e3f6a04ac001006e02d403d864d00ea22f446389e7006e002c32680f50ae9015e01b80f500ae00b203ad4f32d5e4074a938fcc80af00dc0208e81001601ec326845f11de213446389e70ae900de01b8f5f020e0162022c1611d3500de7fb85df00ae40bc01b80950012011403d842d109a231c005831b2ca2041c03a8e81037a0fc4095849f03ee477c3388d830352118a03ac00b0bbe01ec32682cf1f9a01d43308791055e0bf48fd8fda80eb177cb2881070e9e18ec31f959f00ea25e40f58fdb1fd20ecc36b900280af40c426a8056812b40c426f8057806e002c03d81070c9a40dc390809500120a9c8148609091e015c30f902f05e2230a04ad03702ca011468d83b50c16218c42d80ab1fb5015e3908609091e346c30f8001118a1e74a7996af203a23fc7e640378016177c03d81070c9a00dc02b8e812aba117c153802d20523d7c00284df0c12121c81890370e42187c03bc8c310ee11e4119405788d200de2ef810702b6166415392f905f63fda005d035220a0254005802d1f6e024c77985ab00ee015c83e400b812a024c77985ab001641f401b80a68017025400480931de6002c053c02d1f6d02560539105206a00842ef807b01da025406340ed88be024c77940c7a0fa00843268d27090e0fc40dc8ef3006e3eda053d035008e109403d85df0c9a056c8ae9105014e09f495a894a814f0084326851b15ea3bca04acd5f206a441428d9527014237cc0f9400b80f640d400584df2319002e03f85df0142389c326846b0ffe1e74a79915d001623fc8bf407780fe177c050954308be23fc004917f09be46140e3918c80af01fc2ef80a1006e117c00484df230a46340e3810e806f01fc2ef80a1006e19344fd83790e7a08fc88281a906920d4c8c6912b0812523201fc64d008200140fe4027a23644a41958eca804303ac02080b5084a008401f80571aba4f5405080b92a4e12640af93290692009a02bc0eb11a600fc0108041016a46247db8ef308be0254a6a8349220a44aca938409086241f201fc057007e01da043c8e71f6d015e03b8021084a010405a80eb010e029c24c9537030a549c02b40a7a89a549c780408780ee16dc075938f100a214459988d3230901de04d8425008202d40758ef5231a251404395e32a4e246483f4021884a010405a810701d6008403b809b1dea251404395e32a4e01a40e684a902d9021e0cc9329018e) (ReplayFast.packedGroup 6 0x191cb1f8b25162e17a488140358c8e041c27e4027804e00c6083864709fa003c323831128e200c4019c0bb220500c6323963f162d009e00780250c8e17640ad8b1717e217ac8814025884a191c007910301760262010d2131a05007e1a98021003e438404e835f16ea2c3a010c107004200941af873b0f3e033c1d840259aba35445874021a7aa1cec3f5401f801244a4765832920cd00664309610802f03a406f4013827605aa006c0b1093216bc0388974800f0034056920301e100164ab81628007000c0838013002e0eec00280332dae14340128dba800b005c1dd8013000e00140838a4f01162a4c286802518364ce45f14017800a004c00380030136041c39d8a4f011e2fca009c007000a0004001809b020e0064009873b149e008418988fd023e007c00b402180060014000802101a2041c527812d0f9e21041578be304d648d41ff8c1b0062009a009c019000a000401080d1000e041c1dd84090026293c5f1812d04d61472009c003000a000421280210026026c01983d51d023bd44738e668033000c00280010042109404d803500260064a338ba7084a041c0dd842f019900d6001800701361cec6a88bb4802f2e7460d8a93002e3082010c04100423a0200cc0030136001400084250026519c24383d502ed004e083857d0d1e36da003c0030136002c00381af07aa0102003c013000e1594001809b0016001400081070c9a00ec01282af016a00640dc81a7006a150c01b9035010e463201bc719084a1c847198dc3215a336c42d4035a062461c4738fb2803301fc00c402580fe001400084250006197c32e809b020e1934189811f04f605140349105287e549c127816900e6044c0ce80ea8027000c083809b0016004cb6b81ae803301f404291048027039c020400b813e085a003c0030016026c04f8719000a001c164804107aa1cb40e880132255001e08396d70352143408e808f17d90016001809b020e0014004801d000e002c590850d0c525b5c1648b26800f000c04d8005005a001c00c8b0f064e1024a334019820e000c514800706262c34081826d01a2456c3e788a7124a2c5c0198b26800f0014004810714520abc58a80b50efe034415384b7036e2c6a002c007164a00140c18777020e28a41898b0d0206109400c8b19002a24440688a068033000c0838a29000a0c4c5868007164a060c00b8a67023e379c212809b0952127c062857d28ce2c3a00bc26502061094326950f1142229c92e87cf0262456c1d5803b01a200845f490350d2e25c430340078006109403c4005820e000c1578b15016a03440028b1700662c9c3b98a29162a09ac20388430fa204b4b6b851103e5001615780b501a2041c5148b1504d62c943bc840710861f4409696d7055e02d40838a29162a0344592877914a6041458d842504d6101c42187d1025a00140e9939303e5001603f82af2846041c034814f03e6141cb6b4003800a005c31f85f91be602d418982ef000640ccb288019004a001c85482fd05fe00d45908b271afa314458c89d701124d4424e8008806b030c083896d00024f54212804907e204ac077849f15ee4aba003c00320664624326843f1196001c42889b7000100960019102802f000c00b91028033000c8c487af00064624083849b092a3d0c1538008802f000c81991892ca219344bc9129000a1c9c9eb80188017041c4b6800b0f06005c88082af197e18fc3ac802528aa0e32012c03317d9005e005910106261e0c4bc801701361d9200bc31312f21cea005c00b220200148c2840f062625e404d8013815e4e4c60d400b855e001404d800b17ba004c04f8be280272c54000864d0402026c05a80d10c7e000c08393d101ee0224243823b101e004c09682d505a61f2c1519257062e084ca0c95371de9004e0478bd28017001405a80d1020e002c0098b2118361dcc01a81a7210d004e32f809b016a0344083896d0026000421293d101ee0224130848707fe210c3f7823b0426084466083b903ba28f447d8d93148e1c5428680c111b5004e05a80d1020e28a4593826b0ee61014421823b0049002e0058b2127a250d2005c3bb000a026c009800b0062306c12c8016806325b49e886e10551002e009810700161444b6b4013800a004c013c68b0776026c05a80d1020e00c49e88c1b004e005c27294228063022429183a7079a210cb818a4e8027041c0098a49149e0f34012d3d10111004e047800b27a21af2005c0050136027c60d4005a306000e083864d0bbe000c00283130c7e02d49ac8df30bf203443b5800b00262f745908a4901ca101c168933a8027479401b400b8026177c002863f0bf2000c005864d0e4e00665938001008e125442c40138026177c00293590ed602d4068863f0bf237cc18982ef0006041c3268045007e00c403f82d1242a08e4012810110020bf400488c7003100c62ef8003000a0c4c05a80d1020e20bc6f993590ed600c4022cb2105a200d201fd2eb006f2c541008be305a204b413691b9272d004e2ef800526b21dac05a80d10c7e17e46f9882f0626000cb2881070776004c004802505a200c401acbdd14924cec20040318c9a4ce45f084410401009e5ee8a49125a300a012cb1516422c9c4eb92ea80270eec2128051054e00040128b15164231449754005802603ac00580050936121c00180210002)))) (q (q (ReplayFast.packedGroup 6 0xe0018bee817f000c0ae40bd8006034a017c003005d02ee00181d6809b000c02640b9800608c205ac0030c0102ce39b878706f61eb2058c0030699028e65e8e3b014502be024820d1d95008e1f48022815b002475d84d309c2137c00e8079800201e2055c34f1f1502a624c80ea814f000c36d40a5802e3bc2050c5eb013f5b0caaf874701b902760cd844a8083000c020409982fe1d8204ac08d08850056001801481172364481408784c6097c01c405f82a2469c02f8e6f06d902160a7951d09e604848f7405f881a017a03ec40d060a0efa03dc003031901e67fb8f8b28ce054c2d5807921fe071c8804079a302461cac281f7040e004c07540759d9e013a012ca8702660092039ce2f2251011e0d6830b0191003e0018046800f003c0034071801e046a037c00f03f5019e007806680d3003c365406592da1d12031c00f0245017600782e680b3003c02c405b801e23a202bc00f06e101560078cb880a7003c71a404f801e3372026c00f2399012600796d6808f003c4fa4045801e03da020c00f063900fe0078a28807b003c527403b801e28e201cc00f149100de0078a16806b003c5264033801e28ea018c00f1479009e0078a40804b003c521402384063b2a010c0bd170620cc5bf401f9ffe0b44888401b9fe60d3c8794019ac1e026c62e8ec2802f003c05440158646003e00c8053003200dc00780150002109400b8be9020e060401280d9024a4f54aae801b0f3e035c7ed401b80a6006200bc019002e014c013401780321bdc00c86ef002a00949ea801900a6005400084250032009400d8383002e007a00ac015001e00640839035006209fc204837d00aa008c08b802108a2121c609852d1c2100c600a860d03e5005600c800f004e10240118021002a40c2010c00f004a3d7c8018b1908ae02241049030801f00cc00780170042003c019803d006a0064012801b00620d9c1af836510fe014c157838d060a0aec2288141019e0272018c01b1341008600c84610032014c00c800f06be00cc0128017007a00d400f817508a1005e09a828f0032006c20489791236005c8e1830507d2316c1ef400f806600f400c801b026a04f4007802110c6216c204891b0526287400b83de8043009401a93d5161d003e01a802527aa00c483d8025006a3bc402e8033007a1a140bd80210b620064007801b024a04d409e8039053e582c3fe91bb00a61bbca468bb306a61b1415840399f6a0d240a5803b225100c601a802527aa00cc01e8019001e006c09a813d00622c5c73385e900a6137c377948d17660d241a18ecb0c9619dc06d40318066006409e8135007a00e47b68031174a0d241a1906720a600ee33b80db182500e601085b1024a3624018c45f007d00860198035007600f47db834f231a00e483e8021006200fe26f80088073006401d8033007a3edc1a4912b069e46341a190d70cee39bc434815910fd008601d8033007a3edc1a190d7069e463401a9189004a3bcc01c80a1024a008409a8353027a304a01ec1b9003100ee01a91890b5600947798039014200cc092829f02f21ff48dd803b046e002201dc019004a3bcc008849d00a605c4157947720f900ce0198001004a006401d84091c12006420481f2806700d40128033007a028464f403d806616dc01d81070302009401a81250932064406b93d5049e0192019c425004a006401d8409020e060401a801b0062053424c80630f8200ccb90403b820e060401a80250076109401f8225007a3254458960c807b041c0c0803b007e00941128089160a126408c85b7006a04946c4883d0322035c01e80b3042a26cc032403f80761094254891109c61cec0058c00807b419c4588f6c807700b419340378dee26b201ac17d003100ce00780250be500c601280d48033009400780350032440c6ae8c87017600cc82d8031029e14140f94033804a00d400c8d5d1fee3aec01c9103252a1ff48dd904d08be00b4681929d06a60bbc26f946703110066083860100321094b17899b00025a5c87a850129f5006601281070c021bc4366809b220e00d47fb80092a7e006416288ff02d20bd487f4019804a54fc19b8009082a177c8828ff70b623aec01c8287001e049400c83e30c8a0a743fe8033026a21fc01b862b04a61a9a01bcb1120b6026c88381ef01fe0cec1879093216e2c343058669055900d658b8001084a009400d81071fee038c03e8d5d0032239c2c285b9006a18040fa875b1f16354467786f101c205544ca83be806b223476d4031804a3aec09283112a4e43d4aa58ff6804f009c00d81070c020e348814027820e1b6a012c1db006200945e28861004e04ec019c1070012060488288d31fed00c6323802702b604ec48884a917c9009e26f89e9004a006c09f8143004e1404323804d014a35bc09c8425026e04ec366896f168a5a5c27084d30002519c69b8157007a129401892af07460f2c0844031861e280a013c50b004b00c40138025162d009e3238033001d009609d80250c8e041cb1d8c6f18e250f401388f8806304ec01284a8804f4dec01a801b0a26009c18889a507b21f7ca388036804f00c401380250c8e006c083962b00765bdc01f8311096e19243ca860f0aa607ccb1f85dd029e06948f787bf0cfa0eb42958bd6807f006c27a8dfa8077191c0ad9423162e211cb1f4037801e) (ReplayFast.packedGroup 6 0x24ec0dc8ea10c16251c1c7804305b500760038015004a5a8c011401b800a01ca009c00500250026003800b0011006617f80b6802700741688e56801b026c0194009800a00ec75d8f8b0692437c894845f0a3e37ba003c00b001e001c33b8e6f0d0a00140048019002a102c206869d06d2004c4c64009962e001c04d80052099001e0078009000e0052004c00f000a00243218f8b008a0d3c00d8f351b9a3e2c00288d305a2317400f824f016a425c0068037096a43ea004c00924de2a0c3fe88051002471442888c7005658ec01890591e5a43c41278069212100c60028eba80130024002804724de0a7c40288510057441405489b6800b00ac01880250a1e0012018c015002e07540184035814e1aba018c0170062143c0534031802e072c01d80311f160d241a78343006a42ec04d90d8806b01fc056805b00f644a48888387221e337c237838f0f324252018c57b00d601b403a8015007e130a012c031004a025a018c50b0045009600a807716421d2c03b802507ba10cc002c005162d0096017877b007601dc5338031000a009496293b70ea603045b19539155100965338409004a0222018c03b08661a7c20483eb0e5a01240058642805b05fc17240258076059c0058f8a803b3d8c7b882cb1cd5000605c80b50136138403c80010b76007421280bf00820c64177850f005a01246e8402380522c5a005c023001602643cd4023801602640bf850d01d6015c28780048017008c27080250016135c271850b0a022d1469b8031049a14c401c8245168a05943c689690826095c025828317e62fb45428bb917d614e42b44031804a142c005802309c62d1469b84d7007600c400a878d12d21be435c8035234e0f241c540318016008c01284e312de00ec01a821f002a00c4677403589c6008c019cd510075008e012800b075e138c0dc86f50a1600cc0118067007210248d08034807300bc02987c10a521c341b9809517b900d601d896904ea114c05740238016009427181b90dea142c0198501075e138401d810b00de022401a8433004625a43d4804100923b2c91f820d12fe469c32d818f094e165c32496f080670ebc01980350866010404b830327a9008e02987c10a5202340114035881206c2019c065008100962708059095224440148be48017002c28580b48017005404d803b004a102437b96d31d161cdc005803c8063103433e805e804b0164270872d095224440128eba805300a428680048053012405a8017014e3bc2002c005006a00a401780891642021c2cd4029806a015405a80310052440a018c03500aa001405a8031005e0224043859b007100c60478ef0800b00d405a801500e200c40028b20806300d400a8071010a015405a8ef1000a05fc172805500b600ec018840906f60132018c03b05ca00bcb878c2b1836337c028400582fe0b94020802f00aa166c13680310106016c017859b04da00c401d92ad00660dec04e8c2b00fa0012041c02f072e020a042c17f05ca00bc03f8397010a023c01880390107020c019408582fe0e5c172802f16262c845888083a55a00ea01bc08f012200da038c017006a015405a80491de100d6020802f00e22c9460c80350ef6020c484843928463012038cc1904da00d2016c02d28cd00f654980710079020e047942e810310440cb40558d9a029a027c1150029013619986ae808b3ff405591128057143400b40218606304a009c3030081001e01d800100b2001c75b8346800f016402082e5004201140158893000e23f4009804d007e1d2c9ea8d5d2356499c1bd8943010201240524021808a00ac4498013009a00fc3a5800111fa2c5c0108816807f045405a402b800e10e4068802b005e022401f8b1b04be3522015c007009e403495b801327a9001ea1180d1000201343a58013005600bc044800717e6009c5f3825f0c6248e40828bed025e142c3e8808b17e1001e000804d000e02e40ad402b805e022401f8b27162e2c6c0038631247202e4590802b0a161a14a6e8b24800f001c03c404d80020eec1eb83d901061a1404d804d00821034017804f008a0344044803f164e2c5c3b787f1163e1c540ad889313bd01361ec83d70026020c04d8685001e01541dd800101a2583c02680410816103403e8305199e19cc04f82830bba46ac042900c813f2fcc5f580270006061c04440838076003ca334081807600bc0448f25132605bc1e785eb184101e649e803a80e3308459380fb183500ee00a88fd175e00ec03c8a7d010201e453e8baf005e1dec038850128fa2eaa03cc50f17662ebc01d826d00f102065d980fb161d01e60178baf00760284587405d80e20f3c02e407791fa0052028c5eb1449010e4088a64802309b404f40078136056a000c4df09c201dc7dc918d0022461c24e9175206e0204896800f00ee3ee48c6903700861094000805128ce58243fe880523921f6c0038077231a004424e91750c12461c24384750a2e06d203bc4e10022127403c90351ebe40c481485ad0e4201dc8e3407989a61094000811100220bdc2128001093a121c01780830e42030c062860912ee11340498078818b3eac0e3916c81871c842128001003a02e40bd94670e5252d48b64083850e36040ab917b1c3a45bc7d9829b0eea106c333860900861ff431787f512ee1784355808281832d2455483c3166d)) (q (ReplayFast.packedGroup 4 0xc00a802907020094024802f0bda3a12001c015081200ec001800708660014219817f0026029c03186ae800f00040018015000e0124740400786f60e04016835a800700340018015081210cc0024003807600542048bf3001a002c03b80030dde00944c180072e21000e5f984090006003c004870f2a9e0b62009d59b0166260a006c00d002a0e041bd803b001610243a5873b293200d2006c01507020dec01d8077081200345f9400f8002401402e8e82801b0004001800915c20f3c29380bb0e1e40f2004c0012252401405e85470175001e0308303060a0202002c001014e0124742400180760014000800b0fad00160038015081200ec0058004800f00940e6803b0002003c69d400580023dec002809b05a227da002c001000a3b2c1a4833d1cb5000600384df001200cc0058007000203f40048015007600145a58ecb2252006c7c98025069e06a4b5180290f7a20b48379267223d002600a803b0812002ca3340078012001c00980190162003200cc009003a026c003803b001600145a58f93069e24da009c007009e00260208007000a002401d8015081e104400e801b0032004c8d1865b060a30ca009c03b06922d2c0108012803300ec003801d00360d241a58009002a103c02082ef000a0d7c1be80191d2e455c00980a30052) (q (ReplayFast.packedGroup 1 0x400280030052009a000c001013600ec204800b10c500160178005000600a40538bed00222fc2002c0b90001000e287801700923aea000c0930002) (ReplayFast.packedGroup 0 0x77002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34029 : (runProg 6 (evenMask 217) (s34029,get4 s34029 0) p34029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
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
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h82 h84 h86 h88 h90 h100 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z7240 u82 82),(R u1 Z3 1)⟩,⟨Z684,Z4694,Z684,Z684⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z5389 u22 22) u86 86),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R Z6576 u40 40) u104 104),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z146,Z3706,(R Z7392 u110 110),Z146⟩,⟨(R u79 Z793 79),(R (R Z4940 u22 22) u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1920,Z5791,Z1920,Z1920⟩,⟨(R u113 Z2958 113),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3878,(R (R (R (R Z7669 u28 28) u40 40) u104 104) u110 110),(R u15 Z305 15)⟩,⟨(R u88 Z1159 88),Z5178,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z6086 u110 110),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u63 Z3128 63),(R Z6881 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u106 Z500 106),(R (R (R Z4258 u22 22) u86 86) u90 90),(R (R Z7822 u40 40) u104 104),(R u106 Z500 106)⟩,⟨Z1439,(R Z5304 u84 84),Z1439,Z1439⟩,⟨(R u49 Z2518 49),(R Z6304 u28 28),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3291 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3553,(R (R Z7261 u82 82) u110 110),(R u65 Z25 65)⟩,⟨Z711,(R (R Z4752 u22 22) u86 86),Z711,Z711⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5417 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2775 u22 22),(R (R (R Z6640 u40 40) u104 104) u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z188 u84 84),Z3758,(R (R Z7461 u40 40) u104 104),(R Z188 u84 84)⟩,⟨(R Z889 u22 22),Z5052,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5890,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u106 Z3005 106),(R Z6789 u110 110),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3994 u90 90),(R Z7708 u110 110),(R u79 Z346 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2315,(R (R Z6142 u40 40) u104 104),Z2315,Z2315⟩,⟨Z3194,Z6921,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4296 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1480,Z1480⟩,⟨(R u113 Z2540 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,Z7137,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R (R Z7289 u82 82) u110 110),(R u1 Z42 1)⟩,⟨(R u79 Z742 79),(R (R (R Z4789 u22 22) u86 86) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1786,(R Z5553 u90 90),Z1786,Z1786⟩,⟨(R u127 Z2846 127),(R Z6712 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3800,(R Z7584 u110 110),(R u65 Z225 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5078 u22 22) u86 86) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2104 u42 42),(R Z5984 u28 28),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3056 127),(R (R Z6827 u28 28) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4084 u100 100),Z7740,(R Z401 u104 104)⟩,⟨Z1295,(R (R Z5231 u84 84) u90 90),Z1295,Z1295⟩,⟨Z2358,(R (R Z6188 u28 28) u82 82),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4388 u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1504,(R (R Z5349 u22 22) u86 86),Z1504,Z1504⟩,⟨Z2594,(R (R (R Z6468 u28 28) u40 40) u104 104),Z2594,Z2594⟩,⟨Z3376,(R Z7170 u118 118),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R (R Z7341 u28 28) u118 118),(R u1 Z100 1)⟩,⟨(R u15 Z761 15),(R Z4911 u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5719,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6738,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z273 u22 22),Z3847,(R (R (R Z7636 u28 28) u40 40) u104 104),(R Z273 u22 22)⟩,⟨Z1063,(R Z5128 u100 100),Z1063,Z1063⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6028,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R u108 Z3105 108),(R Z6852 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4156,(R Z7783 u110 110),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5271 u84 84) u100 100),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6232 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z7049 u82 82) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4560 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R Z5371 u22 22) u86 86),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2652,Z6530,Z2652,Z2652⟩,⟨Z3433,(R (R Z7215 u28 28) u82 82),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R (R Z7246 u82 82) u118 118),(R u1 Z8 1)⟩,⟨Z690,Z4710,Z690,Z690⟩,⟨(R u88 Z1643 88),(R (R Z5404 u22 22) u86 86),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2706 49),Z6600,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z152,Z3722,Z7396,Z152⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4944 u22 22) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,Z5809,Z1929,Z1929⟩,⟨Z2978,(R Z6763 u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z317 15),Z3882,(R (R Z7676 u28 28) u118 118),(R u15 Z317 15)⟩,⟨Z1168,Z5189,Z1168,Z1168⟩,⟨(R u108 Z2278 108),Z6108,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3153 127),(R Z6889 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4266 u22 22) u86 86),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u15 Z513 15)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5309 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2527 113),(R (R Z6324 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R Z7107 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3575,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R Z720 u110 110),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1734 u42 42),(R Z5509 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2779 u22 22),(R (R (R Z6647 u40 40) u104 104) u118 118),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3762,(R (R Z7471 u40 40) u104 104),(R (R Z192 u84 84) u100 100)⟩,⟨Z924,(R (R Z5063 u84 84) u100 100),Z924,Z924⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5956,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u63 Z3019 63),(R Z6806 u28 28),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z364,(R Z4010 u100 100),(R (R Z7715 u40 40) u104 104),Z364⟩,⟨Z1241,(R (R Z5208 u84 84) u90 90),Z1241,Z1241⟩,⟨Z2339,(R Z6154 u110 110),Z2339,Z2339⟩,⟨Z3199,(R (R Z6964 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z565,(R (R Z4306 u22 22) u86 86),Z565,Z565⟩,⟨Z1490,(R (R (R Z5332 u22 22) u86 86) u90 90),Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R Z6434 u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3328,Z7144,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7296,(R u65 Z62 65)⟩,⟨(R u79 Z746 79),(R (R Z4795 u22 22) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,(R Z5558 u90 90),Z1808,Z1808⟩,⟨(R u127 Z2852 127),(R Z6719 u28 28),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R Z7593 u110 110),(R u65 Z233 65)⟩,⟨Z969,(R (R Z5083 u22 22) u86 86),Z969,Z969⟩,⟨(R u106 Z2110 106),Z5996,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),Z6831,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4098,(R (R Z7751 u40 40) u104 104),(R u1 Z414 1)⟩,⟨Z1305,(R (R Z5248 u84 84) u100 100),Z1305,Z1305⟩,⟨Z2368,(R Z6200 u82 82),Z2368,Z2368⟩,⟨(R u63 Z3247 63),(R Z7025 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z605,(R Z4412 u90 90),Z605,Z605⟩,⟨Z1512,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1512,Z1512⟩,⟨(R u49 Z2598 49),(R Z6482 u28 28),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3392,(R Z7177 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z113,Z3670,(R Z7349 u110 110),Z113⟩,⟨(R u15 Z765 15),(R (R Z4923 u84 84) u90 90),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1873,(R Z5753 u100 100),Z1873,Z1873⟩,⟨(R u49 Z2921 49),(R Z6744 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z3858,(R Z7642 u28 28),Z284⟩,⟨(R Z1072 u86 86),(R Z5152 u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3110,(R Z6859 u110 110),Z3110,Z3110⟩⟩,⟨⟨Z473,Z4178,Z7795,Z473⟩,⟨Z1381,(R (R Z5275 u84 84) u100 100),Z1381,Z1381⟩,⟨(R (R Z2476 u40 40) u44 44),Z6252,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),Z7055,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4580 u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R (R Z5376 u22 22) u86 86) u100 100),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2664,(R (R Z6541 u40 40) u104 104),Z2664,Z2664⟩,⟨Z3439,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u1 Z15 1)⟩,⟨Z695,Z4720,Z695,Z695⟩,⟨(R u88 Z1650 88),(R (R Z5409 u22 22) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2739 113),(R Z6624 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z161,Z3739,(R Z7424 u28 28),Z161⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4950 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,Z5831,Z1933,Z1933⟩,⟨(R Z2989 u42 42),Z6768,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R Z7686 u28 28),(R u79 Z328 79)⟩,⟨(R u88 Z1216 88),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u108 Z2287 108),Z6120,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3164 127),(R Z6899 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z4274 u22 22) u86 86) u100 100),(R Z7839 u110 110),(R u15 Z525 15)⟩,⟨Z1452,(R (R Z5314 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u113 Z2531 113),(R Z6404 u28 28),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3299 127),(R Z7117 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u65 Z34 65)⟩,⟨(R u15 Z726 15),(R Z4775 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1755 106),(R Z5520 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u63 Z2814 63),(R (R Z6651 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3769,(R (R Z7484 u110 110) u118 118),(R u1 Z200 1)⟩,⟨Z938,(R Z5070 u84 84),Z938,Z938⟩,⟨Z2016,Z5960,Z2016,Z2016⟩,⟨(R u63 Z3030 63),(R Z6816 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4028,Z7722,(R (R Z378 u24 24) u40 40)⟩,⟨Z1274,(R (R Z5222 u84 84) u90 90),Z1274,Z1274⟩,⟨(R Z2344 u110 110),(R Z6164 u118 118),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3216,(R (R Z6978 u28 28) u110 110),Z3216,Z3216⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4316 u90 90),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1494,(R (R (R Z5337 u22 22) u86 86) u90 90),Z1494,Z1494⟩,⟨(R u49 Z2548 49),Z6446,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R (R Z7152 u40 40) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z7321,(R u65 Z68 65)⟩,⟨(R u79 Z750 79),(R (R Z4816 u90 90) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5583 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2870,Z6728,Z2870,Z2870⟩⟩,⟨⟨Z247,Z3826,(R (R Z7612 u40 40) u104 104),Z247⟩,⟨Z986,(R (R Z5087 u22 22) u86 86),Z986,Z986⟩,⟨Z2135,Z6006,Z2135,Z2135⟩,⟨Z3082,(R Z6837 u118 118),Z3082,Z3082⟩⟩,⟨⟨(R u65 Z434 65),(R Z4124 u84 84),(R Z7766 u118 118),(R u65 Z434 65)⟩,⟨(R Z1311 u28 28),(R Z5260 u84 84),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2372,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2372,Z2372⟩,⟨(R u127 Z3251 127),(R Z7034 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 Z609 108),Z4460,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1522 u22 22),(R (R Z5362 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2623 113),Z6500,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R (R Z7186 u82 82) u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R (R Z7355 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R u79 Z785 79),(R Z4931 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1893,(R Z5759 u100 100),Z1893,Z1893⟩,⟨(R u49 Z2932 49),(R Z6748 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3863,(R (R Z7650 u28 28) u118 118),(R Z294 u86 86)⟩,⟨Z1141,(R Z5156 u100 100),Z1141,Z1141⟩,⟨(R u108 Z2217 108),Z6062,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3114 108),(R (R Z6866 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4200 u84 84) u90 90),(R (R Z7800 u40 40) u104 104),(R Z483 u42 42)⟩,⟨Z1388,(R Z5280 u84 84),Z1388,Z1388⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6266 u40 40) u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3267 63),Z7065,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4610,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5380 u22 22) u86 86) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2670,Z6546,Z2670,Z2670⟩,⟨Z3458,(R (R Z7227 u28 28) u82 82),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R Z7256 u82 82),(R u65 Z21 65)⟩,⟨Z703,(R Z4737 u90 90),Z703,Z703⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5413 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2750 u118 118),(R (R Z6631 u40 40) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z165,Z3746,(R (R Z7437 u40 40) u104 104),Z165⟩,⟨(R Z885 u22 22),Z5008,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1943,Z5874,Z1943,Z1943⟩,⟨(R u106 Z2994 106),Z6778,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u79 Z340 79),Z3978,Z7694,(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2301,Z6130,Z2301,Z2301⟩,⟨Z3177,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4282 u22 22) u86 86),(R Z7850 u110 110),(R u79 Z543 79)⟩,⟨Z1470,(R (R Z5319 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u113 Z2535 113),Z6412,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,Z7127,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R (R Z7279 u82 82) u110 110),(R u1 Z38 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4785 u22 22) u86 86) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1765,(R (R Z5546 u90 90) u100 100),Z1765,Z1765⟩,⟨(R u127 Z2834 127),(R (R Z6694 u110 110) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3793,(R (R Z7574 u28 28) u110 110),(R u1 Z211 1)⟩,⟨Z960,(R (R (R Z5074 u22 22) u86 86) u90 90),Z960,Z960⟩,⟨(R Z2028 u104 104),Z5968,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3045 127),(R Z6820 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z390,(R (R Z4058 u22 22) u86 86),(R Z7730 u118 118),Z390⟩,⟨(R Z1286 u90 90),(R (R Z5226 u84 84) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2351,(R Z6174 u82 82),Z2351,Z2351⟩,⟨(R (R Z3227 u110 110) u118 118),(R (R Z6994 u40 40) u104 104),(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨Z594,Z4356,Z594,Z594⟩,⟨Z1499,(R (R (R Z5342 u22 22) u86 86) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2569 113),(R Z6454 u28 28),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3366,(R (R Z7157 u40 40) u104 104),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R Z7333 u28 28),(R u1 Z89 1)⟩,⟨(R u79 Z757 79),Z4873,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,(R Z5708 u100 100),Z1821,Z1821⟩,⟨(R (R Z2884 u24 24) u40 40),Z6733,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z269,Z3831,(R (R Z7617 u40 40) u104 104),Z269⟩,⟨Z1038,(R (R Z5105 u90 90) u100 100),Z1038,Z1038⟩,⟨(R u106 Z2170 106),(R Z6024 u118 118),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z6846 u118 118),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4128 u22 22) u86 86),(R (R (R Z7778 u40 40) u104 104) u110 110),(R u65 Z446 65)⟩,⟨(R Z1363 u28 28),(R Z5266 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6220 u82 82) u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7042 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z618,Z4534,Z618,Z618⟩,⟨Z1530,(R (R Z5367 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2634 113),Z6512,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R Z7194 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R (R (R Z7379 u40 40) u104 104) u110 110),(R u65 Z129 65)⟩,⟨(R u79 Z789 79),(R Z4936 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1906,(R Z5782 u100 100),Z1906,Z1906⟩,⟨(R u113 Z2952 113),(R Z6753 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z298 u86 86),Z3873,(R Z7657 u28 28),(R Z298 u86 86)⟩,⟨(R Z1153 u24 24),Z5161,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2230,(R (R Z6075 u40 40) u104 104),Z2230,Z2230⟩,⟨Z3119,(R Z6872 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u106 Z489 106),(R Z4240 u84 84),(R (R Z7813 u110 110) u118 118),(R u106 Z489 106)⟩,⟨Z1393,(R Z5284 u84 84),Z1393,Z1393⟩,⟨(R u49 Z2514 49),(R Z6280 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R Z7095 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z676,Z4632,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5385 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u100 100),Z6566,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3465,(R (R (R Z7234 u28 28) u82 82) u110 110),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3493,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u1 Z4 1)⟩,⟨Z687,Z4696,Z687,Z687⟩,⟨(R Z1629 u28 28),(R (R Z5393 u22 22) u86 86),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6580,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨Z147,Z3716,(R (R Z7393 u110 110) u118 118),Z147⟩,⟨(R u79 Z794 79),(R (R Z4941 u22 22) u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1922,Z5792,Z1922,Z1922⟩,⟨Z2961,(R (R Z6760 u82 82) u110 110),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z3879,(R (R (R Z7670 u28 28) u40 40) u104 104),(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),Z5179,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6098,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u63 Z3140 63),Z6882,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z503 106),(R (R (R Z4260 u22 22) u86 86) u90 90),(R (R (R Z7827 u40 40) u104 104) u110 110),(R u106 Z503 106)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5306 u84 84),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u49 Z2524 49),Z6316,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3292 127),Z7104,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3557,(R Z7262 u82 82),(R u65 Z26 65)⟩,⟨Z714,Z4757,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5419 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u22 22),(R (R Z6643 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z189 u100 100),Z3759,Z7467,(R Z189 u100 100)⟩,⟨Z917,(R (R (R Z5057 u22 22) u84 84) u86 86),Z917,Z917⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5906 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u106 Z3008 106),Z6790,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z349,(R Z3996 u90 90),Z7711,Z349⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2318,(R (R Z6143 u40 40) u104 104),Z2318,Z2318⟩,⟨Z3195,(R (R Z6925 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4298 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1481,Z1481⟩,⟨Z2541,(R (R Z6424 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3325,(R (R Z7138 u40 40) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R (R Z7290 u82 82) u118 118),(R u1 Z43 1)⟩,⟨(R u79 Z743 79),(R (R Z4790 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1788,(R Z5554 u90 90),Z1788,Z1788⟩,⟨(R u127 Z2847 127),Z6713,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,Z7585,(R u65 Z226 65)⟩,⟨(R Z965 u84 84),(R (R Z5079 u22 22) u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2105 u42 42),Z5988,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6828 u28 28),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z406,Z4086,(R (R Z7741 u40 40) u104 104),Z406⟩,⟨Z1296,(R (R Z5232 u84 84) u90 90),Z1296,Z1296⟩,⟨Z2362,(R Z6192 u82 82),Z2362,Z2362⟩,⟨(R u63 Z3234 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z602,(R Z4392 u90 90),Z602,Z602⟩,⟨Z1506,(R (R Z5350 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2595 49),(R Z6470 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3378,Z7171,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,(R Z7342 u28 28),(R u1 Z101 1)⟩,⟨(R u15 Z762 15),Z4912,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5723,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2912,Z6739,Z2912,Z2912⟩⟩,⟨⟨Z275,Z3848,(R (R Z7639 u28 28) u110 110),Z275⟩,⟨Z1064,Z5139,Z1064,Z1064⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6030,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3106,(R Z6854 u118 118),Z3106,Z3106⟩⟩,⟨⟨Z455,Z4172,(R Z7785 u118 118),Z455⟩,⟨Z1371,(R (R Z5272 u84 84) u100 100),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6236,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7050 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4568 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1549 u90 90),(R (R Z5372 u22 22) u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2655,Z6532,Z2655,Z2655⟩,⟨Z3434,(R Z7216 u82 82),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R Z7247 u82 82),(R u1 Z9 1)⟩,⟨Z691,Z4712,Z691,Z691⟩,⟨(R u88 Z1646 88),(R (R Z5405 u22 22) u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2707 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z158,Z3724,Z7412,Z158⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4946 u22 22) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,Z5810,Z1930,Z1930⟩,⟨Z2980,Z6764,Z2980,Z2980⟩⟩,⟨⟨(R u15 Z318 15),Z3883,(R (R (R Z7683 u28 28) u110 110) u118 118),(R u15 Z318 15)⟩,⟨Z1171,Z5190,Z1171,Z1171⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6110,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u127 Z3154 127),Z6891,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4268 u22 22) u86 86),(R (R Z7831 u40 40) u104 104),(R u15 Z518 15)⟩,⟨(R Z1445 u84 84),(R Z5311 u84 84),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2528 113),(R Z6334 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),(R (R (R Z7111 u28 28) u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3578,(R (R Z7268 u82 82) u110 110),(R u65 Z30 65)⟩,⟨(R Z721 u110 110),(R (R Z4770 u84 84) u90 90),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1735,(R Z5510 u90 90),Z1735,Z1735⟩,⟨Z2806,(R (R (R Z6648 u40 40) u104 104) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3763,(R (R (R Z7472 u40 40) u104 104) u118 118),(R (R Z193 u84 84) u100 100)⟩,⟨Z927,(R Z5067 u84 84),Z927,Z927⟩,⟨(R Z2001 u40 40),Z5957,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3023 63),Z6810,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4012 u100 100),(R (R (R Z7716 u40 40) u104 104) u118 118),(R Z375 u40 40)⟩,⟨Z1242,(R (R Z5212 u84 84) u100 100),Z1242,Z1242⟩,⟨Z2341,(R Z6156 u110 110),Z2341,Z2341⟩,⟨Z3200,(R Z6971 u28 28),Z3200,Z3200⟩⟩,⟨⟨Z567,(R (R Z4308 u22 22) u86 86),Z567,Z567⟩,⟨Z1491,(R (R (R Z5334 u22 22) u86 86) u90 90),Z1491,Z1491⟩,⟨(R u49 Z2545 49),Z6438,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3342,(R (R Z7145 u40 40) u104 104),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7300 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u79 Z747 79),(R (R Z4796 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,(R Z5562 u90 90),Z1809,Z1809⟩,⟨Z2855,Z6721,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z3816,Z7596,(R u65 Z237 65)⟩,⟨Z973,(R (R Z5084 u22 22) u86 86),Z973,Z973⟩,⟨(R u106 Z2115 106),(R (R Z6002 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3068,(R (R Z6832 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z415 1),Z4100,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u1 Z415 1)⟩,⟨Z1306,(R Z5249 u84 84),Z1306,Z1306⟩,⟨(R Z2369 u42 42),(R Z6204 u82 82),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3248 127),(R Z7031 u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4432 u100 100),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1513,(R (R Z5354 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u49 Z2610 49),(R (R Z6488 u28 28) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3393,(R Z7179 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,Z7350,(R u65 Z115 65)⟩,⟨(R u15 Z766 15),(R Z4926 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1879,(R Z5756 u100 100),Z1879,Z1879⟩,⟨(R u49 Z2926 49),Z6745,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z286,Z3859,(R Z7643 u28 28),Z286⟩,⟨(R Z1074 u86 86),(R Z5153 u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2204,Z6052,Z2204,Z2204⟩,⟨(R u108 Z3111 108),Z6862,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z480,Z4188,(R Z7796 u118 118),Z480⟩,⟨Z1382,(R (R Z5276 u84 84) u100 100),Z1382,Z1382⟩,⟨(R Z2477 u44 44),Z6256,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3264,Z7057,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z656 79),Z4590,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1553,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1553,Z1553⟩,⟨Z2665,(R (R Z6542 u40 40) u104 104),Z2665,Z2665⟩,⟨Z3452,(R Z7224 u82 82),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3521,(R (R Z7253 u82 82) u110 110),(R u1 Z18 1)⟩,⟨Z696,Z4724,Z696,Z696⟩,⟨Z1655,(R (R Z5410 u22 22) u86 86),Z1655,Z1655⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z162,Z3741,(R (R (R Z7427 u28 28) u40 40) u104 104),Z162⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4951 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,Z5856,Z1934,Z1934⟩,⟨(R Z2990 u42 42),(R (R Z6772 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3911 u22 22) u86 86),(R (R Z7687 u28 28) u118 118),(R u79 Z331 79)⟩,⟨(R u88 Z1217 88),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z6122 u28 28),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u127 Z3165 127),(R Z6901 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R (R Z4276 u22 22) u86 86) u100 100),(R Z7840 u118 118),(R u15 Z530 15)⟩,⟨Z1455,(R (R Z5316 u22 22) u86 86),Z1455,Z1455⟩,⟨(R u113 Z2532 113),Z6406,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3300 127),(R (R Z7121 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R (R (R Z7275 u40 40) u82 82) u104 104),Z35⟩,⟨(R u15 Z727 15),(R Z4778 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z1756 106),(R (R Z5522 u90 90) u100 100),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u63 Z2815 63),(R (R Z6652 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3771,(R Z7567 u28 28),(R u1 Z201 1)⟩,⟨Z940,(R Z5071 u84 84),Z940,Z940⟩,⟨(R Z2024 u104 104),(R Z5961 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3031 63),Z6817,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4034,(R Z7727 u110 110),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1282 u90 90),(R (R Z5223 u84 84) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2345 u110 110),Z6166,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3224 u110 110) u118 118),(R Z6979 u28 28),(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4324,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1495,(R (R (R Z5338 u22 22) u86 86) u90 90),Z1495,Z1495⟩,⟨(R u49 Z2549 49),Z6448,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,(R (R (R Z7154 u40 40) u104 104) u110 110),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R (R Z7325 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z751 79),(R Z4817 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R Z5608 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2880 u40 40),(R Z6729 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z256,Z3828,(R (R (R Z7614 u40 40) u104 104) u110 110),Z256⟩,⟨(R (R Z995 u24 24) u28 28),Z5093,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6008,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R Z3092 u44 44),Z6838,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4125 u22 22) u86 86),Z7767,(R u65 Z437 65)⟩,⟨Z1341,(R Z5262 u84 84),Z1341,Z1341⟩,⟨Z2401,(R Z6210 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3252 127),(R Z7036 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4482,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1525 u22 22),(R (R (R Z5363 u22 22) u86 86) u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2624 113),(R (R Z6507 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R Z7187 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R (R Z7363 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R u79 Z786 79),(R Z4932 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1894,(R Z5760 u100 100),Z1894,Z1894⟩,⟨(R u113 Z2940 113),(R Z6749 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z295,Z3864,(R Z7651 u28 28),Z295⟩,⟨Z1142,Z5157,Z1142,Z1142⟩,⟨(R u108 Z2223 108),Z6064,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3115,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3115,Z3115⟩⟩,⟨⟨(R Z484 u42 42),(R (R Z4214 u84 84) u100 100),(R (R (R Z7801 u40 40) u104 104) u118 118),(R Z484 u42 42)⟩,⟨Z1389,(R Z5281 u84 84),Z1389,Z1389⟩,⟨(R u49 Z2509 49),(R (R Z6267 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7071,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4616,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5381 u22 22) u86 86) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2671,Z6548,Z2671,Z2671⟩,⟨Z3460,(R (R Z7228 u28 28) u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3539,(R Z7257 u82 82),(R u65 Z22 65)⟩,⟨Z705,Z4740,Z705,Z705⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5414 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2761,(R (R Z6632 u40 40) u104 104),Z2761,Z2761⟩⟩,⟨⟨Z167,Z3747,Z7441,Z167⟩,⟨(R Z886 u22 22),(R Z5012 u100 100),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1944,Z5875,Z1944,Z1944⟩,⟨(R u106 Z2997 106),(R Z6781 u28 28),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3982 u84 84),(R (R Z7698 u40 40) u104 104),(R u79 Z341 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2302,Z6132,Z2302,Z2302⟩,⟨Z3182,(R (R Z6913 u82 82) u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4290 u22 22) u86 86),(R (R Z7851 u110 110) u118 118),(R u79 Z544 79)⟩,⟨Z1471,(R (R Z5323 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u113 Z2536 113),Z6416,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,(R (R Z7130 u40 40) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R (R Z7281 u82 82) u118 118),(R u1 Z39 1)⟩,⟨(R u15 Z732 15),(R (R Z4786 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,(R (R Z5548 u90 90) u100 100),Z1770,Z1770⟩,⟨(R u127 Z2837 127),(R Z6698 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R Z7575 u28 28),(R u1 Z213 1)⟩,⟨Z961,(R (R Z5075 u22 22) u86 86),Z961,Z961⟩,⟨Z2029,Z5972,Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R (R (R Z6822 u28 28) u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4060 u22 22) u86 86),(R Z7732 u118 118),(R u88 Z391 88)⟩,⟨Z1287,(R (R Z5227 u84 84) u90 90),Z1287,Z1287⟩,⟨Z2352,(R Z6176 u82 82),Z2352,Z2352⟩,⟨(R (R Z3228 u110 110) u118 118),(R (R Z7002 u40 40) u104 104),(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4376 u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1500,(R (R Z5343 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u113 Z2570 113),(R Z6460 u28 28),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3372,(R Z7159 u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R (R (R Z7336 u28 28) u40 40) u104 104),(R u1 Z90 1)⟩,⟨Z758,(R Z4904 u84 84),Z758,Z758⟩,⟨Z1822,(R Z5714 u100 100),Z1822,Z1822⟩,⟨(R (R Z2885 u24 24) u40 40),Z6735,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3832,(R Z7621 u118 118),(R Z270 u22 22)⟩,⟨(R Z1045 u22 22),(R Z5106 u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2171 106),Z6025,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6847,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4136 u90 90),(R (R Z7779 u40 40) u104 104),(R u65 Z447 65)⟩,⟨(R Z1364 u28 28),(R Z5267 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6226 u82 82) u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7043 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4538,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1536,(R (R Z5368 u22 22) u86 86),Z1536,Z1536⟩,⟨(R u113 Z2635 113),(R Z6517 u110 110),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R (R Z7380 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u79 Z790 79),(R (R Z4937 u22 22) u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1911,(R Z5783 u100 100),Z1911,Z1911⟩,⟨(R u113 Z2953 113),(R Z6754 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3874,(R Z7659 u28 28),(R Z299 u86 86)⟩,⟨(R Z1154 u24 24),Z5162,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,(R (R Z6076 u40 40) u104 104),Z2235,Z2235⟩,⟨Z3124,(R Z6878 u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u106 Z492 106),(R Z4248 u84 84),(R (R (R Z7819 u40 40) u104 104) u110 110),(R u106 Z492 106)⟩,⟨Z1426,(R Z5300 u84 84),Z1426,Z1426⟩,⟨(R u49 Z2515 49),(R Z6288 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),Z7096,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z678,Z4636,Z678,Z678⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5386 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2695 u84 84),Z6568,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3467,(R (R Z7235 u28 28) u82 82),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R (R Z7244 u82 82) u110 110),(R u1 Z5 1)⟩,⟨Z688,Z4698,Z688,Z688⟩,⟨(R Z1630 u24 24),(R (R Z5395 u22 22) u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2700,(R Z6588 u110 110),Z2700,Z2700⟩⟩,⟨⟨Z149,Z3719,(R Z7394 u110 110),Z149⟩,⟨Z810,(R (R (R Z4942 u22 22) u86 86) u100 100),Z810,Z810⟩,⟨Z1923,Z5802,Z1923,Z1923⟩,⟨Z2965,(R Z6761 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z3880,(R (R (R (R Z7671 u28 28) u40 40) u104 104) u118 118),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),Z5183,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u108 Z2274 108),(R Z6104 u82 82),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3151 127),(R Z6883 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4262 u22 22) u86 86),(R (R (R (R Z7828 u40 40) u104 104) u110 110) u118 118),(R Z506 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5307 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2525 113),(R (R Z6322 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3293 127),(R Z7105 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3564,(R (R Z7263 u82 82) u118 118),(R u65 Z27 65)⟩,⟨Z718,(R Z4758 u100 100),Z718,Z718⟩,⟨Z1712,(R (R Z5421 u90 90) u100 100),Z1712,Z1712⟩,⟨(R Z2777 u22 22),(R (R Z6644 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3760,(R (R Z7468 u40 40) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z922,(R (R Z5059 u84 84) u90 90),Z922,Z922⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5915,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R Z3013 u90 90),(R Z6791 u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z353,Z4002,(R (R Z7712 u40 40) u104 104),Z353⟩,⟨Z1235,(R (R (R Z5206 u22 22) u84 84) u86 86),Z1235,Z1235⟩,⟨Z2319,(R (R Z6144 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3196,Z6929,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4300 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R (R (R (R Z5330 u22 22) u86 86) u90 90) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2542 49),Z6426,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3326,(R Z7141 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7291 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z744 79),(R (R Z4793 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1789,(R Z5555 u90 90),Z1789,Z1789⟩,⟨(R u127 Z2849 127),(R Z6714 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3811,Z7587,(R u65 Z227 65)⟩,⟨(R Z966 u84 84),(R (R Z5080 u22 22) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2107 u42 42),Z5990,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),Z6829,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4088,(R (R Z7748 u40 40) u104 104),(R u1 Z408 1)⟩,⟨Z1297,(R (R Z5234 u84 84) u90 90),Z1297,Z1297⟩,⟨Z2363,(R Z6196 u82 82),Z2363,Z2363⟩,⟨(R u63 Z3237 63),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z603,(R Z4404 u90 90),Z603,Z603⟩,⟨Z1507,(R (R Z5351 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2596 49),(R Z6472 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3380,(R Z7173 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,Z7345,(R u1 Z103 1)⟩,⟨(R u15 Z763 15),Z4917,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1844 u40 40) u44 44),Z5749,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u49 Z2917 49),Z6740,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z277,Z3849,(R Z7640 u28 28),Z277⟩,⟨(R Z1070 u86 86),Z5144,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2182 106),(R Z6036 u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u108 Z3107 108),Z6855,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z459,Z4174,(R Z7793 u110 110),Z459⟩,⟨Z1375,(R (R Z5273 u84 84) u100 100),Z1375,Z1375⟩,⟨Z2454,Z6244,Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4572 u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1550 u86 86),(R (R (R Z5373 u22 22) u86 86) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2656,Z6536,Z2656,Z2656⟩,⟨Z3436,(R Z7217 u82 82),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3510,(R Z7248 u82 82),(R u1 Z12 1)⟩,⟨Z692,Z4716,Z692,Z692⟩,⟨(R u88 Z1647 88),(R (R Z5407 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2719 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z159,Z3733,(R (R Z7416 u40 40) u104 104),Z159⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4948 u22 22) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,Z5813,Z1931,Z1931⟩,⟨(R Z2986 u42 42),Z6766,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u15 Z320 15),Z3884,(R (R Z7684 u28 28) u110 110),(R u15 Z320 15)⟩,⟨Z1174,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1174,Z1174⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6112,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u127 Z3162 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4270 u22 22) u86 86),(R (R (R Z7832 u40 40) u104 104) u118 118),(R u15 Z519 15)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5312 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2529 113),Z6346,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3297 127),(R (R Z7114 u28 28) u110 110),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,(R (R Z7270 u82 82) u118 118),(R u65 Z31 65)⟩,⟨(R Z722 u110 110),(R Z4773 u84 84),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1736 u42 42),(R (R Z5511 u90 90) u100 100),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u63 Z2808 63),(R (R Z6649 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z194,Z3764,(R (R Z7473 u40 40) u104 104),Z194⟩,⟨Z935,(R Z5068 u84 84),Z935,Z935⟩,⟨(R Z2002 u40 40),Z5958,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3024 63),(R (R Z6811 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4018,(R (R Z7717 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1259,(R Z5213 u84 84),Z1259,Z1259⟩,⟨(R Z2342 u110 110),Z6158,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3201,(R Z6972 u28 28),Z3201,Z3201⟩⟩,⟨⟨Z576,(R (R Z4310 u22 22) u86 86),Z576,Z576⟩,⟨Z1492,(R (R (R Z5335 u22 22) u86 86) u90 90),Z1492,Z1492⟩,⟨(R u49 Z2546 49),(R Z6442 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3345,(R Z7148 u110 110),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,Z7304,(R u65 Z65 65)⟩,⟨(R u79 Z748 79),(R (R Z4797 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,(R Z5577 u90 90),Z1810,Z1810⟩,⟨Z2859,(R (R Z6724 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),Z3817,(R (R Z7598 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z974,(R (R Z5085 u22 22) u86 86),Z974,Z974⟩,⟨(R u106 Z2116 106),(R (R Z6003 u40 40) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3071,(R Z6835 u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z424 1),Z4104,(R (R Z7753 u40 40) u104 104),(R u1 Z424 1)⟩,⟨Z1307,(R (R Z5258 u84 84) u100 100),Z1307,Z1307⟩,⟨(R Z2370 u42 42),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3249 127),(R (R Z7032 u110 110) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4452,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1516,(R (R Z5359 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2621 113),(R Z6489 u28 28),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3394,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z7351 u118 118),(R u65 Z116 65)⟩,⟨(R u15 Z767 15),(R (R Z4927 u84 84) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1885,(R Z5757 u100 100),Z1885,Z1885⟩,⟨(R u49 Z2929 49),(R Z6746 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z288,Z3860,(R (R (R Z7645 u28 28) u40 40) u104 104),Z288⟩,⟨Z1075,(R Z5154 u100 100),Z1075,Z1075⟩,⟨(R Z2212 u44 44),(R Z6056 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3112,(R (R Z6863 u40 40) u104 104),Z3112,Z3112⟩⟩,⟨⟨(R Z481 u42 42),(R (R (R Z4190 u22 22) u84 84) u86 86),(R (R Z7797 u40 40) u104 104),(R Z481 u42 42)⟩,⟨Z1383,(R Z5277 u84 84),Z1383,Z1383⟩,⟨(R Z2478 u40 40),Z6260,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3265 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4600,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5378 u22 22) u86 86) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2666,(R (R Z6543 u40 40) u104 104),Z2666,Z2666⟩,⟨Z3454,(R (R Z7225 u82 82) u118 118),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z7254 u82 82),(R u65 Z19 65)⟩,⟨Z697,Z4733,Z697,Z697⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5411 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z6629 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z163,Z3742,(R Z7431 u28 28),Z163⟩,⟨Z878,(R (R Z4969 u90 90) u100 100),Z878,Z878⟩,⟨Z1941,Z5865,Z1941,Z1941⟩,⟨(R Z2991 u42 42),(R Z6775 u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 Z334 79),Z3974,Z7688,(R u79 Z334 79)⟩,⟨(R u88 Z1218 88),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R u127 Z3166 127),(R (R Z6905 u28 28) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4278 u22 22) u86 86),(R Z7842 u118 118),(R u15 Z531 15)⟩,⟨Z1464,(R (R (R Z5317 u22 22) u86 86) u100 100),Z1464,Z1464⟩,⟨(R u113 Z2533 113),Z6408,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3316,(R Z7124 u110 110),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3601,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u1 Z36 1)⟩,⟨(R u15 Z728 15),(R Z4780 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u106 Z1758 106),(R (R Z5542 u90 90) u100 100),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2824 63),(R Z6668 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3773,(R Z7568 u28 28),(R u1 Z206 1)⟩,⟨Z941,(R Z5072 u84 84),Z941,Z941⟩,⟨(R Z2025 u104 104),(R Z5963 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3035 63),(R Z6818 u28 28),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u88 Z382 88),Z4040,(R (R Z7728 u110 110) u118 118),(R u88 Z382 88)⟩,⟨(R Z1283 u90 90),(R (R Z5224 u84 84) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2347,Z6168,Z2347,Z2347⟩,⟨(R Z3225 u118 118),(R Z6981 u28 28),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4332 u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1496,(R (R (R Z5339 u22 22) u86 86) u90 90),Z1496,Z1496⟩,⟨(R u49 Z2550 49),(R Z6450 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R (R Z7155 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3642,Z7331,(R Z87 u82 82)⟩,⟨(R u79 Z753 79),(R Z4825 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R Z5663 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6731 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3829,(R (R Z7615 u40 40) u104 104),Z262⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5102 u90 90),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z6013 u110 110),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6839,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4126 u22 22) u86 86),(R (R Z7769 u40 40) u104 104),(R u65 Z440 65)⟩,⟨Z1355,(R Z5263 u84 84),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6212 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3253 127),(R Z7040 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z611 108),Z4484,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1526 u22 22),(R (R Z5364 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2632 113),(R (R Z6508 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,(R Z7191 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R (R Z7370 u40 40) u104 104),(R u65 Z127 65)⟩,⟨(R u79 Z787 79),(R Z4934 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1896,(R Z5779 u100 100),Z1896,Z1896⟩,⟨(R u113 Z2943 113),(R Z6751 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3866,(R (R (R Z7653 u28 28) u40 40) u104 104),(R Z296 u86 86)⟩,⟨Z1148,Z5159,Z1148,Z1148⟩,⟨(R u108 Z2224 108),Z6068,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u108 Z3116 108),(R (R Z6868 u40 40) u104 104),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4218 u84 84),(R (R Z7802 u40 40) u104 104),(R Z485 u42 42)⟩,⟨Z1390,(R Z5282 u84 84),Z1390,Z1390⟩,⟨(R u49 Z2510 49),(R (R Z6268 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),Z7073,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,Z4617,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5382 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2678,(R Z6562 u118 118),Z2678,Z2678⟩,⟨Z3463,(R (R Z7230 u28 28) u82 82),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z23 65)⟩,⟨Z708,Z4742,Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5415 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2767,(R (R (R Z6637 u40 40) u104 104) u110 110),Z2767,Z2767⟩⟩,⟨⟨Z172,Z3749,Z7443,Z172⟩,⟨(R Z887 u22 22),Z5024,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1957,Z5879,Z1957,Z1957⟩,⟨Z3002,Z6785,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z3986 u22 22) u86 86),Z7702,(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2312,Z6136,Z2312,Z2312⟩,⟨Z3188,(R Z6914 u82 82),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4292 u22 22) u86 86),(R Z7852 u118 118),(R u79 Z550 79)⟩,⟨Z1478,(R (R Z5326 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2537 113),Z6420,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z7135 u118 118),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R (R Z7287 u82 82) u110 110),(R u1 Z40 1)⟩,⟨(R u15 Z735 15),(R (R Z4787 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1773,(R (R Z5550 u90 90) u100 100),Z1773,Z1773⟩,⟨(R u127 Z2840 127),(R Z6700 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z218,Z3795,(R Z7577 u28 28),Z218⟩,⟨Z962,(R (R Z5076 u22 22) u86 86),Z962,Z962⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨(R u127 Z3050 127),(R (R Z6825 u28 28) u110 110),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4068 u90 90),(R (R Z7734 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1293,(R (R Z5229 u84 84) u90 90),Z1293,Z1293⟩,⟨Z2356,(R Z6184 u82 82),Z2356,Z2356⟩,⟨(R (R Z3229 u110 110) u118 118),(R (R Z7009 u40 40) u104 104),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨Z599,(R Z4378 u90 90),Z599,Z599⟩,⟨Z1501,(R (R Z5346 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u113 Z2575 113),(R (R (R Z6466 u28 28) u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3373,(R Z7161 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R (R Z7339 u28 28) u110 110),(R u1 Z91 1)⟩,⟨(R u15 Z759 15),(R (R Z4905 u22 22) u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1828,(R Z5715 u100 100),Z1828,Z1828⟩,⟨(R u88 Z2892 88),(R Z6736 u28 28),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z271 u22 22),Z3842,Z7631,(R Z271 u22 22)⟩,⟨(R Z1046 u22 22),(R Z5110 u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2172 106),Z6026,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3099,Z6848,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),Z4146,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u65 Z449 65)⟩,⟨(R Z1366 u28 28),(R (R Z5268 u84 84) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6228 u82 82) u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R Z7044 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4542,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1542,(R (R Z5369 u22 22) u86 86),Z1542,Z1542⟩,⟨(R u113 Z2636 113),(R Z6518 u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z7198 u82 82) u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,Z3703,(R (R (R Z7381 u40 40) u104 104) u118 118),Z139⟩,⟨(R u79 Z791 79),(R (R (R Z4938 u22 22) u86 86) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1918,(R Z5784 u100 100),Z1918,Z1918⟩,⟨(R u113 Z2955 113),(R Z6755 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z300,Z3875,(R (R (R Z7660 u28 28) u40 40) u104 104),Z300⟩,⟨(R u88 Z1156 88),Z5163,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2241,Z6078,Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R (R Z6879 u110 110) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z496,(R Z4252 u84 84),(R (R Z7820 u40 40) u104 104),Z496⟩,⟨Z1427,(R Z5302 u84 84),Z1427,Z1427⟩,⟨(R u49 Z2516 49),Z6292,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3273 63),Z7097,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z682,Z4676,Z682,Z682⟩,⟨Z1606,(R (R Z5387 u22 22) u86 86),Z1606,Z1606⟩,⟨(R (R Z2696 u84 84) u100 100),Z6572,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3488,(R (R (R Z7236 u28 28) u82 82) u118 118),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R Z7245 u82 82),(R u1 Z6 1)⟩,⟨Z689,Z4708,Z689,Z689⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z5396 u22 22) u86 86),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u49 Z2701 49),(R Z6596 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z150,Z3721,(R Z7395 u118 118),Z150⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4943 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1924,Z5807,Z1924,Z1924⟩,⟨Z2966,(R (R Z6762 u82 82) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z315 15),Z3881,(R (R (R Z7672 u28 28) u40 40) u104 104),(R u15 Z315 15)⟩,⟨(R u88 Z1165 88),Z5186,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u108 Z2275 108),Z6107,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3152 127),(R Z6884 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R (R Z4264 u22 22) u86 86),(R (R (R Z7829 u40 40) u104 104) u110 110),Z512⟩,⟨(R Z1443 u90 90),(R Z5308 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),Z7106,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7264 u82 82),(R u65 Z28 65)⟩,⟨(R Z719 u110 110),Z4759,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z1733 u42 42),(R Z5422 u90 90),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2778 u22 22),(R (R (R Z6645 u40 40) u104 104) u118 118),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3761,(R (R (R Z7470 u40 40) u104 104) u110 110),(R (R Z191 u84 84) u100 100)⟩,⟨Z923,(R Z5062 u84 84),Z923,Z923⟩,⟨(R (R Z1975 u110 110) u118 118),Z5918,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3018,Z6792,Z3018,Z3018⟩⟩,⟨⟨Z354,Z4006,(R (R (R Z7714 u40 40) u104 104) u110 110),Z354⟩,⟨Z1236,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1236,Z1236⟩,⟨Z2338,Z6148,Z2338,Z2338⟩,⟨Z3197,(R Z6959 u28 28),Z3197,Z3197⟩⟩,⟨⟨Z562,(R (R Z4302 u22 22) u86 86),Z562,Z562⟩,⟨Z1483,(R (R (R Z5331 u22 22) u86 86) u90 90),Z1483,Z1483⟩,⟨(R u49 Z2543 49),Z6428,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3327,(R Z7143 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7292 u82 82) u118 118),(R u1 Z45 1)⟩,⟨(R u79 Z745 79),(R (R Z4794 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1791,(R Z5556 u90 90),Z1791,Z1791⟩,⟨(R u127 Z2850 127),Z6715,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,(R (R Z7590 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R Z967 u84 84),(R (R Z5082 u22 22) u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2108 u42 42),Z5992,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),Z6830,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4092,(R (R (R Z7750 u40 40) u104 104) u110 110),(R u1 Z411 1)⟩,⟨Z1298,(R Z5238 u84 84),Z1298,Z1298⟩,⟨Z2364,(R Z6198 u82 82),Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z604 108),(R Z4408 u90 90),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1510,(R (R Z5352 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2597 49),(R (R Z6478 u28 28) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3382,(R Z7175 u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,(R (R Z7346 u40 40) u104 104),(R u1 Z104 1)⟩,⟨(R u15 Z764 15),(R (R (R Z4921 u22 22) u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,Z5750,Z1871,Z1871⟩,⟨(R u49 Z2920 49),(R (R Z6741 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z282,Z3854,(R (R Z7641 u28 28) u118 118),Z282⟩,⟨(R Z1071 u86 86),(R Z5148 u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R u106 Z2187 106) u110 110),Z6040,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3108,(R (R Z6856 u40 40) u104 104),Z3108,Z3108⟩⟩,⟨⟨Z471,Z4176,(R Z7794 u118 118),Z471⟩,⟨Z1376,(R (R Z5274 u84 84) u100 100),Z1376,Z1376⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6248 u28 28),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3262 127),(R Z7052 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4576 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R (R Z5374 u22 22) u86 86) u100 100),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2657,Z6540,Z2657,Z2657⟩,⟨Z3437,(R Z7218 u82 82),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3514,(R Z7249 u82 82),(R u1 Z14 1)⟩,⟨Z694,Z4718,Z694,Z694⟩,⟨(R u88 Z1649 88),(R (R Z5408 u22 22) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2738 113),Z6608,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z160,Z3735,(R Z7423 u28 28),Z160⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4949 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1932,Z5814,Z1932,Z1932⟩,⟨(R Z2988 u42 42),(R Z6767 u28 28),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z323,Z3885,(R (R Z7685 u28 28) u118 118),Z323⟩,⟨Z1181,(R (R (R (R Z5194 u22 22) u84 84) u86 86) u90 90),Z1181,Z1181⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6118,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨(R u127 Z3163 127),(R Z6897 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4272 u22 22) u86 86),(R (R Z7838 u110 110) u118 118),(R u15 Z524 15)⟩,⟨Z1447,(R (R (R Z5313 u22 22) u86 86) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2530 113),(R Z6402 u28 28),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3298 127),(R Z7115 u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R Z723 u110 110),(R (R Z4774 u84 84) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1737 u42 42),(R Z5512 u90 90),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u63 Z2811 63),(R (R Z6650 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z195 1),Z3765,(R Z7475 u110 110),(R u1 Z195 1)⟩,⟨Z936,(R Z5069 u84 84),Z936,Z936⟩,⟨Z2015,Z5959,Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R Z6814 u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4020,(R Z7721 u118 118),(R (R Z377 u24 24) u40 40)⟩,⟨Z1260,(R Z5221 u84 84),Z1260,Z1260⟩,⟨(R Z2343 u110 110),(R Z6162 u118 118),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3210,(R (R (R Z6975 u28 28) u40 40) u104 104),Z3210,Z3210⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4312 u22 22) u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1493,(R (R (R Z5336 u22 22) u86 86) u90 90),Z1493,Z1493⟩,⟨(R u49 Z2547 49),(R Z6444 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z7150 u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R Z7320 u28 28),(R u65 Z66 65)⟩,⟨(R u79 Z749 79),(R (R Z4798 u22 22) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5580 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2860,(R Z6727 u110 110),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z239 65),Z3823,Z7604,(R u65 Z239 65)⟩,⟨Z980,(R (R Z5086 u22 22) u86 86),Z980,Z980⟩,⟨Z2125,(R (R Z6004 u40 40) u104 104),Z2125,Z2125⟩,⟨Z3073,Z6836,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z426 1),Z4112,(R Z7765 u110 110),(R u1 Z426 1)⟩,⟨Z1308,(R Z5259 u84 84),Z1308,Z1308⟩,⟨(R Z2371 u42 42),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3250 127),(R Z7033 u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z608,Z4456,Z608,Z608⟩,⟨Z1519,(R (R Z5360 u22 22) u86 86),Z1519,Z1519⟩,⟨(R u113 Z2622 113),Z6496,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R (R Z7184 u82 82) u110 110),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,Z7352,(R u65 Z117 65)⟩,⟨(R u15 Z768 15),(R Z4928 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1887,(R Z5758 u100 100),Z1887,Z1887⟩,⟨(R u49 Z2930 49),Z6747,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z291,Z3861,(R Z7649 u28 28),Z291⟩,⟨Z1129,(R Z5155 u100 100),Z1129,Z1129⟩,⟨(R Z2214 u44 44),Z6058,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3113 108),(R (R (R Z6865 u40 40) u104 104) u110 110),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4198 u84 84) u90 90),(R (R (R Z7799 u40 40) u104 104) u110 110),(R Z482 u42 42)⟩,⟨Z1387,(R Z5279 u84 84),Z1387,Z1387⟩,⟨(R (R Z2479 u40 40) u44 44),Z6264,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3266 63),(R Z7064 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4608,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5379 u22 22) u86 86) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2667,(R (R Z6544 u40 40) u104 104),Z2667,Z2667⟩,⟨Z3456,(R Z7226 u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3525,(R (R Z7255 u82 82) u118 118),(R u65 Z20 65)⟩,⟨Z702,(R (R Z4735 u22 22) u86 86),Z702,Z702⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5412 u22 22) u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z164,Z3745,(R Z7433 u28 28),Z164⟩,⟨Z879,(R Z4970 u90 90),Z879,Z879⟩,⟨Z1942,Z5869,Z1942,Z1942⟩,⟨Z2992,(R Z6777 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z335 79),Z3976,(R (R Z7690 u40 40) u104 104),(R u79 Z335 79)⟩,⟨(R u88 Z1228 88),(R (R (R (R Z5198 u22 22) u84 84) u86 86) u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2300,Z6128,Z2300,Z2300⟩,⟨Z3175,(R Z6907 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4280 u22 22) u86 86),(R (R Z7849 u110 110) u118 118),(R u79 Z539 79)⟩,⟨Z1465,(R (R Z5318 u22 22) u86 86),Z1465,Z1465⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,Z7125,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3602,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z37 1)⟩,⟨(R u15 Z729 15),(R Z4783 u84 84),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1761 u100 100),(R (R Z5545 u90 90) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2826 63),Z6670,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3774,(R (R (R Z7571 u28 28) u40 40) u104 104),(R u1 Z207 1)⟩,⟨Z943,(R (R Z5073 u22 22) u86 86),Z943,Z943⟩,⟨(R Z2027 u104 104),(R Z5964 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3037 63),(R Z6819 u28 28),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u88 Z385 88),Z4052,(R Z7729 u110 110),(R u88 Z385 88)⟩,⟨(R Z1285 u90 90),(R (R (R Z5225 u84 84) u90 90) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2350,(R Z6172 u82 82),Z2350,Z2350⟩,⟨(R Z3226 u110 110),(R (R Z6985 u40 40) u104 104),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨Z593,Z4352,Z593,Z593⟩,⟨Z1497,(R (R Z5341 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u49 Z2551 49),(R Z6452 u28 28),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7332 u28 28),Z88⟩,⟨(R u79 Z754 79),(R Z4859 u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5671 u100 100),Z1817,Z1817⟩,⟨(R (R Z2883 u24 24) u40 40),Z6732,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3830,(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z268 u22 22)⟩,⟨Z1037,(R Z5104 u90 90),Z1037,Z1037⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6018,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),(R (R Z6841 u40 40) u104 104),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4127 u22 22) u86 86),(R (R Z7776 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1356,(R Z5265 u84 84),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6218 u82 82) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7041 u28 28) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z612,Z4518,Z612,Z612⟩,⟨Z1529,(R (R Z5365 u22 22) u86 86),Z1529,Z1529⟩,⟨(R u113 Z2633 113),Z6510,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,(R Z7193 u82 82),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R (R Z7377 u40 40) u104 104),(R u65 Z128 65)⟩,⟨(R u79 Z788 79),(R Z4935 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1899,(R Z5781 u100 100),Z1899,Z1899⟩,⟨(R u113 Z2947 113),(R (R Z6752 u28 28) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z297 u86 86),Z3868,(R (R Z7656 u28 28) u110 110),(R Z297 u86 86)⟩,⟨(R Z1150 u24 24),Z5160,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2225 108),(R (R Z6074 u40 40) u104 104),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u108 Z3117 108),(R Z6870 u110 110),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z486,(R Z4236 u84 84),(R Z7804 u110 110),Z486⟩,⟨Z1392,(R Z5283 u84 84),Z1392,Z1392⟩,⟨(R u49 Z2511 49),Z6272,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,Z4628,Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5384 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2684,(R Z6564 u118 118),Z2684,Z2684⟩,⟨Z3464,(R (R (R (R Z7231 u28 28) u40 40) u82 82) u104 104),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R Z7259 u82 82),(R u65 Z24 65)⟩,⟨Z709,(R Z4751 u84 84),Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5416 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2774,(R (R (R Z6639 u40 40) u104 104) u110 110),Z2774,Z2774⟩⟩,⟨⟨Z178,Z3756,(R (R Z7446 u40 40) u104 104),Z178⟩,⟨Z888,Z5026,Z888,Z888⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5886 u82 82),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u106 Z3003 106),(R (R Z6786 u40 40) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z3988 u22 22) u86 86),Z7704,(R u79 Z344 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2314,Z6140,Z2314,Z2314⟩,⟨Z3189,(R (R Z6915 u82 82) u118 118),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4294 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,(R (R (R Z5327 u22 22) u86 86) u90 90),Z1479,Z1479⟩,⟨(R u113 Z2538 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,Z7136,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R (R Z7288 u82 82) u110 110) u118 118),(R u1 Z41 1)⟩,⟨(R u15 Z741 15),(R (R Z4788 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1785,(R Z5551 u90 90),Z1785,Z1785⟩,⟨(R u127 Z2841 127),(R Z6710 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,(R (R Z7581 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z963,(R (R Z5077 u22 22) u86 86),Z963,Z963⟩,⟨Z2095,(R Z5982 u28 28),Z2095,Z2095⟩,⟨(R u127 Z3051 127),(R Z6826 u28 28),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4072,(R Z7739 u118 118),(R u88 Z396 88)⟩,⟨Z1294,(R (R Z5230 u84 84) u90 90),Z1294,Z1294⟩,⟨Z2357,(R (R Z6186 u28 28) u82 82),Z2357,Z2357⟩,⟨(R u63 Z3232 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4384 u90 90) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1503,(R (R Z5348 u22 22) u86 86),Z1503,Z1503⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R (R Z6467 u28 28) u40 40) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3375,(R (R Z7168 u110 110) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R Z7340 u28 28),(R u1 Z92 1)⟩,⟨(R u15 Z760 15),Z4910,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1834,Z5717,Z1834,Z1834⟩,⟨(R u88 Z2903 88),Z6737,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z272 u22 22),Z3845,(R Z7633 u28 28),(R Z272 u22 22)⟩,⟨(R Z1048 u22 22),(R Z5114 u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6027,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3101,(R (R Z6849 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R Z4152 u100 100),(R (R Z7781 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5269 u84 84) u100 100),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6230 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4556 u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z5370 u22 22) u86 86),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2647,(R Z6526 u118 118),Z2647,Z2647⟩,⟨Z3432,(R Z7199 u82 82),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3704,(R (R Z7382 u40 40) u104 104),Z141⟩,⟨(R u79 Z792 79),(R (R Z4939 u22 22) u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1919,(R Z5785 u100 100),Z1919,Z1919⟩,⟨(R u113 Z2956 113),(R Z6756 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3876,(R (R (R Z7667 u28 28) u40 40) u104 104),(R u15 Z302 15)⟩,⟨(R u88 Z1158 88),Z5164,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6080,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3127 63),(R Z6880 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u106 Z498 106),(R (R Z4254 u22 22) u86 86),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u106 Z498 106)⟩,⟨Z1430,(R Z5303 u84 84),Z1430,Z1430⟩,⟨(R u49 Z2517 49),Z6300,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3274 63),Z7098,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z683,Z4680,Z683,Z683⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z5388 u22 22) u86 86),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R Z6575 u40 40) u104 104),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3489,(R (R Z7237 u28 28) u82 82),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34029 ok34029)
