import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s28110 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 8265006119719660945432) (lf 1368227) (lf 1368227)) (node (lf 130306960629957) (lf 8117233999950018412552) (lf 130306960629957) (lf 130306960629957)) (lf 13577380161132323242088)) (node (node (lf 10268778631) (lf 89619862323216) (lf 10268778631) (lf 10268778631)) (node (lf 102816485367955) (lf 112158239719452) (lf 102816485367955) (lf 102816485367955)) (node (lf 135254360244374) (lf 93468420816916) (lf 135254360244374) (lf 135254360244374)) (lf 8389615723)) (node (node (lf 1224996691971784716) (lf 927840484519862324) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064504349) (lf 138551887888456) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 8707709977384637136946) (lf 876647) (lf 876647)) (lf 2105473)) (node (node (lf 2214797321) (lf 105562780467216) (lf 2214797321) (lf 2214797321)) (node (lf 8486430125394151096454) (lf 900825486644019264) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145189) (lf 8707755023276515573828) (lf 16175145189) (lf 16175145189)) (lf 3309863))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 918817894920978456) (lf 15503515783) (lf 15503515783)) (node (lf 131405532717255) (lf 127552476479496) (lf 131405532717255) (lf 131405532717255)) (lf 8255332435)) (node (node (lf 5033517067) (lf 981891931351760920) (lf 5033517067) (lf 5033517067)) (node (lf 7852171285) (lf 109962840309806) (lf 7852171285) (lf 7852171285)) (node (lf 50033349713947) (lf 7453376399873705295892) (lf 50033349713947) (lf 50033349713947)) (lf 2072701)) (node (node (lf 82814444134824463330082835) (lf 1008911876090257472) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 138551351550132) (lf 123159932829786) (lf 138551351550132) (lf 138551351550132)) (node (lf 1990851) (lf 1540156) (lf 1990851) (lf 1990851)) (lf 17248821441)) (node (node (lf 14698111123) (lf 8265123208911926280208) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147913) (lf 8043699260418551283784) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 9003074065242245660740) (lf 16040943787) (lf 16040943787)) (lf 3522871))) (node (node (node (lf 13221568645) (lf 3277173) (lf 13221568645) (lf 13221568645)) (node (lf 1053944579064422562) (lf 12482723868) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16309248211) (lf 108861046964236) (lf 16309248211) (lf 16309248211)) (lf 68727597867061)) (node (node (lf 9887797105876965343236) (lf 123156241842204) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65424633159703) (lf 12080578612) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332555817037) (lf 103365233573926) (lf 53332555817037) (lf 53332555817037)) (lf 139105067245757)) (node (node (lf 10182836929063844724740) (lf 1080976073842098252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1614019) (lf 927837188803641390) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 134153707094086) (lf 16443613413) (lf 16443613413)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 100065759117336) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 120410416455883) (lf 8265105227498765598796) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091627) (lf 9003074068540780544074) (lf 139104396091627) (lf 139104396091627)) (lf 3195205))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 1433745) (lf 981883680853491740) (lf 1433745) (lf 1433745)) (node (lf 134154513055892) (lf 8707745985290935238668) (lf 134154513055892) (lf 134154513055892)) (lf 8121147447)) (node (node (lf 5301723143) (lf 14362632278) (lf 5301723143) (lf 5301723143)) (node (lf 103916399648939) (lf 138550948364346) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766861) (lf 111062083518506) (lf 139103053766861) (lf 139103053766861)) (lf 9445872513899808129212)) (node (node (lf 3691175955) (lf 123156242038880) (lf 3691175955) (lf 3691175955)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 107764756545596) (lf 16577781959) (lf 16577781959)) (lf 3391773)) (node (node (lf 2214830097) (lf 7379508360984463310872) (lf 2214830097) (lf 2214830097)) (node (lf 51132458688581) (lf 8855446081551400173658) (lf 51132458688581) (lf 51132458688581)) (lf 7584210991) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 19596607540) (lf 7527172385566955733016) (lf 19596607540) (lf 19596607540)) (node (lf 1062970472097464516) (lf 1114120) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1657395039200706664)) (node (node (lf 13490004101) (lf 10939990040) (lf 13490004101) (lf 13490004101)) (node (lf 6863008549520194945170) (lf 1008926169741606940) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6510272537) (lf 103364025614356) (lf 6510272537) (lf 6510272537)) (lf 8255332411)) (node (node (lf 9731956873) (lf 1008913530995081268) (lf 9731956873) (lf 9731956873)) (node (lf 68723839311925) (lf 123158993305676) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 107764085456946) (lf 1892581) (lf 1892581)) (lf 8658067521)) (node (node (lf 720660063086346376) (lf 123154966773776) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4899528773) (lf 918839885153534016) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 8117477227315245695044) (lf 1925227) (lf 1925227)) (lf 3309867))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908873) (lf 8855401009271242670104) (lf 1908873) (lf 1908873)) (node (lf 130855776895118) (lf 81373255860236) (lf 130855776895118) (lf 130855776895118)) (lf 16846332147)) (node (node (lf 13624254603) (lf 107212585238552) (lf 13624254603) (lf 13624254603)) (node (lf 134702322573461) (lf 131953073193006) (lf 134702322573461) (lf 134702322573461)) (node (lf 121510733439179) (lf 120956211920916) (lf 121510733439179) (lf 121510733439179)) (lf 70926889558109)) (node (node (lf 14161191059) (lf 963880282359513160) (lf 14161191059) (lf 14161191059)) (node (lf 1441222253865304096) (lf 131956428636256) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7852597349) (lf 129754989428796) (lf 7852597349) (lf 7852597349)) (lf 3195139)) (node (node (lf 981886983751221386) (lf 810731499300290584) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1044945627757707400) (lf 8043744296414825070664) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 127556637229126) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3473723))) (node (node (node (lf 882786900221427845) (lf 3375481) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1433647) (lf 13825064988) (lf 1433647) (lf 1433647)) (node (lf 16443482323) (lf 127552744914956) (lf 16443482323) (lf 16443482323)) (lf 13724936101522781798452)) (node (node (lf 112709673787525) (lf 138551552344092) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 123157516910646) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398229021) (lf 120957419880486) (lf 51133398229021) (lf 51133398229021)) (lf 141304224719069)) (node (node (lf 10268876947) (lf 113262784872526) (lf 10268876947) (lf 10268876947)) (node (lf 1613893) (lf 7527136372163099492404) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 134153975529546) (lf 7449944167) (lf 7449944167)) (lf 3326221)) (node (node (lf 221207) (lf 112160387203096) (lf 221207) (lf 221207)) (node (lf 120410282221707) (lf 9298140910026889052236) (lf 120410282221707) (lf 120410282221707)) (node (lf 132507057823949) (lf 127558113624156) (lf 132507057823949) (lf 132507057823949)) (lf 3342661))) (node (node (node (lf 7305658333200028598407) (lf 3473791) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581201) (lf 918839882200645660) (lf 1581201) (lf 1581201)) (node (lf 5839151175) (lf 111060070252556) (lf 5839151175) (lf 5839151175)) (lf 7986667575)) (node (node (lf 13892722831) (lf 15033983072) (lf 13892722831) (lf 13892722831)) (node (lf 138001394393259) (lf 117660629778496) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353229) (lf 134151828045866) (lf 16980353229) (lf 16980353229)) (lf 1056879)) (node (node (lf 12282175639) (lf 131954482544752) (lf 12282175639) (lf 12282175639)) (node (lf 98531217785703672605851654) (lf 8043708256622689763380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 7453376421863937851452) (lf 1908841) (lf 1908841)) (lf 3408159)) (node (node (lf 4362346521) (lf 8264952076524132401176) (lf 4362346521) (lf 4362346521)) (node (lf 51132458688525) (lf 1080987063925211232) (lf 51132458688525) (lf 51132458688525)) (lf 16175194343) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 8855337958876459368472) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 8117414143935113560072) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177961)) (node (node (lf 13490135177) (lf 878301993096364056) (lf 13490135177) (lf 13490135177)) (node (lf 8929061901273685835922) (lf 1080987063388209180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967241) (lf 115458653700116) (lf 8120967241) (lf 8120967241)) (lf 16980599003)) (node (node (lf 10805715081) (lf 1080971125167358006) (lf 10805715081) (lf 10805715081)) (node (lf 139101174472891) (lf 123159127523406) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 7748524321546269409330) (lf 1876131) (lf 1876131)) (lf 8657969249)) (node (node (lf 87971199090824) (lf 7379508356586416799760) (lf 87971199090824) (lf 87971199090824)) (node (lf 4899528713) (lf 963875881427320896) (lf 4899528713) (lf 4899528713)) (node (lf 7449960523) (lf 127556503011396) (lf 7449960523) (lf 7449960523)) (lf 3162419))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 1342104577880973322) (lf 9298140881439586730008) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 63227757748243) (lf 7748299120674179547148) (lf 63227757748243) (lf 63227757748243)) (lf 16577880243)) (node (node (lf 13624369291) (lf 107214463729692) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675319574676) (lf 105565196386356) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510733373595) (lf 97867675353126) (lf 121510733373595) (lf 121510733373595)) (lf 68726792364093)) (node (node (lf 14161240211) (lf 1008916280780783688) (lf 14161240211) (lf 14161240211)) (node (lf 17248559293) (lf 138554572243056) (lf 17248559293) (lf 17248559293)) (node (lf 7315693637) (lf 1605700) (lf 7315693637) (lf 7315693637)) (lf 3293443)) (node (node (lf 33537319477269) (lf 963853888912588824) (lf 33537319477269) (lf 33537319477269)) (node (lf 1663051) (lf 8265123239698251857992) (lf 1663051) (lf 1663051)) (node (lf 62129722662989) (lf 9003056051943247773766) (lf 62129722662989) (lf 62129722662989)) (lf 3375425))) (node (node (node (lf 4764803079) (lf 3187075) (lf 4764803079) (lf 4764803079)) (node (lf 1360147563759845390) (lf 16107044892) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 16443400341) (lf 103363488743436) (lf 16443400341) (lf 16443400341)) (lf 16443662517)) (node (node (lf 112159850864778) (lf 13087703092) (lf 112159850864778) (lf 112159850864778)) (node (lf 135252212596902) (lf 109963645616186) (lf 135252212596902) (lf 135252212596902)) (node (lf 68725987057693) (lf 1392682) (lf 68725987057693) (lf 68725987057693)) (lf 141304224522429)) (node (node (lf 12147957909) (lf 117658683899990) (lf 12147957909) (lf 12147957909)) (node (lf 11953940559313576148996) (lf 7527172400960118521908) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7986798631) (lf 1933420) (lf 7986798631) (lf 7986798631)) (lf 3490065)) (node (node (lf 1319063) (lf 123155503644696) (lf 1319063) (lf 1319063)) (node (lf 129206509461643) (lf 1080976068808933452) (lf 129206509461643) (lf 129206509461643)) (node (lf 1135039063399416036) (lf 134155988795496) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 878285499884830736) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 918844280247222300) (lf 1466419) (lf 1466419)) (node (lf 5839052823) (lf 120955675049996) (lf 5839052823) (lf 5839052823)) (lf 16577781943)) (node (node (lf 13892706439) (lf 16912769148) (lf 13892706439) (lf 13892706439)) (node (lf 1126003273486450858) (lf 138551351017536) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 17181712604) (lf 108863597101106) (lf 17181712604) (lf 17181712604)) (lf 1720445434587955310)) (node (node (lf 12282159239) (lf 7084234350616960499728) (lf 12282159239) (lf 12282159239)) (node (lf 113812943986823) (lf 8855446060660679245876) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 120958896275516) (lf 66528037642313) (lf 66528037642313)) (lf 3522847)) (node (node (lf 6510092321) (lf 7084387477402337886232) (lf 6510092321) (lf 6510092321)) (node (lf 59928551661581) (lf 6936606350433440595976) (lf 59928551661581) (lf 59928551661581)) (lf 16040943791) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3178857) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 7896125281440327368728) (lf 11745419399) (lf 11745419399)) (node (lf 43435743043599) (lf 9002902895471056437256) (lf 43435743043599) (lf 43435743043599)) (lf 1990771)) (node (node (lf 5033271307) (lf 918841536568459288) (lf 5033271307) (lf 5033271307)) (node (lf 7852171315) (lf 138546787581980) (lf 7852171315) (lf 7852171315)) (node (lf 1549291054145536024) (lf 103364025614356) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 16846250203)) (node (node (lf 3422724115) (lf 963877535123947578) (lf 3422724115) (lf 3422724115)) (node (lf 1135012671898730676) (lf 123159664394326) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892515) (lf 127555295051826) (lf 1892515) (lf 1892515)) (lf 17249050849)) (node (node (lf 3959644179) (lf 8043699229632225706000) (lf 3959644179) (lf 3959644179)) (node (lf 57729259970569) (lf 8855446067257749012544) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846266603) (lf 9002956971651933814852) (lf 16846266603) (lf 16846266603)) (lf 3359031))) (node (node (node (lf 172037) (lf 3539313) (lf 172037) (lf 172037)) (node (lf 129205167055019) (lf 1080947481506611224) (lf 129205167055019) (lf 129205167055019)) (node (lf 12470512453668770955282) (lf 6936777489418304241676) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 9224480056519836713138)) (node (node (lf 15944059559947) (lf 112163272884252) (lf 15944059559947) (lf 15944059559947)) (node (lf 1499191) (lf 117659824472116) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241050) (lf 1359910) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 114852565098911132447113276)) (node (node (lf 29139004497941) (lf 1135017070347386952) (lf 29139004497941) (lf 29139004497941)) (node (lf 565315) (lf 8043591159733843034158) (lf 565315) (lf 565315)) (node (lf 827461) (lf 129755526299716) (lf 827461) (lf 827461)) (lf 3178761)) (node (node (lf 51131384569869) (lf 83570937004056) (lf 51131384569869) (lf 51131384569869)) (node (lf 99739700883462732043010058) (lf 9298167929425630068808) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429734148749317144652) (lf 134153975529546) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3506497))) (node (node (node (lf 9597689991) (lf 3416479) (lf 9597689991) (lf 9597689991)) (node (lf 11745419407) (lf 900818886352863260) (lf 11745419407) (lf 11745419407)) (node (lf 16443285653) (lf 7453367388276404027404) (lf 16443285653) (lf 16443285653)) (lf 1135041812513980596)) (node (node (lf 1140973575) (lf 13087801408) (lf 1140973575) (lf 1140973575)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 129753781469226) (lf 123709890977997) (lf 123709890977997)) (lf 139104127525053)) (node (node (lf 1677910035) (lf 1008926176385433690) (lf 1677910035) (lf 1677910035)) (node (lf 15369576645) (lf 8265042163909842763828) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 129757942218856) (lf 15638257863) (lf 15638257863)) (lf 3277077)) (node (node (lf 1237135) (lf 6641611576436974796824) (lf 1237135) (lf 1237135)) (node (lf 8634004080183119200394) (lf 1008923972329013334) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1135039063399366860) (lf 3293515))) (node (node (node (lf 9740205143287027277830) (lf 918841536031588368) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11289920815357093109778) (lf 109959216431132) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 135804116066455) (lf 8707809035685718540300) (lf 135804116066455) (lf 135804116066455)) (lf 8121131113)) (node (node (lf 9346855575561) (lf 1008913530592428078) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548349) (lf 119860189937736) (lf 1548349) (lf 1548349)) (node (lf 17181712544) (lf 120958225186866) (lf 17181712544) (lf 17181712544)) (lf 2056439)) (node (node (lf 1253401) (lf 864770297587531792) (lf 1253401) (lf 1253401)) (node (lf 118211393151111) (lf 1135009369001230394) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044872) (lf 8560280145480326545468) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3260709)) (node (node (lf 12953329809) (lf 7527136356769936703512) (lf 12953329809) (lf 12953329809)) (node (lf 130305886871749) (lf 81372987424776) (lf 130305886871749) (lf 130305886871749)) (lf 8855513644349823500462) (lf 3490139))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 8855301930079440338968) (lf 1400995) (lf 1400995)) (node (lf 121509793800333) (lf 93467615510536) (lf 121509793800333) (lf 121509793800333)) (lf 1657386792662171752)) (node (node (lf 13490004103) (lf 107212048367632) (lf 13490004103) (lf 13490004103)) (node (lf 133603213615283) (lf 1135019264605519900) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108003719927611542) (lf 6936777493816350752788) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389615707)) (node (node (lf 1224996691971784712) (lf 927848737702264884) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723570860085) (lf 113263388508236) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 9002857882564526833714) (lf 942183) (lf 942183)) (lf 8658067577)) (node (node (lf 84122774184073) (lf 109960827043856) (lf 84122774184073) (lf 84122774184073)) (node (lf 8486466154191170060422) (lf 7896125303430559924288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 9002902928456405270596) (lf 15638241481) (lf 15638241481)) (lf 3326247))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9298077831044803428376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 129751499767816) (lf 131405532684431) (lf 131405532684431)) (lf 7718199347)) (node (node (lf 9597722763) (lf 1008913529116033048) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950764785684) (lf 113261375242286) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765561280206010400794) (lf 111060607123476) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 68727732084829)) (node (node (lf 10134659219) (lf 105564055994432) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 115461338054716) (lf 1990819) (lf 1990819)) (lf 1157563658807279808)) (node (node (lf 12550627467) (lf 9298140877041540218896) (lf 12550627467) (lf 12550627467)) (node (lf 128106595131529) (lf 8265060189303468556360) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250187) (lf 8707773038774536716358) (lf 16846250187) (lf 16846250187)) (lf 3359035))) (node (node (node (lf 10000375941) (lf 3309941) (lf 10000375941) (lf 10000375941)) (node (lf 1053937981793255562) (lf 12885426204) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 1146892) (lf 14698569875) (lf 14698569875)) (lf 13724936103172250681444)) (node (node (lf 9887797112474035109892) (lf 123158389325852) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1396180759362289702) (lf 138550545711156) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 68725987057755) (lf 8117414160427787976742) (lf 68725987057755) (lf 68725987057755)) (lf 139105067180253)) (node (node (lf 10182836931262867980292) (lf 112163273244748) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1630403) (lf 7600878312461798129716) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1654858) (lf 15906676933) (lf 15906676933)) (lf 3178765)) (node (node (lf 270363) (lf 102264782405656) (lf 270363) (lf 270363)) (node (lf 129206509478091) (lf 963882478497087564) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507057873101) (lf 120960372670546) (lf 132507057873101) (lf 132507057873101)) (lf 3227973))) (node (node (node (lf 11208417415) (lf 3359103) (lf 11208417415) (lf 11208417415)) (node (lf 1974447) (lf 1008905279020367900) (lf 1974447) (lf 1974447)) (node (lf 1098999269451923604) (lf 7453376395475658784780) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986896983)) (node (node (lf 5301985295) (lf 14362894422) (lf 5301985295) (lf 5301985295)) (node (lf 103916399648923) (lf 109964048269376) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 120957688315946) (lf 15101305037) (lf 15101305037)) (lf 9335178535360133824700)) (node (node (lf 5838921751) (lf 123158389522528) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 8855355988668131672116) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 7748515319844572790844) (lf 16577781927) (lf 16577781927)) (lf 3490077)) (node (node (lf 4362346525) (lf 7527082313574408159256) (lf 4362346525) (lf 4362346525)) (node (lf 59928551710789) (lf 1008926171352268890) (lf 59928551710789) (lf 59928551710789)) (lf 7449927727) (lf 3457359)))) (node (node (node (node (lf 9518817189505810874372) (lf 3490145) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 19596607492) (lf 7896107267041817853976) (lf 19596607492) (lf 19596607492)) (node (lf 990904631520952460) (lf 134149546344456) (lf 990904631520952460) (lf 990904631520952460)) (lf 132507192107241)) (node (node (lf 10268844169) (lf 10201096216) (lf 10268844169) (lf 10268844169)) (node (lf 8929061901273753084066) (lf 1080983764853276700) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120885321) (lf 107762072190996) (lf 8120885321) (lf 8120885321)) (lf 8255135803)) (node (node (lf 88520417976457) (lf 918841538581725238) (lf 88520417976457) (lf 88520417976457)) (node (lf 68723839311901) (lf 131955086458956) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 7748515314347014651954) (lf 1925349) (lf 1925349)) (lf 8658034801)) (node (node (lf 87971199107220) (lf 131951059927056) (lf 87971199107220) (lf 87971199107220)) (node (lf 57729259987013) (lf 9298077853035035983936) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 8707773037675025088580) (lf 7449976939) (lf 7449976939)) (lf 3359023))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 15570616456) (lf 963853891194765336) (lf 15570616456) (lf 15570616456)) (node (lf 130855776862350) (lf 7231790286609372577804) (lf 130855776862350) (lf 130855776862350)) (lf 16443662547)) (node (node (lf 11476787339) (lf 1135014318682636312) (lf 11476787339) (lf 11476787339)) (node (lf 134702859460757) (lf 11677925422) (lf 134702859460757) (lf 134702859460757)) (node (lf 138003542139091) (lf 127553281785876) (lf 138003542139091) (lf 138003542139091)) (lf 68727329366109)) (node (node (lf 12013723795) (lf 963880284506996808) (lf 12013723795) (lf 12013723795)) (node (lf 1441222253865304096) (lf 15033368672) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 7047258181) (lf 134153036005436) (lf 7047258181) (lf 7047258181)) (lf 3219847)) (node (node (lf 33537051025429) (lf 837753097467166744) (lf 33537051025429) (lf 33537051025429)) (node (lf 1044945627757707400) (lf 8265105225299742343240) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 134153707094086) (lf 1941613) (lf 1941613)) (lf 3506491))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 14362001436) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832787605) (lf 134149814779916) (lf 14832787605) (lf 14832787605)) (lf 13724936103172250566708)) (node (node (lf 79174300680324) (lf 11678277678) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968418983) (lf 131953610063926) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 129753513033766) (lf 68725718605853) (lf 68725718605853)) (lf 141304224719037)) (node (node (lf 12147925139) (lf 981902379597906006) (lf 12147925139) (lf 12147925139)) (node (lf 11953940561512800755778) (lf 8043645206227906461748) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7986815079) (lf 1720402) (lf 7986815079) (lf 7986815079)) (lf 3375377)) (node (node (lf 221199) (lf 113259898847256) (lf 221199) (lf 221199)) (node (lf 129206375243915) (lf 8855446073854818779212) (lf 129206375243915) (lf 129206375243915)) (node (lf 139104396091597) (lf 129757136912476) (lf 139104396091597) (lf 139104396091597)) (lf 3162439))) (node (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 1974465) (lf 981890277923356700) (lf 1974465) (lf 1974465)) (node (lf 7986667603) (lf 7748542315054057996300) (lf 7986667603) (lf 7986667603)) (lf 16577880279)) (node (node (lf 11745222795) (lf 16107462768) (lf 11745222795) (lf 11745222795)) (node (lf 138001394393243) (lf 123158187999296) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520908) (lf 9002956957358282653738) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 1007735)) (node (node (lf 14429659287) (lf 138551552344184) (lf 14429659287) (lf 14429659287)) (node (lf 98531217821732469624815622) (lf 9298086853637220974644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642343) (lf 9002902924058358759484) (lf 66528037642343) (lf 66528037642343)) (lf 3440927)) (node (node (lf 6509830169) (lf 7379517368183718068248) (lf 6509830169) (lf 6509830169)) (node (lf 59928551710733) (lf 1135030259722158176) (lf 59928551710733) (lf 59928551710733)) (lf 16175194319) (lf 3277139)))) (node (node (node (node (lf 1335429) (lf 3195235) (lf 1335429) (lf 1335429)) (node (lf 1324114368627269638) (lf 900803496411463704) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1062970472097415308) (lf 7305793433487435923464) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 17248952557)) (node (node (lf 7379382255801213173892) (lf 864780748853870616) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1482805) (lf 123153356161052) (lf 1482805) (lf 1482805)) (node (lf 6510157849) (lf 127553281785876) (lf 6510157849) (lf 6510157849)) (lf 16980598971)) (node (node (lf 720655664502898824) (lf 107214598504502) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 139100906021045) (lf 131955220676686) (lf 139100906021045) (lf 139100906021045)) (node (lf 1925351) (lf 9002902918560800620594) (lf 1925351) (lf 1925351)) (lf 8657969217)) (node (node (lf 1269787) (lf 7379562399781945344016) (lf 1269787) (lf 1269787)) (node (lf 57729259986953) (lf 8265123235300205346880) (lf 57729259986953) (lf 57729259986953)) (node (lf 8255266891) (lf 129755526299716) (lf 8255266891) (lf 8255266891)) (lf 3309875))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 1342130966160039946) (lf 8855446045267516456984) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 12470512453668972421186) (lf 6936723446222775697420) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 16846315731)) (node (node (lf 13624500363) (lf 107214597963804) (lf 13624500363) (lf 13624500363)) (node (lf 134152566751380) (lf 109963242962996) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003407855819) (lf 6936777503711955402790) (lf 138003407855819) (lf 138003407855819)) (lf 114852675792889672658419772)) (node (node (lf 14161436819) (lf 1080973874818842696) (lf 14161436819) (lf 14161436819)) (node (lf 17248559265) (lf 16912449656) (lf 17248559265) (lf 17248559265)) (node (lf 893029) (lf 115461874925636) (lf 893029) (lf 893029)) (lf 3318163)) (node (node (lf 33537050976269) (lf 981868287690506264) (lf 33537050976269) (lf 33537050976269)) (node (lf 50033081294923) (lf 981894677983346760) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 120959835799626) (lf 68727060930637) (lf 68727060930637)) (lf 3408193))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 11745452199) (lf 983068) (lf 11745452199) (lf 11745452199)) (node (lf 16443482309) (lf 7748479264659274694668) (lf 16443482309) (lf 16443482309)) (lf 16980549861)) (node (node (lf 112159649513604) (lf 12215148598) (lf 112159649513604) (lf 112159649513604)) (node (lf 135252212596886) (lf 112162668904506) (lf 135252212596886) (lf 135252212596886)) (node (lf 68725718491165) (lf 115460130095146) (lf 68725718491165) (lf 68725718491165)) (lf 139104664527069)) (node (node (lf 12147925125) (lf 117660831383638) (lf 12147925125) (lf 12147925125)) (node (lf 11953940561512599404548) (lf 7600959377255090946100) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 1998964) (lf 6912794663) (lf 6912794663)) (lf 3522833)) (node (node (lf 1319055) (lf 131951596797976) (lf 1319055) (lf 1319055)) (node (lf 129207314768011) (lf 8265123247394833252438) (lf 129207314768011) (lf 129207314768011)) (node (lf 1080994218402152652) (lf 134156257230956) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3342663))) (node (node (node (lf 79791760533807327459983364) (lf 10939924496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 32439284441139) (lf 963880277192015900) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 127552744914956) (lf 135804116164807) (lf 135804116164807)) (lf 16577650871)) (node (node (lf 13892968591) (lf 878300895061114926) (lf 13892968591) (lf 13892968591)) (node (lf 1126003273486450842) (lf 112163608428616) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101296800) (lf 111062620389426) (lf 15101296800) (lf 15101296800)) (lf 2105595)) (node (node (lf 14429642887) (lf 8264825971336519286800) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 127555966140476) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3178789)) (node (node (lf 10805780625) (lf 8855274908481676066840) (lf 10805780625) (lf 10805780625)) (node (lf 59929625468941) (lf 7231754255613330292744) (lf 59929625468941) (lf 59929625468941)) (lf 16040911055) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3211625) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 8043699234030272217112) (lf 15503581351) (lf 15503581351)) (node (lf 1504262753983479878) (lf 111059801817096) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 7852679251)) (node (node (lf 2885804043) (lf 927848735823216664) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412501) (lf 98967723868206) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 7748479269057321205780) (lf 51133398278219) (lf 51133398278219)) (lf 16846250171)) (node (node (lf 5570207763) (lf 981886984287633466) (lf 5570207763) (lf 5570207763)) (node (lf 1135012671898730676) (lf 131955757547606) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990891) (lf 134152364916786) (lf 1990891) (lf 1990891)) (lf 17249050817)) (node (node (lf 6107127827) (lf 8265060158517142978576) (lf 6107127827) (lf 6107127827)) (node (lf 7047028745) (lf 1008911877701107776) (lf 7047028745) (lf 7047028745)) (node (lf 15906726091) (lf 8707854102468317904964) (lf 15906726091) (lf 15906726091)) (lf 3408183))) (node (node (node (lf 565253) (lf 3424627) (lf 565253) (lf 565253)) (node (lf 129204361715851) (lf 9298239960631389061144) (lf 129204361715851) (lf 129204361715851)) (node (lf 14698602707) (lf 7305712370893166362636) (lf 14698602707) (lf 14698602707)) (lf 2007157)) (node (node (lf 15944059559941) (lf 117660831105052) (lf 15944059559941) (lf 15944059559941)) (node (lf 30239992635415) (lf 119858847760436) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020867820175514) (lf 120957419880486) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 114852675792886373586534460)) (node (node (lf 83417800140907063963435012) (lf 927853686511222860) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 581699) (lf 8264952088618760306734) (lf 581699) (lf 581699)) (node (lf 15906709733) (lf 134153572876356) (lf 15906709733) (lf 15906709733)) (lf 3211529)) (node (node (lf 85835946946058649289785356) (lf 1134990677302804504) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 99740291179273090748661770) (lf 1080973869785677896) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314408012) (lf 8707809069770579001418) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3522881))) (node (node (node (lf 10134560903) (lf 3441021) (lf 10134560903) (lf 10134560903)) (node (lf 16040452263) (lf 918833285130780700) (lf 16040452263) (lf 16040452263)) (node (lf 134155184259268) (lf 107761535320076) (lf 134155184259268) (lf 134155184259268)) (lf 2023543)) (node (node (lf 3154255887) (lf 13423108168) (lf 3154255887) (lf 3154255887)) (node (lf 67623924949035) (lf 123157785346106) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 134151828045866) (lf 139103322218715) (lf 139103322218715)) (lf 9445872513900345131228)) (node (node (lf 1677910023) (lf 119859854639194) (lf 1677910023) (lf 1677910023)) (node (lf 13490495621) (lf 8855337974269622157364) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 134155988795496) (lf 15638257831) (lf 15638257831)) (lf 3293461)) (node (node (lf 87971266216078) (lf 7084333434206809341976) (lf 87971266216078) (lf 87971266216078)) (node (lf 8634058123378647646346) (lf 9298167937122211463254) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1957999) (lf 3342667))) (node (node (node (lf 9740205143287027277828) (lf 963877532305375248) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 102816619602099) (lf 1135017065582231580) (lf 102816619602099) (lf 102816619602099)) (node (lf 135254360342726) (lf 9002956940865608237068) (lf 135254360342726) (lf 135254360342726)) (lf 8658034793)) (node (node (lf 10035172900632860393480) (lf 107214061633582) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738222026805) (lf 123158724870216) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 127555295051826) (lf 843877) (lf 843877)) (lf 2056431)) (node (node (lf 13745439023113) (lf 95667175669776) (lf 13745439023113) (lf 13745439023113)) (node (lf 127008023044231) (lf 7527172407557188288576) (lf 127008023044231) (lf 127008023044231)) (node (lf 13282196226605860028488) (lf 7453376426261984362564) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3309861)) (node (node (lf 15100813457) (lf 7600923333064909127704) (lf 15100813457) (lf 15100813457)) (node (lf 112713566560397) (lf 6936642379230459625480) (lf 112713566560397) (lf 112713566560397)) (lf 1974385) (lf 3539291))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 864774699392434200) (lf 1466531) (lf 1466531)) (node (lf 130305886822541) (lf 97865662087176) (lf 130305886822541) (lf 130305886822541)) (lf 1657395039200723052)) (node (node (lf 9731907717) (lf 89620398440472) (lf 9731907717) (lf 9731907717)) (node (lf 102816619585683) (lf 1008923970718318620) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510272585) (lf 97866467393556) (lf 6510272585) (lf 6510272585)) (lf 8389615675)) (node (node (lf 1224996691971768328) (lf 963877534721294388) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723570860061) (lf 117661435084876) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 7305793456577180106802) (lf 942187) (lf 942187)) (lf 8658067569)) (node (node (lf 88520954912905) (lf 113259361976336) (lf 88520954912905) (lf 88520954912905)) (node (lf 8486466157489704943750) (lf 8043699256020504772672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145161) (lf 111063828348996) (lf 16175145161) (lf 16175145161)) (lf 3162411))) (node (node (node (lf 1335443) (lf 3260781) (lf 1335443) (lf 1335443)) (node (lf 1368201) (lf 8043744270026546003992) (lf 1368201) (lf 1368201)) (node (lf 130855776895174) (lf 134149546344456) (lf 130855776895174) (lf 130855776895174)) (lf 111830139851395719213236274)) (node (node (lf 10403029131) (lf 1080971123154092056) (lf 10403029131) (lf 10403029131)) (node (lf 103915996995733) (lf 117659421818926) (lf 103915996995733) (lf 103915996995733)) (node (lf 12765696388745191374874) (lf 7748542319452104507412) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 68727732084797)) (node (node (lf 10403094675) (lf 918844286085726280) (lf 10403094675) (lf 10403094675)) (node (lf 175926223011872) (lf 14630715482) (lf 175926223011872) (lf 175926223011872)) (node (lf 8929278100447367282850) (lf 120958896275516) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162371)) (node (node (lf 14698111115) (lf 9298167898639304491024) (lf 14698111115) (lf 14698111115)) (node (lf 127556839325892) (lf 918844283200045128) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846250155) (lf 9002920943954426413126) (lf 16846250155) (lf 16846250155)) (lf 3391803))) (node (node (node (lf 13221601413) (lf 3342709) (lf 13221601413) (lf 13221601413)) (node (lf 1053944578863022218) (lf 13422362652) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 115458116829196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 13724936103172250681396)) (node (node (lf 9887797112474236461060) (lf 131954482479132) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1396180759362289686) (lf 109963377180726) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 53332555816989) (lf 8707709970787567370278) (lf 53332555816989) (lf 53332555816989)) (lf 139105067180221)) (node (node (lf 10182836931263069331460) (lf 1135019269370642508) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1663171) (lf 7379535397975390371892) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 115462277578826) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 270359) (lf 105563317338136) (lf 270359) (lf 270359)) (node (lf 113813212455051) (lf 8265123241897275113548) (lf 113813212455051) (lf 113813212455051)) (node (lf 139104127639757) (lf 127557442535506) (lf 139104127639757) (lf 139104127639757)) (lf 3260741))) (node (node (node (lf 13355901063) (lf 3383707) (lf 13355901063) (lf 13355901063)) (node (lf 12953444497) (lf 900822184887795740) (lf 12953444497) (lf 12953444497)) (node (lf 134155184144532) (lf 8707754992490189996044) (lf 134155184144532) (lf 134155184144532)) (lf 7986896951)) (node (node (lf 9731956871) (lf 14631067738) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393267) (lf 112163071557696) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 127554758180906) (lf 16980386013) (lf 16980386013)) (lf 9445872510601273245884)) (node (node (lf 10268893331) (lf 1135030264486920288) (lf 10268893331) (lf 10268893331)) (node (lf 47834057990151) (lf 9298077846437966217268) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 8117450201319434911804) (lf 15503777959) (lf 15503777959)) (lf 3522845)) (node (node (lf 6509830173) (lf 7600869289869380583448) (lf 6509830173) (lf 6509830173)) (node (lf 42336231399437) (lf 9298167939321234718810) (lf 42336231399437) (lf 42336231399437)) (lf 7449731119) (lf 3490127)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 160535408967684) (lf 8043681219631762702360) (lf 160535408967684) (lf 160535408967684)) (node (lf 1062962225558880396) (lf 7231970428395444469768) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194349)) (node (node (lf 110511187435657) (lf 878297595049787416) (lf 110511187435657) (lf 110511187435657)) (node (lf 8929043885775664726162) (lf 119854821228572) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839069209) (lf 108861583835156) (lf 5839069209) (lf 5839069209)) (lf 16980599027)) (node (node (lf 9731940489) (lf 963870386754863158) (lf 9731940489) (lf 9731940489)) (node (lf 68723570810909) (lf 13691191372) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 8707746006181656166450) (lf 1990885) (lf 1990885)) (lf 8658034785)) (node (node (lf 84122707067016) (lf 9664659472) (lf 84122707067016) (lf 84122707067016)) (node (lf 40136939708425) (lf 927847084408291392) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 115461874925636) (lf 7315742795) (lf 7315742795)) (lf 3506479))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9298122867041077215256) (lf 1400875) (lf 1400875)) (node (lf 1071970524325265550) (lf 7305577262904345001996) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16443662515)) (node (node (lf 13624270987) (lf 1335324) (lf 13624270987) (lf 13624270987)) (node (lf 103366241173652) (lf 138550143057966) (lf 103366241173652) (lf 103366241173652)) (node (lf 121510733439131) (lf 129752305074196) (lf 121510733439131) (lf 121510733439131)) (lf 68727329366077)) (node (node (lf 14161207443) (lf 981894683016511560) (lf 14161207443) (lf 14161207443)) (node (lf 175930450911264) (lf 138553498501216) (lf 175930450911264) (lf 175930450911264)) (node (lf 860261) (lf 108864805060676) (lf 860261) (lf 860261)) (lf 3260675)) (node (node (lf 33537051025421) (lf 864774695634042904) (lf 33537051025421) (lf 33537051025421)) (node (lf 127556839325832) (lf 963880279473832008) (lf 127556839325832) (lf 127556839325832)) (node (lf 68727060930667) (lf 9002956972751445442630) (lf 68727060930667) (lf 68727060930667)) (lf 3522875))) (node (node (node (lf 1543577607) (lf 3449251) (lf 1543577607) (lf 1543577607)) (node (lf 61026049810471) (lf 14630469660) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400389) (lf 7231970430594467725324) (lf 16443400389) (lf 16443400389)) (lf 16980549875)) (node (node (lf 918813498284261508) (lf 12080930868) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968418967) (lf 138550679928886) (lf 135801968418967) (lf 135801968418967)) (node (lf 68725987057741) (lf 107763548586026) (lf 68725987057741) (lf 68725987057741)) (lf 141304224653533)) (node (node (lf 99516071190661) (lf 1008923975214694486) (lf 99516071190661) (lf 99516071190661)) (node (lf 11953832472922519257092) (lf 8265006135112823734324) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7047274567) (lf 1802332) (lf 7047274567) (lf 7047274567)) (lf 3440913)) (node (node (lf 1288047087359016974) (lf 117657945423896) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 129207314800843) (lf 1008918474770874444) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104127590605) (lf 134155183489116) (lf 139104127590605) (lf 139104127590605)) (lf 3211591))) (node (node (node (lf 13745036271623) (lf 3539327) (lf 13745036271623) (lf 13745036271623)) (node (lf 1974417) (lf 1008911876090232860) (lf 1974417) (lf 1974417)) (node (lf 5839151127) (lf 8117477196528920117260) (lf 5839151127) (lf 5839151127)) (lf 16577880247)) (node (node (lf 13892706443) (lf 1335416) (lf 13892706443) (lf 13892706443)) (node (lf 138001260109995) (lf 131954281152576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 103366038880306) (lf 1843297) (lf 1843297)) (lf 1007727)) (node (node (lf 12282159251) (lf 684626310076760080) (lf 12282159251) (lf 12282159251)) (node (lf 118211393167559) (lf 8265105214304626065460) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 7748542341442337062972) (lf 66528037642341) (lf 66528037642341)) (lf 3473695)) (node (node (lf 4362346513) (lf 7896026202248525037592) (lf 4362346513) (lf 4362346513)) (node (lf 59929625468997) (lf 5460866824533992112136) (lf 59929625468997) (lf 59929625468997)) (lf 16175194287) (lf 3293523)))) (node (node (node (node (lf 1597573) (lf 3309923) (lf 1597573) (lf 1597573)) (node (lf 1324114369164140550) (lf 9298059816646293913624) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1695823) (lf 107761266884616) (lf 1695823) (lf 1695823)) (lf 17248952553)) (node (node (lf 1138699) (lf 900827138058944536) (lf 1138699) (lf 1138699)) (node (lf 4094074931) (lf 1135030259721961500) (lf 4094074931) (lf 4094074931)) (node (lf 8120967193) (lf 134150351650836) (lf 8120967193) (lf 8120967193)) (lf 16846315739)) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 1543675923) (lf 1543675923)) (node (lf 139101174472885) (lf 13825409102) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990887) (lf 115460666966066) (lf 1990887) (lf 1990887)) (lf 8657838145)) (node (node (lf 3959660571) (lf 7527136352371890192400) (lf 3959660571) (lf 3959660571)) (node (lf 7047028805) (lf 981890279936835648) (lf 7047028805) (lf 7047028805)) (node (lf 7181262891) (lf 134153572876356) (lf 7181262891) (lf 7181262891)) (lf 3375413))) (node (node (node (lf 106501) (lf 3482023) (lf 106501) (lf 106501)) (node (lf 1342130966965346314) (lf 1008889887468552216) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12470404365078690807826) (lf 91268860657676) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 16846315699)) (node (node (lf 7453250302387237781643) (lf 105564055535644) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 112162266251316) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1126020867820241098) (lf 103365233573926) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 114852675792889672658288700)) (node (node (lf 7748434236364146507923) (lf 109962102505544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441906336) (lf 7084360467899201519662) (lf 140750441906336) (lf 140750441906336)) (node (lf 7852564549) (lf 120959433146436) (lf 7852564549) (lf 7852564549)) (lf 3326211)) (node (node (lf 51129237020685) (lf 1008889885857382424) (lf 51129237020685) (lf 51129237020685)) (node (lf 58829979639883) (lf 9298140907827865796680) (lf 58829979639883) (lf 58829979639883)) (node (lf 110016824881924623630630988) (lf 127556905664586) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3440961))) (node (node (node (lf 4764917767) (lf 3375485) (lf 4764917767) (lf 4764917767)) (node (lf 11745452175) (lf 16912449564) (lf 11745452175) (lf 11745452175)) (node (lf 14832672917) (lf 8707709956493916209164) (lf 14832672917) (lf 14832672917)) (lf 139104664461493)) (node (node (lf 112159850864772) (lf 12483584058) (lf 112159850864772) (lf 112159850864772)) (node (lf 135252212498582) (lf 113262180548666) (lf 135252212498582) (lf 135252212498582)) (node (lf 12839492372788972978204) (lf 120957688315946) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 139104664527037)) (node (node (lf 810731505810817156) (lf 1135024766928781398) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 13758963909) (lf 7896107282434980642868) (lf 13758963909) (lf 13758963909)) (node (lf 16040927463) (lf 129757136912476) (lf 16040927463) (lf 16040927463)) (lf 3391763)) (node (node (lf 1269911) (lf 10201530392) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 981902374564741206) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399416012) (lf 9003074085033454960744) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3162443))) (node (node (node (lf 9740205138888510980100) (lf 878300893047848976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 63225878437907) (lf 981894675969933340) (lf 63225878437907) (lf 63225878437907)) (node (lf 118211661586583) (lf 129751768203276) (lf 118211661586583) (lf 118211661586583)) (lf 1112522164304265398)) (node (node (lf 7600842263877932630150) (lf 878301994572759086) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1126003273486385306) (lf 113263120072776) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 140752589652128) (lf 1458226) (lf 140752589652128) (lf 140752589652128)) (lf 2105591)) (node (node (lf 14429905047) (lf 8855121781696298680336) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 864793391090106426) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 129754989428796) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195173)) (node (node (lf 12953329817) (lf 9297996766251510611992) (lf 12953329817) (lf 12953329817)) (node (lf 12249124504285601103884) (lf 76974940848136) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 16040911023) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3342697) (lf 1597575) (lf 1597575)) (node (lf 12282290311) (lf 8265060162915189489688) (lf 12282290311) (lf 12282290311)) (node (lf 1504262753983479822) (lf 115457848393736) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 7852679219)) (node (node (lf 5033287691) (lf 963859940656201752) (lf 5033287691) (lf 5033287691)) (node (lf 4094074901) (lf 100067235512366) (lf 4094074901) (lf 4094074901)) (node (lf 67626206978123) (lf 9002857866071852417044) (lf 67626206978123) (lf 67626206978123)) (lf 16846119099)) (node (node (lf 5570256915) (lf 1008913531397734458) (lf 5570256915) (lf 5570256915)) (node (lf 138551351550138) (lf 14362280022) (lf 138551351550138) (lf 138551351550138)) (node (lf 1925315) (lf 107764756545596) (lf 1925315) (lf 1925315)) (lf 17248952545)) (node (node (lf 6107389979) (lf 918813496874467344) (lf 6107389979) (lf 6107389979)) (node (lf 128106595147973) (lf 1135012667536113728) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 8707908145663846449220) (lf 15906726059) (lf 15906726059)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3178869) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022219) (lf 11677319196) (lf 129205167022219) (lf 129205167022219)) (node (lf 16309215443) (lf 103363488743436) (lf 16309215443) (lf 16309215443)) (lf 68727597867123)) (node (node (lf 42333143965709) (lf 119857706909724) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424633258023) (lf 123157382692916) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020317460381850) (lf 134151559610406) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 139105067245805)) (node (node (lf 10182728842672787832836) (lf 981896882039767116) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 614467) (lf 864786794020339758) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 111063962566726) (lf 16443580645) (lf 16443580645)) (lf 3227913)) (node (node (lf 85837127537679366701088780) (lf 95667712540696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 99740291233316286277107722) (lf 1135017065582624840) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 13429788191944845590604) (lf 9002956974950468698186) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3473789) (lf 13355786375) (lf 13355786375)) (node (lf 1071952929991475342) (lf 927840484519739420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 120960373522580) (lf 7748515293456293724172) (lf 120960373522580) (lf 120960373522580)) (lf 8121147507)) (node (node (lf 5301739535) (lf 13691543628) (lf 5301739535) (lf 5301739535)) (node (lf 11585104750433446281242) (lf 131953878499386) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14832853197) (lf 103365502009386) (lf 14832853197) (lf 14832853197)) (lf 9445872513900345131196)) (node (node (lf 3691192343) (lf 1135026965952036954) (lf 3691192343) (lf 3691192343)) (node (lf 15369609413) (lf 9298059832039456702516) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 134156257230956) (lf 16040911047) (lf 16040911047)) (lf 3326229)) (node (node (lf 1318945) (lf 7600842268271616311320) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 1080981566367072342) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7584211047) (lf 3490125))) (node (node (node (lf 84122371432583) (lf 1008895936393117712) (lf 84122371432583) (lf 84122371432583)) (node (lf 100617462112403) (lf 981896874993221660) (lf 100617462112403) (lf 100617462112403)) (node (lf 118211594469526) (lf 8707854071681992327180) (lf 118211594469526) (lf 118211594469526)) (lf 13872528070710259515496)) (node (node (lf 10035172900632860393480) (lf 900818886352986164) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 35738222026781) (lf 131954818023496) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 129754318340146) (lf 876645) (lf 876645)) (lf 2023663)) (node (node (lf 18143619751945) (lf 98965710602256) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486466157489772093634) (lf 7600959383852160712768) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175145191) (lf 108864805060676) (lf 16175145191) (lf 16175145191)) (lf 3326245)) (node (node (lf 15101075617) (lf 7896071238244798824472) (lf 15101075617) (lf 15101075617)) (node (lf 130306960629963) (lf 7231790284410349322248) (lf 130306960629963) (lf 130306960629963)) (lf 62129856946281) (lf 3178845))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 155655) (lf 155655)) (node (lf 19596214276) (lf 9298023787849274884120) (lf 19596214276) (lf 19596214276)) (node (lf 130306960629901) (lf 103363220307976) (lf 130306960629901) (lf 130306960629901)) (lf 1657395039200723048)) (node (node (lf 10268778629) (lf 107212584484888) (lf 10268778629) (lf 10268778629)) (node (lf 133603213631667) (lf 117655797940252) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120967255) (lf 9002812830075578630164) (lf 8120967255) (lf 8120967255)) (lf 8255332443)) (node (node (lf 9731956877) (lf 981891933230809140) (lf 9731956877) (lf 9731956877)) (node (lf 35738221977629) (lf 119860458373196) (lf 35738221977629) (lf 35738221977629)) (node (lf 13060808272824844976194) (lf 7453367409167124955186) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 8658067553)) (node (node (lf 720660063086346376) (lf 117657408552976) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 7748542345840383574084) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244331))) (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (node (lf 1908903) (lf 8265105198911463276568) (lf 1908903) (lf 1908903)) (node (lf 113813011087502) (lf 9003056017858387312648) (lf 113813011087502) (lf 113813011087502)) (lf 16577896691)) (node (node (lf 11476770955) (lf 89620399194136) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460787) (lf 123156980039726) (lf 134702859460787) (lf 134702859460787)) (node (lf 12765696388745191309338) (lf 115458653700116) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 68727732019293)) (node (node (lf 12013707411) (lf 918844288233209928) (lf 12013707411) (lf 12013707411)) (node (lf 175930450911292) (lf 138553095848026) (lf 175930450911292) (lf 175930450911292)) (node (lf 7315726437) (lf 127555966140476) (lf 7315726437) (lf 7315726437)) (lf 3187075)) (node (node (lf 14698373275) (lf 10200776728) (lf 14698373275) (lf 14698373275)) (node (lf 110514207752328) (lf 9298077857433082495048) (lf 110514207752328) (lf 110514207752328)) (node (lf 15772246187) (lf 120959567364166) (lf 15772246187) (lf 15772246187)) (lf 3440955))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 13690830876) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832787653) (lf 120955675049996) (lf 14832787653) (lf 14832787653)) (lf 13724918087124272316468)) (node (node (lf 112709673787531) (lf 13087211548) (lf 112709673787531) (lf 112709673787531)) (node (lf 1396180759362191382) (lf 112162400469046) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 68725718605901) (lf 107763280150566) (lf 68725718605901) (lf 68725718605901)) (lf 141304224719085)) (node (node (lf 99516071190675) (lf 1008919579315667022) (lf 99516071190675) (lf 99516071190675)) (node (lf 1728707) (lf 7379562419573154644020) (lf 1728707) (lf 1728707)) (node (lf 1099008067021611204) (lf 120959835799626) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293453)) (node (node (lf 270351) (lf 109961363914776) (lf 270351) (lf 270351)) (node (lf 129207314784459) (lf 981896877006602316) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091621) (lf 134154512400466) (lf 139104396091621) (lf 139104396091621)) (lf 3293509))) (node (node (node (lf 13356032135) (lf 3408255) (lf 13356032135) (lf 13356032135)) (node (lf 16174669969) (lf 102262634922012) (lf 16174669969) (lf 16174669969)) (node (lf 1761367) (lf 9002902897670079692812) (lf 1761367) (lf 1761367)) (lf 7986798647)) (node (node (lf 11745239183) (lf 15033720928) (lf 11745239183) (lf 11745239183)) (node (lf 103916399583387) (lf 113262583201856) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218701) (lf 129753781469226) (lf 139103322218701) (lf 139103322218701)) (lf 1056891)) (node (node (lf 10268893319) (lf 131952335061104) (lf 10268893319) (lf 10268893319)) (node (lf 98531217821735768226848834) (lf 7896134304032744914996) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 8560172059089269456956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359007)) (node (node (lf 2214797329) (lf 8043591147639215128600) (lf 2214797329) (lf 2214797329)) (node (lf 59929625469003) (lf 1135026961187274842) (lf 59929625469003) (lf 59929625469003)) (lf 16175194347) (lf 3539279)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 160535408967684) (lf 8265042148516679974936) (lf 160535408967684) (lf 160535408967684)) (node (lf 1062970472097464460) (lf 103363220307976) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175194345)) (node (node (lf 13490069641) (lf 819744752580083736) (lf 13490069641) (lf 13490069641)) (node (lf 8929061900174174208146) (lf 1135026961187029020) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8120885273) (lf 1212436) (lf 8120885273) (lf 8120885273)) (lf 16980599019)) (node (node (lf 10805715085) (lf 1008913531129298998) (lf 10805715085) (lf 10805715085)) (node (lf 106115557187765) (lf 138552156323916) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876163) (lf 7453376416366379712562) (lf 1876163) (lf 1876163)) (lf 8658034753)) (node (node (lf 87971199107208) (lf 138548129792016) (lf 87971199107208) (lf 87971199107208)) (node (lf 7047028807) (lf 8265105220901695832128) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 120959433146436) (lf 7315742763) (lf 7315742763)) (lf 3522863))) (node (node (node (lf 73733) (lf 3408241) (lf 73733) (lf 73733)) (node (lf 58827831894059) (lf 8265123213309972791320) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 81373255860236) (lf 1728595) (lf 1728595)) (lf 16577880275)) (node (node (lf 11476885643) (lf 1597468) (lf 11476885643) (lf 11476885643)) (node (lf 134153036538034) (lf 102266661453876) (lf 134153036538034) (lf 134153036538034)) (node (lf 138003542139083) (lf 134150351650836) (lf 138003542139083) (lf 138003542139083)) (lf 68727329235005)) (node (node (lf 12013756563) (lf 1008916278633300040) (lf 12013756563) (lf 12013756563)) (node (lf 12953559201) (lf 16107110512) (lf 12953559201) (lf 12953559201)) (node (lf 7852630117) (lf 111063828348996) (lf 7852630117) (lf 7852630117)) (lf 3285391)) (node (node (lf 51129237069837) (lf 900803493189877784) (lf 51129237069837) (lf 51129237069837)) (node (lf 127556839309448) (lf 9298122893429356281928) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930661) (lf 8707908146763358076998) (lf 68727060930661) (lf 68727060930661)) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 1360147563759878158) (lf 15033171996) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 14161584277) (lf 7305757406889440149516) (lf 14161584277) (lf 14161584277)) (lf 139104664576181)) (node (node (lf 918813498284261508) (lf 12080144436) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617260679318) (lf 105565599039546) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332555702301) (lf 108863060230186) (lf 53332555702301) (lf 53332555702301)) (lf 141304224653501)) (node (node (lf 10268876933) (lf 1008923977362178134) (lf 10268876933) (lf 10268876933)) (node (lf 97926681079912863791333380) (lf 8855301945472603127860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1900648) (lf 7047274535) (lf 7047274535)) (lf 3457297)) (node (node (lf 1319067) (lf 119856968712216) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 9298167931624653324364) (lf 120410416439435) (lf 120410416439435)) (node (lf 9298240007368016167116) (lf 129757942218856) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3260743))) (node (node (node (lf 40133852274697) (lf 1335363) (lf 40133852274697) (lf 40133852274697)) (node (lf 131954281660560) (lf 105561169854492) (lf 131954281660560) (lf 131954281660560)) (node (lf 7986667591) (lf 8707773006888699510796) (lf 7986667591) (lf 7986667591)) (lf 16577781975)) (node (node (lf 11745222791) (lf 1597560) (lf 11745222791) (lf 11745222791)) (node (lf 846779546229620890) (lf 12885884992) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1585337444088905760) (lf 107764085456946) (lf 1585337444088905760) (lf 1585337444088905760)) (lf 974959)) (node (node (lf 14429642899) (lf 83572547584016) (lf 14429642899) (lf 14429642899)) (node (lf 127007486189767) (lf 8855419039062914973748) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 115461338054716) (lf 62129454227529) (lf 62129454227529)) (lf 3490079)) (node (node (lf 6509830161) (lf 819738703118647320) (lf 6509830161) (lf 6509830161)) (node (lf 51132458639373) (lf 76974940848136) (lf 51132458639373) (lf 51132458639373)) (lf 16040943823) (lf 3342675)))) (node (node (node (node (lf 1138823) (lf 3342691) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 7600977376260437671960) (lf 12282355879) (lf 12282355879)) (node (lf 61028197556295) (lf 108860778528776) (lf 61028197556295) (lf 61028197556295)) (lf 1153054011731837160)) (node (node (lf 2885787659) (lf 918823944382414872) (lf 2885787659) (lf 2885787659)) (node (lf 3557187605) (lf 131949449314332) (lf 3557187605) (lf 3557187605)) (node (lf 8120770585) (lf 7305757411287486660628) (lf 8120770585) (lf 8120770585)) (lf 16846315707)) (node (node (lf 1812111379) (lf 864793393975787578) (lf 1812111379) (lf 1812111379)) (node (lf 105565801365684) (lf 138552290541646) (lf 105565801365684) (lf 105565801365684)) (node (lf 1892547) (lf 120958225186866) (lf 1892547) (lf 1892547)) (lf 17249050865)) (node (node (lf 6107144219) (lf 8265006115321614434320) (lf 6107144219) (lf 6107144219)) (node (lf 4899512329) (lf 9298140903429819285568) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 8707809066472044118084) (lf 16040960235) (lf 16040960235)) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649227) (lf 9298167903037351002136) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512451469747699730) (lf 97865930522636) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16309182643)) (node (node (lf 1155085) (lf 109964249595932) (lf 1155085) (lf 1155085)) (node (lf 134153036538004) (lf 113261777895476) (lf 134153036538004) (lf 134153036538004)) (node (lf 990912328639266970) (lf 107763280150566) (lf 990912328639266970) (lf 990912328639266970)) (lf 114852675792889672121417788)) (node (node (lf 1220629) (lf 109964249989192) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 7527082325669036064814) (lf 1597507) (lf 1597507)) (node (lf 958565) (lf 127556503011396) (lf 958565) (lf 958565)) (lf 3350935)) (node (node (lf 51131384569877) (lf 1080947480969052184) (lf 51131384569877) (lf 51131384569877)) (node (lf 50033081278475) (lf 1008916275747618888) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 129755928952906) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3473729))) (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (node (lf 16040452267) (lf 927837185984806940) (lf 16040452267) (lf 16040452267)) (node (lf 16443482261) (lf 7305793435686459179020) (lf 16443482261) (lf 16443482261)) (lf 16980549813)) (node (node (lf 1171471) (lf 12886237248) (lf 1171471) (lf 1171471)) (node (lf 1107986125593821334) (lf 117660227125306) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 127554758180906) (lf 15101305051) (lf 15101305051)) (lf 139104664395965)) (node (node (lf 1237015) (lf 1008926174237950042) (lf 1237015) (lf 1237015)) (node (lf 112713432342661) (lf 8043681235024925491252) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577798375) (lf 134155183489116) (lf 16577798375) (lf 16577798375)) (lf 3178773)) (node (node (lf 1269903) (lf 138548666662936) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 8855446079352376918102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1135037413930598604) (lf 3195211))) (node (node (node (lf 9740205143286557491204) (lf 878301992559493136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11289920813158069854226) (lf 1008916274136809500) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 135804116164759) (lf 134149814779916) (lf 135804116164759) (lf 135804116164759)) (lf 8121147497)) (node (node (lf 1187857) (lf 918841538044854318) (lf 1187857) (lf 1187857)) (node (lf 1126002723126591642) (lf 117661166649416) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140752589652128) (lf 115460666966066) (lf 140752589652128) (lf 140752589652128)) (lf 2105583)) (node (node (lf 7896026202252887867526) (lf 9663905808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127008023109831) (lf 9298059835337991585850) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 134153036005436) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3227941)) (node (node (lf 15100813465) (lf 7379562404179991855128) (lf 15100813465) (lf 15100813465)) (node (lf 121509793849541) (lf 8117197971152999383048) (lf 121509793849541) (lf 121509793849541)) (lf 16040714415) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3178861) (lf 1204363) (lf 1204363)) (node (lf 15503646887) (lf 8855355973274968883224) (lf 15503646887) (lf 15503646887)) (node (lf 1504262753983447054) (lf 120955406614536) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 7986896947)) (node (node (lf 2885902347) (lf 963877532842246168) (lf 2885902347) (lf 2885902347)) (node (lf 7852236853) (lf 105564793733166) (lf 7852236853) (lf 7852236853)) (node (lf 51133398212635) (lf 8560172037099036901396) (lf 51133398212635) (lf 51133398212635)) (lf 9298289549712696230074)) (node (node (lf 5570453523) (lf 1008911880586788928) (lf 5570453523) (lf 5570453523)) (node (lf 138551150198964) (lf 138552827412566) (lf 138551150198964) (lf 138551150198964)) (node (lf 1925283) (lf 111063291478076) (lf 1925283) (lf 1925283)) (lf 17248952513)) (node (node (lf 12550627475) (lf 9298077826646756917264) (lf 12550627475) (lf 12550627475)) (node (lf 110514274869385) (lf 7896125307828606435400) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943819) (lf 9003056050843736145988) (lf 16040943819) (lf 16040943819)) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3228021) (lf 10000343173) (lf 10000343173)) (node (lf 837765199679471754) (lf 12080021532) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 107761535320076) (lf 14430134419) (lf 14430134419)) (lf 68727597867109)) (node (node (lf 42333143932933) (lf 119859854393372) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424633258007) (lf 131953475846196) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 7231970444888118886438) (lf 1810525) (lf 1810525)) (lf 139105067245789)) (node (node (lf 10182836931263069331474) (lf 1008918479804039244) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 680003) (lf 8265060175009817395246) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1622086) (lf 15638241477) (lf 15638241477)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 98966247473176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 99740291233317385788735498) (lf 927853681478058060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429788193594314358860) (lf 8707854105766852788298) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3178821))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 1581231) (lf 963869282075574300) (lf 1581231) (lf 1581231)) (node (lf 134155184259220) (lf 8117450174931155845132) (lf 134155184259220) (lf 134155184259220)) (lf 8121147479)) (node (node (lf 5301723147) (lf 13825761358) (lf 5301723147) (lf 5301723147)) (node (lf 11585104750433446215706) (lf 12483231802) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16980353243) (lf 9002902914162754109482) (lf 16980353243) (lf 16980353243)) (lf 9445872513900345000124)) (node (node (lf 5838675991) (lf 1080987068958376032) (lf 5838675991) (lf 5838675991)) (node (lf 13758931077) (lf 8043699249423435006004) (lf 13758931077) (lf 13758931077)) (node (lf 16040911015) (lf 7305793462074738245692) (lf 16040911015) (lf 16040911015)) (lf 3375389)) (node (node (lf 2214830105) (lf 7084360455804573614104) (lf 2214830105) (lf 2214830105)) (node (lf 1679437) (lf 1135024762164019286) (lf 1679437) (lf 1679437)) (lf 7584211023) (lf 3359055))) (node (node (node (lf 9731907719) (lf 1008913528579162128) (lf 9731907719) (lf 9731907719)) (node (lf 133602945179827) (lf 1008918473160097820) (lf 133602945179827) (lf 133602945179827)) (node (lf 135254360342678) (lf 9003074034455920082956) (lf 135254360342678) (lf 135254360342678)) (lf 8389615731)) (node (node (lf 1224988445433233416) (lf 900827139937992756) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723839311931) (lf 13422755912) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 134152364916786) (lf 942181) (lf 942181)) (lf 140754267586798)) (node (node (lf 1677893641) (lf 102264245534736) (lf 1677893641) (lf 1677893641)) (node (lf 7896134315035445444742) (lf 8265042170506912530496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 7748524331441874059332) (lf 15638257865) (lf 15638257865)) (lf 3162407)) (node (node (lf 1008911880453030032) (lf 8043645190834743672856) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 130305886871693) (lf 81372987424776) (lf 130305886871693) (lf 130305886871693)) (lf 13577380161132323242088) (lf 3244381))))))
set_option maxRecDepth 524288 in
private def p28110 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21943d1479990ca1e6240ac82b10811ffe42387fe8e8b211c3a2476d90a21db2392c8510e491fa642887e88de321a4378481390da1bc2408c8670de11dc643586f08edf218c378462590761892283c8130a0d1db640885068ed7205428341cd8ede07323b3c76d03991d863b881cc8eab1dac0e647358ece0732090c7550241002e39a800a8e631cc4005472d8e5a002a394c72900151c96392800a85370794277880710b21d840ca81bf10ae1a1435a880510ca1e8c14d82dc87730cf41dc43bd867a0ef221cc33f0871095610182549d5f1bec7574ebb84063aea740c1ef1d01393638a8e4c9ce30d147384e778c6e39da716c5331c59385e1028e169c770cec71d4e3f868238fa705c3411c1508fe101823e8487080c1214241840609021b0c34106c10f761a283dc87af0d141eb43d5868a0f52111c20104450916101824485130814144428d840a0a32222c34708890e0e1a1838285230814148428b840a0a2a147c205051d091e1018246870b0d0c1c2438186860e021bec34306f90dfe1a1837e87b30d141ec43db868a0f6a763c3431d8d3a9e1018ea69c7b081471e4ecf8a7a19623b4c76903993b3628a86588f3b21343ce48439086191a765c64706a2210e3e3884284ab095405582429d9317042e385249d8f019c2b283849d8b0814349868d0521304607780eb00510d4619c835089eb139427a4c0183c60bf40ca81be97f7079440781bf0ecb1ef43b24bf78d260bc22f3c5e90bce14925f8c169059d212e426884a97db2fc45fb81b703722fb25fbcc0103662fda5f8cbfb17e206d46084ec384a60902760c6f50df21b6a75fc3470682118275cceb914a53af6337837309013aee1a285a70a493ae657782fd15bd3ade02185be9d6b07dc38c84f49d6707dc27a4eb1852200a411b81a305e93abe37b85970dc13ab62b1855f0dfd3aae34982f29c871c5c7214dfd8e360cd239fc8030e7d205e0f9818e8f1707d418a83348e6f37f43c5461f81b609422a8c5510c3e0af428382150e6e205a754c69305e93a9e2d380b304893a9638186410d693a8e2fa85f10a4931f604b823498df1c7427c4bab892e2eaa636c48f091212345db4c2982fe30a2630cc6d18c2317c1f18c7c98c331b463783e118c13a861cc852b06a131be1f38c6d98de31b41f68c589d3f1c1435a4e9d82d611fa6cdc3e907ca366a1a9c03706a53a6e0e781d503113a66315845c86a714c41a947c790061f1a74bc1cf03aa063a74ac11b00720a8470a8e938eb205023adc8030eb5183e30a860f0dfd3a462a086d50cb11d763d7875c9d1f144c28a869e9d1b142c286869e9d171c840fe83349d131c8427b4e878e361b82742c5e101b6093a417c85710b220ba741c70906513a0638884ee9cff14cc2c780971c5a08cc6fd87729cf71c8473d4c8b82fe322a73ec0a104651e4642887909cf707f427c4e7983e6364e0748112832306446c985351ba5064629785311b2906360c681d1032139de09984449ceb1cec3e04e7380620d3a738c0a907ad39be3d88e6d90ca1e2a0dec4ef037a39ae4038e6990b21d82733c1f51ccb05ac0c74e638d1e1a342924e5d898a2c1a06ac59f0bf10346068800f01a936167318d931cba3612731ce6307ca0f8c63a4e639b6e0fc46344e618396040272fc197094d39761f583e318b51b9607986e49cb71a5422084b89cb3305461183f117e9395e72b8d9307de31d272bc3ed07e6316a72acc711b960fc46c74e538a76166c2e94e5183e23934727c4ef0f72202e406880a9c9b07c41964e4b8086048c0144e4982d207d40c74e478d16067416e4e458d36390e2f386fe9c831a7437f4e3f808e0d8271ec63702660a32717c5071c5e16f2106c52d041938ee2a9805706d538e6105807580ea214e3ba873b90a61cea71bc6930dfd38d638b86da9c67208c3bb4e318e4e1efa1a5c339069538be40f8851102138b601a820e9c5716342dc4e29853e083a713c33906a538962c785b89c4707d40c54823908e208a710c10b0195386e14f86ad0c911e1670d87848e671f1c3998e1f8ef6082a70ec67302ea0b4a70dc8510f7d1f563ea88510ee538660c2818303b5385e31a869d051d385629b82a1041d384e339817508fd38460a187598ef220ac3ac4e0f818638363ea88510e85382e0228360818b06d41f980c49c131a4425c45bf814e032a2ddc5bf09fa16ea703c58d07ce16f2702c69b05e1380e28085749c03055400f8123021e032a091c1250246076a372c5f708511b8e37186f30dc9379e10282a91bcd1e0e0b481868e6f1cdc3c147d190061f426ffc6f10c0e218c6fec86510591f2e42887d48e4f1c9c3e54dfb90a21e126fcc7cd0fad37d62c78df48fd705ac0ed472f8e5e1faa40dc5770e571cac40d4df78aee140c32147cd8e561f326fac81f0b7937ce3ea8851103d37c638286068fb31ccc3ec477f90a21dfa3c3c8470f0d37be0828ded90121d3e41a874e8bb305bc0b980288bab176428585d49bd705c40b680289bd3059c0b28028810b036c081407f80fe02140144de7824e18b41464d479bce34d41f28d469bcf0fa41f78d2e9bcb28845e684891785378e14f8d569bc3080428a82870445377e6ef829f052a33fa6efcced053234aa6eeccf5052a34826edc05f00c6076a6ecc16903190d3619c834c9baf00bc01c803517d9) (q (ReplayFast.packedGroup 6 0x3e02231c35508c52eae29c835084fb37ac014827d05a528d605382031c950b1e0ae8661058d289e5d58a35141e122c5134bab98da2eac5ec4fed96562bec24b89d09b7f36fc7f64ff3892612444dc4b279fe62c9c2628a549fe7130c2688a4c975f3fcc5d784871766130c5de4baf94e613445d74ff3892212145ea84c317bd36fe2498dbe9fe305d42414fef898626ea784c6831e113fb67f68bad092a282a7f6c4870912284a6dfc491090a28aa6c4cc6110a236241f88dbe826312546f2412d826204b40ed4feb890e26c27f4c5b316653f9e2668a8f899e13045474fe5887611ea1b8c0f10bd60dc27f1c21704b93e5612185ef1f293ede2fb80f30855058e0b18fb69fc3161c1154fdf85263efc6ef4fdd814e3f6e2ce82429dd707c47754fd98f620cb2785cfb3034e3c6417a4efd86aa13a434883c11dfa3ba425a840903ae11042e28f0b084d3dee0f08705017a3dea7b7c76f1edd39860f087510ec639827ebcded02013f560a4814f00513dce7b981009fa700f40654fd1887611fa7e4cfc903420a227e7c5410cb13f3602782149f9338f47e4828a9f9704e40ef81be8d6f1a0c35b4fa59f4a06fa7e4c63509713f1e01f80929f8b05b41674fc38fc620227e0c2cf0cda0a3a7dfc12705113ef60ba84809f7705ac2404f098e0e3c227dacfb508761be425c4fb9868e0d1425b4fb78cd20b127dac43b096e11fc1e485d89f670f240d284ba9caf395c0c7818d029e37a272bc081010e37a472b4f758bbe1d2c3a887df106e3dd27d8c01902a93eae1e08faa9f5f1d843f34fad80d6040a7d5c6f30dee3ea625d81d708513e9e78b81c09f4b1d8c3d5429b89a20a6a7d1c16b1c013e860488e669f3f107c20e854d1eb20ef27cec43b1c253e6e0cc82dc9f331cac3e04f97807e390c0144f958b4e10a277ec6911df93e4e3d781970d06073423684a49deb07f43908ef49f2305a40c54f8f83f63d3a78cc243047e169c78c4f8d84da17521b8c37108553e2e27384f69f13073c19a4f4989de37b47a44f8788b2104a7c2c32b03823e0e3b187b89f0303740804f7f89d2104a7becf2d06a13dee2d98e289ef318c433a4f778e6e18127bac41f071e181a7b9c74f0ecd3dc63fa87e09edf20b43024f6d8dea1be43704f6b8e9220a27b4c66b0dfd3d9e1d98f658bca10727b1c69705e63d8631886fe9ebf17941274f5d8aee3d6e39587749eb31f643b54f578d360bd27aac43b09723d4e37c847e9ea31a4426d86e09e9f1c6427a4e2981b617847144f4d832a0bf40e04f4b86163a0a13bc30504ed3d2606d81009e8f134438384ee8f230c2c3c84f459c1238f47554f438b3a09027a0c7091e7f0cac35b8f3d90561eca79dc5851e730d541d74e4f83e2393a750c7111d423a0278dc5e11e353cde38c84e709e13cd61d8841c9e371c4c78d4f338e32139c76c4f3183963c72797c20f1e5b1df43e44f2b9cda1d2a794c68b0766129a793cdeb05a9201e071841e8f23078c2688e4e8ccf1a7425e45e3887612f213bc685032a134438381e5100a201c3d18e6910560b7c16e81bf03821adc35a886d012e163c30e8119017a16e440f8dfb0f221db411982770cce178c3b74f2582d20b4a772c5df1dc93c8e06e841f0726181a790c0db1e393c7e02180cc9e3b0cac77681009e373bcc76d86049e33069c25d4f178eca218278ac64d0db53c4e1aa83a69e230d5422d4f0f850a0b3a0c4c1d303b20622786c16905a93c2e1b785249e133a842774e619cc20702783c5df08393c162b283829e07075c0894f01832e132c77fc683094d3bf61e084ba9df71b542324e2d9c5a3be671985bc9def20dc3034ef589c613da374c1a70d3a12ea304c36d08561bf424046038c121ba43014ef383c63bc6389832a9ddf07ec27c4eed8ea21ee2775c71506553ba62e686530db5393e38a8e4f06553b9e00b82449dcb037420e4ee39066181a770c0a901a53b7e0e08e6b09dd3b7634884ba9db71eec41c4ed983f613da76bc1fb09e93b562778ed3901620da710ce2102053b462f282509d971cbc3e24ec38d061292758c1d9031d3a8635b882b100d39f67408ded020539ce0fb84f89caf00a40a4818a9cab02ac05984289c87016402d81da9bdf37bc7404e39839a1dc2714c1010c0a38863a988389c3714d47654e158bd6185a700c36d090137de06e81029b3704cc31b828e90db1ad429786b690d70814758486980863802433c043019521962948df6837b07940de4863805e38e2062c0330189216629b8e1a90af395c72a485187d6366a1a9c3f106a521360188ea0908f1a3c721484184023b0a41dc3391ce520d62ca8e7c901b00e470a48038a6e38a23fcc03d1c410efe19e83be8f7b07b4042436786760d9a1b5c33b06d50eee19e83ba869f0ce41a74437867e10da1b4c33b06d110ce19f8432886b0cfc21a47618f7a1d823ddc7bd0f751eb63de87ac8f431ef43d0478f8f7a1e3a3a9c7bd0ea5073640681cc8ec720343b147dd901a1f723f2c80d0fc91ebe40687f88ea320343a8400b8f5e002a3bec7af0ef91d263d787488e831ebc3a0473190061cc23a3c8030e8d1fb640187ec906720d441947e3906a1f8a312c84d0c491e5e426879682432164090482b90b2215a3fac8590fe91e9642c87a48edf21943b7473590ca1cd23f9c8650fe51f7e43287de8f47) (ReplayFast.packedGroup 6 0x7bc888513b821a3f4a89cc035041543f62a090fca1bf00dc86f4f6781c63d9a794c19d1e513ba62748ee8869714e41a54d7d82e235f289bc02f215d2fce01d8bf29d130c14744513589c613ca7a5c1e31e953d1e0f28f46a26707dc732435386720d4a426c33910991e2e38d878a9dc301141fd8ee09e5f14e47975131812e407e2c782328a6b14d480f512f89520f6a820c03b208144b61e280ed084d426e295909a9f7b19cc7de512b8aaa155c37f502b8a7e40aa894c53f1c153a862688ea0a24f19841624fc389de3f0c20f51258a2e143c2c3512380ca0dfa890c59f07b9447e2cb853b0a49446e2ae83809cdf01840ed4d7d843a0b5260bc3251cde187a609cc13182e446c1c98d90982f305c60a4c139afa305c6094d7da23635f288ec1191c21084e2a782129a37447414b82a11a35447665782991909446e1cc838d1b51305e610838b182d44664298070913f3d84147489d913a227c292511783c607b40f4896ca22b09cc1514f238bbe03743dc87b70ea21f944198f230205444e2f7852489b313641e08fab09ee073c0e984bb0df610a2888c0db1fae3a02728c7151ca1443e06e85df083d443605884b107b53cbe01d8f2ea217029c12251098dee1bec36d51078bbe4342882c1e5037d3d360f18f4c94fb126c1f48a7ca20718ac22251018c5a1962708c0391c2143fe2a0859d21f943062a08e910daa146c2e850758936430483a50f9803e00440654a8589962a123acc75921f143f636a85d0a1f7111423050f9807205022dac8230b6943de05382428fa71d043e94ff7805e013c7fb50258a86011481250f581520f72879c8190e4e38ea6f7c1ef1bdd43c63558642a1df186c32350ed803e0552875c04f10c543a6093815484f3047c13c50e78a06191a872c59d04892a065e684c51501438e5db84c514f13ebe7d7841c9eb30cf47ac9074a1c3049c147472f8b3a1742311c49b0c4510de316812705520a3a1b3c7270fd210dc21a850307660d9a1b4c0570aa60da2396c72f0e59014e02987249c1f383c1de506b8a1241aa5b0cb6114b613145af50df87ca389a86ec4570db9436e05985a707b94366316828e882f106420b8e38a02f005c065431985c20c6209dd017027528de17083168e6700ec3994a3185a60b5413f8a2f843e14924d9c9b3146e28bc2688a30946f13142658a369ebf038c7af50d7844a0b5286ac1e5219f433c27750d39dc60cb2868c7111d02433e7698606a19b1c4c1934ee39dc61eda79ecf3d0d69432e429807aa19304a42224e77868e39da863c59b07a93e1602e837e9e63134c05e81e10e0a0c2c7988f84a18b1a740d382f4a1870c2c18289f09e7f1c243418f3e9e0b019c7824fef86263aaa4d9c9b31fde26d271bc7171c6d3e667cc85749e07073c78150338a5240ca3f6c75b0fda05042478436a0eb02641f490748f4b1e9416e50c18a0a10e270fc7471c3d42fe2ac8380a17b0b8475347938fda1e4a85dc6fd0c2d42e636c90b4a16f1a4425a50b58b3a175a859c59d0ba542c61298fdaa15f14b41054e119c22083a856c5a707b542ae7ad820aa15302641f580c0877702642c683baa14f163c63e50a58d261b727e6c54f1f990eee1f583ba9fe319cc7f850a386fa0e1402e83ae97e700d40178bf29d973b2c71350a1892e2a4a84fc71509dd427629c909b8076083a84ccf4b212f1cd43d8509583c63e12311c11f0c45424e29c803b04151cce3998e268c47188c21c509182fe01da847c54107fe42362cd85d6a1170bfc55850898f76213a412c8151049421e387832ca10b0c2c57050838cae0c72840c77f042541fe1ef80d0a0fb004400f80cca0f7004400f80d2a07f40fc42250798a1a146c2eb5077809e01da3a6c79d0e9941d624d83bca0e71df41044e339c6616e282ac5b920aa20a2838c54d0ae93dae0618f6b1c0d41be3c48747204541163589044a0db37ec11a506b8a26175a3aac79d0ea941a628985cea0cf142428985d2a0cb049c1485063a00e1cdc30f506180a201da82fc51b0cb1417614582890a2a0064111505b812e030282cc72b0ae9415e01d8f7d041541563be820a848f169c0598246826337945e08131143137962338de5090e123c50e4fd98f323f62829c36b0a0610da828c4370f9f1cbc3e7504f8a5a3d74106504d8a6e0a64107485390a6082a825c0e30399412611283aca08f15940338222a08b14cc1078e331c0d410e00b80cca0830a4c797cf2f1c4d40fe3be820e9f073e0c0df503d813240ee3bd8747018540e602e8382a06f02842ca83bca06b18442ea50338cf2191a818c305159d40be0998637052140b62cd85cea0570e8c814c04106c1409e41185b6a043081c81080c0a04b10141b05023812e030a810c7450eed407e1cb8350a03b0e4c2a6901b80a20daa80cc0390282405e3ac820ea02b00ec5d550138ab20e0a808c623023e10da807c20f201b191c805c8150ef1402630e8646a00f17843024f1d8f321ec25aec71303da3c725a2ca5916ba0c145a2500580761ccc1a54f618c6a3d82801cc8f0542354a800c039040d3ffe32686531d453ff637a84809ff707ec6374ff983a610a27d6c5691f5a0eaa7b2c0e31ec93fde03b8ff590a6083a7c5c1a70d3a12e27c0c7191f153bb6776832c9d13065434282dc9c9707f47444c6d8e0e130c2774bd983de))) (q (q (ReplayFast.packedGroup 6 0x49cc94092830f6e20cc84f8be90e2a18148d38a96a50749cc941509f8f721edc4058833213e2fa65f492858e261812941c32d0e262cba940c26d0b2e174c29d854324fa49fe04783aea4fb3b5c8af527b892a282293cc2b704560abc02182c9245a034a93bca77092a26ba8afcfed092a457a76bc6f71dad49d61a18341074d49ce92181e903c626d2938c13308c149360f481e313712de60d0924c94cf2de417f830b14cd2de654c82fd16f1479e0fb86f709f146762a091009dbf0f946a14d8b8aba4672409d1d723cd1eb60ea81d9016a37a23cdc79b224d1e86330827310261e843d68d89a24e07260e482dc98c3137c36d47a583de1e92428cc611b1221441f983ef1b151e9605e84cf1dbd085602b82148f371e943cd526f89ae392a936c4e50dbd20763ae881ca4d70c345205269853a32ba4bcc1e903be25e2933cd4f0cf2354a932c5970b9d498e644829719d9498632882ae81fb03f4277406382d2018a910c27b24420bca8c7d18f09f1497e01e8092a4bb073c27b485390a601da87dc4dd21f547b637e91ed2225496e094845aa4b3366c21b845ca4af004c01080cca08700348214a658606299292ac1d105a909e630e82789e2b1bec37b8f149f4f0c2c7d34f5b9eb608221c5c38b20e1494e6ac8c4907e234da03fc1a300fd47fe387832897bb0d0c8ff4bd797ba2f5c9298a3297af12542478bd6a4a7121c51452518aba0e12927c77f1f99493622184bca49718b414651ff868a47fc924c0e9084d491e386870f17314916072806880c7018c9174a8b899e1304545524383e207940f589aca48335f413e523f9f7a289a91ec53d23e148e62ae837ca467142491951c78df61bdc32686dc9b7f471c50e4a279b7e289a8ecd1df23b148de50081df14d924ae91c9237247a121c4955239a472258a91ec491246d48ee2428a86a473254c2428936a46f253c2458930a46b14ec8f852338a1617e25e2c4d309962f12918c6532211452e184914aa3ff145c8ff522f8df61bdc9124c7f8b6631fa916c0a50146076a915c045019548a609782e30511489e05781daa44b3ab411152238122482a910c1d505a5487e22d812902a94876006801701a5486e26e84b4a433005c1c04a418d06132c0cb8a40a42f074416945a18b42090290ac6fb0dee1b7420386dea427133c0de52118cae1b72851d0a30749483e7b3920d8fca1ee2905c15103193c5e0458169102d3a9628a851b0bf12046794868b102129060df8f171d490bee17d8a3f05fa2aba17dc30705f62902904c6591bbd44fe178913f05e5481e0d18242a40b13a436d5203887a11fa900c1d51c1147fe28e85f8a3fb11041e084b4a3f7010c0aa51f98b2e17428fbc201040a0b428fac5a121ed47ce37d86f70dbe1b7427491ee90231fd44084fa59d120c140ca8fa4a3e315542c351ef8b2e174a8f6c36d23a9444e2f99112a3d70a0c17951e994a20c2c59851e7a3be14928f2c30d1485478e37d86fd087a194431c51e188fe11ec0b98380a3bf0d1c1a1847aa3bb08141a386370a4923be47688ef0a4923a647388e90a492c7613f82d2833b1a2c0ce84a496332c64595848516392c66248848b1631476e31b8460a3b3176424051d7887a3a728eac43d08f5474e0fb8c6ea3a303d40ed51cf83ca25e28e6c4e10975472e0b58fd0a39302ac12151c79746125c5e64f719e523dc47b351c58d06065c35a8f17037d470e6a78d3f071634c2708c11b1c2147061858a4ea37f0b8412051bd817a29128ddc27b1c3946e60ba82d6a36f07f47c051b58db2392a5fdcbfb09dd2fd65fa8c730732316a8d9c05d084d46c61888315051d46be0e784b8a35b139423251ab89c613c28d4c15d224d1ca639d8728a34f133c5e851a589b612ea8d1c49513893fd60b9822280e33fd403851a1892612545c0519f88a23a72865c02f219546761b685f8a3370e3c6c05199891a2c728cbc6b10d5a355a8cac68b0edd464e01791370726014403a519182ea0b52840d0810ee5409e00c80929bdb409c3bb40fd9bda03f28c7c1d1090146360e884f8871b34c4604838d1a7d45be8b7916ca2f304bc8bc518b8fea1eca82dc0351c3e416a7d3c1971f4e1ada8c4d17b09751f563ea83bca30f0b8415951858072082a14dc70705352f765f48a3909122f728c1c2e1063901fe0cf807ea3030294065517f8082024a8bec1a705ed459638781e922c945ee0d3831ea2f30b8c147517789ba10ec22d5175892a2ca28b9c66102ba38e280bc00d202d45c64e88487139945be24a848f163145b64ea8b2b09122c723c4c73f0f11455e02191568fa31e043e88e3aa2d70fac20e5169814a034a6d0c00f1b41459e2478e3aa2cb0b1c78e8328a2c71efc8b0c72706d509161738244a2bf12444e3515d958616cc55a515b824e0a328acc4e901a1455e0aa801f019545560968444a2a7054415b5151842e0b528a7c2171e190e861d0805d217d453640485ff906617fa8a5c6411a5537066e0830905f62b826e0cacf06062bc26d0c017012531fe6d08dc107ca31fa8a4c12b0519451e17a81a301a5451601e80cea28701741c04f999f320d3a8a0c009018544fe0578242a27b25dc4bf8305131d44660179118982f07b460b50f18a5e43c2784c4c31e11418e2f090629e171a747854f2183da3c8214dc3030535447e2aa911ea223) (ReplayFast.packedGroup 6 0x1c6477644838ab2120a333c1a70ccd469638c84db24ba469234ac6950d321492976c5eb08514bae95092b6a5d303a421552e78aae19ac29252e58d4216242e852e38b32166c25a52e18b36149296fc60d0dfd4b7626f83daa5b73e3c2ea52d98e3213c25cdc04317354b5e0548f1ea5ab02a4014410b814a48b470c810b24bd4b4e05180a908514b4620280d0a59f04a401452cd8e3a13c240bc71d1c29027e6fd809f046a0664392407d80fa205a965c58d077939562f58e551fb54a4e07192928b430c8c13742478b42091c21450ad816642b2961c06725854b260fb84f2a58f1c742f584f703a610aa962cddb04454b0e2b28380a58319bc240500f8a6e403a319c6330c5e1bfa95fc66b0dfe18cc24152bd8a860d8295dc6290c4e1bfa8fec69523f94ae634982f69da3038c76852b78a76161a885c59d221542a62ef86049d4f07b47534eed89ca13c2700c36d1c0207642154e0da15238341dd4ea79dda040a03dc26f01e617dc75386e480f301ec0008078a56b166c1ee52b38ac21bfa958d12b0b0d440e100825c9d4f3a9c12e437f88ca440c22e406180c20dfa957c5e11da54ab60f6832aa55707b43898f2306551cde2f086050e6e0942769c70b1da54a4e2f28f652526094209dc03902753f8610085190a223f82954d08b08494a9e5598ae306122c02952c5df245d4a8e3168290a543142428985d0a53f0df4845c38300c210a23cdcaaf21162b0a0e2c5990ba1070e0e281c30f3507263da87b10f3a1e8c0e482c4a53b1bec3798616a53738746cd8e12a533139472552978cae1b8a94acf5f1eca4a4e3f2878c828b15f42c08e62827f0514001813ea1ab1c4486a441d83961072946c34325194a4669883951a9d3d363498f4c92f3079c4bc52038cd6480a923c70b248d469634891a4a46b182c91a51d58cd6475227ac1f709e9201e2f288068a6b00c429a528f805e08328ebc5332271464633591d69f7319cc8c847ed82361fb27dacfb91f6945c615686d5056545be36c86d3056d45b68b6916f22e14a362ae8524a50b4a145e8528b9aa2310c1f88d30a04300d481052859796125450f43ef87de310a540ca81178d2b4e5728ad3148d446e02e911a9b530e241ca8da8a5073a9c205527b841249e6805864aa4e7075425c4c6987c231a25cdc0a907fe034a5b9cb7317353b563888ed50c0948469088b7ea48709ec5fb514d8e224534277523795c6394457d4bbb97762baa917cef124233b6c942509fa13e2bb27bed09d0a7200ec7be4f2da13a3cb41a552078dba114c37052058a5a37526cec52d0a6614e46ce46498c36192288cc04f2231433e38890cea3ff34c460483991a9d47b693d8ba4a347303c6b983991ac144160278075805e01d410740d5884203526c9cde9031d018e03191051b25408604b902097fb00e45fe51a18a66083a882c6fb0dee401632b92049daf3b5c5714ef3a4e64682771c7131dc63bca76bca4505fa2b426c9ced71b253d3618982f49b274414802865706260be41348d9315d6468c5774d938dee1bec03186db097e09b413484df1b261edc41987b90f5e1d8c3d885db1c9e3d328cacb0d092a27227a6ca4f16521c4c7a68b2b0c022c8456d867723293d365848b2115b61a2c7a683eb1cbd40160319004a34f07a45bf51a1a48648da569c2fd15a5441637b8eeea13f481c52850058df61bdc9084ed38ae2181a6c9d27323fe4a0a5eec197098a4412408c90f128e230c49f891d12b21984264881096ff1c4c1964b73971e123c50049238a72401248fc481144d155633082c2830f3b4c30140639dae018a072c2010455018e03185cd1e6609841368bdd0b2e1bf40728a2f234e023c51340e580c61734799826104da2f740c382690b2e03942aa85f9246a247c4918a051126121c8f689fc92471254244892323da2e4248fc5690b56176c5cc8b9b1402247c5b9870b223e1804418879d235209c424791e3171d0396031826104da2dfc047822b0b2e157c91785f901ca019c1d483f9084d2dfe0318f33030e09a48d080631e66061c1348b7e80c709b413085970ba648cc29d806304da061c1348d93213e023c2cb85d30a76427c8f9c543075d364e8f9859704da174c29d865504c248cc37b81fb09ee4a2c6c986d924f147ce2cb826d0ba614ec2a18261030e09a48f9808f2516427e8d08b7f96fe427c500528b82221bdc27a51f3845648bc03383a918262b8a8d0ca0523422e6a5bfc495092e2dfa84fc49113ed061e0c38ed78116482a5ddd1f3149d259e2038112830f061c2e6826104da2f7476b82690b2e16ac2ed909f17764a2c2b485550bf24a0c3db8833251a259c8f68bd6a51b1c4c300528b830e2eec944c08f1e7132260bf8c8897d3153c8274bbba13e09b476b82690b56176c94187b710662fa438a860517754a1e4ea849315fd2eee51c849317754a06389860124fb3b6c778520785fa2b728f9c2fd15b5427e1348ed724e6061c130826d0b2e16ac2ed870f24fa023c84f82f906561edc4198f390ad218045eb8d8b1e25469e51891f7163a2a5a84fc18704da195c2e691f2963b031c0648dea946347dc5184a2fa3ee05d48c88b1d145d39e65fb92071d552a5e0e881d90225061e13682610b2e174c919853b152e018e0f9808b1cf208ac0318187245a05340694a9784da3b5c13485ab0bb6)) (q (ReplayFast.packedGroup 6 0x11a46de8c7b19d616546cc4c4186820d0c1a28da518ce360c66f859581320f9401a85390b2a3114713478586820d0c1a287850a6e34f46208ccf1a5a026486f8595188b41b43df478588d20d041a283471a8a31146698d3301320f942ca823507121e141a54907920e238a61dc0bd1ee5241e1a1834719e211a467b49059d7e23fe36b865891e739ec46c48d1804e00540aa48b1806a327243ac6d90b15210e9b388d1097e210c43a82a511623df41a08cee91630d0445883891a1122c645883430682341461d853907ca4102458c34106860d1468383891a1d21d6013801502aa4d1c482484385f214840138015068a0d1c42182a521d222c41478667120e21d42458ac090eb065c09b834106860d1c47f9275011a21d40f088f3037e1d7c685873508da3df46bf4d0b88e21cd2421c8431efa342a421cd0b06860d141a3848b0712343c6888c3b1a2614e430d884321bd342e1a08343068e342c2348d04a6cf3afc468c8d1054e0d04677936707123df29b3c34319e13b2e25f8341068e22e449e894508c2078c0cb8f4b026e3e0a1f0c03b0a720f847658622a6c3162c1d2507385560c8204ec53921bd014e04e8052920741cc42247338a721cca479c0dd26c2240c9a088f2a6cb1484013850f002a055422b93639d6a196270bce1709694d8606d80e310ea49244815055805e14cc82a535f8b1a0f8c2dc48f78bc2177c47b934112754d762f085df12924d0447d42158aa608529adc6f90db94d662608f70a4930d0c1a29248a6af397c373882ea6ab036c0f781009faf07bc7eb84eea6a7178476a535183de3b5245fc4e325910a6e45f829b1191321e27484089907320c643534f8e9e2024277534da69a258c3888968a69b1c2c386895ea697097c46c429b92ca13144ae42779e8e0a6c13b48bf917e132c2688958917f230c26188bea69309ec157534786860d1c9a2c16b08f94d0e38c84f49bdf02f46f753418bee0d0c1a280f308594cfe0e9825ca67b17ac212533b97b23cac7af50d9a1b2366c0978e08a67316cc76a5187a30e0ada99bc5410ba54cd60b5818aa6671b3436186fea6634cc424b849113d14cc65ac849513c14cbe0b4932d85aa4cae2b0867320714ca6362906a82c32b6c0b08ac8a64f07942628bfa98b300d401d8c58a64b02c41ee51d18bd6446a7dac4dd1f6944be2cb85990dfd415e91691d0888714e482b41438b36110c2a0814325c21174326912e8c731bcc31c444388860ff42325195a32a2c2282fc50b20bd4c8e0998e12a6430f8c6a1531f815602b42d443d181da0f4282cc7750a0241628bad17513a5429638d90a4895313ac2548460a63b2de427540c1813203027ccc34306e646442924b83970e121c5c141ab8a56153c7cc41438c564b8208bc1ab022e050a1e8c3d108514c6e1fe902ca63317ac928482f83ca13142774601905e18028dcc673237141be83790a6a62f0db4974478383ea1e0a98ac69b05ed10c6028833f0e4e1c94218901ca37b159470e82229a0746f44c145a78166169c12147d38fa641823b4c5150a1a161a090c1210ed1327630d900e99070a6414f82a11905321e6438297053a340a643cc9d052a321a3aac15d0eaa46a2967c195060a0702913c5eb06f210aa123c23f01da091a74cce990cb147ae04c81b907d2030a897c3fd0bad3cd63dc87e50bbe037479a80dd0f721edc3a88833020242a405b85ab081d110e232912f08c106860d08443096d11e623c8384838f0b8c1484105807e4b3a07fc0ff038e0412893c15d0ec14456384819709964252881c0dd16b9420634b91ea86071a4c7434187830e3a020b0c30302c122660559226912f226444b8028a07f173c6c24edf8a5a0822741cd9107e2373a6c4c59b07b52e6628f85110bad2e3e6218edf1a6128ce20592b5082525ce28c85110b0d24867f48b2e8b9f147428785ce9093144c2858586903b080c88142a38612190415147a7812206323d0c5331c66475a3cec54f0ae91e560f481ed12e51d5e2c785bc8c930d5451346258a6e40fc324458b8a7618442e842c38c3610e20e4c5432059070e1fd8199808a03320b1d0810415058613986610d0a1c0c3208d890f2a212442a91150cfa1acc29381610f4e3a2416e81990f4217f42a4803904161dec3ba875b0e5604f424b857482c31904342870304e6362442a86b30d6a12fc33088490cfa149c2b48795222a00e409b81c903863a0c3ce82c32352449c0b1854f02ae05843d085db0bfa162c40e93150c4a388c1358a328c4b00e45008b9912422e3c98b86f51d3a3f442178b930c4a132c3b6875702794c5e2d58616a62b392c96492cd14054c4e0fb818a903b1344248813d103a15d20e1c273038536263cc87a31b114c4635986ed0c014c3e06d8f72a61b17d437f530b8b96185a984c55906f94c1627981cf089a4c12983c4db09e14c1625c86f309e113862708fb2a5e3069497852d5807a4b52981c22507514c0636a85d6a5ff1a5497084baa5fb138c0fdc1fb09e53a4e2a085ce879b1a5429283cd09750466800803902323a4a97dc1a70d3a0bca430c8610f760caa97cc3fd21194bde844867ca5eb17cc1bb842aa5c30d142a092e09c031bdc37a8e00a5e71bdc21252f1834200a2977c43b23aa3f9423e86f90cde07542ec852507a612f290dc3c72435497637e842a9ddb) (ReplayFast.packedGroup 6 0xd1c23e81d9085a075437c84bd02ae4d1c7f88037097e0cdc1a083df01be03849a683bd0832077c275800b12c6256c20b89488017077c1ef8345068e12f41388337068212544ac894712be065c1d985df18b2002c40887fb05e63fbc3b282f91f962422070c59511c5037e1a188e323be0d1c23e81d10dea13e401b88e305460d0c8ef86fd068a0d1c23e81d9085a075437c84bd02ae4d1c25f8337068210640ef80df12c6256c4a483b318b2002c3fb87f30fc620147b284ef11f61c549a540df82ae0d041a2849512b2251c1d98c59032e077c19b800b0fee1fec3f187611eca037447c826710fd002e0cb8e5f09461bb408f90111f5e1fbc06f80e10015106619b8341068a228c45488a111361c340f28417832e0ecc4178c59100a1fcc39a84a301be038408f872d20210a8e15183bda68e0d3644388c7092a230a162c2c50926125c4b142c5a68e228c24888a885470d0c1a3847d03a231ba0d6c09124e904860a882ac806f00dc457411d83aa062a04ec343068a0d1c6dd84691b4500de090811d054602744218797006e1064245834d0f921d7420b848f097e138c27284d7128a24f43818197035a115c1de4121882e0474151848b091e027421c8121058a02f4272846b115621c41858eef0e422362235c3df06820d148e9903e858b138c27282c5128910e618388f2882f047420b82a2883311b442183e50f2d06b634185210a1e3afc0d6863b0cb21ad4149885f02821ebc08d84a4882f121c3c242a38546238a08ec2a3023a254a162c30b0589047620b811d013a13943cc82c4882f047404e846d10861e5c1f283bf89c6250a0d6c343068e06b21dececb058b3a2c46c41ad992e11a464d411d854612fc1a28347058a04744a7894b03ca199c26f891912aa1a147448707060a3e943d1813710aa3afc31d86b4823b0b1404e8343068e1f84242811d108604840d68469053e0a746338457185906b614f829d18f6115c618412186820d1c09084691efa3172090c34106863df462b411d890a0d041a18345068e04740d98121035a3df41b2cd8708d235ea0d6c345068e06b42348ca5053e115c6de41ad86860d14650829f08ae3692090c1b3090a0d0c0908469035a115c64641ad88d20d041a181ad1b060a7c45841ad81320d0c01b83e5069a1efc3e287cb102a0ef427e85051a82386c1868642824312141a08343068e10e422b81211b5a35fc14f8f7c824306cc0d6848503ca11bc23881210e0e0c347be809906820d1c6cc80350d4a200c80787730a0a1f2c20b83be82430d041a381211b320a7c01a853724f2200a090c099066e00dc1f2834d0f7e1f2c1dc836508320484392443983660d1c648411d890a0d0c1a3846d01321e5c01b83e5069a1efc3e287cb0fd220541de84fd0a0a16442c98d6f03ca12fc234846b0872046c08e81bf192e1d7c22b876f1ad61c1c321479786820d0c1a387968fc30d041a18345068e256433384dd09be247449f8965060a11b442183e50f2f358c2348d5e858b1e1415188e3013a0a8c16287970fc10236046927490870d0c1a38c4f08d2314a3facf8325591e5e38a81e5097e25249249341110623ec06d879712d613a44a180bd1e911e5e7c987968fc30d0c1a288d912a61224454894903ea4bcc19a47b5817a4442162c2a3058a13a43cfc51d06820d0c1a2892b26c210323ccc30b12d51e5e3dc8f4a858b0a8c25f82c50f0b1484287851d0a2e23a2236c343068a0d1c6b484691ad90b164a181e5032e11b43c282c512a511b61d981e5032e1c5427788050fe6254c3ef846c8f0b4d2c47d446d894e128c376846908350b161d98f670bca038c3f08faf0fea11b425142a3897e0d0c1a2834723be11f49a3865b0df21bf40ab81d503b212f42168329058a1e7c3cc87b10f0a22a44ad8949118e077c0cb904b11f64d2c7a5896b09d213944a1896307660a8a3c2d3470f0a12544439347092a0d0c1a3847d03b20d148ef86fd085a226c0ea86f9097a228432d815706520b143cc87b10f3e07940cb904b09ea22323c2c59523be196c1a18347268e11f40ab8329058a1e643d8879f03b20d1437e842d03aa1be425e88a312b2251c46181df032e13d482588f88da3138c45c4595a3be1bd41a18347231a11f227ad08726950ca61a1834708fa07448ef86f5268e3fc44488913092a243c6378eef09c6139448888771166242c48a8f311ef64d2c47a42a390161ebc9ab409d86820d1c4218293013a4d1c46882a30dae1182151c5210a1e0d041a3865908c1027642182930a42143c482878510860a4c0138341002a0d1422b8155013a22ec24388c309c613940fb8c6f117223242e788c50c8231fa04ec8430f0a007428b82a306464d2c19482230a420a4c013828d06820d0c1a28347196233bc61b8cf319e233dc02b855307120274234916286530a4c00a802702aa04dc17c8521068a0d1c7248329051e46c42ca89550cce252c52081e1011621ea194c22517e10a8e1498015004e055409b82f9097e236438781e306521ed43dc87970ec60a8c62086d1090e13d447f895c8da30d141a38c0118822464333894a89eb0be425f86d109ea137c46189591883078c0cb81be920f1a0c38486b491ff0d141a3866706351e16421890712a6165629082930a1e23fc2908293004e0a3c17082d906820d141a387851882)))) (q (q (q (ReplayFast.packedGroup 6 0xb7616e855105bd0486090820511ae23c438487f7115a078c7a587b90f661d8c41587ef119a0ab415781370c76143c472836511aa1a140ca8c010d6606ec25f84d30b5602dc7c388dc8fef235c18588ac8fdf148c102851105264822300c5e10c011f8e32f876e8c031c1430047e18e3a46aa090c7e102423a2c4768889092a239a3f0c8cd0a46081428892088f8b081410082d1059e1efe37a86b783a20cd2300c6010d6d1e7e102820117e1154611785508f3307d46fe4121840a04823b2c8cd11aa0c04456475d86aa1042340c8330e9e08042ef8df70c0e165603585690455164e465859304c221ca2c9c5931196097c46b45938b2a232c3b2868103de1c542c98e4f1dd61d7446f4797840a08040ab82bb0f0b0b3c469468191960c8c340476584c623aa3aec7b710661ee43f28751097e177c88192ab254a3cd46fb910f0c0e0fcc03583630ad20eb449245958b2a239a15ec2db05760af471c472da5720c5a394c71726151b4606e8ea6868707b438983428d030be434088d70d7722b417e88d48d731c4c0f68f231e951a960f68b7e8b2b232c2ca820104061a9437b825d03a644d2352d1ab0b291a06102820305de0bc40eb86fb1039165646588dd04c6165233fc1ed2549165613085948b9f1c6426d869110a212d422686da8b2b147c28885d324ae3bb4475859518ea21cc05e88ac8b2b16cc478459381e617dc40e4591832e078461d452186ca0c7228ec26d0ba5145e2ef81f1245d143e26589068a0b133c72744fd840a05441594365834e0d9227ac657040a0aba251c20504060c4c5fb446d87823ea2235c5f104b910e635d86e70d7110b637c86f5061e3e24179441d85e60bbc20cc5a521ed105e5dc8a7709962ec21f2c54f0a5a15da1f0c7091e7a0c9a1dfc30915050ece60f83911b4d0e266288d71036a32621b2c20504061a7417b434d83ca133c05e80fc868f002c0ec80ed01e2063c082818a868b1c4c86943439e462dfa1a0c7bd1e56187a19bc6fb0dbd0ca60cb9098858b0c44137429b8d0219fc28342679a8e311a0d6c6f90dbd066e3948076823f07d406fc3111bf9033638c8ed8813b088c115408d8fca1ebc1d9841d1dfd009e0cd8ec2803b09ac2e8401585de0bc40e786f30669002e0138341002a0d0c1a28347001600748ef847d268e1bd437c81d109ee12d4162845b08ba0554149865705363df469a4023a36237f200ec01d004606b44954023868e002c1a0845d02a2116c290850f26c50076005808d003a253c72588d9004e0d0400a8345068e22ec22d845d02aa195c15582a912aa0c2c68e8d1f19da34941f08d22803b002c1a083470652007422d845d0cae4d9200ec00b1c9623641a18345003a123c24681e9126e25ac463811f077e1c24185896911063cc4195894323563cd437b8425129100760058e4b11b2009c00e8023002a0d0c1a288a91156221c245870f03c60c2c44a811f077e22944388f310656225c8d58f350dee109444d408d84ce1484287851d0a2e227424a89528017033406f892b066e002c046809c866f037c471826701be238c06683299146123c4b14267890e122445440cd8016099c7fd8023002a138c066426781be238c1a1826707be0f9489284e50b9e0ca4245896912d616cc1a68337071236ba194c26707ca13940058365016e12fc4998939116e16cc19488f287cb099c1ef800b004600541f2436584ce0f7c0058023002a0d941f2c0cd077f0d041a183bd811e0e9a1b2c0df11c6135c4ad848b12590ca60f187131f4d099e1df80df11c6002c245848f09c6099a151c30b2229099e013801d004600540668897011a249a06fc343068e11f40e891df0dea002c011834109f2037c89d83a681bf0b149a382a3112902760118015019500de074842c8017002c01b84671256037c005809d0a1e14741ef85d306820d0c1d2800b01be184404e40df81be00dc00584e908ce1e7a06fc037001624fc2438942806f002c06f81ad006d02761a08343068e0274194836507d60ef462e409d86860d1c1a6809d07ca31e42348c64806f002c01b826709160efa133c4e3124d00de0058267006d0ef62348c5686cb0d041a18345068e0d92194c3f107c60ca21a6c34106860d1c6cb84691b010cde1a08343072a466a133d1d301bd00de27283df006d037e13380de86530d0c1a2834718c611a46354267804e00740118341002a0d14247848b112a13942718897207e047e1a08343023d037e1a083431152123449b84e509c6037c08fc5850749037e4a1803786820d1481f400b91c64d1c00580370da20d3201bc34323be1bf41a2834708fa076421681d50df212f4194865b268e12fc01b80df058a13ac08f82a304ce4d3419b896312b625ac4b4935d0d061dc4405882e866f077c1a18345085a12544ac894712be25940cb85df0d0645cc3b780e30f6213d447c42a39262125449b426786860d041a283a50c22103208fc34106860d14451889b112a07941d2840d0ad216ac0708611114903862ef914c81bf4d1c013801d0046005406f84e3112d037e19484e303be0d0c8ef86fd068a0d1c23e81d9085a075437c84bd03a21bd44a1893d127625140cb87030d0631bc777894110f223dc06e9172806f13949a38027003a008c00a803709d2225a01bc4e9127e12544a1400b8686238c8ef86fd068a) (ReplayFast.packedGroup 6 0x15e2c985e103de1f4406d871111be0b1477b859301b617840f787d1058a1e341288e850b5a16bc38880570fce1d4c0818101009e21bc16e40578b26036c2f081ef0fa20b143c682511d0a16b42d787111dca443c19e80a100ae0b7c1c982dd17b244443a584c30d4e1dbc7cf86650cc6085216fc5930f1a3a1477280a1067a443c06d85e104a2153c2d685af03de1f44388851d071e130c35390371f3e1dc43eb865d10350b763d580bf05f2164c015906f20461a143a18771013e0b72162c5ad03de202c3a887e518da040c080802b1dca026470742bf915a21cc16f815d058a237c478870511aa1a140ca81e10b26036c2f0820504021a043d487670de23a240ab82bf0f090b7e0ae82c505be235c94c88e685bf07842c980db017e0be4191871316ba4ab418e80bd11be239c46e84e71e690b162c9815d05be17ec05f8249058a23c216fc8730aa21a8405f88cd061e0b7a2a8c15d0d42164c05f8293064221cc7bd88dd1dea239a0aec5cf02ba154447388ad0bca02fc17c84c51c9e235a2f2c8d506ca23922e7c87302ba239c475826b11be02fc17c8593115a235c0ca87151dd6393c79087a50f721ec426280bb0ea21f9473683290f79164613583168aa309ac47543299eca201c7af8ed1072240dc3ed87d70e821f3483084891c7505764758329017e0be42c980210026032c0ae8873115a237c0f08551236e139c46b840f07623d943f387bb06491546010815d0a3e0f642a8415d8042147c2e583d9234a164c43988ad11ba239406d815c8aa3008400980cb0b2621cc45688dd01b6173c472815d82ba1642194c8730aa209ac16fc0bf063a0d942c980db0a22147c47288ad11e2237c46b8683032e07847a585e50e120ca43d881570ede196c16f889711a515461358550918714ec2e848bd80ca39ba220c64d0882116a0d3c1a71e8922ee0788028917313a437148779f5621da45bc43b1fa2137c900451d83de39f21fdc47b1f7a19ac14640cf815201141fd80cf0a86166c28e41418002001c0a0408d898e177c04648b389ae13dc0e88fd08fa3133499c457b83ce01bc2bcce211da508563e8821489f715ec27d8578916300b4848455d8aba4aca082c22704b9002e0058104915f002c97f48ab80164b521e6c00b07991a5600586949153002c97748a580164b9a451c00b25e1051600581449143002c793489d8016364a44dc00b16391eb600587ac912f002c5184895801628ba03fc00b00fd22460059240911b002c88948878016447a441c00b1ffd09f6005827c90ff002c7ea487b801628d243cc00b1d4521de0058efc90e3002c7cb486b8016395a421c00b1d91179e00585e6903b002c43548118016398a401c00b1bd51fee0058de88bb3002c2ec4029801600a2292c00b0a491f8e473849111b51f1618a88f08f2b1e5449a892f090e24a23cac795092212144a8479592c2122c4a6476589a2434235dc1ed06591a2e03391bc8bdf1a446304551864202fa23cc56108f113d60789226838f04bc0e344db8d22473203ec16700f9134e0f88794838702a40e141c987f20722253c40701a10f46189924285b713748fe42bd8bde0f42126c00b0492164c608424ba1f61192117c1e517f503f60f780fc82bf132c8e2412184da23aa074c0e9085102fe456815f10e6092c0af822f040a080c0908bf711ae1aec0f18205040604845fb88d5032a3ccc46e85930a22147c13685d311d609343898ef111ca1ee434584c90f5e129c84a8f29017e383478d424b84d221cc0afc22f1d160b6c46b824b045e065c0f08121057a0576102820102ba234c8dc88e102be134a0aec15d09a74d0c44442db824208bc38c82db0aa2134c46988e502ba136c27a4551824208141018bf711a9134e46b81950b26092c0f080db09a50b6e46b824b03c208bc102820123720b6c15e81210e32239447084db02be13d6759888885b7048438c820504062fdc0ca930712350af62c980db0e6a1ec4956870f11d9093638c8f508497092c12682fd11ad0936102820302422fdc12586bb122d092e745822f845e0814101812117ee1d9427a8120845f239c45681e5040a080c0908bf711aa06542a8822f0496093215dc4e911b909361008cc084970814101812117ee23542c9824d04960aec469826911ae1c543fd42bb8b26092c13482050402235c77587b9039a055c167422f91ce22b40f28205040604845fb88d5032a15442c9822f0042004c43980cb057617ec3e282bd187202f446e85cb0f42340215ec593049a21cc06d82db0fc6234c15e871504d6235a3f1c205040246e4470826b11ae1c5477587b10fc623b23e2c5fb002600840658873115a04841008c33017a23742e587a119890aee2c9887301b6239c0f28205040604845fb88d5032a08bc3508249040223ac13787110f8a1e9446982bb10061cdc659853304e638b2401c7c511a6048438885930bc2036c102820317ee23543fdc2bd19d90aee2c980db040a08046198c3905763dca2a8c5510242164c134826b10e622b447388eb1d0a1784388878d1cda202c4168e81105e181425f88e50b561a447434551840a080c0908bf70aa2235a3fbc593049209ba3f7c5e10e223ddc74245518d763372287c55109a2143a2a8c8bd09862302287c4cb12ad134e84b832485bf1ec473687b901b607b430f82c10399)) (q (ReplayFast.packedGroup 6 0x1fc63748e768d0b1a14248848b16d91fbe647829719e91f8e1e484b68fb72c6457f8af7090e2bea3ebc4d1098629d23e8c1a3033e00a23c7c183030a1e3a3e7c0b107b51f1629d931a8f6b13cc27881d11ff91eae0b481da857709ec18782ba8f53121c24a8a248f4b10ec90d4797887613747c5478fa45a3c7a3c2c1f726691d9e126825c8ec704440ed474d8d260c4436f474395fa2bcc2d98b008b470f641eb85a309710b7e06e81ef0e9e20cc7d682de8e5318cc8aa46f18daa41ca35bc8bd07011a9e10086bd0d8e17147568524876b3f9c1da4687814e44ea342cb59090e2d52340c7750e5641c2332c197264d198e017904e8bcb121c56045af805e2eac73a85ae8b9f0fc449145bd872e110a2d7c02f20ed16561c7850e8af300347d84551807e024487445218f961fa483a451d8ab20e12287c46909461f3c80844e7807e0552252c57f0a49128e2348e3a893f2ed42628a7a893b09847ee4499809a066a238c99f098626621fdcb8509862e2a1dbc4c509a22f221dacb0709862c3a1b2c51b0a1a174a195c73f11610c9613680d0837701440dd42c7a18626ac17f89ac857710b491082d30de61ada10ac61325bd07062e185c90a4906fe0f382c70e9a04020ddc46902fe046c24c87f10e4e1fa482940fb81da03c443f405785220a3415390c4803b0fec0b7847c803721cc00d88cd115a006c00e80bf057606fc17c85230a22147c28c80570f724ab438788ee80af128c46a8195017e0c54192859300ae092413780bf05f2148c288851f0a3217ac07d88e90e2a1e9446e82150e5103ee38b80fb017a3cdc46e40fb8ea21d8c2c980db017e0be40e081bb01f612fc0e684f702f607dc444432583da078445a42bb803a23c20dfc0bf119a1f1446b401d90e60cac13582bb0036015c05f801d119a0c3c0df88e509b2164c06d85230a22147c100851911d623a42f090d10b2a14720dfc59301b602fc17c868311d622b446a85e103c2065c1928e47037e39b439a87970c3d06fe05f82f9040a1d7c0df4325817e0be410287ab0f461d8c0dfc855037e3a7c09b8324803b008400980cb0d42015c288851f097e392c28783c1003a103a195c6a1017e1fdc19583b5063a0d9428743b58fee0cac05f82f90a46144428f851911ae393c474432b8bf60aec1ef8057082a02fc17c84d911ae22b447281ed0e120cac15184cb0d061ee43d98f410f5e20ac780886d076d0c9631d82b285771a8402b925711ba0c9415d87f7173202fc28880210a3e004c38e8e150b0a0d846c2852107b50c96135859311d63dec45642bb91ae02fc17c88e703271334727401b90e622b414980bf076a09ac190801b062e1a4c38b851f0042015c1b28203040a4ae40eb84710db6064c05e82ba8327078414980bf076a09ac190801b062e1a4c38b851f0042015c1b28203040a4ae40eb84710db612fc0c982f9038239a43d9832511ad11c62f585cb013d11be6258299186d0ede1dd8df31c550ed64768205076a0a6467a43b5803621cc2c98249040a33fc14b8c9504de0a4c10280250402004c0aa8bf1017e0be447588d3115a1c2c13981e111aa17940af831111e10ca634184cb07c106be29b91188037080c10280bf00ae0a4c00d85110a4619640d786cb1d2217ac30b82158b0a1f8c476401b817e0a4c28885230cb21b5c28f90fd040a080c00d81af11d6085443988ad11ce0ca426788dc8653164c06d85e1040214742ca90d480370a4c28885230cb2006c0098fe100d6024c9a188eb11b60ca4440849110f90ca62c985e10a46144428f851901b60ca42bc88ee865307bc0f088c085bf1c4430342d780d6063210ac35504290b0606d851c857f16cc90842158042004c0658412835f1b5c7a78e4b039e1cb20aec1d309f1027e1ed842880af164c0ae82bf00ae21cc04f810383de036c38885e10fce1f7c3c78753100a20b474282510206040427790070c0e013c01583f30b1e149c1cd85bd103e209c6fd877f0e7e1d1c8538fcd00ee408c0ca9126813f057402b887311be0afc0f785930e221784772910f035e3d9c04f8ed5093a127c16b409f8b260b7c1da83b7067a036c10a8e810a3a4444883880500560144293854d0fe616f4717881f0d0e027c21884a4842b164c16f84c5093a127c10a81ef0b26036c1b187110b26178410282010652181c6ff8837105a196c237904b1cda055c16082508653149c2a6838f1c0e207c41388210e4e1d1c39590230aee0004243836a85bf0edc0f780db0e221784742933b0f1a39b44058751105a13bc4178103200e181c01585271ed50b5e1b185930bc2081410090630c0a3dbc41b865b08de412c0ab82c185820b5c240890c842b07bc2c980db0e2217845ec8f730e963dd42388e6d0ede09441608214835f21cc0ae805711be3b9415f85930e2217840d7878d106e3a1480386070a4e02841f383eb22210b7626787b4835f164c46f81ef01b61d4408081030e22202c2778ee5221e02641f4839105ba11c40e681af09aa1ff43e592cb206e1fba16ec0db0bc20b744168e6d1d0a094481b8df91c750b762f090070c0e4b2c6fc901c858b10ec23e40a1a06e1f2c6fa405790e60afc0f7815d0e22164c02b8e2901b6178430288370ea2040c015882d1cda1f9405f82f91e121f442c9832911bd015e46f805703de1c447a386811011) (ReplayFast.packedGroup 6 0x2042675c40908564c92634c1c10bd2159a18dc2e30635099e6a3826718d233aa68fcaf71a3e46644ea4d1f8916125c4e64c9399260a5c67d4d138a8244bc35e85d09a2314b47ae820a9a1f1ba46cd4d0ba4963426097812b03b5341e801862d0fdd0da61b4834a9a0b3a9495d4d01889228ca67fc88d25d133de4918d9487cb0f9429690aa97732ee45134cf3824e49c2678c6d3129533b6284906895ef2bdc4e3848f15fd33ae6a38c3e985700ec615495592aa2b8a66fcd7118e206cc6544cdd9a6e19e469d4cd3a13a30ac103424ba3b6092a4aec2b712ba0aca615c035007230aa1b4ce3106d1333e58689c9091e2c12662c50d0ba132ce970840a9963223421544ab896612ac2054ca58a860fe48144ca18a821b1c89785d2993b19b44504c97a2ea2cba635ca3f15860c1455746a78b9a1a9a1a3c1d3068d014e19d805291d707a464b410b8146042a46ac26d11d5225630588d4876f133c1db40578c5a015a082c5f70209110626f84408fc719cc44a47a58c6a31aa34cc6990f491d360d287e282db05b478744798e361d320e0cc9d038101960328478993b09b400d4c9b8112020c047801b00511fd60f087f4992f1784908410b802e042a13ed1f704f9318e6318aee992b4c846a84c91a18a39da512c26d003628925c1cb831711323620683dd09ba104a4a1cb51174e2e945388a091742077c4a14a31946208041674c89897a111c25d4c7f888634c2256c4eb095a11824ffc4bd0896202a4fdc2cf05aa081433648a1a3ee22824f8c4bd088e202a4edc9ff13e228044ed935913f50fb66a88d3107da3532177c28105dd31ee31988c098f3176423f4a258bce2892096c45d025a0dfa63ac4ab08c1210e2e38717108620447b44b1d8e2e080458e491d923a1bfa62ecac318ba2ac23cdcdc10f350c2618491e515e1316662c8aea98db0acc189829098d70b941454c6781620f5a415c82b0a49319629d85d698af315c4e24c6394a60c2c5994c6185fa421262ec30b147d31668e08b2c98af275c18589a692ab2c041858a4486130c241838a54864f1c3c193414d8df225520a3c14d028e00a2629ce650fb5313e3d5917917e11cb63968320988f457c9438fec988b48c462245e5957a179455c4c459e2a179a1f0c68307c11f5e5808ae3148a0a8c57c449f87f2423220bc4170fae127a401c1d5016a200a620c2f5033e20841784c3b85d60c720bbce4302ed30e626484c5174530de1d6923e9137226c54b4c339caa3f6c618c017070930a65cf8c29174927b6337856682df05bc4f6491b8cde246a1f7c3ef1a9930b62a190289853121c5d14c118e2e185c37d920680e300bc0384c018dea42ea5fdc31d064209ec17b4bef854e44025e4c7d1063925ae4b5889c97730d540984bb5808a0d540694bb18bb2200c5aa4bab86ea00a245ec10f11a222f423c41238ff600a4091818a973338fc22a840e970b115c4284b7b8a8a0d825b6cd29187a0fc468e4b5d944e48fc96191b896b32e8c7278b7a96ab155c33a49bb858e26ea58ec21f150508fe120823f0a264862583c635055d2a0e2e085c7102224ca53bc6c50b32175a53ac22326524892520ca1513ee26bc1518a0c946b48b44334a318cda0b4a517c66d1e4909160578244944b16a429249ed887e11f24d5c53b129d267e1aa8460933314ec2e9496b808606324b4c53d0d824ac248ac2f70d2e24524b2c53d257619624b1c2e11c7a168c2d449618a764adc95086cf0d8a4ac24afc04322d1257613d831c92b74c8c70e49598ab24b024abc6ff124b391449249558b5222923c9c14b005109e66778d3b04f21e4c8084953981225461cb8d30929b1be44a6494fa25e1742174c5a505d125362d4866c8d3b1a748be494b8a82417c2e849498b9a17143364947a5763f3a394c51f0a22174223bc4770e5125162ae83830cd6210a4a1c13924d50ba6174824092830bdc18e493f878a10a249ec5cb01a124ee4869329070124e628492c4926f3ab496249358b821c5c2e386c5126719b437f49318e4239ca497c00d121924b683d91fa92573df462d401d9c7a0072494c1350051249e2cc89258d2e149248ecf690cde149248dc3730acd24662a190b4922f07ac4b849158d361492489c4e9082124466148bee921f19e4624490d8aba0e02485cc091a9e0e4c69f4909862e0c843678821257119b6338866d0a49241634a88a3097523fe33089ec91f719d437f48f98b3a149247bc3550ba923d636c832091e71bfc17b8f610ce923c617380af21c923be36286cf0dfd23ae03191f891d3301c1cb8d1c91cf0e5468e48e58bae1a3429248e388524b0c60948e19a5619e469348dfa25e4ccc2eb48dd9912301a46dcf61059644bc292417782ee076a46cc651056d209e4138d7691af1b1c95d48d59d4a221a469c12700512346087810703b5233602c91b29197204436d48c9889a11f23acc7592001231e1909183056523169988ac08973228c25c48c18d2a12d23f8c7f1205d22d681d820691630b542ab85869113323c440c4591aa50026234849b0f961fa496580090869030601a8e1f018121f62ec847c90e716748df40c1806a0302437c61b20191a163428ac08fab16343ea486d816202b470c482b9cb60f72413c2a1193120867b0828c903f1ac42dd481b9a9a34843588d5090171a5425d47f79b36))) (q (q (ReplayFast.packedGroup 6 0x364c0eb8f5c8f9f150c83385d500362f443e74f6985f62ac27b3c5d5235a1f3e4138f5e815b1f3c0568d889ecb1d9c1374f63844e499a7afcac1137e125455e4f5d9b3209ba59ecf5d24ce110c62d8b3d198d3d762218d909ea3499c5604be3952613245f14f4d9e9a0a426f7c4cf1bdd358e6b18d529e9f07bc8e74de39bc634927a4c4cf09822a327a2c92705e93d060b488978cda225a79ec803059d3ca61138fb89e4f23845604f258afe087c1154f238752362e823822a9adf34241444bcf9b1611ea5e2cbc5179d2d8e1b9847a966f278c5a48b3711d62d8a63dcd6f1ead2dbe64c8c0f02fe2dba4eec5df0bc227725dfc3931b4d2dbe4138b6e86df0dbc2f9842496c3145463d4a6194c22d825b7cc0f1aee2efc6604a618982133c5304b4b8852109c2f98382967318dc0998f1a93cf2dbc5a589e711d62ce2790cdcd0cf237223d2c7a5245224da78dc8bb1e2b22342144f0f9d9a111c3da4ecd88f611f437a918c985f00e401a8c2e97a31c64408926c87133b341c44bbf8a6e3fda5c4ce13144d267696186e518290bfe4ce8b8917a219fc5df42c7858e0bfa53ec1b914f9092e679824a9e130f7c3994163806a058a77fc011204d3bf645d842a9df7228c25e4ef78e6635826dfcdbf0922124c510493f805222ec49f4ef18ac23de276dcf2f1ac13b5600d907d11552f9622d8e7108890b1e163849714cd2f3e5e784c917c918d631a82f49da310841d34ecd836e06e46174ecb8d7a1b1c9584e71a4b61192642d263053a0a546424beb9ce22faa48dc91b12393b262718464984314547fa92be982b3c14709904696ef12345e14b45872a0e6c60a4a7b9b220e5c61049b1892e122c4d84a65968a2ddc5328a7a96ef0c341808b769d872fcc6cf8ec294d3379c71e845c8c4b1abc31249db9ca229a424a89da9b1b363437f48bb81da22ea762d00b09fd017e02f842a9d87082c22187731ace32fc9278c0c9b1f110c6c74ebf885603b46c443378dee0cda648cc911b3506b637a81ac9c3f387c23f4d8d9d5a17e25a6c55726650cfe05a85d886730ce419f8d8c82c7153c0b14b3b90221b7a4f4cb4d167627a44758b709b3f14e429b852d1b3d246e37d891a9c6738cc5bf4eb182d611fc752c6f51c3d3a8e205842114653a4605e80fe9c673b6c3014e1f8df21bf448e47cf8b361f3a5c5c55d0a49209e5c58826897b1a5425e4dd5953e201c5734bcd931202f452746158c2a08aa5e0cbcd09162f024a9c8110db91f5e3368f0c8c2b38cc30a8e730fad1a7618e82a50d391f5e71985850c2209b40c689531c6606341358ea30fae0c8418b86930c2209b47bf864b09d238d26c9cf631b251f5e71985850c2209b40c687d712a7387c74847d79c6609ac2c2857d0fae184420984bf12a648da3ebc18d0c2209b405b80d1202e3754433838101520e343258409117213743eb45b58b6a1dda751d20b1c653a7e093889e8ccf1a742d3866698a33144568cd0315e50c961ef832485ff2b8c56882ff160130c615e8c309c6708ac3088e329817302c1cb8d3a9c6738cc2c2832525163a464a98af29c671f8471940f5803203d468445a5a32e35743578d5485db0bb42d24b07960e389a717c58f1c5d34ce14f8d3a84f309e4699480383b2200a056c0ad03b53a261b98927123939f613185a69ceb290c05e898092db07bc0f2896c9ce3132c5f14e6f9e5a34c2731cf2d1a69397e7968d1c9caf18441154e478db23bea719ce33045538e65c48b87092a27e2719c585188d31b663682b69c63193432985249c5f14cc719820e97f3302c1508bf89c5b4a2c73889f49c5333bc14c8d3a9c4f0abc83282b69c3f0f7c70f4e218ca210f42304e1f93ea4b5c9454e1b878610a2707d08b261138366a88d4d1bdb0fcc6214c959a8635441f38d4c94df37b410549f5992a34c24ddce77059d0b1e16389bb140e0bf44fa4a6794ce29ba6c1c0191b0537fe6048df982fe323a6fac6d30ba937ce38c85d48d3f1c6436c84f08b4b169434f4da3a586368a6f5cd09051937a627286e29bb7110c68e4d479a8e33d238fc1f50e3e0cd26eac5eb04da4b4c4334dc19b4e11a46e14dbd8b1e1e826ddc1d31d6136be1528a36847708ec12e4dada25614926d2c66d05a9368e7dc837d2246158416a4d99a16647bc12e406585a201941674d958bee03cc12e4d939eae14925d1d1ed1745192e06884570c96219a5cccb9908191efe23d87bf08f9361e37f855d0ce9360e00b81a91bb535fe33682d09af7112c2054d6f83ae09726b6c47511a135ae34991469ad33424148435786ae0324024464b81521022322c0a7152d13fe32584ff0c8911b626e846c8f27054c3c9490f921e312a6b1c29f1a41357e1aa8f7e90d3041c4344d478532354a662c88d01d1039e07391c8973b04bc17a47f78fee169c86243ef87de34c25bac88d084929be5378b75060a2e725f4c7511bed2e5628d8cc4971b3b1436f4b8b853e49a259ec03517d129a65c68b3d172a3dc45ba4a5b949e065456d483f8a6e37523ffc7ff107d295e2f085df14ad0efe1df8b4914b60c2c5b2481d9a1220721dfc3bf17160c3453443bf860e0efa6a2c4e3082529be5338a6e9a831b1c35e89329a7b0f1437249fd93fa121c502494d8dfa2532696c5091d99349e1478ea5113d348e23a83a4994332842ea491b9236) (ReplayFast.packedGroup 6 0x201c4f24c5da0622bc2627cae51c9e2c2261cc497139118be23985610c5e19d2602c6f70df61b72375c6eb0cf92fc62998ef923ad2f862ae838295ab0264965487b9706320c43d496b8402019c014487b97ee3da23fdc0bf1e891046897841085fb2b9c52482fd15a9104636786c511de096c6c641f3854e24520d7c389104e28fa045cbf11e1a1bd43188c4f066901f678b808b021a022c0f98411017e25ac054818d029e05440c787fb02ca36ec03e887b1d2e39940d7826d04d230141c383af074e160c2bf83851e364b4c1b286fb238e0bd47df879b17c13016134808b031a053c20880bf03e6063c3fd8dbb00fa21ec73281af14fe301476b8d6b12a930160f98e65082201f40d78a7f04c205e46028227198235842d78c0e980b06340a8822b044614548ad8be19ac237747be4b8386123172183ca45060e2b8a53fd1ff20260e323fdc0c701921fea208c08b021a09a45f0815106424d0c0f98e65029e0be404581af04da104403e8dbb1d2e21ec3968e3d11a637ac6f3845b018e02a41b284bf075e15a413089f504da2e0c53f441197c2054404581f304da041c130807d1d2e21ec208872c97ab309414c8c04979719346584b879eba1cba208cfd522b50f2626e83c908212d664ae83208117022c7ef4b3f84d20c82567c4b50d8a45ea538ced714e112c62588c6694e32d645388c39174129fe53f8bcb170e2f5459f4301959e0c045214fe189d62f927a4c6f50df243747b64ec19e0a09746ca92389a271be43798d1297cf1fec43f818a92733b0419041af811606ba27ecf85228619bc74e41af83e6063c0b4817909fa1e9c1308be7044e04dc07b8cb9111206bc60444fd9fbe01140f9818f02d207547a4826904c213f43fd80c72252382c49c822a89fb080c10280bf09fa1cb27efc1f3152e063a7eac5150a1a161c04e4fa59e0a08aa5b8c5291f492d3e5a78e5116e13dd65908f7516113f2e2ea906716753ec664182f31ed13d362ea836521663d32557c543216514165778a53161a141459548fb955e23ea41fc20f234220fa7d2c6790c852c165828b0d09162bca7a4c45917c3022c0c6479582d61e54542874d0ff52f4e5938fa4975f35c414e8ca891f747e495088fa950b105c2618baf09162f6c5428bd297ab17847714ba997aa12442438ba897ab2f5487184c524752f565d9848517a92ea653984c5175113262648be094031324590491789da3d2454044d389a6245a4cbc4d31402079c4cb413583b204d445d47f79cee1fdc6cd4a0189a6245c50048ff8cbe23fa5c1ce4f17053ebe5278b2d060a2b6a21fc01f087e31e27d6d0f320e100767de801c956f1a7c73d8320955f419c1b291ef0cea23ba0b0c16116552a3e1b68b7487f72a3c59643b787f613341db491783de245a530caaf14c22af2557cab7156a2a6c55d8f71155d2e5e8978b8a972713a42324a9589d21f3a071c0db01c62612544c671261928be9358b20935b445c4d649a59d2e36ec05a49a389ba3eca4d0ca2f0fad06fe06e81be81fb037407e44c79726131c5c343b787f613045cb43b5876e0ed453f8a95098e2a221a6c34d0396484a4cdc9b51fd626e2238c471134226944cd4471934611c24d2c4c713493eae9338d631581268e26684c1134528be46d8a2e8a3b14741d34a919f063d846ef433f867e11f2536ca8b152129ae53684c114d53d9e1138f669eb715fc7184ed58a5a3d6c2bb48139d4a204a5e2cfdf104d2d8e8218ed4876f0edc5e2423b8cde2d8a075c0eb0475041618890a481e703cc08248d3840a234a47cc20311f10486090801a92c70b8c4b142df8bbe0b7a4a2c6f5128927fe34a89fe98a7314c62348e3870e238a0a6c6fd029927c634a89f095071c5c54149698d9625a246dc20511b522be2a088ae927b09b449e48fb972a071439188fa9f4f358c72f4fa5965a2c842658a4e9f3f326c1d34a938f9e0d545494be78456411c1d64a998a761292549c7cf07be0e1c6b18e6e951b12544d344c397ce2a4c54c84c315193e5e41390e91bbd3e4e3cd8ddf1cbd3e0e7c188269f131bdc7fc433f83aa076419f48b5806a22d27c3c33708f21c6c44f4f7fa2a207647f14d99958628fc2688abc97d7003c8764be797d613442628be699bf166c4614b9d851a2e7414543898712337a5e6c59d04a92b86180830d15c122de7be8d308f9f1f3c91185d5116e006c8338d990e363dfc53ec38718fd22de2ea8eed01a236645e688b70a86113c2e992e30b3634846218d431a9a29f46a54e759c2645b245bc5d5179a06b43e78293070e03446c78ddb125645b48ca88b71f0d2f366cc8455097e1f3c14980d1070e24ac8ca8e751ca22f327c3cbcd037213045264f758992293a7aec59d1cf23d0a6ccc2b70f9f17547ba87991eba3dd404887cf06ca17546cc915b1d2e3aac7b48d209b333dd40488dbb1b313dd62ea8eed1ebe3d762ea8f750f323d727bac7cf06ca17547ba8f5c9f07456c6ef4f7f8a86115459d4f7584be37f46ef81cf21c243a4754800f1fb53d763e783650baa377c870812722b615447ba853b21663d7475486f503aa45441374d9984de085c115853b1b311f3e3d387ce9ef316747a191c91bd639e24b6c1eb12d93dde146828b025e3aa27b3c225075d1f3e3e78f669eeb08ac7b5c21704dd3d7685991ef20ce0d9400d828f11b6)) (q (ReplayFast.packedGroup 6 0x16644724a5383a607640c5413b80fa43a2036c00700da04ea528c01f001e08dc3b348039006253416a4a4f8d163c12526c3971ef9292e02e839f01251a062a183f90ba50e4e296913707261a02524c52d0d024612523c86922ad291625384070db23e323c3c6d90ec710042ea4757836a02123a2c4011859042608487628187025c3c387451046429c06183050ead290e01e918110ce028c70c8da0947f24745f04a3d8e2e185a4d3d1d912ef10fc5d549178052087414849138dea4d6a456c6c90d7e4aec6d648398e1e19f2403c04f10a51ef62998a6e8f6f086c12e474b843209ba386c26f0d770964115464190f209ba302c035207a44e22f6cac1137e2afc5598a9b065a25f22d0cec70455167e2ef85e1168115ee16582228613105c73142bf922e2a020c9cb8311c1058e38b853d0d7a170430588d71b59057671e8f8b1f910366593815c811b08a40c64085857e269c03e8977011a0c24521808514a21c4c75380d903da2dfc3dc87510f7a03fc6048091045208945228d4f197215bc0b14085857e269c03e89770612290c0f68193149e02143a787b71c99021604680848613294c15f89a71cf6293c2488487148a3e845254193857e474c4d3408d857e269c035818d057e269c0a88a3f00fa023452781f72686295489a8c6f148e034452885d5032616cc52986411aba115c42b408d811a292c2438a5285bf115c7254193857e269c0a88a3f011a292c22c845514a6121c52793431c962954190914b1485023615f89a700d606342bd8a45057e269c16f8a5102d63af4035808d115a054451f8e651e761614523819314aa1c5c421861685bf294c2bd8a45057e269c0358e650e160afc4d3816b00fa25dc0e981f503ee290c5278e510d4a1ee43db87510fca0b7c3048a4885bf20cc15f89a700fa25dc8878bd921520d8c1f9830905bd15ee529857b0922293a2bdc2bf134e01ac89944c1844e1852042c26d12ee098c04242bf857e3062196c0db0bc215ea15fc2bf1496123c52942bf94a60afc528871d06590afe73d82bf14850cb624b8a451dde25dc0f3808d02ba292473d8a430e1e0cb43dc87e5057e29442608363100e098c51e44c1892e291473d8a43057e2944387808d02ba2924368806b0b0a0eb215fc08d092e29140ae8a4909820afc523415d86da38040ae842a857f07a42ef82bf0b4229547c78976898339ec52191a703d21c2c24b8a4523564bf42718e0112ee3cd452442bf8bbe0afa042c085147902360468a4514a6130424b89a68983294c0468a450922293c26091d314a11306529808d148a176c37e8ed3106e1f942f689770c0a269c2cf848b0982443a302c5ed12ee294c2ed808d148a3b4c41b875100de079c2bd8df701b63f7a2f6ca53011a29142b885db00fa269c1348a4303d20d12260ca4b06c63eea046c08d0dee13047398a4e8983294c046870d149201f44bb80dd03de1d2c26081008b4303740f38604811b17b452889a71832168452486f70bb646ac7778a4712ee079c06e808d14aa4a645218605a34e48443dc87510fca45ac080408d934e30642d08a490dee46ac5238a530bda294438585db0b66181441b8839011a1eec52691a7122517b652989a71832168452486f704da17b44bb8a3d23563bb49668e7b148e295426b8a430e06293490786ba922749bc521470d882a1684527870d14a5168637b85a11dde25da2d0c5eb0bee03dc2d08912964f0db47d249139cf6290a386c4950b3f292437e89a723ce293c2488a451f46121c52544c183de02dc06e8495134e1c3437d86f70bb61bf4456848714963a747dd919108760d8c526841f1f861f7c2608b27105a291c1aa8ee91226167c946474b81ba176c37e874b0fbe107c24a8363090e269c7dd8a4a9227176c48985ab0b9618145284fdf947a17dc5244fa58dee1bf48c7430986aa291a0c9c6a103ea07dc1848a430326293a7b8c59b266d348e691845a8a3b14741d74f4580fa3bbc8b648758a3e21d405f42358b1e08d2762d0ff08d643f2703c5370a7234ea4b9c53704121de440a86472012186c68a48a59d8a2032241c973109214ec95b88a5090534d63998d349167404c7d244f789ae10ec45984f70df246ba5c6c0811d2d214e0178852950f13a423c405fa08e017c11142b5971a0ad24efc9df12a912362468a86826b075c09a4db186ee204a613c9a71833293c24a8a5293cf279c1c7839b1831209635584ff104a381a59bd27714f12a2e1ad804893d32a2c58649e79b620e44613486980fa21a20f5c07d04da07ac59b89e90982279a31cc6f50c7136363868d8c8f532eec75c84c10f513c5e4d7830b13ed36363888b2e9ad73aac97d84ea9ac317849174cc18ba6166c6624b819b3e468c7968b80987313ac1da8d70981b303c1cd8d7297c74a8439787fa86030dd41804b81997e44146064b4f8d9e1b142e2891c966b4a842a187290e5e245256dc2a316452a3653c8b8117660a8c5de49db8c5e11820f5c26d03d62d3a282c07d13b61412545cc3915e5277e631849718ad07ae03e826d13d239444ef8b3503d64d4a4edd1951516276c2678a8c95172a9c5888b211eea3dc456d4a7394f229cc24789ae94db47a45764917922e2f8a264ca6d15161322633c4cf1ee90c062ec924485f70bec1808f689403133c50042ed9ec20bb437f49d993b2) (ReplayFast.packedGroup 6 0x171c2e087170c2209b400d860d123645b22d0c8ab0c29141686d80a7081513be0428f7518ce3972266cc43036a323a264ce1d11b63ee2030cf051b2a01847604477832e2b6221fcec705a105c60b882ce8823133439942fd8b4a34ac69286ab1a5109d634482751f35058e2a081631d950ac637b86fd0c1626aa11dc25304550496092815483d7023c15881eb011e01f43718913117237a411d8411089624b417e916c882301f48b68c8315821b8c25f8913180a01f41368387262e09a47798abd248e13bc40287df1bb63da46b581d509020d8c1308abd00fa10fa11dcde9017e244c37181eb00fa0d6422a844719062b048b6847b08fe08ec1ce81d512a62044470871b1f6107ae20883bd1bd201f48b683bd12261b8c60281eb011e01f498b8477089624b417e4477803a0d8c37184bf1bd201f42308e3d1b361a4c08286dd1de61c044138fb9042e2b0455e84ef100a1f7c21fc49513b110461de8de9017e244c371808f06b6111c2828e1318f211fc21f82890346191475442b1820e0ac21fac71b1b590ef60838337811e0ac678180d483d70d540f588b881ab00dc07280d5017e023c1368f3923e6419c7e585d321662f4438d859b1eae3b7470088e105610bf654b847e81cb0354047826d0d8a1b3c07282611e7247cc1d68365172e0bf43398d8a85fb023c06a8f3923e60394136836505fa16841d6410783d60d54136810706ca150c2e9851f05fa0d6c8b486cf01aa023c1158411117a0eb20f5c0d524fd041e06a8037011e041c79c81ea820f043c6fe8037020e035419b80bf011e09b437982611fba0ef41fa836508ee0ebc1d6835b0d16451c09d447784c23f7423b80e925a636248628b9b056e209c5608f6911c111de0478ec707590fd606a9288877b035472642b1857e34920f5c0bf011e09b48f98fca827734246b48917059248b206ac53b006e035438d86cf017e04ec1aa85c503d6102c2bf8a99044e09842d38465011e2a5c05f8da51e063aa45e28355070e0ac47b48dda856301f41aa8153077907ae09d80c9011e035436780bf0b8a0d5429d803700fa3c4c22d82b10ab207ac54c43bd88b60ac40f5d1dd24c104ee06a86cf0e321c6c37986f50a7600dc2d5826d06ca394c85981eb02760e74232845b12be12ec6b68be4827716ac01b80d50dea1bcc38d86cf0e3209b41b28e530a7642cc05f82fd03d602dc0478569074e0d241ad914704c204ec25d921d114504ee1de8fbd02750ef603e826d17ae04c43018ef3106e1f741fa87a9099107ae0478f03152e089c13084bb1d520b5409dce2703d5035629d8037011e09b4777822701aa0d944cc8e532166147c2cc8fcb08ee44bc7818a9704d212ec1de839d06b61e1c19f845f11f60b3c152813a8f0f2a5c781826d23de42cc1b2844f0f0e26ec47d47879f7205bc6368908877b0ef4291c45b08e62f92264c4c91402295c9408a6a8a0b01f48b644778a7609b406a91ef133244bc01b851f1f960d9417e8e5320ce141423b808f074e391c4af88bc88ef043c083835b22d227c423b88d08a0b09b406a8999006e4b8c777807d04d214ec130851f1f960be41b282fd08be24b4189850481ab023c78980d5019221ec2e283550a7600dc03e855908b60ac429280630c650356047887b044e148c2e283550a7600dc781840b1e26116c2ac91dd1022149436f863301aa018c13282570e5903561aa8037011e09b4789845b01aa1e1a43dc0bf0026089c2918355006e023c03e8f1308b60ac403187878c5e23ba291c355006e023c3c382050a4646e443d81d5152e0ffc26d8be490f7081416747878b8a14ec047889b1b490ac690f8b92806f0ac4113803685fb09b466042b184da49fc9338786806f13a4047826d056200dc2ce8999075900de15886d9006e023c75481d5248a02fc0cf81a300520d6c1de403785fa0ac41368c190db202fc44384e91ca600dc2b484e5097e16ac03e82691de6038443d41eb978a07aa43dc08f070e0e9c22a8b6e85fb0ac404783ac81c32eec84f80e105f90ac627284df09d21b643668dad056221ec0a98455011e09b460c83af0db21b34136853b21663d1405f83751f7224bc713487b88aa02fc2d5808f00fa09b45f585791b123064115853b04c2331428e8fb91f0607aa158c4e90db21b346d684df1c9a0e74230853b011e09b41c390b323de3a9c158887b16dd3a9e73b847326653936047822a9c03499c75c4dad83f20cd260ccb9509d20d925ecc38901091a062cd868096ff00d41f2478788aa1e1c15b8b41904e2b02546c4471a9929be1568459055d1d8e3b181fa925f1f44754490f8a4a21e4075409f96821c74136801b013e171c2e086c30c1a247204fcb410e3a13e40e9826d003641ac04f854306c2111c2298a6f1e1e239400692ed1219027e136809f15a239ec26b8a8d0e3a027c835907904da129c5a084f903a6006c487844925c23b344ce92ed22861852487c26d15a21844487409f96822dfc26b906b0e3a13e40e991d3125e183404f492fa0d61c7427c81d30c2209b400d85d711ca166c9768bab06c224bc7874baba386450c8ff409f8c2209b42858543238647fc8a18da1013d2dfe5a0826d0036171c2e086c31d4a08525a0d1d31a3d2c9e3ed93431a3d2a0675f90c694df166c1fc8e3f06c2175c00792dd08bd2956752847a91cb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24cc410483f841a20fa2fac5f504dd1ede4c88b4716b6440c5a945f58bea1eda246c48d137129d61b7903926790fc661a83f1199529ae7e8843b24e5292e136801b1c6a211c718410f84464b140879016932b34742de8c06924b13440f28f471cd64b3a488caf525262a8244cc9d50ae2274a43acac11566122c55c40f59a4e007c07a47c5810a318462e46558df22492327c1e103c627e403e89948c03193c32a85248247226409145899b7e2e8a0c3c4530b0a1164966818720560e860c68c46830f114c308840f259a11342c2845904da006c29f8c470fb63ac49a283c307420632074d0471c263b1a070c6d30c22175420380e109c613741ef845708a61b4c3088229031a16ac29e8569097e1cbc95085d10b1233c42c38293070e03a44888cd312461dcc6668dfb012e31f4810823305b2061c7d78b29164218045964187830e325a074c9d113a6061c4b740e18452292c43a8f0309c6027436986110f8a14f42b48453097e4a842e891f904d203a46788849070e03840f9c1f30639038603e8ef30b562f8c0708dda94971b4c81a41019e5604024cbc003132d28066d88b4a93e3132482349d984ca1e1a183c30715651b9e02390e886f317ac1bc933c8d671b9c35949bb8102021c3e843e5805e0e6c1f249b5966e3fcc85089b4935b14cc7fb4979856a127a089c11312f226b24d5c1e91ac10d4e29c803b04161dec3e38352932f414480d497184ba365488d4963854a45e24afc01d1921109e45d842692a73a9463c493da28204f2412c3eb1c5514be2978824925f078c84346eb8bc20942373c6e70dd500062a6891b1a2220640009160923715341c785768dc31494408912f0dc1243e20180d091f731cc47d83f308a6372247dcc7307e6374447d8cab08aa372247dc3f311f6235629788d491f737242238dc491ab20343f6c779102a1dec01c82a10c361fb487748bd8daa23ea44dc0bf125d2106010890e8c1714ec8f945318a66182a01bc6d3006d14ae298935e871714ac1c5479f8f3e3d02045c1f501151ed60478f1283770e440dd45f18082292a260c22909810c0e188830285df067c17744d3932e13b426940eb8be203aa04ec26d013907c60f884ed1de601f47a746dd8d36258a34ec1d719d5136e34e8320894b02fc6c9449d840a2ce2232d04718410de62ac8e0e857302fc4a942658a823502129c26d013a38145fb85d08483248c61f42039b463ef20fcc583094907ae38587051779044e0ef81e103c625c2059cf37016504462e692b08167138c2ce88c309e21bcc0598fb304763c62059c4e30e5e13c4379859d118647cc73d91350a8647fc4aa809d127a15045ca81cf040611947388be51d6e1ed420585a701664ad41bc879306420bcc14682b9042e3b0a04ec09d25fa4b6c04ec09d01cf023c03e8c46815f351c737409d8b3a039c08883df117a03dc04e829303d602bc28485430a7617341d791ff022625545c090b104a6210400b9349044502be101859d0e5e07ac1308f5d013a3d0c141852511aa04442d380e904863f742748a9700fa02bc26d83df0a0a2ee475e8c4683d71674122809d00fa09841218f43237e005c7f788c30e5e4a848f9822b04463874513409d84c2044404e81eb0b9a2cfa0f5cfdd152e0274088859d237e3d0c39785a70db2090c00b8fdd14621b74205835512c10276130859d03f2090c00b81eb11864a8404e41eb8b3a090c00f80171e8607e445e8f5d051a378411581eb0ed107e6088820303f2173444d859d040609841218f431eba005c00f891b1b4907e645e859d11861cbc8f9826100fa090c5f588271189044e13281f91fba044a088c49d0406090403f8110848316741308240822322f424e836520ce17540848111021a08a40478c2d00fa098411285a712be470c5d5903908ea03a47dc80631ef21b6422d449d80fa16744cc90b323e6150c8ff849d04c2169c4afcb8f174524f6885928292373784292821f0519245e7ea828c8dbb1a4c36786dc917b22f404790ff0a8201f42ce8203216609543978f330da61af436388fb11f2157465882610406090c7d98505089a242652a8a2691f7235c31682571eb922f687f85410b3a080c45e858b0d7a1b1c89585250c5a09847ae48bd917a150439790b311ae22e245ed0ff0a821cbc8598257170e18b445cc6a7045522ae8da8e8a9147150c3408cc490f71734408891c8bf3165c2fc48378df21bd42e290048fbf11fc23e85610701127e2a1849e8f5300bc01c8bfe8be70e6c60d45198a5a14e46c8436f8be610941b783770852074c07687a90a3221ac51347dd856e051e0a38fc68fab40a402088bf01251ea62f980e908521b940e98c6f1cf609ba3c3c5410ba11a261599187205d0f3672d83cc8143126c1f380a08c170fac04c91d70faa16341f5860509962fc22e0c53b246a161c5a68cec856b1844136801b0b961c5c2e085c70c161a241b09029001a098c30682b50d8624cc36186dda44a08aa15ac5cb0c16171c344836104c61834008800d205238fc49e87170c2208ac58e922514ea1af415a81ae8d131a2436c86dd09ca1b0c369860b0b8e170438b826d003618348a9891d144d1b7634486d90da618447d5405f9d5a017a344c93d07de1ccc698464589de3532305c60b04c618343228b1d208d191630890488c17184411580911dda) (ReplayFast.packedGroup 6 0x140c40a903287ef116c3198be48787131c74c43a1944e48fc7fa891e870305c47e2890508890df621581d9090106260c4849716ed0626510848b143101a603483a10b0a27a4034858503110de62478b9e83131f8462341458a66203435585b480d31304308826d003601a40a28717011a115422c86da80d3130411485850b0201a471f818c80d313041af8069045216042be85850c2209b40c48381002e0de40658b9903190de62be858500d206241be9191098208a4905826b07ee160432c85850c220c846d18f8310362b0a0c4c4c10452482c2c2858104d6474c2be81890d0a0de41fb83c1150a063422c85a8831309b400d881309ea0af41e1887f03124bb2034c2290bce074403445e7831a13042c2844f02a2011c22a85811c7e09ac8e9818f0f2a0ecc95383211a4901a60c684c10b0a05442c0826b23a6113c9a2868508b2115471f822704da006c0e9806910fe1d3454285a98642378a242cc29178212142488bc28b47003c00b886d0125048e0c28122874316042c283df074238fc26043a18b46161411483a08b474b341ef85810b0a18442608e3f0b43114c2238c8f1aa6354446a8d4a8b2326345c08988823305fc08c4551805e2ff2266c26d003619544794437984a1aac61143d39b4200f492f91810ff2390a142c9c715fe125457d4187878e2302084c9ff219103d61428109054e1b5c07a8a6924b20b8418883d3030e131c3398436830f0f4c36b82a701ea496418886530c5a08140c344378dfa0b2c30a826f1fc63654077c0ef0a390f4e36b82a701ea1b2c0848a691e8a3ee4113927e81eb11341e98e130daa03d43658f4487a718b415391790dae1b5407a84592292234421b42858dae0a9c36a8109011e03d45349259050a0c4417086530b421b2c360862d07a6212426382cb01121d9a1e9c08f040a09bc11280891936154440185e71f7226441e9837e821318b415384cd051a00648a491790dae1b2c36a86c114d203d41368969021209849124109821208aa266cb27054e384c316813323621b2c3608fbd0aba19cc26382050daa05d48bc86d70ca610ec441844d14962234486801704de01f476c88d11d46215c2c4443787b602120c3c88310f103d636b86cb09e218b415381870516164426382cb086e08ac31682a7030e0a2c2c884c70b4603d42a282051b36384c1478019003e004426645a3873e4caa266ccb103a62f9c8b640f5854e061c36584cd01ea097c18b40f581ea0cbc18b45918dae16842a2862d054e061c1478011040a223486c801f224216441458d9b1c26006492886fd086e04ac86b83ac8b23103c1b044378c5a0a9c0c3828b099a10dc4b487a71dda366c73a44cd854e16440c3c5450b4218b410289fd030d0f76115826324490f6e2668d4c830f168c263862d054e45e436b818702663824142812b0032007c00883110a8a168417c82051dda0f741b083db02de3a941b686dc87b719d428983db09de372c6d98c7107d6313a1eec205081e357c2d48ef10cea144c4cc83dc8b533a941e187de8b4718b41888545040a19020c3c62d054e0a342a285a10dae1b2c10285a3081e16a42f38187172d16a631683110a8a0814320862d054e0a342d1831105c2131c165835f1ec9168e30782a706220b842a285a10c5a45e436b86cb0d8208143388a2504de2a246ca88490a4a16a422685a2944b1514316820513fb179c0c38a3c8ce30c44338460f86221514307867185960b244fe460f8622151436586c10c5a08143078a252256157433888790acd2896102862d0a8a149436086cb0c1e003c153831105c216848bc826f0bce2894722931f07960b341b081db167a024477681fe8c1f2a2442045a1854e1b2c360862d16c60c4487c828d0b423dac1378a890c1e1514420922a8c1f2d8c188862d054e43e414685a11ed60b8413786cb0d822a2406886d7040a194c71888831082131c2d488670ce60f1c1bf45a196c61b2c10285a1098e39142f48e308b431b045b1901721f2300431682a7051a0b84102853d0c1e0b2c4a68ee10b412d8e31682a721f20a3a59ec22b030e18524fec62d040a131c16a85e71371276e36a8d2093334ba455c48798bce09ba424c2490b2621e2244cb7313fa122424a8b90898f1b2c36086fe89671844259405b80b63f1a259c849133112be6ab829919f10f3e263826d093e166c63283a500ba12bc5d1906b003602241e783d5070a348c4ed84b308e608524edcf5309710f3e24f859b18ca0e945d1906b20f20db41e78e7117750f3e1e78be4895f09ac24f859b18ca0e945d184af221a085473e831d06420bdc5fd82a513b512be13684c716c6127c2cd8c6517460e1c25784eb1cf60c8411282931679131e24f859b18ca0eba1dbc3b7098d2eee64d9038974715049804b9784da006c30b8935093d2e2e11491c2970f1a647524b81892a25ba5b7cafb010a13445804b5b8c5208525a6c53d257614925a3cb01131e01bc4eb4b3982c633b495b4a6b8a821b1c2e28b8a89ef13dc37a86f314d525e64bc8680966f3a947f247ed8a6e1fb258ec10720490fc61f88cc695eb457455f4ad9a53a38d255ccfb704dd02b642b80ad04cd2ace352920d221d24be436800a86af023c1ab42978e1e4bdc49741638daa02fc0b14119852e046254cc5331df2082a4d8c9b114e526e612d826e9323)) (q (ReplayFast.packedGroup 6 0x2232361d2fd0fa91aa627e85f08d474b445ec418b856e23845a0416590de2032094cc6312aa124462c40ab83ea3a2c629822901563a2c0fa83350dea1a8c3ed919f1f5502ae05581f51d16294c08e87eb163102ae0b281f5066a1bd43548e9d02d63994240818b045208949978129015640bc2288ddf055e3c9a354ce8b0fb505960fa8e8b15fe0594351c7db02a24cd2055c1f5066a1bcc05f818b031e26ec70c887101560bd20b2c1f5066a1bcc3cc80bf14ca05940c5818f010e02044dd8e1905e60bd405588d282cb07d419a86f30e3e07540b4816505e6492c146876924cd191607d8a528bf3068470b45ed9bda35422bbc07d0f1d152e3bc8775102a1cac43284fb0aee1aa435185490a963dba2cbc5590b0d147e36a85cd00362ae46fe81d3179510fe28f843f1bfa073c745871b0036097c2bf889515262d3446b86d30b8a22bc322451f887e37f40e9871b003615fc549851f0b2e38c228fc4290b362d3221fc53b044e37f40e888b10f321c6c12f86c302c617b21ecc51f0a22174a132c26904be09942af85f884cb097c113822504ca411c21f85090a1617342a18223002e0f6479180d118262e3c579443f84be0994113822504021c6c21f86cd1d161e646fe84a703a6244435e92bb11523ab491292e1001a0d84471828492231e6438d85ed88f21b7c6b18b070bd922a695d86a68d9b10fc12f8265208e089c112871b06221b64362832f1d5a48940068d83202e1b341b08a1a8d9b0844100871b0b8a14945b083b10d02304c488443f84be09948238227044a080438d843f06221b6436288ef065e3ab4912800d1b061b342e2852516c21a041d446cd86ca22a433a443f84be099411382250e363a2c3cc8dfd039e1b348238a930d7a3ab40878c27075211641c44265844a089c38d821d043e099428585c50992236c1c283ad01a210fc36a8a1b1c7e1bfe933893c887f1e6468f42658bf20804132843f0d8a20442e68543152603449618a1a887f080438d86ff12660b2c4a48543087e03441d48a1b982628665688c428cab1af432a49ff97da0212436c86d10fd27f60b4914893df07d42608a531a1526c602e91c2932302f4042428f803e2944147495d8c1a2a0a272c2cb2449129e274895d1322139456884a7188513964c8807d09ca311a4c8c6d3056a1b6401b87ce8d9b1b643698a948d871b343618990933314ec2c3495d8d9a1b0c1c3895d132314ec47a495d870e257494884470802150c814868104562674485495d8b960e1c6a7839b072a30246168d30927b346c1598ac087c311646474329871a39ba09cc4f3089213e437a8e9d08ae39ec194913509ee03640fe83871c5a04e41dfc2931cdd0ca622984f2827312fc77683bf010a18ec27b832907c204e449e43e196922d941f08b5e927b0c8464c432993f2288c1948a1a89ef135c27b49198a26142c2c348ff82d63d5247ad12b0b0d12364d8848d14e5237e0e184b491ab307c5df8dc8913f1bfc172889e9183126c6514813856a174a401c039053a41123b1d0290a1240e22dac2a522b51576895855d075509e61158261100507f646a8f671dda16d496684e30b6a31bc0fe81cf04f21d8c8358541216a1fec3e28d208ec723042da8c6f03fa022446a91d304f2204c1c388df05261d8c6318f7d19b91d8e3b185b504f20a4c40988d5259a129c47083871efa32fc6b38b7f1899237e5c18f971e4d23562da8c6f03fa4b3413c881308a611547768193904e0adc0c98ac08b6b23043b182791d160894044826f0b6a235446f8f370ff1237e27185d491ab1d8c00d84f10dee1c645498685099b17549508b95196509e63b1801b1cf6235436c88df0baa41ac63781cf11ea09e42a090b903e509e646a86d91cf6237c2ea8c6f063a23d40e7860d0e3a41ac46082790a860e7c22a89191e1e257426642799026235436c8e7b11be1754637831d05b223d414983cf03a64bb48358387074a428c23388ff08c20a947be827891ff112c23982b305ca085246fc4e311ab1d8c73d88c100364b341378083044a2adc27884f30dee1c640e9831d04ba3b145288793118d230640983af0b6a0ad440983ad0c160ebc2da92cd080231bc0e9860d0e3a237c131849f25da21e6401822a90631c6436984f08ec7204c136808f1f1e1d8c1d7481390264bf440984e3106121760488e96906318444098f370a7617443978e7b09e6074c40dc26f044e11aa409c81309e2204c77786110ff1204e3088df290073b1c23980e88ff317546fa86d90f9d161e03485868fbf09b458e85d48f2b42047ab81f88e0b01a413746ef818e029c05185f48dbb01a429f85868d671aac6b84685a1f216fc3b346718e8e1d6c0da83f3127919a647f89ef0cd228aa302c5330c090cae80c877b000e0caa2daceed11ed16a62b285430b3616a42da866d208d195636386fe8c8342cc15a90b48c1f131c69645ffa0f23f3a2f3c0d115a20c844aa8c3c8b6b0fe42a1868111ca08522d4c2630d01068e3e28b8303464204292823d1ead15860f681e7138910fe70e83850ac210fa2c2c01b0b9625247b588a082e308740b84581856a31142bec069056a28f2281c7050a06212c359867d10ba1bbc2ff45038e0a20c442d9310823b073c08e44f5807e291c08688672302028c70c44c183ea3e42222c67900720a84406904f0ef2) (ReplayFast.packedGroup 6 0x31c0c382b7055e234c13685d507be2e540478387074e09a41ba8be50dd21f147d341a98a460e9a0c3c26d0baa101c0fd80c701922e5439488c30a76023c11382690e46253c5d888d1058a00a41808b55059e09ec1368729011e17540638405080e4a841c387c50352061c2288c07196a347446e85ae858b052c09782ac854715644cc42738aae26620efd00b23ad069627485c51ed906762ec88d082432cbc0908b1b033a123c4e9419d834a2bb40ce93431662021403e898b117e4b2451084d715b5069673d819d965204845118b1a8243077c4e9819d034a02148c8844f08aa05240a884591d3a384c1468abf0dea3acc5948121095d06960ef89d302d606947118aec834b02140ef89d3034a4d0c594812100fa262c0f08715031a01ac1398b0b269e3a42139c19d03be274c9a18b2906aa0f1a090c19d03be274c09084cf098a2c2c591835d170e472a0d2c1df13a60c343c28b28833b077c4e9807d13160674594808503c24d0c27b8b311646065c26581a515da29b438482a30f5a1fd4510863b026e3b220d2c19d1cf62ca20cec1df13a60c3403e898b010a067426f84e916462c2c51081971b1a484c417813710121d3c16b8e90833b02141a681df13a60c340d28b23032e0b141398e9d085e0d8c5c981370786173437182f917ba1d7c73487f30f6606747758add06222bb21e1c1df13a605ac1398481061a01f44c5812107863e641e3cafd09222cba1e1c1210a26171446586e30e021c6c17c87f515d90d8e0ef89d302d612041b18e9d069a4644186807d0242194c22883c3078e1954207868f1d0e3944576440f861a2cbc32981df13a604847cc849115f90f1e757928c8787363432b8653131607bc09083c30b26176c4468aa91626036c7e14273861a048437a86f90dfa19cc337887b1dd22b2c8028f6d0db62afc3278e5115da0c0c56e827319f10b161a681df13a601f44c580d1144231c20d2c1df13a601f44c5816b024223fc8e5843b058a069437a86fd0cde42dc22d845d10ce38c4438887f078e3d241ba805d144225a45fa8afc869b077c4e9830d0242021426784c516162c8c8e5869922ee19bc718430d96620c342688084861b0c345768a6d1c9d0c360ef89d303ea0214598870700fa262c0b58e231cca04dc0a8806b01220d3455f80ab16160c3418f86650f2e2c8a0b7c16f06aa3e7a0efc08503be28ac5988a2515da29b43c88b29147a3d2c3dc87af0546132c79f8f01016e39442d583b107d62ca42078b0a947b13dc5914a259cf62892515ceed144b2ca424a8b2e9447121c5974a2193222c2a32ec65d1569287e197826e943b0f7c06882669243248458645938492164c44184c6943712fc9644a179e96462c7804a0985ee420c39649f980fa073c0ea8a351d35278e2898c308c4b00bc31249459f823c3249ed2c5171a088a13ecd7d04f918161f58604922314cc7124763873e1d8a327c0f517dd154601d8550840b077c327413b840a04ea43dc5c510f5228e13688a281cb1b540724301801a0c0225bcacf096d241e2768ba8869b02f41a649058dfa2f3a470c6f91289051e00d8146915b14f445648a9870e2eaa44ac5cd169d21de1c38a7e8c4f0a4c7c1446d86420c7417282b285b7189c5ad41a18782068416d888d1e3611b41af869525421022438d2bb25c11f7e81c8f050c291b664c8898c8cbb26444be457d89d221da207c4e3081d145e32e876e89930db467f437986f22e921e8d26714cd0e066228a3c85ff11346a54189a05637fa03dc07b0c22062422c81c7a4ce2c320c4c18903fa01ec1c386110bf61e9c44a8225073e37946a78d3f197214b47d6418980f6184c30686110a8640a471f8361001a098c2be822b20d6088c264818d1bfe0624504407b8a8616ac55787df0baa0d9436c81c7205238fc1b08e0b1dda2f6400886d505f206346ff900313c60c5463683d11ed601ec28b41c78db21a042a191ef20ce0d942ea87df00362abc0e3804708b21f3c47786cf01a20bfc33a8871044a0e0479e8479062a3a7a438c3650a8647bc2ea87df20ce071c22c87cf11de2abc17f867501a2011c34083811c9222a21c0c01b04de3dac3b381271e790bfe55787df0baa150c0e384590f9e034417c844f008e1a041b2801b0b562a3c19f839d073e08ac933826505fd071e2a191ef0baa21c436a88ef070219cc0e388958f4e22520e3c3650a8608a41cf9267200624f4560816f038e3d321c0c7df0baa419c2a191ef10e21b5447786d90d020d9400d867511c208940448083120a117c73b838091c30d942a191ef0baa21c447790670cea07f46ec8130915307f409848718db21f7c35146d98a8617543ef86d30db211543fc90291dda209c623920b15691f7e4388f8d0fbe01f444acdff13911f7e4388459112a1f7c7814517943e285c4fc8517143922562a180d51c7d21c60478c2c90df029c915458184da006c2c04865991e0a74694486190ae40b4133481393ae2c0424b8b32901b00ec01a8c5a8a2300ec01a8c5e80b7060c02d40b1917600a40588428828702a41ff8b9b019e144413682b5003641ac0a1451187fe166c2e9851120ce033c5cd80a902851fae2cd88130bad02c605881da8fb709bc12e81d703e51c3e387870b15d91eb63848861120d1e3e3b48ece8e3f020443646cd8c8a1eb42148b4b2406))) (q (q (ReplayFast.packedGroup 6 0xe4405083a702c6148c1bc89c8814313b422c8c8f1a7e06ec6a54021811a01a42c480a70152109c229802117ae2ee42268cd101c235446a58d4d1a8616c42d980a0804302a405384bd004214f422691d508f603840a644278b1202a42138229097a164c1d383df02c627d22c4c427097a0084046858907be164c5dc83550b2d138634884e08b2f14f448c844d14a9164e0468229097a008429e83a71232289c0708a55089210ba2c4c4bd045230241c88c7f04523024046845908a6323c070817f1c1a2722213c4bd0042007c00780690a7a3bf4213923d111a02a411480e1070e0e9c6048459191e375c68382c51aa105560bf8155191d0a5e33082968a4727d4054928a8a3b0e1c0d28c7e898f007c00782ab02a912f629e8559034a12b653e8586895313c427986f524a912069458cce881308a46ff427792da10244ba89b7147609dc4f9440993ba433a1c8c3911a7d035662181b31a41023604680d501c2116403e864a81ab14f420480d50b2d1026046840908b208a40708227071a331c61a85cf1995102606a821100fa006c29e8229031a3a5c22c8615071a102448c91f10fae03846f38451090225a445680ab1d56215c2098e0914e112060a8878e8813115c96440d58f4e116406a8227081103563d380d50452399c22881f5031e059c6dd885d0afe097c070807d003614f475b85a7097a2e1422b8e4b0eba1474214888d0c9a0ed469a44098f4e0354114885d0afe14f42048e491bce01f400d891508ae054472586591cb62f4c18f8d25010a2b8463544098c9a1e9c06a81f51bfa08a47248de71cce11440c781670afe03841c3807d003605e429e8675098e22349288409088632da204c443081214cc4038c088813365c686850f1b01035603e801b0a7a10242bf82291b76089c070806910ba1e9c24084571e9219347188f0d1bce3aac40d8eb71d76104c4288ad301a9120642e807d0f4e0aac20486cb0d8244ac240853d0c9e1cb2240c01b0e0a0c5c12b823916991086330846288131e9c839853d0f4e128c42e857f04520384034807d0036120425f81510cb2417c72d84a90e460ed44b283a70826102421080a9105512a63d3853d0946286c24044a385524402240c7a70902115c692448190ba14f40a886590f3618a417944639072422484344378cbe0a5a217ca270b122cdc20490f50825103e1a2859f052e295a1b4cd311a7e0da465c43f58bc21c2c30343d997ae16cc5ef8a2d092a2f6a1e3c4cf1fad0f0e63a84ad0952178a1deca590922298a1b1c7d105e90d365718b011e7e2be219bcdc911aa41c46d3432b80ba2f82180cb350639069629f839d0b2d068621b8c1e82df127c37241638c222ce2075c16f08e625da070c0690a7a058c01b80e11a2606240d280eb0afe0c042ea8787034207f41ef838705262f4c73141a1a02e006c0d089a30d323f4c28e4301803618042e280d0834b058c03480eb01c2062401b801b0cae13320c4c06902c603ac32b88f682c701a40b192ea81d701a407581630f1d03ae0348037003603844a590c1044e10fc13781a5089a4b44072883106021714075845906b61e9c43e8189061b0e244cd430180d200dc4a5801b1eb5069603480372182252c21f826f0036220c1808069006e43044a5843f04de08a411386c7003603842bf853d11ae19544388b4d11f221040d281fd1036219c6dd826723290c0603480372182252c363801b01c215fc1808655169a06940688bd8860301a401b90c1129610fc137801b11050b5e1c887d309450b16299817f065646820a6c14d129a2d52158c7f90b8109e614e8d2081273bfc6d0801b0126224445d805d24b9094e285851b0b362dd20d4c81707fa4b1a096cedf213a400464f4107918e0ada072c39d054503565b68ef6819b3bfc27340c78a664812031ce27051500de01b928900c5027612d904680c7018c01b927e80c7018c01b826d06ca0f6465088a3011e09e41d6406384da0ef42ea4037818e033408380c70d8e1af489580e507ea01f401b80cd017e018c04e864d1c62221c2e2921d125a348417d8ea91136431462081cf03ae0d6c794812c819b031c07283f500c6023c1c3809d1e063aa417d80cd01aa11646ed40cd818e06a436386bd2256039401b80cd013a023c7818ea900c602fc29d864d1c624b8466288af0b8a09842778baf14c106a619b80c681cb0394063c0c700c62cfa063c26d011e14ec0e2826100c6230c0638b950baa02740d48be304a6073c0eb8f03173a259c11388691f721fdc23141a984da14ec2ea81a9129e09a497e872283531bd46d6806304da230c063879b0baa0f7c1c383551f4d031e28d8fce80c7031c32b8063018e00dc07281ac80c7031c03186550779061e05f8b3a818f09a413685d5011e14ec0d492fd030e0a9c95082b1018e03245ca8729013a07cc3918bc9129e05c4113830116a906a6134808f056207f4136853b0baa10140c38a4519be2e5418e87230dd206a44a742b1830e0b140478f03056209b429d88c304d209b40e292a10baa027497e8355063a2fec391931511e6253c152846108e61ed2162c08f1e0609b429d81c5013a0a9c1348a08830f09b466f85d5030e0b1447b80e108150b1629d809d04da4a8404781871e061fec2ea83df070e09a43e287b5073a3e9a0c3c26d19be175420384050192) (ReplayFast.packedGroup 6 0x77e0ef90f0834b0434521408b81160a4c15582a50452354c0d28c0905a200bc29b820f0ef2205429b900919e90b4665c8c0919ea0e4469f802f209a14dc3b98ff70e4e459a045c1a505a208a46dd807d0036052422782db00d214fc16b87d7011605a44a282e110350b5e1688229089e0b6c0bc85b50c32302465c8d4b072234fc2348553132e0b5a16dc1a518120e4465c8d4b19ea143c69f42d18026115422781a505a245b473d92d906410b46766801d1a8e3d7a14bd0e91a8d0a0622a86e284ef05447d5424799ca19e4674423d84be4b120f1d2c30dca293a0ddc26d0241067607a831e80df01bc4c64185a32236c44468e1a826b04d478a41818d9a19147ca8247047a28020afc455191d055627884f30dea485a0a6c7430ae2248209cc44908fd04c633c8b3281d70a9437340e18a5a439c33140d3856e0acc187902e8193242c7829191031a0524905828d014102fe0c18185007e01f4114826f02a23eac0508317024e0b8c12681da8143499c6a38ac0811b3f3c16d894a80e737fc4df40298b6a294c6f540218a3618a4316913e802708a429e80290026008407082690afe006c408838700e63a1c2298c7e80e7004c134802101c20e1c01486d7014200961aa8c7e8043004c73d808d188d004e014808d017e3e3c62380e1017e08a40148021044e023431d85690cae30240698fb9004a13a41aa8d5f0192291c00980eb08b9009629e822701a63ee423380bf04523024014864d0cae03841c380f70042023431d85690026132401289c91972013c098802d00e61ce43938e3b1a7e06941f689f509be0f5a098c63b191e222422b83ec804b00a405f8f8f011a3bcc1148c090cae0984034863b0ad205fc647845708b211441f692851c72291c54b847f0cb6103a009c013004a05540c040d3805202fc7c7808d22d902fe0988a7d003608a4098853d0b0e156448c81390052034c79b83df01c2023451380bf085d04c6046802901a63cdc269801b0452008429e822706aa11641af8919193a04c209cc02909d2034e29e802901a61afc36488f508a629f2069c0e104520286010808d181202841f689c902fe323c6988d511e3e0d4c62140a1844e069422c8c8f02fe00b42268d4b1a7e0b5c65c4029845200a409c80a1063a0b9c069857f0ad218ec046853d00d2089c0af8fb918120c841558c8f02fe0604070864f004219440f181f91d762ed411c89f504de27241ab819c827315a431d808d0142089c0af8fb9181200a419082ab191e05fc0c0829301a603840dd81d50ca205347e88138829b07540eb86090a7a089c7dc80e1070e053413b844d0c5e0e9a13bc1d508fa069422e81b3096106ee2b4863b011a0284113815f1f72302401483210556323c0bf81810376034a0f1ca8b0bb2269c0f1837508e624a20f1c8c9074d06ee29e857f03e506064428893114e0a5c4474139991e05fc1c381cf027226cc0c0845309d606ce1ef8e6e830332ec4d68d5482bf302405080d3070e00a429e864f05f201a4113808d0c7615a419082930556323c0bf815f147226dc51484371405057e31d817f030200b40af81dd022613e407b87010dea01e4168873b0cd21dd40d9867d109e1eec8d08503064e281a0d9d24d1409057e0af89c483033bcc244815f93aa273432f84628143034c28e8269003639ec06980e1004201a404683a7089a02841ad887c8143192405041318a7a161c2ac808d0c7615a46ff8c090722284c4fb842113d5034e01480690f1e0aac29e85870ab202346ff8c090722271a050c0a1026102fe034853d017e0e9c48c91f11d4a0df205fc55906da161a014c029011a02fc0698229074e277c69040d3805239ec0468229037502fe01481b2814334fc6a88d4b08d20f62014c22918121164647817f034a0e44010844d017e00a4022887d08a601a4046863b01420f7c1aa8bb9260a39ec0af40a18042034a014c02908b2114c5ec402981c24a2c050822903c63ca4014808d0c7615a44e48c09158e2b9458681810841078e05080e1011a12020ddc3a7188d06ce29e81ba805302840468e7b01c206cc014928b026100a603482290366078c22b80490a7a112425f825f04d239ec05f8021011a15a43df89531232417c1c3837506da0ab401482810672376c6ff82771f5d078e0d98069014208a473d808d0a7a21844e4813103c618ac2288ecf13fe0a4c5268c8a83c714f43df81bb8ab212b20d9c2291cf602340d2844d08b21efc2298dff061902860508e7b07be08a40d98c0912a231fa0d9c08d034a11343df8bb88143023429e80a10946323c1148c0902fe06cc0d2835508a60e441c489ae836714f405084a3191e08a4604817f22020a4c1ef808d18ae3b6a050c1b306aa116405041b381c201a46a284130e46115c05082ad081a008482f896504523b4464640a180d20ab43c74021804208a460484bd03660e9c22680a08367008477684bd011a08a460483911cf601a429e863b0ad2161c2ab81b31bfe26bc4fb8a1302be078c2318fe50cbe282a0d9c45908a206ea0afc9af142228344fb8a1503c606cc0f58f1702bd06ce5208a0d13ee28540d981b50f5906ee01081bb09c613c437984f303a2073c3a684bd225a3bb473d808d045201a429e838d074e117428282271162379c26382f7058e376a0ddc4bd00423b3404682291812)) (q (ReplayFast.packedGroup 6 0x251c1aa826b04c60e1c1ef822507523c8c2b2866d11b6255c1908f9283931594306861304c627c20e2d2c3054608aa039c1c900e640940d7803705660b9c91a827311de4ccc0e28dff071206344d44073806e0acc17381c907461e9c03941c9806e1bfa0d7c1af006e0acc30880a0838b00dc1598229014106be01b82b30baa100420281c5167e06ba0e2c5d5080207242a181c5006e0acc20282e703c6392c0d7918905f216ac0908ac3157625f455e80850d063a820f1c32117b100de03f813511ee01fc01b86d30daa1a8a09ac07f06aa098c3068613257601fc30880370036150c226835b056a25e409a85d7225e078c43c83ac83c70ad4306861325763f3c156854300fe00dc00d906b216a0d6c1358083179207ca03fc2cf0daa127c03f86130c1a4aec308826d08a6150c96682db0b8607041b7844d03c61aa411289ed0ace1be425a8a851b4e33246e18dc90b2a345a0f1c26d0036063411581e312110b6e03f8453259a0b3c36a849f0c22184c3068543185a0d848358a77031a08ac00682db16ba0f72167c453204a2f6203fc453204a0b9c03f91710daa2b047768389077901fe009844d00fe114c4a58a6f060229bc1868543003607245ca85d506be04d41ef92a10e5e4094198832f129e0b3c35b833f0cea3e445dc42cf865e006c0ea811d04be0c9c11582cf0be20cfc33a432783722ee2180c5d506be150c8fc92a10e5e006c13783010fb608645e4430d9c9613cc0e7830080ff0b9c1868a6f22e209a4394902506020c7403f8f02861b114c0fd807d11890b9e3f784591bbe00761a4801c85b74aa421286e50d150b5e03e801b003e00645f341658a6e0592063c537018d0b4e6a7838f1a7d056e1a480b482b305640ad873085a33c742aa42bf832a073215ec3492386248a14bcd312516248a06ac0d5191d08867978d30818303dc62180c11a850806714839717a904960068124806300c41a841dfa4fa180a0dccc1508f6384c23e866f03aa4b120b8c7130e1e2bba075cd3100de02d4074828108b203ac01b845506aa16043e740eb88b200dc1aa87cf0c2203aa098c5271c061ef2074c0e9016a01bc6988171026211642d286b31aed05c6350845906aa1754308815584d6499c6318d20826335d422c85a481d3115469840518b1e3382013c58d0a9a0cec293876d00a20cec3e587250862009c96540b580de34c404cc459016a02641ef8e3f08aa150c17e40998132115405a8d210d5e353204cc455016a11646bb8dcd0b4a409403d8c7707f206e46dc80991ac622d205ac45508b2011c0748543204a0d8422783df07f202d46bb8dcd18ee371c6dc81b9093613543fe88010a421d2400191ea816b03a4023854306c20fe41ef844f204a116405a92671a4235346a78d4b1886350c294861b0372126c32187ff09a902d62278459045202d469040e981d23482075d267166503a622c8d5308b21b8c0988d4f0452113c05acd630169032614f927a816b30246a98d4b0c4a353200ec01d03bd01be0ef8d31003b11647b18225003a0e1c05a844f08aa03a456082a5019201bc0aa8b8881932b0410080c902e21e4a064c387158203ac100804708aa113c0a5879312d6088410c887d0cea0e8473d81fb259a1d2a037c44f003a02d40748ac1070e116406482a501d601bc14b8f0512e6279a037c0170a12088c1308c0900de275214bc3870402011c1b08455052e144c2b28a54852f1d341c382010a4a0af496191e107663b3441b84c281d7116410080470a2a146c2868361089e115431c84f1144e478c33591e112a634f423240e988b2011c1498296816b00741c380b5019314fc2ad8586816b02d41c38225089e305448540b5870e089410d86dd042e1164064401d95fe011c1008455089e03a4033856506b20b4c1aa801d05a2116407582bf01690b4e34a84b885a31594033844f08aa08040238e7b09e213cc96c86f50de6073c0e880eb05a612e423f904707063b1c3728355215a2502074c225044e0eb457f40b5861a373200ec01d044a0544227845508b2089c05a80e91d3a399c49c40e98aca019c22a92c91d2e08041c18ec706b20d541e682bf1a9902d69648e97268a0eb453c8bb7175a370448384d11c122ef200ec225008e1154168844f044e11640508127016a25e44ce84b7003a2ecc5d68dc121d24b2487140b5889e150c1008047075a00dc2d4896b06aa190406889a5024a02d412c88bb01d10b4611382ab1aa6353c14984550b5608942948c091a9a152c94741df9a6232e422c808b05a2077c6a982a5052614b416b861b0c3a0b6a16bd2671206191a0efc2d105ce19e416b81de861b345c14c897283bf113c0458455045613d46a58d4d1886354430d81de85cf1164045926705ce11546e642e788b20b4417383e518490b9e22c82d705a20b9c6dc8dd309ea31dc1f98b7f070e0e3c6d5805d161a23b41ae871f0d86311a173cdd30a6213d463b42d785a2153c22c808b08aa499c115897905ae113c27a84b705ce37346dc8dc709362c92173c54305ce1f2c3f48d4b1a9a350c621861b093602641f48bc7077210cc1aa841508ce11a47c28d3e85cf14a440c883d0ae617ec6a58d4d1a86310c30d8f5925ca2dc216bc4551a9a0a9416b8cf485b7113c68a42d78526354c2949009107a1fa42278d4b0c46350a168c08b1a9d) (ReplayFast.packedGroup 6 0x1464406834f0f821cac1128417066d02c630980ad013e002c99e85eb1502017c05880ce80bf002c7db826d0036094c2f585c70d2224cc02f40cf813e002c99e826d02862862056c00b013e4cf420a80ad07be0fe48e18368815b0ad404f80cf001617ac21580f101da09b400d8253267a02c405685d7093e150430a803f11a6351c45b40cf801617ac99e826d019e003c30a40b180164cf424f91c2815b027c005933d015a1504621900304da2b4432e83cf056d02b6005809f04da006c12985d6813f0ad408985410c22002c136809f074a116422981350c9e1a8a04fc0ad013e02c4580409fa59a138c04f40b1816202b4089826b00d618ec2d5826d12aa2dbc57d84391c9e07c442f8b7d17d2264a089c147022609b404180d08227184493380ad0016044c1d28afe828f18440568129a4ce2bfa089c61124ce02b4089807b01062bfa089c0b107be30b4041861124ce09b403d86d9188502b613686110016470c2a18387016240a42e18349016a01cc3a292cd056a3294020860d0c2608947b080ad038227b451387f108be193c69080ab0251042e6ff818d138d02c63088d4f001617ec60483931a7d02b600d87d71b42327202bc387116d003e96991448017015c00780830c220ad4835800b1d8e0e1402e822a8017003c04182b520d609b430681fd0016184400d8613015a182c1d7826b216a239424f92ed03ae129464487c5187102b60078083056a183402b800b0ec602b404181fd04da006c83588e50a8241e430986f91a423f84720826b0f8902b6007808300ae184c15a90790c1a002c3088215015a15046c3826b032600fc1b8826d03fa184400d826b012207fc7d5814b055e0b3405840ad801e020c02b87630c260ad4835826d01a218340fe8387001618442fd90b50bae166c4f192ed03ae074c0ec8225094a0cd43e28c9b16f24c741da80ad198614446b281ab1af1015e007826d00360dcc02b860d1085015e308800b00ae15040aa4057801e015c005808306e60dd4308810b04da006c3c9826b0036068c690410b8bfe3eaa033c2b71f55015e007808300ae07f427583b51a99015e007837506e6020c005826d00363e7421d87a700ae182c2eb859b01a22a2c77d4057a0f207f400d85f108c211742a085ff25c242d4472931d00ae0ab2007c00b04da18343098263001e3c1403385cb021618543ef805d1f0a0cac28a8e5514ea0f141fe83c11d1e2f944a3814705de0dfa085c0670b96003c306849f253e042c1b78f848217003c7828e5680cf003c782861100ce30b41154067801e1f7c15a906a801f002c308826d0036003c7dc8e5700ba019c28685c70b9215040898627021636843ee88c4821709ac13b819280cf002c0078e5700ba1844131826b00ce042c08981751a424a44623808712aa226c76b41758c1a09b400d859d1caa08fc85a8ea51c6d044e04f92cc82171f84005826b001e395c02e80670b960f7c005826b02523bda033c26d056a1f540948d20801f184413186130c1a002c135826d00361594033822503924b0c8238c1512ba17242a1854102ea256c8ff810b089613c4089800f016207fc90585e6822747fc085826d1e3e044c8dd83d118a1044e13685e682170adc953818a80170ad4005808304da034400581fd0216024404183cf073e2e3c8ca400b82160894085805d23a2078c136801b04c606bc00581130a8640944bc85f10082060435441e384da006c47088ee8227098c309810b022606bc005826b00ba24ec72a826d03e6078c8e984f909ee36840e98d8925d907ce22d86f108b9078e18e832109d6199c26d82a70785044e0d7800b0c22184c08591d104d6017417c826d003617242e18e1f147e3ac402d925f03c6251c22e84dd2522044a0d7c2630c26042c135805d17c23e1481c86c505d229d4835849f07820f7c74782eb05ca1cb414982208217098c085861104563c140f98c148217182c08581c91cad042e3058611075e08ac1a480830fd609b400d856500ce3b1c98c86e5208e24d430988db00de06ba005c61100161854227844d031a499c6ff89d4801711cc15a847504da002c22785f1089a388c2368214801711cc15a827304d60dec1bb906b04da0854005925f1b42078c2558d00801711cc30882150c260ad413985e904d641ac1ef837b08ea09b400d91d305b6002c085892f1af50b6e239831d064211b4720829308924a44184427388e61844136801b045601748e891430c2609ac10a8633225e07045d18c3b04e63f1c2364273868e386423641f3a58617ac23988ef04c6072410a9047149e0b947ce8e8c82270a4c13681130106172c2d58c8f12561d5c1a641e38df61bcc37c85cb0b920f7c136801b06420c74236829312ae1a5c03481e3044a159419441e3810609b430a8c6900ba36840a3408383e6020c0f1837303fa45b20f1c3550c220e92041c3550c220e942e5835504e61854041826b03e6078c309860d0b861724136801b0a4a4aec7b082af01122f24131831d1d12249c61982f684e70d547b341f386aa098c309860d0c22170c2e4826d0036024430a83a91e4615944d041e38b861724136801b0c22184c30685cb128e0d5413581e30c2a022419081f30cda22845f5819283e7172c1aa860d0c2609ac4a3832107be2a445c18eda83c7170c2e4826d00361844309860d0b96)))) (q (q (q (ReplayFast.packedGroup 6 0x12c77f4269803624fa131c01b1e35098600d88ba84a7006c752424780361e4a11fc04b1a0508ce02590f8842b012c51a41ff809625b20fdc01b0fad07ce00d8b7483e3012c80b41e9803624ca0f1c01b1239072600d89488387006c40540fb803603ea0e0c01b068d06ee0259056835f006c97041ab803622720d4c01b23b1068602591808333012c6d041898036220a0c0c04b10cd05d600d8fb482ab006c435414780963ada0a2c04b0b7d032e02580ca81a3012c0684135809609ba091c04b03fd044e025898e821b012c4be40ff8096262207ec04b12dd03de025898081e3012c4c640e7809625fa06cc01b0a4903560258984819f012c4c140c58096261a00dc04b00350306150816481630a8469d40ad8a8a193c039409f9a2622f4535408f87c60e54491407d801e2bf2038c459234501a66ae829919f90146009822a809701446048069009601c41cd8d4e80e30144604806900960e5c0288c0900d2012c1c382271972013c00980f7016a400c6ff807080d314b429c85330a6e353c6988d510312354a025c0691972089c034804b1a9d01b607a832080d3014460480f721d5012e1348cb900a230242b4826d024203dc13091930a5a218c865804b00d2469c3d88e6d0dd62aac5508495154e07ec93384531ecd01a65778a9f15c61784128878d0fca123c24a8dd515d203645754051821a06ec034806b04d201440738f8f0ae215bc130807d04da03dc44c8aef155607a42f08c4324223fa4060905b0b4e3342034c2291a9d014603483491812023c05a810d00a20354042405185f23024047806904d209841a480b5021a30bc6218229037601f407b8d4f191e014485785ab0ef61d1c06285a11a9901a6604808f021a06ec03e826104d2271c5508ae3052e16ac4754051938e2a844d58ae2807b006c01e85bf06c500d600d805b007e048a007c0691a9e098c08985690bf6003c0678d3100a202d407483870069014600780cf0ad234c4056805117fe0e6c0784051801e310c089805107e614b406791391a6202b40368c1f088e307422987ed184901b6028839b001e033c0368d3080a3003c621852d026a44e43ba872b0eee208c05681130bf61e84712850118060e6c2ba400f801e014469890930ef61f1c5a29014801f0144698826d013e1bdc0588f09001d02c604f87170e3a1c0405b806b00a234c42fd909302261ddc411852b04da02c407f8aa7155a25ec20880fc81ff044c13685fb252a41fc48840b1954626145888b1701b610447eb409f8ad201ac0288d310bf6424c3ba872b04d6002c296826d0c2e38542ed809f15462b9c4c283410f3a0e1c8e891c2813f15a400586170bd2176c70a80511a6217ec84987750e560e2c0898777104614ac03580b70a5a09b420d87e70ea603fc4bd929311521e72028c05108a604d42b4809f028a15a40584145801609b400d8380816309ac136804500164a748c085450c9e250204fc569001614b404f82090eee208c0288453259a044c94e826d0bf63484608844d11be353435883fb103d027e028809f1a420a741f0409f8a8a0d24037864f0fdd014629685fb013e0144058829309ea400a058c569041202c43ba4051813e04d40a38c7f0ad201443d4800b15b2044c296929d04da17ec02281c3028a163c10587bd0ee61dd42d281a11bf61cac8c090550f3a15d427d84bb07be15240cc80951e424b341358233076e305c2384145990233a46718ce10b1a0f9c0a24051822614b413685fb02aa34c4074806f038634840ba858d00a105d63de85b7005e20a4612877d053e3b7a0aac26d20fe248a0a3c09f026a044c2b4826d0bf603441ef84031a620d2c3e087c30e56208c488824709f5027e1c38135028e0d2405a826d0386400c4878c8f0072002c64a809e828f0e5469841358ad209b409a814702aa089443791fe82ab15a409a86870455051e2b481350016029c60090f7108e142c136814710de09b46988f2d10ce0a4c80191010fdd051e1928135822615a429685fb188602b40678d3122721ddc3ba88230e56209409a80350aea03a428085b90b4e328c0368c1a826b169c2fd852d0226310c89c87771046209405685f282630a9c18c411380163542078c349001617ec6a88c8f01d200d2036c0ad026e37fc005852d026e310c42990cb017a01b480185ed08a6353201acc4323ae1dd43958777104600d409888fb0b7503b62a2864e819f01a41a480ad0016310c8ff85cf1aa102b603480ad070e033c05a8c2f18860b4c1c3826d1a62089405a800b0bf617c40bc8d4f1aa2323c65c852d215e153c3bd87750e5615cc3388d4d08a6499a067c0ad0e66002c1a48c43072a3a0a056c00b0bf6310c05680cf069214e474190930eea1cac3ce822507e1033e056800b0bf6310c6988d4f0bda00d48578d4d0eea114c058c72b24ce13ea056c263188602c400585fb015a373c3d0858d0b4e36d2056c52d006a42bc3bb877510461cac3ce85750a0216e405640b1801617ec62180350162339c672852d215e41643d040b1816236f46e740b18a5a44e43bb877510461cac712879d015b0894665409f801617ec6a88e2f19a1020e00585d480bf085c6d2400b8c2202b404f800b0bd64cf430980b101062a0402f849f260502c6056809f00164cf42fd80b107be172c1fc81a907fe0ff41e091c31a62) (ReplayFast.packedGroup 6 0xfc01482292182028201fc01b0006002c01a90c100b600fc02f801b0006002c01a8b9504520c84860832f0142499c8bc84c31c860dd4106405f8036000c005803525422e541148321063e43041978129044a021c19c805f0052028202fc16d04c21eaa01fc01b0006002c01a8b9504520c84860832f00ca021401f84010142499c4fe802915fe089499691c2807f002c09082f90b56430479080f116662cac9a886ed1d41000e1498229003601941ef8003007e499a001c293003601941ef8003007f0a9c155807f0441000e114803f000501664548e6e807f02d41a4929115fd000e01a82290036019401f80590006002c0698689029d016600592a10452016c11280931f72010481c91c315fd00fe0058035254208a400d80652286000c01f820300b6347a01fc229007e0164529838b0211000e001840108c1016e2608b58807f002c01a822901a61a2413385d10a86042201ac01b00ca002c2e684e90b8a1b5436786c5022200d4933803f0f160c4c05f82b30f3e40bc001403f8016006c36780650d8a044436a92671582400c0ad800b00361b3c03286c502221b5401f80a124ce13a402d913b14662bfc0ae8da3238500fe01f801b0d8a1b3c03285c50b9a3edc2fb805d05b5016e01f80350016006c36780650d8a044436a85c50b9a005c12f80bf021224342fb82da807f019401a800b00361b1409a878b0d9e044436a837d01be17342e2822503f600fc7df80a0807f019400d86d5001604d401a878b0d9e1b14088803e806b006c0058035026a0c5406686cf00ca1b1408886d5007f400c7a84035803609ac0cc8035044a002c36780650d8a044436a8d9524ce00fc88d82d315fd00fe00d80650532347a01ac6c50d9e01942e285cd04aa09147ed825704be0a640f4812302ed006e032800b00ce072c09a8229044a00d437283c51b2a3edc02e801b06023eaa01ac06500ce002c0e58135044a13a401f8081006a016c0d2809906ea102a02dc4e914a62f6412e8189242900d600581cb007e021c0408225026a019403385c509d2095401a825706e22f6201fc00b00ca019c2e681cb0b8a04d427483df033200fc87281c700b6069404c830d00be28cc02e81a717160efa0e3c03f00ca019c274868717b100fe0cc800b03960894114813500ca019c27483df007e44ec5ec403f833209ac01f80990ece06240e341cb80ca019c27483df001602ac1b1826b033244ec5ec809909ce195c0e3406780162e5403385410cb2019c2a081cb00162e5415682bd03ae07645298be304d60894148932d247d0af600580670a8247e4397822504ba04d40558c4684cf04d4112846a80cf072c1148066839708a400592a10396099c0d280650132102c1a7826d9f56499c18089b115fd099e032800b07fa04a437288cd026a02ac186412980ca1004454812883970694005845908ae0e120e3cd311f560af402e8300829f08946ca8134821301941ef91c31a62400c79640e580160c62032c08301a2053c032853b1886499c1bc8b0c80cb002c2e9859b20ce0b348f7836501ca053c0e58f6704da0d4447781c704520e9c22d8e4708e618bc5f281091f52258c03241c781a2039400585d30b36053c0e5835104ce071a0e5c00b0ba6166c8f7906706ca12cc9338aff238622a48ff929f0dca10a41128fb9026a074c6fe8311062a0a2c05040e581060d841a4814f01d6310c072900322de0dca072c14f0692310c075845f069203ac03d800b155e150c039863702660de493380e5039625848d885d3026a0d6c126836c83970adc4af414f8a82052404186d50da603440e58e3f185a0e240a741cb81061b4c0e580830cae052436a86d318862f6424284511c2629a46ee8372829f06344da41498016175436a80d11bea3dc42a090b300260e8c0a4814e874711645ec414f87de46520a4c7a70122053c0a489a5045625ac1d541cb81a20fba0dec1bd03963f5a161c0911c91083668785f882cb18a434d80d8827f0c9c31d822902ca00e409b9003204a20fc3bc881509fe1dec3ad87730f9644ec770834d014e05e409f80d107be353435584cb1b6e40dc67341658452499a001c0032006354c0b28d4a8007400c6578ca91956329c29490ef107a21143f4877d041a426c0018c2f1a620b0c77088c08743036c3b04395853a349204fcabd22222a6a00dc01b013d012e02585908727012c8ac403d809600f201ac04b00690e4602585f480bf006c02f418580360612049c04b01250e2e025917e8563012c158438580361332066c04b01990e0e00d89d88703006c300437f809628721bec04b143d0dee00d871e86f3012c36c4377803615f21bac01b10d90dce025865c86e3012c342436f80361e521b6c04b10350da6025851e86c7012c21f436180964b421abc04b0e090d4602587f8869f012c2d1434d80960f4a084c01b0211068e00d81a28697012c5a343478096161202dc04b00b50d0602587b6867f012c4dc433b803629aa19cc01b137507e600d81f8866f006c370432b8036254a193c04b121d0c9600d87d08633012c7b5430d80963f1a180c04b00361f72177c04b24550bae02587d485d3012c38642e5809617c216dc01b147d0b3600d88e4856b012c3a5429980362252071c04b01c50a5e025913c84ef006c6bf42738036225a137c04b152509b602587ce84d7)) (q (ReplayFast.packedGroup 6 0x8c1fc8cdf078247fc1844023811a022c00592a1172a0194205854301120d7c0f9849d133a008a046c0190006022c00592a10526023403283df0286101420381f10dca266401191ff04463e74184408b8016022c0468065015e1a4c2e285cd00321f8c129813501661b14583408b803201942e2808d0b9a094c00580af026a02cc05f86cf013a02fc367801900ca171404685cd04a6002c057813501661f8c066814b02a605441268123011610f406c80d301ae2562045c0af019a00640a8812300ca002c09a814b02a6093405f86cf0b8a02342e6825301661f8c045851501a6120c06bc2af02e62072069c00b015e04d410d80030455022e00186cf00320194005829307be4adc11580d32586022a069c0af00ca002c001822b056a1bdc13440cd817e002c367801900ca171404685cd04a602bc09a80b3056d02fe00c80650b8a02342e68253001602bc09a80b309d2078c36f930d067e008c057801900ca002c09a85cd1092023405f82a523c502fe03283550032388404640b38d8e1af49868380815f006432b8019062a37f40e9806500160d8c38d85cd09d202340c3826f25ea000c132822a811b0064046922322d90236001920b144d022e04c832880ff0cc444f407387be088201bce4b09c6020a00dc279191d006600c801b006e01fc03283df011a0e1c11380b3015e022c03940b3811a006c04ec00b04dd024e00d80191a8d023601b82a3003201fc032808900060f7c00d838d015d02261a480b500e501fe01b80298a76002c0fe82271cf604d4114899923e22464259802901664cfa038c223024a4b1202dce970e5900de00d80190141007e00983ae8037016c00d8e7b002601942a080190016007c001808d0e3617146fe81d104be28c401b88d71a0a0da404e822a806f150400d8e7b00ca02342e28dfd03a2007c35e80ab01b20cec9608a26803f006400f800b1296006c73d800b00ca004c689864d06760e9200dc08d0daa006c17d8d20803f116401b401b8a82023400d81fd0292171400581350d7a1b54363801917ee0bcc11b88bd033e03641aa8c9b0ab9006e00c808d0daa007c35e86d30a82002c038807f00ca42cc0b18eb505e215e417d830d0036376a03fc00b011a1af436381110daa006403f82fb13b501fe2e28bf71cf20bcc0e78f81000608ea038c019011a1b5400f86bd0d8e002c642807107be044403f9291060d01fe6b988e71cbd01c604686d50da603445ec401f88b20b3a00dc071059e468a00cc00b003600641468b950112007c00d8019051a145438c807f104207dc12d893c8113007c00d8019051a18c4925828900160194044833f172a23bc1138faa8113002c5438b94803f007c00d8019051a002c5ca807f80360064146924b00fe38f4044407f80160d9200fc01b00320a34005801f03ee017c7c0836480bf002c5ca401f803600641468515003e008e00189990455007e032801b00320a349258e3d00162e542748f108033008c00c81270256006c03d809300be063400f80111c7a002c12d807f0a3614345ca8f6106561c64513407f8046006410d807b00fe17342e280d880ff006c14580190046097c113812f024e002c1908b8317c615040c540198036008c03d8019001601fa049c0190016024c03fc1350446417428a807f2541024e0fe81270f4e097c12c81231a1101ee03280670105008e008802300f60f7c95e809280f7049c095802300be006c71e809300f61004028845e8127049c095802300be08ac0098cf280bf000c989826a8047006c01181fd00ca002c1aa8cf114d1008e0fe8065024e006c71e899e8037006c0fe806500be024c01180bf00160b2c112860b233a253c198826e817f006c0fe805f05863ee48b640238b9a171406c821f13f6074409580228127006c02f82c303fa01940058b950c5a18dc044c4e9006901fe27486a708f1017e00d81fd00ca017c0058135063215043168051109202241478383068e417a02fc00b03fa04d4032826f062e0c8414386930b9a17140e486cf261a036200dc05f0106006c033c719094e13c202fc01b1cf6138c01fc0e5095100d622d86e708bd00a600590671f02230a00dc01b000601942a080130c5a22e4880401b8006006c014803f04be00d201fc59d0016090c00b801f122d00d62ce82550006002c09a823b0ed2456c6f5818d024500a600d859d0006002c0148135146e0c6411d853b03f6358c7af40298b3a002c12f88731f560d8c461401b80060194005801b172a1da434686310c6e13a41158029006a0ba419f82b511de00fc74b818d05ea3efa01fc1231ade226c1af845a806b097c23c905c8053000c005801b0ed208ac31b83191c263924513401b80ca006c01480ab007e13a401a8f86807f006c00592a113323eaa01ac0111f2e3d7a014c01b00060194005813500524a844cc822b03260c648ad40298b9a13a47bb8849035a3dfa00dc00300ca002c8bc89610456006c174831706320c8419f83910d261b3c14c88f280370844005896122f2000c03285ab065e0cc412f87a5043e0b2416581db225e035c06c85430b9a47fc57e81eb0e6e2a82001c0650016006c01a8b95000600a41358225019a0c84197805f007e45e41468e431f720e2c125405f8036000c02dc00b218100fe1148003014100a600d8003006a0c84197800b172a) (ReplayFast.packedGroup 6 0x3443a4087821a2d9c35c8a5e8103019c086812100ba3bb4580834316d5019e033805d1dda2b0a033c1210102021c24b8571137e0174086812103da077c776806702cd021e086812100ba29647988b5109c613645ab8a1707620322040c32300ba3bb45c14067917e0172006c1f71c2644cc101929b001a070404383250f5501767af805d158202240bc8abd021a04840408e81101220cc40287a31cda233c54d809f0bc20b04742861f07ea4abc2a7804f0ada2644061405d80ce0172044cabd021a04840408e81101220cc0338ab10e22401c12f8a9a81032af40428d99099e131455d8ab509c23d7c0338ab103ea0552033cf5f157a394455e8067157613140424067897e366400180671eda472c2f2406786462af42f28085062e133c2628ab50f2e2aea02fc0bd078d007e1aa801e80bb097c55840598bc21d9201fc06b006f00241c38442805303cc0ae400b800607f40018067001600a400180171d1600dc009854102464be401f84e320d604240888d210b320b1c17a81d7085222a463f403f806e15040918019002e000c0fb8e730de600fc15688d914a604747c882f51ad100fe01b8457001500de00580370032005c15b8003117e028201bc0370006138c0944037802e006415b80291a62499c01b830d00ba36a42214037805247fc57f400b8052006400180171d1613cc27881cf0de600dc00582f5007e0162005c017000600dc96480290b3a002c2c5819904d90166157902f08b500de00184f10de613cc0e780290126005c74580130a82048c17a8037211e0dfc06480cd0f8a22a472f40379a6202bc79740298032000c00b834906c204ac24f8089016a37fc0c682b70026114c0648389038a242c4d740178006005c0928036802f000c0fe809702ba0be400185ab0052020404180cd07be016400b926702422bbc57f80f10cfe47fc0b78b14802f000c01480970102033404183df00b2017c00c815d0a820aac00b8051035e02b40728dff0d76238c4e34059800600a4049815d044a02246ca8058812f000c5e680d311e20064014800b24ce02240408aff2386041c02e8e190619020634f8002802f006405f86d501ae034c06f82ab063a047417b400d801a005c04081aa809b1c44417880910661d3c40287a31cda203c0cb84c503de178416e80db07421bac74293550582401c868804d0a9e025c05d852702b2030a0a6c9231a61003e007814c8243003c09040af801e02ba0b8c00f0ddd05b6007834082cf003c57a415f801e0c620a0c00f056904fe0078768827b003c7ea4135801e241208dc00f246503262798f8909e1030606d81e70ea902360a08076805b30240168395058901561cd800880a70d6404640399a6e35642e78c488017002c00180bf026a00a411d40099a62000660481710452353c29380c1001201bc05a8387073e34fc2a6803900023b542348d6308a2352a01cc1371a9e19e444440099a86163419e82291a9e149c6478039019242bc3b9813d0cf219dc33d9267089a352c0048387073e34fc2a68a490eda17f43f487270072163408d846906ce1884029843506d62a643b884a100aa05b40d881cc8013350c0208167089a2dec2298d3f1a960f7c0048d4c827b08a46a78c8f0072350c85787750e56149c48d8d3f073e0b940b381791aa6400c74a852f151a352a064c0c90c0a310c64782291a9e04f46a98445070e04fa09ecc8f007208a46a78527027a4612064cc8f0452353c29392670a8a114c6a688031a42193c67a87ef223903061148d4f0a4e03046a984531a9a03240bb815e827b04f408d82fe827b08a46a7877b0eea1d6c395813d123605e41728d3e82bf323c2a2815f0fde0a740c2415f8a8a447467a815f030b193c69041779dc20f6a0afc1b7053a384417f40c984522204060cd4f0a4e19e40608d4d0d56057c03780c91a41057e31d8c8f20062292060c4471a9603040af41738542323a0b8cc09011235420b3c2e500ba010422c844d0a8a2dec52984fd030a2d2a07dc3eb15a900ce0da8033204502860a880a1226604dc0fb818f003239ec9a192c902ce115443b80fb01a24a2a07dc085174e2e945a8820509ae49ac5d040a182a207dc2798455014238641148577089603ec22b84fd06f6499c05991c31749028673987210e3208a40fb84f302a2115c050831b1f5505b6381868309961ad442d885510961dbc2fe867c82b3449c39a8fcd02b21e02061c58f012e00ac03b819b0e721cf46fd876d018609d411a41638762321a06cc0d9050e09da0aec00f0269053e0688c42829703440a4c9911885050e38881bc8023004416b412f8bf605c2095ceed000504a600582b0824b22ac001412380161cba088c00b1d250426005926481cb002c8fc40df854e006206bc00b1a25034e00590fe819b002c95040938526024a05fce7b000502262a1800b000607f40448041069202d43a284f10dea0bac00b805d03521a0437984f3039e12ec73b845f06c24b24246864f071102ce00c8d8480030e3c00040af87be218204ec0330ce1023617c81a281172e2c1c6406583fa000a011c1e503c203fa001c06500060d541c38019052606ca001c08b00164a844cc80230032000c905822b2586242c14240238032000c045800b25420a4c03283df004610044cc91ff1cdd008e001808b00160064149806507be))) (q (q (ReplayFast.packedGroup 6 0x7d438d80110f4e0a24011835508aa116425785ef09dd008e01e809103ea063c0ab87a7003e00ac08f878b1c920044144802700060214011800d0e360e1c0218bf30062004c7914031824217842f78e2917aa064401887c90e8201e403b80db009e187c3c682bf08ee073201ec02b004e010c07e81210d422744081888b007a000c1c38085009a273c1bb83551396058c772402b804e0e1c021808901fa04844e889d7111607fc04284d1013e0c14015409f8e22036c2688f4700560b047eb8805032a02ec05c809f045d02260908027011202f4596808501fe009402181f51ef62c2407f81e11656000c3d3815524460d5409b800d079228ba05ec08905b23e841c38043017a0214268802b01e2121c062402b8bc2036c9a882c122223a042d6802b100a39b4375824f009e31f43c48076817b3e8406140899f42009c04480bd01872c7c2438b32817b009c0448fa1017a2b5c2438ade817b021438884d1060a06543d38137045d02260488e49165a0584911800c804f0224498802681131c8477a8e731391010e0218089154d0286776800308b20a02044c15d155612544de849115423e842438aa4805300a41a480890f4e004c03780a122a60032044c0bd0692004c04480e901d602d2044c02904520d5404440bd80520e7473d83571f6e3bb42b480c306aa0214068814902422b945818b0f0bbe02f2061c029073a39ec1ab8fb70ad2035409085df1cf603dc7768113010a02f61858ee28053056c114818d0052271c0ad8408805308a40ad8dff018608a4009815b00ce01740c683490ad20284006802904be0c544eb80fd024227444de8059010900a617c8357017a00a485e86e4818708a4009815b00ce0be40c683491dda39ec08580a11bfe003405e8107005102f609089c501fa4aac4e540a18142358a05ac9d7165a125459940af93860c144eb40ad818e082a052c6ad102502060408066814301bc8014081a546020204fc0f90e6a05ec08a8498813303d4098409787be08fc0a7409382e63572044cdff0079021e2af85630c1d02061568c85001901761598d1b0019010e73d815c807b009c4e4401f80ba291c0fa821502d2060c02e80d1004a007c0fa821502d6010c06580d1017e1c6c27084e90102004c01e910907ed020606884e90086032c27081f5042a1e6438d825f02d605a40c181a10456020449b85150d8200f45f2401f801a0c7c055801f17890206115825f021d017601b8151062a010c0688e7b034204dc01280b7065e097c10a8157010a008c02e8aa701fe296c987403d86920d5405a4037817e034473d802504be00dc0a880d10086068409b80b7024200f494b805d154e274459580ff1f5e0cb46ed405d810a0174089892501cd01760908711010a06f45e9817522d900f6042812101a20f7c09b80b7097e0e4c77b8faf02860a5a01bc3550131009600a830f062200dc523818103ea029405187ab1c320094696823d00a1009600a830f006e00346a38a4703ea060405280a31c321eac06881f10b6a00f41c38024807b097c09e4037802a0c3c01b9003001900de00a81f104660344187803705c6193c925853d04be27bc01e822b05920b2c197807f0376076c77a8423186d00f600a830f006e27bc1a680d1070e03b41ef814c806f005418780218fde003200ac23303e23a2c00a8181028e029417a86f90de61bec19a81d103ea47ec010836f25a642fc48f4021802a051c0c080a505ea1bcc19a81f503e2008401f830c8043005411981470302029417a86f3066a07d48fd82bb03ba1bec051825f1d1608ac108805c802b019c009803d0de60cd40fa8093002a08ac035803703310056745825f00ce0084040803d0df21bcc37d8419002a0cd40e881f50112074c0ee80868113019c009823301a2208432c82d506ba0894044409380ce00f4379833503ea004c74582ef227602261d78c46810f084474582bb00bb411c21580b702420174025808701b60404375408795562a8c0df8a9c80cf209c15b800c807b3a2c12f81f10102004c01e806721ee0224115905f0dea1394216406783e200f400980d100ce3c2c001808105ea073c0ea832504560cd410a80450dea1bdc0438093001a4884823869c81272f4c5d7406783e2020422980670dea097c009803d01120bd40ea89f902720ebc513408983e243dc11580878a26417c910822280cf07c40688081066a004c12f803d039e107417a91f521ee08ac26e806705d90206776800306221a4c1c98e8680cf144c2bd405d864602dc4de805d01fa048427693552222000c3a784bf060620244eb8f47010901764e88e7b1389009e07e83df029500360068ab11cf60172006c00d004e0f7c1c383551cdd009e00c832300ba3bb45c1832102ce0dcc0688c54801b2b04086812103da0c8c02e8eed00ce02040068b530bbe0374043817914b24a9c7a58f311dc619fc0b687b9017602e43a887af0fca37dc783841f20c21ce43e58027099603ea043c10d00ce00345a981210bbe23f4040871303da278435286d1068a2acc90887b10ada15ac2d6848f203a1f3414d85170a0d0036033810d0242125c006834313c9003604080670242003408683430916021c2b8810d03da01745a1890114ba10841858f4b1c660d1431e863f0d561ee42d685dd09ee1dac7308b690fb20eec50b400d80ba) (ReplayFast.packedGroup 6 0x19e487840058012034400180450196004412f81710342051411980050052001c1158217002a0aa4905821706c2003a00ac2b7010215140b282f48023002400180450196028c0d0832704663b8405b80050052001c021815d1d16005401b822b0016020415b821104fe0b2c10f854502420214131813b03861784071833304a237fc19b878d01fa02bc5e98e60801705e4011815c8013000c002808500120aa422983888013002c001800500ce113c0148007241608ac004800f02ba411c74587bf22d9003e22a80a1008e08441a4825f04360864469800105fa2b345788b3313ae0d2c02991648013000c014800704560014033844f2416057c7098e8b22d900160018029000e08ac15282f9069209c40c68001191e05fc4ea8005065e097c0088e7b18a50016090821102be27144e082d12199000e00480050026000c113803b00cd002600180050026454c0138005044e003c12f82930026000c13880071c0e08243bc881500620024032858300660a0c0fc8849008100ce001800700c618644ca8443009900c6604838711d2302c1c68397188e0a8c69c8eed0149009e00280030026454c0028f2904f609fc113800f04be000c00982b7000e009c57b80651e4a160c4208ddb02a61f14489827c804f0e1c48c808b000e22cc77380608013048409780cf158a2b8c57f89c70ac23f648d44005801e000c003822b042e001400680311bce00fa002c293000a0aa494880071efa367c1048779102a302469d8d370cf20382002c00f000e08ac10d823b0492000c033862d00124a440c68007045600147b389c6800b0a4c7be812d0ee637ec6668005106a06bc69740059b3a0a4c7be812d0ef61d6c3b98dfb000e15446668c09191e34e473f901f02f605f408b800501363dcc03a400f807a003c0138de70006057405f803302f2008e01180aa80673a2c2b4804304e200cc082804f045a3a2c2b48121009617847428e6d105a37c405a404fa18a0484042804b17a617848688ac9165627445908197018100ce7458569008609c403185150a1a04fc01980110242021402580b500b22b245958a5b0181013669c88591a7500f601380070456411c001815d1d16304c1d580ab050900ee006803d007600640c8800704161dec026829f181232f46ae8c0b19ee201c2e783df02f224b4621404d8f8e303c29a8d2a804f009c7948003000e05747458e4922d9009e0078003000e009c0ae8e8b009339242288e74804f001c11582c9001e000c0ae8049000e08ac10f80bf0a8e00cc04281211c92007c745821d00864d241398027052e3ebc8b68c4701b61c4402f82471c26465422583cb0eb9009e6cf800717e6082c3bd87c7004d0126006803fa522110c01ecd331a3900ce38d82b8804f001c6078d73109a3472007c00300ce004c018800f0526001c0289047031a304c1d589c7012e3cb40134031800e00346048c8f053a34746b983991bb5003e13d82930006019c00980070086057474587830062195c0074031a3462374015c011138d003e0428121000e02bc14b8faf004e124c16e8f2c8013001c8d18dda800700241138003054a049c007833104be00c42da8e3d1042146c09f8135002205e40154031800e3ee4724802b9cf645b2007c0090026000c1528daf001e16d471e851b027e116c1c3835701e60c84220839309d20f54059892300dd003e00180091b5e089c007802b0b0615fc001800701e63ee4152831701b203bc235402b86ae0022007c009044e3ee400182a5000e04fc87082e106ae347c6dd914f0dfa3f8a004c007075e001c11580030012379c10b8451001e0cbc724802a801f000c00480070456057c6f34009a522110c69d8d370cf22bfa001c003054e003c00480250339003e0078331065e001c024800300260634153862d22f2014412f87a505920b2c32781db006204cc1d7802a806301fc130811a805706e468f400f8006004c00383af0006037c04c80070aa2004c6ce820b0ef61d1c00791ff1b1e110c64783ef199a00cc61f400f8006037c15380070aa2004c6ce820b0ef61f1c0c680f505f212fc8ff807d1602003c22184e309ae34e42d98942801f001c0c6800f202a009a007c9f71c9e283a004c0f5054e0c82001c00900060034221800e8007000c0c880070aa20a4c107877b0f8e4054698402799163022004c007001200345fc8397001d00260048d3105263cbc1ef80d0801f05cc69d400980120a4c00c8c8f01260a8400780b080130024001c0031d9201ea004cd31149a001c72c8f2e800f00fc035802b000e006401381a5045244ec0548031069a003400489ef0fdd0026013913b014e0d340d28a5304520894035815d12e200248e184428063001c006806b0126323c00482a11ab6023c6a4402780d600ac0358009000e006401e400f86a6312a003c00702a201ac015800f0099001e01f8006801f0a4c02b400780d600ac0188e7b009a00c47768027044a057412481210452020c3c281791b3a0a4c0688c2b041e1dcc3bf8b0507e2494c109800f000e1d64656404d8062009c776808301a24a2c4f44041847231ea018c22900d600c4026804116f6499c5868121165603c46f78084809b00c40688d31000600f69458732806301ac013802b86920002013c29300e5008e0ae8011804e000c01e802b0f16047c00680911c92)) (q (ReplayFast.packedGroup 4 0x640048007003600440098a7b0071006e0008007148e051c02d40178002346c0098c92800700240068003001e001c00b82951329005e00085bd19dd000e00385690a5a00240068001000600640ae82490476016c5238bf3002242bc22b87730ef637ec3e383ef23fe090400b883b1811005e66691311a7100560008007070e293c60940118002001c23780690402173c714400f800e3022005cd73052a33ea004c00d00020b9a002c0011a8d000e010800180120004002800d003e006c0028001001200946cd801f04be000c0148007065e0cc473d822b0f4a063473a4009800600140048459001a003c00d4001801600140018459002200340148349000e097c00a89ef0002323c6fc829d181a00aa00ac00b01da000a005c011000a000c12f801500ce113c005845500690056008825f000a00340018029000e0cbc198822b0f4a400c72486e68023001400480030032001c22c8dd7001a00a41a4800f0002323c4328df9053a14cc61e8c0d04161dec04e84530059003e002806d0013000c0048067008e00140068029000e08ac0ae823b042e08645e28627064a18d2004c003000a003400b9003008e00a422a8349000e08ac0ae815f0282092411d85b51f7e234c30c82d90002025401780ad0ee61de46fd88150462336c66a8cd919ae) (ReplayFast.packedGroup 3 0xe3024002800305263df40008d30800b2544000c0050006000400e8a6e800b323c0028df9005e000c149800100ba081c3bd873f0eb600240468007002647fa004c0290002046468c4005800e15a40018293000a47fc45b4005991e0d24003802f00060a4c103877b0e7e1d6c6ff80550119000e0068005002e0064001801f04be001c00480110026014400a8038800b00340008ddd000e15a4115800304be003419780050032002c00f801105be021c024893d00e10016006800b08b20012005c007001e06341cd8df90055000e00680010006006c6ef80130015006e0068003002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28110 : (runProg 6 (evenMask 217) (s28110,get4 s28110 0) p28110).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h78 h82 h84 h86 h88 h92 h104 h106 h108 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have u18 := (R (R (R (R (R Z7231 u28 28) u40 40) u82 82) u92 92) u104 104)
  have u44 := (R (R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104) u108 108)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s28110 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5008,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1967,Z6744,Z1967,Z1967⟩,(R Z2881 u24 24)⟩,⟨⟨(R u84 Z175 84),(R Z4042 u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1267,(R (R Z5163 u78 78) u124 124),Z1267,Z1267⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7075 u40 40) u104 104),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u63 Z3126 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4391,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1506,(R (R Z5381 u22 22) u86 86),Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z7586,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3264⟩,⟨⟨(R u44 Z583 44),(R (R Z4788 u22 22) u86 86),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1814,(R Z5715 u124 124),Z1814,Z1814⟩,⟨(R u84 Z2686 84),Z7739,(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z953 84),(R Z5027 u124 124),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2015,(R (R Z6866 u40 40) u104 104),Z2015,Z2015⟩,(R u49 Z2929 49)⟩,⟨⟨(R u1 Z213 1),Z4104,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u18 Z1308 18),(R (R Z5317 u22 22) u86 86),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2313,Z7137,Z2313,Z2313⟩,Z3177⟩,⟨⟨Z429,Z4539,Z429,Z429⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R Z5408 u22 22) u86 86),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u113 Z2537 113),(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z657 79),Z4894,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1854,Z5756,Z1854,Z1854⟩,⟨(R u113 Z2739 113),Z7768,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5076 u22 22) u78 78) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u106 Z2115 106),(R (R Z6973 u28 28) u92 92),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z2978⟩,⟨⟨(R Z270 u22 22),(R Z4174 u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1361,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1361,Z1361⟩,⟨Z2350,(R (R Z7346 u40 40) u104 104),Z2350,Z2350⟩,Z3210⟩,⟨⟨(R Z483 u42 42),Z4612,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5486 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z7659 u28 28) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3359⟩,⟨⟨Z695,(R (R Z4939 u22 22) u86 86),Z695,Z695⟩,⟨Z1899,Z5803,Z1899,Z1899⟩,⟨Z2781,Z7817,Z2781,Z2781⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5110 u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u106 Z2186 106) u108 108),Z6999,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u15 Z318 15),(R (R Z4290 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1478,(R (R Z5362 u22 22) u86 86),Z1478,Z1478⟩,⟨Z2382,(R (R Z7461 u40 40) u104 104),Z2382,Z2382⟩,Z3227⟩,⟨⟨(R u15 Z524 15),(R Z4714 u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1761,Z5555,Z1761,Z1761⟩,⟨(R u113 Z2634 113),(R (R Z7690 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3452⟩,⟨⟨(R u15 Z760 15),Z4969,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1929,Z5863,Z1929,Z1929⟩,(R u63 Z2815 63),Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),Z5012,(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z1971 u104 104),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R Z2885 u24 24) u40 40)⟩,⟨⟨(R u84 Z183 84),(R (R Z4058 u22 22) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1282,(R Z5183 u78 78),Z1282,Z1282⟩,⟨(R u44 Z2249 44),(R (R Z7107 u28 28) u92 92),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u88 Z385 88),Z4408,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1513,(R (R Z5386 u22 22) u86 86),Z1513,Z1513⟩,⟨(R u113 Z2525 113),(R (R Z7590 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z613 u108 108),(R (R Z4795 u22 22) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u44 Z1820 44),(R Z5723 u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2700,Z7744,Z2700,Z2700⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5044,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z6889 u28 28) u92 92),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u113 Z2943 113)⟩,⟨⟨(R u65 Z227 65),(R Z4116 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,(R (R Z5324 u22 22) u86 86),Z1324,Z1324⟩,⟨Z2326,(R (R Z7154 u40 40) u104 104),Z2326,Z2326⟩,Z3189⟩,⟨⟨(R u65 Z441 65),Z4566,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1629 u28 28) u31 31),(R (R Z5412 u22 22) u86 86),(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,⟨(R u49 Z2543 49),(R (R Z7641 u28 28) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3319⟩,⟨⟨(R Z669 u78 78),(R Z4907 u78 78),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1867 u104 104),Z5774,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2750,(R (R Z7779 u40 40) u104 104),Z2750,Z2750⟩,Z3594⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3858,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1129,(R (R (R Z5080 u22 22) u78 78) u86 86),Z1129,Z1129⟩,⟨(R u106 Z2168 106),(R (R Z6979 u28 28) u92 92),(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R Z2990 u42 42)⟩,⟨⟨Z286,(R Z4188 u78 78),Z286,Z286⟩,⟨Z1381,(R (R Z5348 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2357,(R (R Z7379 u40 40) u104 104),Z2357,Z2357⟩,Z3215⟩,⟨⟨(R u106 Z489 106),(R Z4644 u124 124),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1712,Z5533,Z1712,Z1712⟩,⟨(R u49 Z2595 49),(R (R Z7666 u28 28) u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3380⟩,⟨⟨(R u15 Z731 15),(R (R Z4943 u22 22) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1906,Z5810,Z1906,Z1906⟩,⟨Z2791,(R (R Z7827 u40 40) u104 104),Z2791,Z2791⟩,Z3641⟩⟩,⟨⟨⟨Z139,Z3884,Z139,Z139⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5139 u78 78),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u44 Z2191 44),(R (R Z7009 u40 40) u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z4300 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1482,(R (R Z5367 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u106 Z2391 106),(R (R Z7473 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z544 79),(R Z4724 u124 124),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1788,Z5561,Z1788,Z1788⟩,⟨Z2647,Z7697,Z2647,Z2647⟩,Z3462⟩,⟨⟨(R u15 Z764 15),Z4975,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1933,(R Z5869 u124 124),Z1933,Z1933⟩,(R u127 Z2837 127),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,Z5018,Z917,Z917⟩,⟨Z1975,Z6835,Z1975,Z1975⟩,(R u88 Z2898 88)⟩,⟨⟨(R u84 Z187 84),Z4072,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1287,(R Z5187 u78 78),Z1287,Z1287⟩,⟨(R u44 Z2259 44),(R (R Z7112 u28 28) u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u88 Z396 88),Z4460,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1530,(R (R Z5393 u22 22) u86 86),Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z7599,(R u113 Z2529 113),(R u113 Z2529 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4816,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u44 Z1827 44),(R Z5741 u124 124),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2712 49),(R (R Z7751 u40 40) u104 104),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1044 u17 17) u22 22),Z5050,(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2099,Z6895,Z2099,Z2099⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z238 65),(R Z4136 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1337 u92 92),(R (R Z5329 u22 22) u86 86),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2330,(R (R Z7320 u28 28) u92 92),Z2330,Z2330⟩,Z3197⟩,⟨⟨(R u65 Z450 65),Z4576,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1647 88),(R (R Z5416 u22 22) u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2547 49),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3325⟩,⟨⟨Z683,(R Z4915 u78 78),Z683,Z683⟩,⟨Z1871,Z5779,Z1871,Z1871⟩,⟨Z2765,Z7795,Z2765,Z2765⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3866,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1154 u24 24) u31 31),(R (R (R Z5085 u22 22) u78 78) u86 86),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u106 Z2172 106),(R (R Z6985 u40 40) u104 104),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u106 Z3001 106)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4260 u22 22) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5353 u22 22) u86 86),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2364,(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),Z2364,Z2364⟩,Z3219⟩,⟨⟨(R u106 Z501 106),(R Z4686 u124 124),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R Z1736 u42 42),Z5542,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2609 49),(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3397⟩,⟨⟨(R u79 Z743 79),(R (R Z4948 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1913,(R Z5814 u124 124),Z1913,Z1913⟩,⟨(R Z2801 u86 86),(R (R Z7831 u40 40) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3649⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3976,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1235,(R Z5148 u78 78),Z1235,Z1235⟩,⟨(R u44 Z2198 44),(R (R Z7018 u40 40) u104 104),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z344 79),(R (R Z4310 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1495 u95 95),(R (R Z5372 u22 22) u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R Z7569 u28 28) u92 92),(R (R (R Z2501 u104 104) u108 108) u111 111),(R (R (R Z2501 u104 104) u108 108) u111 111)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u79 Z555 79),Z4740,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1798,Z5581,Z1798,Z1798⟩,⟨Z2664,(R (R Z7714 u40 40) u104 104),Z2664,Z2664⟩,Z3467⟩,⟨⟨(R u15 Z768 15),Z4991,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1943,Z6720,Z1943,Z1943⟩,(R u127 Z2847 127),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3793,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z949 84),Z5023,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1990,Z6855,Z1990,Z1990⟩,Z2912⟩,⟨⟨(R u1 Z201 1),Z4088,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u18 Z1297 18),(R (R Z5192 u78 78) u124 124),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u44 (R Z2264 u42 42) 44),(R (R Z7121 u40 40) u104 104),(R u44 (R Z2264 u42 42) 44),(R u44 (R Z2264 u42 42) 44)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z414 1),Z4492,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1548 u86 86),(R (R Z5404 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2533 113),(R (R Z7615 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z630 15),Z4871,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1834,Z5747,Z1834,Z1834⟩,⟨(R u113 Z2731 113),Z7758,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3832,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1064,(R Z5054 u124 124),Z1064,Z1064⟩,⟨(R Z2108 u42 42),Z6960,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z2961⟩,⟨⟨Z249,(R Z4156 u78 78),Z249,Z249⟩,⟨Z1341,(R (R Z5334 u22 22) u86 86),Z1341,Z1341⟩,⟨(R Z2344 u111 111),(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),(R Z2344 u111 111),(R Z2344 u111 111)⟩,Z3202⟩,⟨⟨Z471,Z4588,Z471,Z471⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5426,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z7650 u28 28) u92 92),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3351⟩,⟨⟨Z691,(R (R Z4919 u78 78) u124 124),Z691,Z691⟩,⟨Z1893,Z5785,Z1893,Z1893⟩,⟨(R Z2776 u22 22),(R (R Z7802 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1161 88),(R Z5105 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2182 106),Z6993,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z3013 u124 124)⟩,⟨⟨(R u15 Z305 15),(R (R Z4272 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1447,(R (R Z5358 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2376,(R (R Z7432 u28 28) u92 92),Z2376,Z2376⟩,Z3223⟩,⟨⟨(R u15 Z513 15),Z4696,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u106 Z1752 106),Z5547,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2623 113),(R (R Z7685 u28 28) u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3417⟩,⟨⟨(R u79 Z751 79),Z4952,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1920,(R Z5858 u124 124),Z1920,Z1920⟩,(R Z2805 u86 86),Z3668⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4016,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1260 u17 17),(R (R Z5155 u78 78) u124 124),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2235,Z7025,Z2235,Z2235⟩,(R u44 Z3085 44)⟩,⟨⟨Z354,Z4356,Z354,Z354⟩,⟨Z1500,(R (R Z5377 u22 22) u86 86),Z1500,Z1500⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R Z7574 u28 28) u92 92),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,(R u127 Z3253 127)⟩,⟨⟨Z565,(R Z4757 u78 78),Z565,Z565⟩,⟨Z1809,(R Z5707 u124 124),Z1809,Z1809⟩,⟨(R Z2672 u20 20),Z7727,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3493⟩,⟨⟨(R u79 Z792 79),Z5003,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1956,(R (R Z6736 u28 28) u92 92),Z1956,Z1956⟩,Z2855,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5009,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1968,(R (R Z6786 u40 40) u104 104),Z1968,Z1968⟩,(R (R Z2882 u24 24) u40 40)⟩,⟨⟨(R u84 Z177 84),(R Z4044 u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1268,(R Z5164 u78 78),Z1268,Z1268⟩,⟨(R Z2241 u111 111),Z7096,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u63 Z3127 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4392,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1507,(R (R Z5382 u22 22) u86 86),Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z7587,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3265 63)⟩,⟨⟨Z593,(R (R Z4789 u22 22) u86 86),Z593,Z593⟩,⟨Z1815,Z5719,Z1815,Z1815⟩,⟨(R u84 Z2689 84),Z7740,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z969,Z5028,Z969,Z969⟩,⟨Z2022,(R (R Z6867 u40 40) u104 104),Z2022,Z2022⟩,(R u49 Z2932 49)⟩,⟨⟨(R u65 Z221 65),Z4108,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1311 u28 28),(R (R Z5319 u22 22) u86 86),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2317 u47 47),(R (R Z7145 u40 40) u104 104),(R Z2317 u47 47),(R Z2317 u47 47)⟩,Z3183⟩,⟨⟨(R u65 Z434 65),(R Z4546 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1606,(R (R Z5409 u22 22) u86 86),Z1606,Z1606⟩,⟨(R u113 Z2538 113),(R (R Z7637 u28 28) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u79 Z658 79),Z4897,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1860,Z5757,Z1860,Z1860⟩,⟨(R u113 Z2743 113),Z7774,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5077 u22 22) u78 78) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u106 Z2116 106),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R Z2986 u42 42)⟩,⟨⟨(R Z272 u22 22),(R Z4176 u78 78),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5339 u22 22) u86 86),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2351,Z7349,Z2351,Z2351⟩,Z3211⟩,⟨⟨(R Z484 u42 42),(R Z4616 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5513,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2573 113),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3372⟩,⟨⟨(R u15 Z726 15),(R (R Z4940 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1900,(R Z5805 u124 124),Z1900,Z1900⟩,⟨Z2782,(R (R Z7819 u40 40) u104 104),Z2782,Z2782⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3880,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5111 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2187 106),Z7001,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u63 Z3030 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z4292 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1479,(R (R Z5363 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u106 Z2385 106),(R (R Z7470 u40 40) u104 104),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3228⟩,⟨⟨(R u15 Z531 15),(R Z4716 u124 124),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z5556,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z7691,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3456⟩,⟨⟨(R u15 Z761 15),Z4970,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1930,(R Z5864 u124 124),Z1930,Z1930⟩,(R u63 Z2824 63),Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3762,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z5015,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z1972 u104 104),(R (R Z6828 u28 28) u92 92),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2886⟩,⟨⟨(R u84 Z184 84),(R (R Z4059 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1283,(R Z5184 u78 78),Z1283,Z1283⟩,⟨(R u44 Z2250 44),(R (R Z7108 u28 28) u92 92),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u63 Z3140 63)⟩,⟨⟨Z390,Z4436,Z390,Z390⟩,⟨Z1516,(R (R Z5387 u22 22) u86 86),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z7591,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4796 u22 22) u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1821,Z5724,Z1821,Z1821⟩,⟨(R u49 Z2701 49),Z7746,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5045 u124 124),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6891,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u113 Z2946 113)⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,(R (R (R Z5325 u22 22) u86 86) u124 124),Z1333,Z1333⟩,⟨Z2327,(R (R Z7155 u40 40) u104 104),Z2327,Z2327⟩,Z3194⟩,⟨⟨(R u65 Z446 65),Z4568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R (R Z5413 u22 22) u86 86) u124 124),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u49 Z2544 49),(R (R Z7642 u28 28) u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3320⟩,⟨⟨Z677,(R Z4909 u78 78),Z677,Z677⟩,⟨(R Z1868 u108 108),Z5775,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2753,(R (R Z7781 u40 40) u104 104),Z2753,Z2753⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1141,(R (R (R Z5082 u22 22) u78 78) u86 86),Z1141,Z1141⟩,⟨(R u106 Z2169 106),(R (R Z6981 u28 28) u92 92),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R Z2991 u42 42)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4254 u22 22) u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1382,(R (R Z5349 u22 22) u86 86),Z1382,Z1382⟩,⟨Z2358,(R (R Z7381 u40 40) u104 104),Z2358,Z2358⟩,Z3216⟩,⟨⟨(R u106 Z495 106),Z4676,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1733 u42 42),Z5537,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2596 49),(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3392⟩,⟨⟨(R u15 Z732 15),(R (R Z4944 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1907,Z5811,Z1907,Z1907⟩,⟨Z2793,(R (R Z7828 u40 40) u104 104),Z2793,Z2793⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5143 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u44 Z2192 44),Z7010,(R u44 Z2192 44),(R u44 Z2192 44)⟩,(R u127 Z3056 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z4302 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1483,(R (R Z5369 u22 22) u86 86),Z1483,Z1483⟩,⟨(R Z2398 u78 78),Z7478,(R Z2398 u78 78),(R Z2398 u78 78)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z545 79),(R Z4732 u124 124),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1789,Z5565,Z1789,Z1789⟩,⟨Z2652,Z7704,Z2652,Z2652⟩,Z3463⟩,⟨⟨(R u15 Z765 15),Z4981,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1934,(R Z5871 u124 124),Z1934,Z1934⟩,(R u127 Z2840 127),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3767,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5019 u124 124),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1976 u104 104),Z6839,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u88 Z2900 88)⟩,⟨⟨Z189,Z4078,Z189,Z189⟩,⟨Z1288,(R (R Z5188 u78 78) u124 124),Z1288,Z1288⟩,⟨(R u44 Z2260 44),(R (R Z7115 u28 28) u92 92),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z401 u104 104),(R Z4464 u124 124),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1533,(R (R Z5394 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u113 Z2530 113),Z7604,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3273 63)⟩,⟨⟨Z618,Z4849,Z618,Z618⟩,⟨Z1828,Z5743,Z1828,Z1828⟩,⟨(R u49 Z2717 49),(R (R Z7752 u40 40) u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1046 u17 17) u22 22),Z5051,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2104 u42 42),Z6921,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z239 65),(R Z4140 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5330 u22 22) u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2338,Z7321,Z2338,Z2338⟩,Z3199⟩,⟨⟨(R u65 Z452 65),Z4580,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1652 88),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R (R Z7646 u28 28) u92 92),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3326⟩,⟨⟨Z688,(R Z4916 u78 78),Z688,Z688⟩,⟨Z1873,(R Z5781 u124 124),Z1873,Z1873⟩,⟨Z2767,(R (R Z7799 u40 40) u104 104),Z2767,Z2767⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1156 88),(R (R (R (R Z5086 u22 22) u78 78) u86 86) u124 124),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2179 106),Z6986,(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u106 Z3008 106)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4262 u22 22) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5354 u22 22) u86 86),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2368,(R (R Z7428 u28 28) u92 92),Z2368,Z2368⟩,Z3220⟩,⟨⟨(R u106 Z505 106),(R Z4688 u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1737 u42 42),Z5543,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2610 49),(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3399⟩,⟨⟨(R u79 Z744 79),(R (R Z4949 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1917,Z5853,Z1917,Z1917⟩,⟨(R Z2802 u86 86),(R (R Z7832 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3651⟩⟩,⟨⟨⟨Z163,(R (R Z3986 u22 22) u86 86),Z163,Z163⟩,⟨Z1236,(R Z5151 u78 78),Z1236,Z1236⟩,⟨Z2229,(R (R Z7019 u40 40) u104 104),Z2229,Z2229⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z346 79),Z4316,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1496 u95 95),(R (R Z5373 u22 22) u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R Z7570 u28 28) u92 92),(R (R (R Z2502 u104 104) u108 108) u111 111),(R (R (R Z2502 u104 104) u108 108) u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z556 79),Z4747,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,Z5604,Z1799,Z1799⟩,⟨(R Z2669 u20 20),(R (R Z7715 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3488⟩,⟨⟨(R u79 Z789 79),Z4999,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1944,Z6721,Z1944,Z1944⟩,(R u127 Z2849 127),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3794,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),Z5024,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1998 u40 40) u47 47),(R (R Z6856 u40 40) u104 104),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R u49 Z2920 49)⟩,⟨⟨(R u1 Z206 1),Z4092,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1298,(R (R Z5313 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2300,Z7122,Z2300,Z2300⟩,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z415 1),Z4494,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1549 u78 78),(R (R Z5405 u22 22) u86 86),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u113 Z2534 113),(R (R Z7617 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z631 15),Z4872,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u44 Z1838 44),(R Z5748 u124 124),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2732 113),Z7764,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3837,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1065,Z5055,Z1065,Z1065⟩,⟨(R u106 Z2110 106),Z6962,(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z2965⟩,⟨⟨Z258,(R Z4168 u78 78),Z258,Z258⟩,⟨Z1355,(R (R Z5335 u22 22) u86 86),Z1355,Z1355⟩,⟨(R Z2345 u111 111),(R (R Z7339 u28 28) u92 92),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3203⟩,⟨⟨Z480,Z4592,Z480,Z480⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5427,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2568 113),(R (R Z7651 u28 28) u92 92),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3352⟩,⟨⟨Z692,(R Z4920 u78 78),Z692,Z692⟩,⟨Z1894,(R Z5786 u124 124),Z1894,Z1894⟩,⟨(R Z2777 u22 22),Z7806,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1162 88),(R Z5106 u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z6994 u40 40) u104 104),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,Z3018⟩,⟨⟨(R u15 Z308 15),(R (R Z4274 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1465,(R (R Z5359 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2377,(R (R Z7433 u28 28) u92 92),Z2377,Z2377⟩,Z3224⟩,⟨⟨(R u15 Z517 15),(R Z4704 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u106 Z1753 106),Z5548,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2624 113),(R (R Z7686 u28 28) u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3418⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4955,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1922,Z5859,Z1922,Z1922⟩,Z2806,Z3670⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4028,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1262,(R Z5156 u78 78),Z1262,Z1262⟩,⟨(R (R Z2236 u108 108) u111 111),Z7026,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u44 Z3088 44)⟩,⟨⟨(R Z374 u24 24),(R Z4364 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1501,(R (R Z5378 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u49 Z2509 49),(R (R Z7575 u28 28) u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3254 127)⟩,⟨⟨Z567,(R (R Z4784 u22 22) u86 86),Z567,Z567⟩,⟨Z1811,Z5708,Z1811,Z1811⟩,⟨(R Z2673 u20 20),Z7733,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3495⟩,⟨⟨(R u79 Z793 79),Z5004,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1957,Z6737,Z1957,Z1957⟩,Z2859,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5010 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1969,(R (R Z6811 u40 40) u104 104),Z1969,Z1969⟩,(R (R Z2883 u24 24) u40 40)⟩,⟨⟨(R u84 Z179 84),(R Z4050 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1273,(R Z5179 u78 78),Z1273,Z1273⟩,⟨(R u44 Z2247 44),(R (R Z7100 u40 40) u104 104),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4400,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1510,(R (R Z5384 u22 22) u86 86),Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z7588,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3266 63)⟩,⟨⟨Z602,(R (R Z4791 u22 22) u86 86),Z602,Z602⟩,⟨Z1817,Z5720,Z1817,Z1817⟩,⟨(R u84 Z2692 84),(R (R Z7741 u40 40) u104 104),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3814,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5042,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z6868 u40 40) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,Z2935⟩,⟨⟨(R u65 Z225 65),Z4112,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1320,(R (R Z5321 u22 22) u86 86),Z1320,Z1320⟩,⟨(R Z2318 u47 47),Z7146,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3184⟩,⟨⟨(R u65 Z437 65),Z4554,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z5410 u22 22) u86 86) u124 124),(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,⟨(R u113 Z2540 113),(R (R Z7639 u28 28) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3317⟩,⟨⟨(R u79 Z659 79),Z4900,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5759 u124 124),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2744 113),Z7775,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3849,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R (R (R Z5078 u22 22) u78 78) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,(R (R Z6976 u28 28) u92 92),Z2135,Z2135⟩,(R Z2988 u42 42)⟩,⟨⟨(R Z273 u22 22),(R Z4180 u78 78),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5342 u22 22) u86 86),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2352,Z7351,Z2352,Z2352⟩,Z3212⟩,⟨⟨(R Z485 u42 42),Z4620,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5522,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z7661 u28 28) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3375⟩,⟨⟨(R u15 Z727 15),(R (R Z4941 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1901,Z5807,Z1901,Z1901⟩,⟨Z2787,(R (R Z7820 u40 40) u104 104),Z2787,Z2787⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3881,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1216 88),(R Z5128 u78 78),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R u106 Z2188 106) u108 108),Z7007,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,(R u63 Z3031 63)⟩,⟨⟨(R u79 Z331 79),(R (R Z4294 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1480,(R (R Z5364 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u106 Z2386 106),(R (R Z7471 u40 40) u104 104),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3229⟩,⟨⟨(R u79 Z539 79),Z4720,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1783,Z5558,Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z7693,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3458⟩,⟨⟨(R u15 Z762 15),Z4971,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1931,Z5865,Z1931,Z1931⟩,(R u63 Z2826 63),Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z5016,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R Z1973 u104 104),Z6829,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u88 Z2889 88)⟩,⟨⟨Z185,Z4064,Z185,Z185⟩,⟨Z1285,(R (R Z5185 u78 78) u124 124),Z1285,Z1285⟩,⟨(R u44 Z2251 44),(R (R Z7109 u28 28) u92 92),(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u127 Z3151 127)⟩,⟨⟨(R u88 Z391 88),Z4446,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1519,(R (R (R Z5388 u22 22) u86 86) u124 124),Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z7595,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R (R (R Z4797 u22 22) u86 86) u124 124),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨Z1822,(R Z5730 u124 124),Z1822,Z1822⟩,⟨(R u49 Z2706 49),(R (R Z7748 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5046,Z1023,Z1023⟩,⟨(R Z2029 u111 111),Z6892,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4126 u22 22) u78 78) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z5326 u22 22) u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2328,(R (R Z7156 u40 40) u104 104),Z2328,Z2328⟩,Z3195⟩,⟨⟨(R u65 Z447 65),Z4572,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R Z5414 u22 22) u86 86),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R (R Z7643 u28 28) u92 92),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3323⟩,⟨⟨Z679,(R Z4910 u78 78),Z679,Z679⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5777 u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2755,Z7786,Z2755,Z2755⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3861,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1142,(R (R (R Z5083 u22 22) u78 78) u86 86),Z1142,Z1142⟩,⟨(R u106 Z2170 106),Z6982,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u106 Z2997 106)⟩,⟨⟨(R Z295 u78 78),(R (R Z4258 u22 22) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1383,(R (R Z5351 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2362,(R (R Z7424 u28 28) u92 92),Z2362,Z2362⟩,Z3217⟩,⟨⟨Z499,Z4678,Z499,Z499⟩,⟨(R Z1734 u42 42),Z5538,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2597 49),(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3394⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z4946 u22 22) u86 86),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1911,(R Z5812 u124 124),Z1911,Z1911⟩,⟨Z2796,(R (R Z7829 u40 40) u104 104),Z2796,Z2796⟩,Z3644⟩⟩,⟨⟨⟨Z146,Z3886,Z146,Z146⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5144 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u44 Z2193 44),Z7012,(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1491,(R (R Z5370 u22 22) u86 86),Z1491,Z1491⟩,⟨Z2454,(R (R Z7567 u28 28) u92 92),Z2454,Z2454⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z550 79),(R Z4733 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1796,Z5573,Z1796,Z1796⟩,⟨Z2658,Z7706,Z2658,Z2658⟩,Z3464⟩,⟨⟨(R u15 Z766 15),Z4985,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1941,Z6713,Z1941,Z1941⟩,(R u127 Z2841 127),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3773,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z5020,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1977,(R (R Z6841 u40 40) u104 104),Z1977,Z1977⟩,(R u88 Z2903 88)⟩,⟨⟨Z194,Z4084,Z194,Z194⟩,⟨(R u18 Z1293 18),(R Z5189 u78 78),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u44 Z2261 44),(R (R Z7117 u28 28) u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u1 Z408 1),Z4468,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1539,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1539,Z1539⟩,⟨(R u113 Z2531 113),(R (R Z7612 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z621 15),Z4850,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u44 Z1832 44),(R Z5745 u124 124),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u49 Z2719 49),(R (R Z7753 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3563⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3830,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5052 u124 124),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2105 u42 42),(R (R Z6925 u40 40) u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u113 Z2956 113)⟩,⟨⟨Z244,(R Z4146 u78 78),Z244,Z244⟩,⟨(R Z1339 u82 82),(R (R Z5331 u22 22) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2342 u111 111),(R (R Z7332 u28 28) u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3200⟩,⟨⟨Z455,(R Z4582 u124 124),Z455,Z455⟩,⟨(R (R Z1655 u92 92) u95 95),Z5420,(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u49 Z2549 49),(R (R Z7648 u28 28) u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3327⟩,⟨⟨Z689,(R Z4917 u78 78),Z689,Z689⟩,⟨Z1885,Z5782,Z1885,Z1885⟩,⟨Z2774,(R (R Z7800 u40 40) u104 104),Z2774,Z2774⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3873,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5087 u22 22) u78 78) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2180 106),Z6990,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3009⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4266 u22 22) u86 86),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R Z5355 u22 22) u86 86),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2373 u42 42),(R (R Z7430 u28 28) u92 92),(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3221⟩,⟨⟨(R Z506 u78 78),Z4692,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u106 Z1749 106),Z5545,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2621 113),(R (R Z7683 u28 28) u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3403⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4950 u22 22) u86 86) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,(R Z5855 u124 124),Z1918,Z1918⟩,⟨(R Z2803 u86 86),Z7852,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3661⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3996,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1254,(R Z5152 u78 78),Z1254,Z1254⟩,⟨Z2230,(R (R Z7020 u40 40) u104 104),Z2230,Z2230⟩,(R Z3068 u124 124)⟩,⟨⟨Z349,Z4320,Z349,Z349⟩,⟨(R Z1497 u95 95),(R (R Z5374 u22 22) u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2503 u108 108) u111 111),(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z557 79),Z4748,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1800,(R Z5661 u124 124),Z1800,Z1800⟩,⟨(R Z2670 u20 20),(R (R Z7716 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3489⟩,⟨⟨(R u79 Z790 79),Z5001,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1950 u40 40),(R (R Z6724 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u127 Z2850 127),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3800,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z951 84),Z5025,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6863 u40 40) u104 104),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,(R u49 Z2921 49)⟩,⟨⟨(R u1 Z207 1),Z4098,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u18 Z1305 18),(R (R Z5314 u22 22) u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2303,Z7127,Z2303,Z2303⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z424 1),Z4500,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R (R Z5406 u22 22) u86 86) u124 124),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 Z2535 113),(R (R Z7633 u28 28) u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z634 15),(R Z4874 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1847,(R Z5752 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2733 113),Z7766,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3842,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1069,(R (R (R Z5073 u22 22) u78 78) u86 86),Z1069,Z1069⟩,⟨(R u106 Z2112 106),(R (R Z6971 u28 28) u92 92),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z2966⟩,⟨⟨Z262,(R Z4170 u78 78),Z262,Z262⟩,⟨Z1356,(R (R Z5336 u22 22) u86 86),Z1356,Z1356⟩,⟨(R Z2347 u111 111),(R (R Z7342 u28 28) u92 92),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3208⟩,⟨⟨(R Z481 u42 42),Z4604,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5462 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),(R (R Z7652 u28 28) u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3353⟩,⟨⟨Z693,(R (R Z4937 u22 22) u86 86),Z693,Z693⟩,⟨Z1896,(R Z5788 u124 124),Z1896,Z1896⟩,⟨(R Z2778 u22 22),Z7807,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3877,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1181 u95 95),(R Z5107 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R (R u106 Z2184 106) u108 108),Z6995,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,(R u63 Z3019 63)⟩,⟨⟨(R u15 Z309 15),(R (R Z4278 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1470 u31 31),(R (R Z5360 u22 22) u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u106 Z2379 106),(R (R Z7437 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3225⟩,⟨⟨(R u15 Z518 15),Z4708,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u106 Z1755 106),Z5550,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2632 113),(R (R Z7687 u28 28) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3420⟩,⟨⟨Z758,Z4958,Z758,Z758⟩,⟨Z1923,(R Z5860 u124 124),Z1923,Z1923⟩,(R u63 Z2811 63),Z3677⟩⟩,⟨⟨⟨Z172,Z4034,Z172,Z172⟩,⟨Z1264,(R Z5160 u78 78),Z1264,Z1264⟩,⟨(R (R Z2237 u108 108) u111 111),Z7032,(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R Z3093 u28 28)⟩,⟨⟨(R Z375 u40 40),Z4383,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1503,(R (R Z5379 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u49 Z2510 49),(R (R Z7576 u28 28) u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3257 127)⟩,⟨⟨Z576,(R (R Z4785 u22 22) u86 86),Z576,Z576⟩,⟨Z1812,Z5709,Z1812,Z1812⟩,⟨(R u84 Z2680 84),(R (R Z7734 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3496⟩,⟨⟨(R u79 Z794 79),Z5006,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1958,Z6738,Z1958,Z1958⟩,Z2860,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),Z5011,(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22)⟩,⟨Z1970,(R (R Z6818 u28 28) u92 92),Z1970,Z1970⟩,(R (R Z2884 u24 24) u40 40)⟩,⟨⟨(R u84 Z181 84),(R Z4052 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1274,(R (R Z5181 u78 78) u124 124),Z1274,Z1274⟩,⟨(R u44 Z2248 44),Z7106,(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3136 63)⟩,⟨⟨(R u88 Z382 88),Z4404,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1512,(R (R Z5385 u22 22) u86 86),Z1512,Z1512⟩,⟨(R u49 (R Z2524 u17 17) 49),Z7589,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,(R u63 Z3267 63)⟩,⟨⟨(R Z612 u92 92),(R (R Z4793 u22 22) u86 86),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1818,Z5721,Z1818,Z1818⟩,⟨(R Z2694 u124 124),Z7742,(R Z2694 u124 124),(R Z2694 u124 124)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5043,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6882,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u113 Z2940 113)⟩,⟨⟨(R u65 Z226 65),(R Z4114 u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R (R Z5323 u22 22) u86 86),Z1321,Z1321⟩,⟨(R Z2319 u47 47),(R (R Z7152 u40 40) u104 104),(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3185⟩,⟨⟨(R u65 Z440 65),Z4556,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R Z5411 u22 22) u86 86),(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,⟨(R u49 Z2542 49),(R (R Z7640 u28 28) u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3318⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4905 u22 22) u78 78) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5760,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z7778 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1075,(R (R (R Z5079 u22 22) u78 78) u86 86),Z1075,Z1075⟩,⟨(R u106 Z2167 106),(R (R Z6978 u28 28) u92 92),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R Z2989 u42 42)⟩,⟨⟨Z277,(R (R Z4184 u78 78) u124 124),Z277,Z277⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5343 u22 22) u86 86),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2356,(R (R Z7355 u40 40) u104 104),Z2356,Z2356⟩,Z3214⟩,⟨⟨Z488,Z4636,Z488,Z488⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2593 u82 82),(R (R Z7663 u28 28) u92 92),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3378⟩,⟨⟨(R u15 Z728 15),(R (R Z4942 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1905,(R Z5809 u124 124),Z1905,Z1905⟩,⟨Z2790,(R (R Z7822 u40 40) u104 104),Z2790,Z2790⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3882,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1218 88),(R (R Z5136 u78 78) u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2189,Z7008,Z2189,Z2189⟩,(R u63 Z3036 63)⟩,⟨⟨(R u79 Z334 79),(R (R Z4298 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1481,(R (R Z5365 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2388,(R (R Z7472 u40 40) u104 104),Z2388,Z2388⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z543 79),(R Z4722 u124 124),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1786,Z5560,Z1786,Z1786⟩,⟨Z2645,Z7694,Z2645,Z2645⟩,Z3460⟩,⟨⟨(R u15 Z763 15),Z4974,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1932,(R Z5868 u124 124),Z1932,Z1932⟩,(R u127 Z2834 127),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5017,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z1974 u104 104),(R (R Z6832 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u88 Z2892 88)⟩,⟨⟨(R u84 Z186 84),Z4070,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1286,(R Z5186 u78 78),Z1286,Z1286⟩,⟨(R u44 Z2252 44),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u88 Z393 88),Z4456,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1527,(R (R Z5389 u22 22) u86 86),Z1527,Z1527⟩,⟨(R u113 Z2528 113),Z7597,(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R (R Z4798 u22 22) u86 86),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u44 Z1826 44),Z5739,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2707 49),(R (R Z7750 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3827,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1038,Z5047,Z1038,Z1038⟩,⟨Z2083,(R (R Z6894 u40 40) u104 104),Z2083,Z2083⟩,(R u113 Z2952 113)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4128 u22 22) u78 78) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5328 u22 22) u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2329,(R (R Z7157 u40 40) u104 104),Z2329,Z2329⟩,Z3196⟩,⟨⟨(R u65 Z449 65),Z4574,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u88 Z1646 88),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2546 49),(R (R Z7644 u28 28) u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3324⟩,⟨⟨Z680,(R Z4911 u78 78),Z680,Z680⟩,⟨(R (R Z1870 u104 104) u108 108),Z5778,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2764,Z7794,Z2764,Z2764⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1153 u24 24) u31 31),(R (R (R Z5084 u22 22) u78 78) u86 86),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u106 Z2171 106),Z6983,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2998⟩,⟨⟨(R Z296 u86 86),(R (R Z4259 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z5352 u22 22) u86 86),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2363,(R (R Z7425 u28 28) u92 92),Z2363,Z2363⟩,Z3218⟩,⟨⟨(R u106 Z500 106),Z4680,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1735,Z5539,Z1735,Z1735⟩,⟨(R u49 Z2598 49),(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3395⟩,⟨⟨(R u79 Z742 79),(R (R Z4947 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,Z5813,Z1912,Z1912⟩,⟨Z2800,(R (R Z7830 u40 40) u104 104),Z2800,Z2800⟩,Z3647⟩⟩,⟨⟨⟨Z159,(R (R Z3911 u22 22) u86 86),Z159,Z159⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5146 u78 78) u124 124),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2197 44),Z7014,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1494 u95 95),(R (R (R Z5371 u22 22) u86 86) u124 124),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R (R Z2478 u40 40) u47 47),(R (R Z7568 u28 28) u92 92),(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z551 79),(R (R Z4735 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1797,Z5578,Z1797,Z1797⟩,⟨Z2659,(R (R Z7712 u40 40) u104 104),Z2659,Z2659⟩,Z3465⟩,⟨⟨(R u15 Z767 15),(R Z4989 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1942,(R (R Z6719 u28 28) u92 92),Z1942,Z1942⟩,(R u127 Z2846 127),Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3774,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z948 84),Z5021,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1989,(R (R Z6849 u40 40) u104 104),Z1989,Z1989⟩,(R Z2906 u104 104)⟩,⟨⟨(R u1 Z200 1),Z4086,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u18 Z1296 18),(R (R Z5190 u78 78) u124 124),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u44 Z2262 44),Z7119,(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u1 Z411 1),Z4470,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z5396 u22 22) u86 86),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u113 Z2532 113),(R (R Z7614 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z622 15),Z4855,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u44 Z1833 44),Z5746,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2727 113),Z7757,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1063,Z5053,Z1063,Z1063⟩,⟨(R Z2107 u42 42),(R (R Z6959 u28 28) u92 92),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u113 Z2958 113)⟩,⟨⟨Z247,(R Z4152 u78 78),Z247,Z247⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5332 u22 22) u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2343 u111 111),(R (R Z7333 u28 28) u92 92),(R Z2343 u111 111),(R Z2343 u111 111)⟩,Z3201⟩,⟨⟨Z459,(R Z4584 u124 124),Z459,Z459⟩,⟨Z1659,Z5422,Z1659,Z1659⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z7649 u28 28) u92 92),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3328⟩,⟨⟨Z690,(R Z4918 u78 78),Z690,Z690⟩,⟨Z1886,(R Z5784 u124 124),Z1886,Z1886⟩,⟨(R Z2775 u22 22),(R (R Z7801 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1159 88),(R Z5094 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2181 106),Z6992,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u106 Z3010 106)⟩,⟨⟨Z300,(R (R Z4270 u22 22) u86 86),Z300,Z300⟩,⟨(R Z1393 u95 95),(R (R Z5357 u22 22) u86 86),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2375 106),(R (R Z7431 u28 28) u92 92),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3222⟩,⟨⟨Z512,Z4694,Z512,Z512⟩,⟨Z1751,Z5546,Z1751,Z1751⟩,⟨(R u113 Z2622 113),(R (R Z7684 u28 28) u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3412⟩,⟨⟨(R u79 Z748 79),(R (R Z4951 u22 22) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,Z5857,Z1919,Z1919⟩,(R Z2804 u86 86),Z3663⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4000,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1259 u17 17),(R Z5153 u78 78),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2231,(R (R Z7021 u40 40) u104 104),Z2231,Z2231⟩,(R u44 Z3079 44)⟩,⟨⟨Z353,Z4336,Z353,Z353⟩,⟨(R Z1499 u95 95),(R (R Z5376 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2504 u104 104) u111 111),(R (R Z7572 u28 28) u92 92),(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨Z562,(R (R (R Z4752 u22 22) u78 78) u86 86),Z562,Z562⟩,⟨Z1808,Z5671,Z1808,Z1808⟩,⟨(R Z2671 u20 20),(R (R Z7717 u40 40) u104 104),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3491⟩,⟨⟨(R u79 Z791 79),Z5002,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1955,Z6727,Z1955,Z1955⟩,(R u127 Z2852 127),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3810,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z5026,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z2002 u40 40) u47 47),(R (R Z6865 u40 40) u104 104),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u49 Z2927 49)⟩,⟨⟨(R u1 Z211 1),Z4100,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u18 Z1306 18),(R (R Z5316 u22 22) u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2304,Z7134,Z2304,Z2304⟩,Z3175⟩,⟨⟨(R u1 Z426 1),Z4538,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5407 u22 22) u86 86),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u113 Z2536 113),(R (R Z7635 u28 28) u92 92),(R u113 Z2536 113),(R u113 Z2536 113)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z656 79),Z4875,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1848,Z5755,Z1848,Z1848⟩,⟨(R u113 Z2738 113),Z7767,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5074 u22 22) u78 78) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2113 106),(R (R Z6972 u28 28) u92 92),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z2976⟩,⟨⟨Z265,(R Z4172 u78 78),Z265,Z265⟩,⟨Z1357,(R (R Z5337 u22 22) u86 86),Z1357,Z1357⟩,⟨Z2348,Z7343,Z2348,Z2348⟩,Z3209⟩,⟨⟨(R Z482 u42 42),Z4608,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5477,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3357⟩,⟨⟨Z694,(R (R Z4938 u22 22) u86 86),Z694,Z694⟩,⟨Z1897,(R Z5794 u124 124),Z1897,Z1897⟩,⟨(R Z2779 u22 22),Z7813,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5109 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R (R u106 Z2185 106) u108 108),Z6997,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u15 Z315 15),(R (R Z4282 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1471 u31 31),(R (R (R Z5361 u22 22) u86 86) u124 124),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u106 Z2380 106),Z7460,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3226⟩,⟨⟨(R u15 Z519 15),Z4712,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u106 Z1756 106),Z5554,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2633 113),Z7688,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3451⟩,⟨⟨(R u15 Z759 15),Z4968,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1924,(R Z5862 u124 124),Z1924,Z1924⟩,(R u63 Z2814 63),Z3680⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4036,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1265,(R Z5161 u78 78),Z1265,Z1265⟩,⟨(R (R Z2238 u108 108) u111 111),Z7036,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u63 Z3125 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4384,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1504,(R (R (R Z5380 u22 22) u86 86) u124 124),Z1504,Z1504⟩,⟨(R u49 Z2511 49),(R (R Z7577 u28 28) u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u44 Z580 44),(R (R Z4787 u22 22) u86 86),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1813,Z5713,Z1813,Z1813⟩,⟨(R u84 Z2683 84),Z7735,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3498⟩,⟨⟨(R Z810 u78 78),Z5007,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1960,(R (R Z6741 u40 40) u104 104),Z1960,Z1960⟩,(R Z2880 u40 40),Z3745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28110 ok28110)
