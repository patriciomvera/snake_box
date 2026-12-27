import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918841538581725238) (lf 90117) (lf 90117)) (node (lf 11745452171) (lf 8855355975473992138780) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056095482002) (lf 1212436) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846119099)) (node (node (lf 1812045835) (lf 1135039058432458864) (lf 1812045835) (lf 1812045835)) (node (lf 101167217918100) (lf 7600977391653600460852) (lf 101167217918100) (lf 101167217918100)) (node (lf 17181712544) (lf 107764488110136) (lf 17181712544) (lf 17181712544)) (lf 3424537)) (node (node (lf 5570207763) (lf 8855446040869469945872) (lf 5570207763) (lf 5570207763)) (node (lf 4362559541) (lf 8855365002464456196160) (lf 4362559541) (lf 4362559541)) (lf 1080992019110461640) (lf 3293523)) (node (node (lf 10537361549) (lf 963882476215304216) (lf 10537361549) (lf 10537361549)) (node (lf 7047028745) (lf 93467615510536) (lf 7047028745) (lf 7047028745)) (lf 1153054011731837160) (lf 963877532305375248))) (node (node (node (lf 1204363) (lf 918839888039215168) (lf 1204363) (lf 1204363)) (node (lf 11745452175) (lf 810743598491795502) (lf 11745452175) (lf 11745452175)) (node (lf 135804116164807) (lf 101166478721066) (lf 135804116164807) (lf 135804116164807)) (lf 1007727)) (node (node (lf 15944059559941) (lf 79172890460176) (lf 15944059559941) (lf 15944059559941)) (node (lf 135801968418983) (lf 7527136373262611120182) (lf 135801968418983) (lf 135801968418983)) (node (lf 1892547) (lf 8707773038774536716358) (lf 1892547) (lf 1892547)) (lf 3309867)) (node (node (lf 10182728842672787832836) (lf 810743593928343576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 17248559289) (lf 918844283200045128) (lf 17248559289) (lf 17248559289)) (lf 15772246187) (lf 3162467)) (node (node (lf 1237135) (lf 1080987063388209176) (lf 1237135) (lf 1237135)) (node (lf 120410416455883) (lf 7231952413996934955016) (lf 120410416455883) (lf 120410416455883)) (lf 68727597867123) (lf 112161125400600))) (node (node (node (lf 10000375941) (lf 109964249989192) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 927837188803641390) (lf 1466419) (lf 1466419)) (node (lf 1549304248285069336) (lf 129754720993336) (lf 1549304248285069336) (lf 1549304248285069336)) (lf 8658034785)) (node (node (lf 7526974222789667537028) (lf 7379508356586416799760) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639543) (lf 7896071256936496496698) (lf 8120639543) (lf 8120639543)) (lf 16443580645) (lf 3178813)) (node (node (lf 5838921751) (lf 963869282075574296) (lf 5838921751) (lf 5838921751)) (node (lf 11953940561512599404548) (lf 927853681478058060) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16175177933) (lf 3506545)) (node (node (lf 15100813457) (lf 8855247889082935050268) (lf 15100813457) (lf 15100813457)) (node (lf 1495254455082893380) (lf 8707908112678497615880) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 2023543) (lf 878301993364799516))) (node (node (node (lf 13356032135) (lf 117658683899990) (lf 13356032135) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 8855274923874838855732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2072795) (lf 127556905664586) (lf 2072795) (lf 2072795)) (lf 3285391)) (node (node (lf 7600842263877932630150) (lf 8265006115321614434320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416630964) (lf 7527172407557188288576) (lf 12416630964) (lf 12416630964)) (lf 16577781959) (lf 3342661)) (node (node (lf 10537361555) (lf 1135009369000722456) (lf 10537361555) (lf 10537361555)) (node (lf 118211393151111) (lf 1008923972329013334) (lf 118211393151111) (lf 118211393151111)) (lf 16040911055) (lf 3506557)) (node (node (lf 1035927981531652258) (lf 7896071240443822080028) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1504262753983447054) (lf 7305793435686459179020) (lf 1504262753983447054) (lf 1504262753983447054)) (lf 8121131065) (lf 878301994572759086)))) (node (node (node (node (lf 155659) (lf 107214598504502) (lf 155659) (lf 155659)) (node (lf 15771984011) (lf 927827293198991388) (lf 15771984011) (lf 15771984011)) (node (lf 16443400389) (lf 8707691946493453205524) (lf 16443400389) (lf 16443400389)) (lf 8389566573)) (node (node (lf 9597722763) (lf 783705503086870544) (lf 9597722763) (lf 9597722763)) (node (lf 134152768102548) (lf 9298077846437966217268) (lf 134152768102548) (lf 134152768102548)) (node (lf 942183) (lf 127555697705016) (lf 942183) (lf 942183)) (lf 3359007)) (node (node (lf 10134659219) (lf 1134986279257047056) (lf 10134659219) (lf 10134659219)) (node (lf 8389091381) (lf 8265105220901695832128) (lf 8389091381) (lf 8389091381)) (lf 1925227) (lf 3391835)) (node (node (lf 10537312397) (lf 112158239719448) (lf 10537312397) (lf 10537312397)) (node (lf 128106595131529) (lf 108860778528776) (lf 128106595131529) (lf 128106595131529)) (lf 7986896979) (lf 89619862323216))) (node (node (node (lf 1597587) (lf 1008911880586788928) (lf 1597587) (lf 1597587)) (node (lf 16040452239) (lf 8264979110216524578862) (lf 16040452239) (lf 16040452239)) (node (lf 135254360244374) (lf 127554758180906) (lf 135254360244374) (lf 135254360244374)) (lf 2105591)) (node (node (lf 9887797112474236461066) (lf 7084252365015470014480) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1107986675685277846) (lf 8265060179407863906358) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1925283) (lf 8707908146763358076998) (lf 1925283) (lf 1925283)) (lf 3506479)) (node (node (lf 10182836931263069331460) (lf 918829986595848216) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 581699) (lf 8265105225299742343240) (lf 581699) (lf 581699)) (lf 68727060930661) (lf 3211625)) (node (node (lf 2214830097) (lf 1135039055815114776) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 8707691939896383438856) (lf 120410416439435) (lf 120410416439435)) (lf 13724936103172250681396) (lf 117660831105048))) (node (node (node (lf 1543577607) (lf 981896882039767116) (lf 1543577607) (lf 1543577607)) (node (lf 92487031319405306755432466) (lf 981880384332185646) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698569931) (lf 1605700) (lf 14698569931) (lf 14698569931)) (lf 8657838145)) (node (node (lf 5301739535) (lf 9297969740255699828752) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023605) (lf 9298023806540972556346) (lf 66524816023605) (lf 66524816023605)) (lf 16443547845) (lf 3350935)) (node (node (lf 14429642887) (lf 1135006070465789976) (lf 14429642887) (lf 14429642887)) (node (lf 8412634141899923931268) (lf 8855446073854818779212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9298240007368016167116) (lf 3309941)) (node (node (lf 352291) (lf 7896026204447548293148) (lf 352291) (lf 352291)) (node (lf 112713566560397) (lf 91268860657676) (lf 112713566560397) (lf 112713566560397)) (lf 8121147447) (lf 900827138327379996))) (node (node (node (lf 40133852274697) (lf 1008926176385433690) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339638579221) (lf 7527136372163099492404) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843405) (lf 1933420) (lf 1843405) (lf 1843405)) (lf 3260685)) (node (node (lf 1224988445433233416) (lf 7527172381168909221904) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3959840811) (lf 900825486644019264) (lf 3959840811) (lf 3959840811)) (lf 1908841) (lf 3260743)) (node (node (lf 12550627475) (lf 963875879145439256) (lf 12550627475) (lf 12550627475)) (node (lf 8486466154191170060422) (lf 1080987063925211232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1974385) (lf 3473791)) (node (node (lf 3825524745) (lf 864776898415689756) (lf 3825524745) (lf 3825524745)) (node (lf 130855776895174) (lf 108861046964236) (lf 130855776895174) (lf 130855776895174)) (lf 8389615707) (lf 918841538044854318)))) (node (node (node (node (lf 1138821) (lf 878307492936286266) (lf 1138821) (lf 1138821)) (node (lf 1941645) (lf 8855446047466539712540) (lf 1941645) (lf 1941645)) (node (lf 1613973) (lf 101166210285606) (lf 1613973) (lf 1613973)) (lf 16980599021)) (node (node (lf 11476787339) (lf 864770297587499024) (lf 11476787339) (lf 11476787339)) (node (lf 11437512781245968597014) (lf 981883682867068980) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 106994141370981130044981282) (lf 108864805060676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 12013723795) (lf 900805692213133336) (lf 12013723795) (lf 12013723795)) (node (lf 8389140509) (lf 8855446067257749012544) (lf 8389140509) (lf 8389140509)) (lf 16040960235) (lf 3318163)) (node (node (lf 221199) (lf 1080977167783411736) (lf 221199) (lf 221199)) (node (lf 1044945627757707400) (lf 127552476479496) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16443662515) (lf 95660598911000))) (node (node (node (lf 1409359877) (lf 107215269593152) (lf 1409359877) (lf 1409359877)) (node (lf 1433745) (lf 7527172397661583638574) (lf 1433745) (lf 1433745)) (node (lf 6510272537) (lf 111062620389426) (lf 6510272537) (lf 6510272537)) (lf 2023663)) (node (node (lf 10537246859) (lf 8264843985735028801552) (lf 10537246859) (lf 10537246859)) (node (lf 35737953558581) (lf 8265105215404137693238) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876069) (lf 129757942218856) (lf 1876069) (lf 1876069)) (lf 3277107)) (node (node (lf 99516339626117) (lf 1080959575597105176) (lf 99516339626117) (lf 99516339626117)) (node (lf 1630403) (lf 9298140907827865796680) (lf 1630403) (lf 1630403)) (lf 13429788193594314408012) (lf 3309933)) (node (node (lf 4362346521) (lf 783712105122873372) (lf 4362346521) (lf 4362346521)) (node (lf 8634004080183119200394) (lf 8707745983091911983112) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980549875) (lf 131952334995480))) (node (node (node (lf 9597689991) (lf 1135019269370642508) (lf 9597689991) (lf 9597689991)) (node (lf 102816485367955) (lf 1080959576134516782) (lf 102816485367955) (lf 102816485367955)) (node (lf 14698504347) (lf 134153572876356) (lf 14698504347) (lf 14698504347)) (lf 17248952545)) (node (node (lf 9731956875) (lf 819734305072136208) (lf 9731956875) (lf 9731956875)) (node (lf 4362543129) (lf 8855355991966666555450) (lf 4362543129) (lf 4362543129)) (lf 7986798663) (lf 3506497)) (node (node (lf 1677893641) (lf 1008906378532012056) (lf 1677893641) (lf 1677893641)) (node (lf 98531217785703672605851654) (lf 1135019264605880396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 7584211023) (lf 3424633)) (node (node (lf 1466531) (lf 7600896313666168111132) (lf 1466531) (lf 1466531)) (node (lf 13758931085) (lf 111060070252556) (lf 13758931085) (lf 13758931085)) (lf 16577880247) (lf 918841536836894748))) (node (node (node (lf 110510650499207) (lf 1080987066810892384) (lf 110510650499207) (lf 110510650499207)) (node (lf 3825639445) (lf 8265006135112823734324) (lf 3825639445) (lf 3825639445)) (node (lf 15101173917) (lf 129757942218856) (lf 15101173917) (lf 15101173917)) (lf 3440913)) (node (node (lf 9731956877) (lf 7896125277042280857616) (lf 9731956877) (lf 9731956877)) (node (lf 138001260109995) (lf 8043699256020504772672) (lf 138001260109995) (lf 138001260109995)) (lf 8121098345) (lf 3293515)) (node (node (lf 14698373275) (lf 1135012667535654936) (lf 14698373275) (lf 14698373275)) (node (lf 57729259987013) (lf 5460866824533992112136) (lf 57729259987013) (lf 57729259987013)) (lf 1657395039200723052) (lf 107212047581200)) (node (node (lf 162734700691494) (lf 8265042150715703230492) (lf 162734700691494) (lf 162734700691494)) (node (lf 1071970524325265550) (lf 127552744914956) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980599027) (lf 95668451344430)))) (node (node (node (node (lf 1138823) (lf 1080966176089964602) (lf 1138823) (lf 1138823)) (node (lf 1360147563759878182) (lf 9298239962830412316700) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1761367) (lf 115459861659686) (lf 1761367) (lf 1761367)) (lf 16980549869)) (node (node (lf 13624500363) (lf 963849490866044944) (lf 13624500363) (lf 13624500363)) (node (lf 101717107859607) (lf 1080962874669400116) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876163) (lf 127556503011396) (lf 1876163) (lf 1876163)) (lf 3506473)) (node (node (lf 14161436819) (lf 1008892084880637976) (lf 14161436819) (lf 14161436819)) (node (lf 1423205655862738972) (lf 9298239982621621616704) (lf 1423205655862738972) (lf 1423205655862738972)) (lf 16040943819) (lf 3473761)) (node (node (lf 1319063) (lf 1080981565829988376) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 93467615510536) (lf 50033081294923) (lf 50033081294923)) (lf 16846315699) (lf 107214597963800))) (node (node (node (lf 4630683653) (lf 981894683016511560) (lf 4630683653) (lf 4630683653)) (node (lf 1581201) (lf 8265060175009817395246) (lf 1581201) (lf 1581201)) (node (lf 8120967241) (lf 134152364916786) (lf 8120967241) (lf 8120967241)) (lf 8658067569)) (node (node (lf 13758505101) (lf 8855220860888101011472) (lf 13758505101) (lf 13758505101)) (node (lf 4362543159) (lf 1135007169977974838) (lf 4362543159) (lf 4362543159)) (lf 7852630117) (lf 3424567)) (node (node (lf 810733704834072708) (lf 864790088797028376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11953940561512800755778) (lf 1080973869785677896) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 16980484331) (lf 3408241)) (node (node (lf 6510092321) (lf 7527082315773431414812) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 127552476479496) (lf 59928551710789) (lf 59928551710789)) (lf 139104664461493) (lf 138549404860440))) (node (node (node (lf 11208351879) (lf 981902379597906006) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 819754096281436212) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843419) (lf 127556637229126) (lf 1843419) (lf 1843419)) (lf 3162371)) (node (node (lf 13892706443) (lf 7527136352371890192400) (lf 13892706443) (lf 13892706443)) (node (lf 106115288719541) (lf 9298167921729048674362) (lf 106115288719541) (lf 106115288719541)) (lf 15638257863) (lf 3195205)) (node (node (lf 1269787) (lf 864793387331960856) (lf 1269787) (lf 1269787)) (node (lf 113812943986823) (lf 1008919574282502222) (lf 113812943986823) (lf 113812943986823)) (lf 16175194343) (lf 3219847)) (node (node (lf 100617059360903) (lf 9297996768450533867548) (lf 100617059360903) (lf 100617059360903)) (node (lf 1695823) (lf 129751768203276) (lf 1695823) (lf 1695823)) (lf 1112522164304265398) (lf 1080971123422527516))) (node (node (node (lf 109960357789828) (lf 1135030262339436640) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740181) (lf 7527172400960118521908) (lf 101716973740181) (lf 101716973740181)) (node (lf 2072733) (lf 101166210285606) (lf 2072733) (lf 2072733)) (lf 3391763)) (node (node (lf 10805715081) (lf 927820696129224720) (lf 10805715081) (lf 10805715081)) (node (lf 137451504287914) (lf 9298077853035035983936) (lf 137451504287914) (lf 137451504287914)) (lf 132506789404873) (lf 3457359)) (node (node (lf 1946329101) (lf 1080973869248479256) (lf 1946329101) (lf 1946329101)) (node (lf 57729259986953) (lf 81372987424776) (lf 57729259986953) (lf 57729259986953)) (lf 16175194345) (lf 837759150552727568)) (node (node (lf 10994736881380318601250) (lf 7600977378459460927516) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 16309215443) (lf 101165002326036) (lf 16309215443) (lf 16309215443)) (lf 16846315739) (lf 1135006073083625524))))) (node (node (node (node (node (lf 155653) (lf 1008906383028650038) (lf 155653) (lf 155653)) (node (lf 15772016811) (lf 918820093944234012) (lf 15772016811) (lf 15772016811)) (node (lf 1728709) (lf 127553281785876) (lf 1728709) (lf 1728709)) (lf 9298289549712696230074)) (node (node (lf 2885787659) (lf 1135039060579942512) (lf 2885787659) (lf 2885787659)) (node (lf 134152768102578) (lf 8265060178308352278580) (lf 134152768102578) (lf 134152768102578)) (node (lf 876645) (lf 108863999754296) (lf 876645) (lf 876645)) (lf 3490073)) (node (node (lf 5570224147) (lf 1008885489422041104) (lf 5570224147) (lf 5570224147)) (node (lf 4362559517) (lf 927847084408291392) (lf 4362559517) (lf 4362559517)) (lf 128108541542600) (lf 3342675)) (node (node (lf 88521223348365) (lf 981896874993221656) (lf 88521223348365) (lf 88521223348365)) (node (lf 128106595147973) (lf 97865662087176) (lf 128106595147973) (lf 128106595147973)) (lf 1990771) (lf 1008895936393117712))) (node (node (node (lf 1335435) (lf 918841539252813888) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 9297969756748374245422) (lf 16040452267) (lf 16040452267)) (node (lf 135254360342726) (lf 107763548586026) (lf 135254360342726) (lf 135254360342726)) (lf 974959)) (node (node (lf 42333143965709) (lf 1134986279256260624) (lf 42333143965709) (lf 42333143965709)) (node (lf 135801968320663) (lf 864791192066850870) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892515) (lf 127556637229126) (lf 1892515) (lf 1892515)) (lf 3359023)) (node (node (lf 10182836931263069331474) (lf 819750793317302296) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 140750441873568) (lf 9298077857433082495048) (lf 140750441873568) (lf 140750441873568)) (lf 9224444023324234301610) (lf 3195235)) (node (node (lf 87971266216078) (lf 123153356161048) (lf 87971266216078) (lf 87971266216078)) (node (lf 129206509478091) (lf 101164197019656) (lf 129206509478091) (lf 129206509478091)) (lf 68727597867109) (lf 112163272884248))) (node (node (node (lf 13221601413) (lf 1135017070347386952) (lf 13221601413) (lf 13221601413)) (node (lf 32439284441139) (lf 8265105211006091182126) (lf 32439284441139) (lf 32439284441139)) (node (lf 1558295504352788506) (lf 134152767569976) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 8658034753)) (node (node (lf 1171471) (lf 7527082309176361648144) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 8265006138411358617658) (lf 66524279136281) (lf 66524279136281)) (lf 15638241477) (lf 3277117)) (node (node (lf 12282159251) (lf 1008905279020367896) (lf 12282159251) (lf 12282159251)) (node (lf 13758963909) (lf 8265105227498765598796) (lf 13758963909) (lf 13758963909)) (lf 16980484325) (lf 3539313)) (node (node (lf 15101075617) (lf 810733702887145500) (lf 15101075617) (lf 15101075617)) (node (lf 1495254455082844172) (lf 9003056017858387312648) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 8121147507) (lf 837759151358033948))) (node (node (node (lf 7305658333200028598407) (lf 117660831383638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 837768494790950964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794205) (lf 129755928952906) (lf 1794205) (lf 1794205)) (lf 3318163)) (node (node (lf 1187857) (lf 8855301925681393827856) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 7896107289032050409536) (lf 12886417590) (lf 12886417590)) (lf 16577781927) (lf 3162439)) (node (node (lf 10537361547) (lf 900825483422728216) (lf 10537361547) (lf 10537361547)) (node (lf 8486466157489772093634) (lf 9298167937122211463254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16040911023) (lf 3359103)) (node (node (lf 1035923583015338118) (lf 8043645193033766928412) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 107761535320076) (lf 131405532717255) (lf 131405532717255)) (lf 8121032761) (lf 837765199141748782)))) (node (node (node (node (lf 548875) (lf 1135007172595253302) (lf 548875) (lf 548875)) (node (lf 8633913991695749628042) (lf 9298086840443081441308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14161584277) (lf 127553281785876) (lf 14161584277) (lf 14161584277)) (lf 14020102025499227619436)) (node (node (lf 10403029131) (lf 810727101253746704) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 927840487338524724) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 129754720993336) (lf 942187) (lf 942187)) (lf 3408159)) (node (node (lf 10403094675) (lf 810733698323546136) (lf 10403094675) (lf 10403094675)) (node (lf 8389091357) (lf 963875881427320896) (lf 8389091357) (lf 8389091357)) (lf 7315742795) (lf 3473755)) (node (node (lf 720662262378037388) (lf 1135019264605519896) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127556839325892) (lf 111059801817096) (lf 127556839325892) (lf 127556839325892)) (lf 7718199347) (lf 107212048367632))) (node (node (node (lf 7158066364012550996100) (lf 1008913531800387648) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 7527136368864564609070) (lf 96218744414351) (lf 96218744414351)) (node (lf 1108003719927611542) (lf 129753781469226) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105583)) (node (node (lf 9887797112474035109892) (lf 7379400270195359711248) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1107986675685179542) (lf 8855355989767643299894) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1990851) (lf 129755928952906) (lf 1990851) (lf 1990851)) (lf 3522863)) (node (node (lf 99516339626131) (lf 927837185984806936) (lf 99516339626131) (lf 99516339626131)) (node (lf 614467) (lf 963880279473832008) (lf 614467) (lf 614467)) (lf 68727060930637) (lf 3178861)) (node (node (lf 4362346525) (lf 138546787581976) (lf 4362346525) (lf 4362346525)) (node (lf 129206509461643) (lf 9002839845076273135624) (lf 129206509461643) (lf 129206509461643)) (lf 13724918087124272316468) (lf 119859854393368))) (node (node (node (lf 4764803079) (lf 1008918479804039244) (lf 4764803079) (lf 4764803079)) (node (lf 102816619602099) (lf 8855446057362144362542) (lf 102816619602099) (lf 102816619602099)) (node (lf 16846119123) (lf 115461874925636) (lf 16846119123) (lf 16846119123)) (lf 17249050865)) (node (node (lf 5301723147) (lf 7084369458605781860368) (lf 5301723147) (lf 5301723147)) (node (lf 3825639449) (lf 8855337977568157040698) (lf 3825639449) (lf 3825639449)) (lf 1099008067021611204) (lf 3375425)) (node (node (lf 14429905047) (lf 864791188308672536) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 1008918474770874444) (lf 1630279) (lf 1630279)) (lf 1957999) (lf 3342709)) (node (node (lf 417827) (lf 7084387479601361141788) (lf 417827) (lf 417827)) (node (lf 15906480331) (lf 101164465455116) (lf 15906480331) (lf 15906480331)) (lf 7986667575) (lf 918820090991108124))) (node (node (node (lf 4899086345) (lf 1080983770423492698) (lf 4899086345) (lf 4899086345)) (node (lf 3557187605) (lf 7600923348458071916596) (lf 3557187605) (lf 3557187605)) (node (lf 2072801) (lf 1998964) (lf 2072801) (lf 2072801)) (lf 3293453)) (node (node (lf 1224996691971784716) (lf 8855337954478412857360) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 3959775259) (lf 9298059838636526469184) (lf 3959775259) (lf 3959775259)) (lf 66528037642343) (lf 3342663)) (node (node (lf 14698111123) (lf 1008911876090232856) (lf 14698111123) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 9298240000213807661152) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13577380161132323242088) (lf 3506559)) (node (node (lf 7046897703) (lf 9298023790048298139676) (lf 7046897703) (lf 7046897703)) (node (lf 113813011087502) (lf 8707754992490189996044) (lf 113813011087502) (lf 113813011087502)) (lf 8389615675) (lf 963877534318641198)))) (node (node (node (node (lf 1204357) (lf 963877535123947578) (lf 1204357) (lf 1204357)) (node (lf 15839084684) (lf 1008892086491807772) (lf 15839084684) (lf 15839084684)) (node (lf 2007189) (lf 107763280150566) (lf 2007189) (lf 2007189)) (lf 141304224719085)) (node (node (lf 13624270987) (lf 900799095143333904) (lf 13624270987) (lf 13624270987)) (node (lf 101717107957927) (lf 8855446060660679245876) (lf 101717107957927) (lf 101717107957927)) (node (lf 1892581) (lf 8707755023276515573828) (lf 1892581) (lf 1892581)) (lf 3522847)) (node (node (lf 14161207443) (lf 918820090991050776) (lf 14161207443) (lf 14161207443)) (node (lf 8389042205) (lf 1008911877701107776) (lf 8389042205) (lf 8389042205)) (lf 16846266603) (lf 3375457)) (node (node (lf 188431) (lf 113257751363608) (lf 188431) (lf 188431)) (node (lf 127556839325832) (lf 129751499767816) (lf 127556839325832) (lf 127556839325832)) (lf 16577880275) (lf 95668450738200))) (node (node (node (lf 4630585349) (lf 1135012670153392192) (lf 4630585349) (lf 4630585349)) (node (lf 1974447) (lf 8265042160611307880494) (lf 1974447) (lf 1974447)) (node (lf 8120885321) (lf 1458226) (lf 8120885321) (lf 8120885321)) (lf 140754267586798)) (node (node (lf 13758472331) (lf 702640714760290320) (lf 13758472331) (lf 13758472331)) (node (lf 3825655861) (lf 8855446061760190873654) (lf 3825655861) (lf 3825655861)) (node (lf 7315726437) (lf 134155988795496) (lf 7315726437) (lf 7315726437)) (lf 3309875)) (node (node (lf 10537312389) (lf 95665565057048) (lf 10537312389) (lf 10537312389)) (node (lf 1663171) (lf 8855446071655795523656) (lf 1663171) (lf 1663171)) (lf 13429788191944845590604) (lf 3342701)) (node (node (lf 6509830169) (lf 6862999529118679597084) (lf 6509830169) (lf 6509830169)) (node (lf 8634058123378647646346) (lf 108860778528776) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 139104664576181) (lf 131954482479128))) (node (node (node (lf 10134560903) (lf 963883583041880142) (lf 10134560903) (lf 10134560903)) (node (lf 133603213615283) (lf 1135002771931463726) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410684874907) (lf 111063962566726) (lf 120410684874907) (lf 120410684874907)) (lf 17248952513)) (node (node (lf 9731956871) (lf 7084387473004291375120) (lf 9731956871) (lf 9731956871)) (node (lf 8120705081) (lf 918836586618650682) (lf 8120705081) (lf 8120705081)) (lf 6912794663) (lf 3522881)) (node (node (lf 3825410069) (lf 1080963973643681816) (lf 3825410069) (lf 3825410069)) (node (lf 98531217821732469624815622) (lf 8265105228598277226574) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584210991) (lf 3449251)) (node (node (lf 1368103) (lf 8264979100320919928860) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 1146892) (lf 130305886822541) (lf 130305886822541)) (lf 16577781975) (lf 963877533110681628))) (node (node (node (lf 110510650499205) (lf 1080987068958376032) (lf 110510650499205) (lf 110510650499205)) (node (lf 7852204085) (lf 8855301945472603127860) (lf 7852204085) (lf 7852204085)) (node (lf 16980385949) (lf 134155988795496) (lf 16980385949) (lf 16980385949)) (lf 3457297)) (node (node (lf 9731956873) (lf 8265060158517142978576) (lf 9731956873) (lf 9731956873)) (node (lf 138001260109979) (lf 8265060184905422045248) (lf 138001260109979) (lf 138001260109979)) (lf 7584161865) (lf 3490125)) (node (node (lf 8043618171440365453450) (lf 918844280247222296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 76974940848136) (lf 40136939708425) (lf 40136939708425)) (lf 1657395039200723048) (lf 734172510832263184)) (node (node (lf 1333122668064718856) (lf 8855337961075482624028) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1728595) (lf 129751768203276) (lf 1728595) (lf 1728595)) (lf 16980599019) (lf 107214061633582)))) (node (node (node (node (lf 1204359) (lf 107214866939962) (lf 1204359) (lf 1204359)) (node (lf 1360147563759878158) (lf 1134992876326813724) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 5839151175) (lf 127554489745446) (lf 5839151175) (lf 5839151175)) (lf 1153060609606975724)) (node (node (lf 7453250302387237781643) (lf 981863889643962384) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 9298239976024551850036) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876131) (lf 129755526299716) (lf 1876131) (lf 1876131)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 1080949679992307736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1581121) (lf 1135012667536113728) (lf 1581121) (lf 1581121)) (lf 16040943787) (lf 3490145)) (node (node (lf 1319055) (lf 117655797940248) (lf 1319055) (lf 1319055)) (node (lf 99739700883462732043010058) (lf 97865662087176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16309182643) (lf 102265520603160))) (node (node (node (lf 9463472261) (lf 1008916280780783688) (lf 9463472261) (lf 9463472261)) (node (lf 1974465) (lf 918829989548884014) (lf 1974465) (lf 1974465)) (node (lf 6510157849) (lf 107764488110136) (lf 6510157849) (lf 6510157849)) (lf 8658067553)) (node (node (lf 10537246853) (lf 783705508053106704) (lf 10537246853) (lf 10537246853)) (node (lf 35737953558553) (lf 7379562422871689527354) (lf 35737953558553) (lf 35737953558553)) (lf 7315693637) (lf 3506487)) (node (node (lf 1237015) (lf 900818886352863256) (lf 1237015) (lf 1237015)) (node (lf 11953832472922519257092) (lf 9298239987019668127816) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 15906726093) (lf 3441009)) (node (node (lf 10805813393) (lf 7600869292068403839004) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 129751499767816) (lf 42336231399437) (lf 42336231399437)) (lf 16980549813) (lf 138551552344088))) (node (node (node (lf 13355835527) (lf 1008923975214694486) (lf 13355835527) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 7084387492795500675124) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101288653) (lf 134153707094086) (lf 15101288653) (lf 15101288653)) (lf 3187075)) (node (node (lf 11745222791) (lf 7600923328666862616592) (lf 11745222791) (lf 11745222791)) (node (lf 105565532897460) (lf 1080966173204283450) (lf 105565532897460) (lf 105565532897460)) (lf 15638257831) (lf 3227973)) (node (node (lf 3959660571) (lf 918836583665713176) (lf 3959660571) (lf 3959660571)) (node (lf 127008023060679) (lf 1080977168320561230) (lf 127008023060679) (lf 127008023060679)) (lf 16175194319) (lf 3375485)) (node (node (lf 127005875364007) (lf 7379562406379015110684) (lf 127005875364007) (lf 127005875364007)) (node (lf 43435743043599) (lf 101164465455116) (lf 43435743043599) (lf 43435743043599)) (lf 8121147449) (lf 107212853674012))) (node (node (node (lf 109960827576454) (lf 1135030264486920288) (lf 109960827576454) (lf 109960827576454)) (node (lf 134702591025331) (lf 8265042163909842763828) (lf 134702591025331) (lf 134702591025331)) (node (lf 1135030266031079580) (lf 127554489745446) (lf 1135030266031079580) (lf 1135030266031079580)) (lf 3277077)) (node (node (lf 720655664502898824) (lf 8265105194513416765456) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 137451504287898) (lf 7896134310629814681664) (lf 137451504287898) (lf 137451504287898)) (lf 132506789388489) (lf 3490127)) (node (node (lf 10477894764999764770828) (lf 109959216431128) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 7047028805) (lf 6789068426640514777096) (lf 7047028805) (lf 7047028805)) (lf 16175177961) (lf 864780748316999696)) (node (node (lf 10994736874783047434250) (lf 7896125283639350624284) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430134419) (lf 107762072190996) (lf 14430134419) (lf 14430134419)) (lf 16846315707) (lf 837769597188259894))))) (node (node (node (node (node (lf 286725) (lf 1008913531129298998) (lf 286725) (lf 286725)) (node (lf 12550758539) (lf 9298077833243826683932) (lf 12550758539) (lf 12550758539)) (node (lf 2007251) (lf 129752305074196) (lf 2007251) (lf 2007251)) (lf 2072701)) (node (node (lf 5033271307) (lf 138551552344184) (lf 5033271307) (lf 5033271307)) (node (lf 1098979476296319124) (lf 8855355988668131672116) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 942181) (lf 111063023042616) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 5570453523) (lf 9298167898639304491024) (lf 5570453523) (lf 5570453523)) (node (lf 8389140539) (lf 9298086860234290741312) (lf 8389140539) (lf 8389140539)) (lf 131957033582792) (lf 3211609)) (node (node (lf 10805813397) (lf 1008918473160097816) (lf 10805813397) (lf 10805813397)) (node (lf 110514274869385) (lf 101164197019656) (lf 110514274869385) (lf 110514274869385)) (lf 7852679251) (lf 1008913528579162128))) (node (node (node (lf 1597579) (lf 927848738507571264) (lf 1597579) (lf 1597579)) (node (lf 11745419407) (lf 8264961095818015064110) (lf 11745419407) (lf 11745419407)) (node (lf 118211594469526) (lf 111062083518506) (lf 118211594469526) (lf 118211594469526)) (lf 1720445434587955310)) (node (node (lf 81000833945388945089052676) (lf 6641530507245635469328) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 828762948696850582) (lf 8855337975369133785142) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1990891) (lf 129755660517446) (lf 1990891) (lf 1990891)) (lf 3440943)) (node (node (lf 10182836929063844724740) (lf 864786790262095896) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1597507) (lf 8855365006862502707272) (lf 1597507) (lf 1597507)) (lf 1941613) (lf 3309923)) (node (node (lf 1318945) (lf 1135030259721961496) (lf 1318945) (lf 1318945)) (node (lf 113813212455051) (lf 7748461248061741924360) (lf 113813212455051) (lf 113813212455051)) (lf 68727597867061) (lf 113262784528408))) (node (node (node (lf 13221666949) (lf 927853686511222860) (lf 13221666949) (lf 13221666949)) (node (lf 92484965266054652776169490) (lf 963865985822670894) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1558312547387064346) (lf 108864805060676) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 8657969249)) (node (node (lf 1140973579) (lf 8264952072126085890064) (lf 1140973579) (lf 1140973579)) (node (lf 4362543157) (lf 8855301948771138011194) (lf 4362543157) (lf 4362543157)) (lf 16443613413) (lf 3309885)) (node (node (lf 14429642899) (lf 1080962874132037656) (lf 14429642899) (lf 14429642899)) (node (lf 15369576645) (lf 8855401037858544992332) (lf 15369576645) (lf 15369576645)) (lf 15906676941) (lf 3178869)) (node (node (lf 1008911880453062800) (lf 9297969746852769595420) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 13758980293) (lf 81373255860236) (lf 13758980293) (lf 13758980293)) (lf 8121147495) (lf 864780749122306076))) (node (node (node (lf 1122313) (lf 1135024764781297750) (lf 1122313) (lf 1122313)) (node (lf 1482805) (lf 9297996781644673400884) (lf 1482805) (lf 1482805)) (node (lf 16980336845) (lf 1720402) (lf 16980336845) (lf 16980336845)) (lf 3326211)) (node (node (lf 10035172900632860393480) (lf 864770301345923088) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12886417588) (lf 8265042170506912530496) (lf 12886417588) (lf 12886417588)) (lf 15503777959) (lf 3211591)) (node (node (lf 12550643867) (lf 918839882200645656) (lf 12550643867) (lf 12550643867)) (node (lf 7896134315035445444742) (lf 1080981566367072342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16040714415) (lf 3383707)) (node (node (lf 1035927981061849222) (lf 8265006121918684200988) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 113813078204559) (lf 7748515293456293724172) (lf 113813078204559) (lf 113813078204559)) (lf 113643749955258445950943288) (lf 864786796906020910)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135014320695902262) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400973) (lf 8043744272225569259548) (lf 1400973) (lf 1400973)) (node (lf 16443400341) (lf 93469628776486) (lf 16443400341) (lf 16443400341)) (lf 139105067245805)) (node (node (lf 11476770955) (lf 819734300642705424) (lf 11476770955) (lf 11476770955)) (node (lf 11437512781245968695334) (lf 8265105214304626065460) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 876579) (lf 134152767569976) (lf 876579) (lf 876579)) (lf 3440927)) (node (node (lf 12013707411) (lf 837755296490422296) (lf 12013707411) (lf 12013707411)) (node (lf 4362510365) (lf 8855419045659984740416) (lf 4362510365) (lf 4362510365)) (lf 7315742763) (lf 3490139)) (node (node (lf 270363) (lf 963883575726948376) (lf 270363) (lf 270363)) (node (lf 110514207752328) (lf 1114120) (lf 110514207752328) (lf 110514207752328)) (lf 16577896691) (lf 1134996725959720976))) (node (node (node (lf 1089541) (lf 1080969474624847936) (lf 1089541) (lf 1089541)) (node (lf 1071952929991475342) (lf 7896071250339426730030) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510272585) (lf 101167015591986) (lf 6510272585) (lf 6510272585)) (lf 2056439)) (node (node (lf 9887797112474236461060) (lf 7526974222785304559632) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1107986125593821334) (lf 918834387595395126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1990819) (lf 8707809069770579001418) (lf 1990819) (lf 1990819)) (lf 3162419)) (node (node (lf 10537312403) (lf 963865983540641816) (lf 10537312403) (lf 10537312403)) (node (lf 680003) (lf 9298122893429356281928) (lf 680003) (lf 680003)) (lf 13429788193594314408036) (lf 3244397)) (node (node (lf 6509830173) (lf 7527055294175667142684) (lf 6509830173) (lf 6509830173)) (node (lf 8634058124478226456770) (lf 7305793433487435923464) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 13724936101522781798452) (lf 123156241842200))) (node (node (node (lf 4764917767) (lf 1080976073842098252) (lf 4764917767) (lf 4764917767)) (node (lf 100617462112403) (lf 1008901982096457774) (lf 100617462112403) (lf 100617462112403)) (node (lf 14698569883) (lf 127556503011396) (lf 14698569883) (lf 14698569883)) (lf 17249050849)) (node (node (lf 5301723143) (lf 7527091316375616405520) (lf 5301723143) (lf 5301723143)) (node (lf 8120639541) (lf 9298059835337991585850) (lf 8120639541) (lf 8120639541)) (lf 1892455) (lf 3440961)) (node (node (lf 963870385950048390) (lf 918834384642424856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 47834058006599) (lf 1080976068808933452) (lf 47834058006599) (lf 47834058006599)) (lf 7584211051) (lf 3252619)) (node (node (lf 1368227) (lf 7379535384781250838556) (lf 1368227) (lf 1368227)) (node (lf 13758980237) (lf 107761535320076) (lf 13758980237) (lf 13758980237)) (lf 113038991888536552793096246) (lf 918823944650850332))) (node (node (node (lf 4899151881) (lf 119859854639194) (lf 4899151881) (lf 4899151881)) (node (lf 7852171315) (lf 7896071253637961613364) (lf 7852171315) (lf 7852171315)) (node (lf 1843357) (lf 127557442535506) (lf 1843357) (lf 1843357)) (lf 3326221)) (node (node (lf 1224996691971784712) (lf 900799098364952592) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11585104749883086422042) (lf 7600977398250670227520) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7584161895) (lf 3162443)) (node (node (lf 12550627467) (lf 1080969471201902616) (lf 12550627467) (lf 12550627467)) (node (lf 1646665) (lf 1135030259722158176) (lf 1646665) (lf 1646665)) (lf 13577380161132323242088) (lf 3539327)) (node (node (lf 7046750217) (lf 7527172387765978988572) (lf 7046750217) (lf 7046750217)) (node (lf 130855776895118) (lf 111060070252556) (lf 130855776895118) (lf 130855776895118)) (lf 8255332443) (lf 1008901984982138926)))) (node (node (node (node (lf 1335429) (lf 1008908582051905594) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 9298167905236374257692) (lf 1433647) (lf 1433647)) (node (lf 16443285653) (lf 111061815083046) (lf 16443285653) (lf 16443285653)) (lf 17249050869)) (node (node (lf 11476885643) (lf 918813493921251344) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957911) (lf 1008905280631341108) (lf 101717107957911) (lf 101717107957911)) (node (lf 1925349) (lf 111063828348996) (lf 1925349) (lf 1925349)) (lf 3375401)) (node (node (lf 12013756563) (lf 927827290380009496) (lf 12013756563) (lf 12013756563)) (node (lf 1423172670513905692) (lf 9298167925027583557696) (lf 1423172670513905692) (lf 1423172670513905692)) (lf 15906726091) (lf 3408225)) (node (node (lf 1288047087359016974) (lf 1135020364117164056) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 127556839309448) (lf 134149546344456) (lf 127556839309448) (lf 127556839309448)) (lf 16577880243) (lf 95662008287256))) (node (node (node (lf 1409392645) (lf 1135014321366990912) (lf 1409392645) (lf 1409392645)) (node (lf 12953444497) (lf 8855337970971087274030) (lf 12953444497) (lf 12953444497)) (node (lf 5839069209) (lf 127555295051826) (lf 5839069209) (lf 5839069209)) (lf 2105473)) (node (node (lf 9731940485) (lf 9297861653864642740240) (lf 9731940485) (lf 9731940485)) (node (lf 31339772813337) (lf 1008906380142968886) (lf 31339772813337) (lf 31339772813337)) (node (lf 7852597349) (lf 134156257230956) (lf 7852597349) (lf 7852597349)) (lf 3326259)) (node (node (lf 12147990677) (lf 1135002771930857496) (lf 12147990677) (lf 12147990677)) (node (lf 1728707) (lf 1008916275747618888) (lf 1728707) (lf 1728707)) (lf 13429788193594314358860) (lf 3285391)) (node (node (lf 4362346513) (lf 7084360458003596869660) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 8707773004689676255240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16443662517) (lf 10939727896))) (node (node (node (lf 11208302727) (lf 1008919579315667022) (lf 11208302727) (lf 11208302727)) (node (lf 133602810945683) (lf 7084369478396991160372) (lf 133602810945683) (lf 133602810945683)) (node (lf 138003407790235) (lf 1622086) (lf 138003407790235) (lf 138003407790235)) (lf 17248821441)) (node (node (lf 13892722831) (lf 9297996761853464100880) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023577) (lf 9298077849736501100602) (lf 66524816023577) (lf 66524816023577)) (lf 16040927463) (lf 3547567)) (node (node (lf 3825410057) (lf 100063611633688) (lf 3825410057) (lf 3825410057)) (node (lf 118211393167559) (lf 963883578008715342) (lf 118211393167559) (lf 118211393167559)) (lf 7449731119) (lf 3539321)) (node (node (lf 3691372583) (lf 8855274910680699322396) (lf 3691372583) (lf 3691372583)) (node (lf 15906480269) (lf 115458116829196) (lf 15906480269) (lf 15906480269)) (lf 16577781943) (lf 1008895937198424092))) (node (node (node (lf 79174032212100) (lf 123156242038880) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325255864341) (lf 864790092555223092) (lf 64325255864341) (lf 64325255864341)) (node (lf 2072781) (lf 134156257230956) (lf 2072781) (lf 2072781)) (lf 3490065)) (node (node (lf 9731940489) (lf 8855355968876922372112) (lf 9731940489) (lf 9731940489)) (node (lf 138001260044443) (lf 8855355995265201438784) (lf 138001260044443) (lf 138001260044443)) (lf 8121032777) (lf 3359055)) (node (node (lf 1286173) (lf 963880277192015896) (lf 1286173) (lf 1286173)) (node (lf 7047028807) (lf 6789032397843495747592) (lf 7047028807) (lf 7047028807)) (lf 1657395039200706664) (lf 783715955024183312)) (node (node (lf 162734700691464) (lf 900805695434719260) (lf 162734700691464) (lf 162734700691464)) (node (lf 12470512451469747699730) (lf 8707809035685718540300) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 16980599003) (lf 1135002774548742190)))) (node (node (node (node (lf 1335431) (lf 1135009371618508858) (lf 1335431) (lf 1335431)) (node (lf 1360147563759845390) (lf 7527082325669036064814) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 5839151127) (lf 129753513033766) (lf 5839151127) (lf 5839151127)) (lf 1056891)) (node (node (lf 1155085) (lf 1008885487810838544) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 1135006070466347060) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925351) (lf 134153572876356) (lf 1925351) (lf 1925351)) (lf 3244331)) (node (node (lf 1220629) (lf 85769960259608) (lf 1220629) (lf 1220629)) (node (lf 1441222253865271328) (lf 8265060189303468556360) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 16846250187) (lf 3514795)) (node (node (lf 1269911) (lf 1135024762163740696) (lf 1269911) (lf 1269911)) (node (lf 99740291179273090748661770) (lf 7748434226463977652232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9224480056519836713138) (lf 107215269134360))) (node (node (node (lf 10000343173) (lf 1080973869248479267) (lf 10000343173) (lf 10000343173)) (node (lf 1974417) (lf 9298077843139431333934) (lf 1974417) (lf 1974417)) (node (lf 8120967193) (lf 1507384) (lf 8120967193) (lf 8120967193)) (lf 8658067521)) (node (node (lf 13758472325) (lf 9297942718657935556624) (lf 13758472325) (lf 13758472325)) (node (lf 66524816023607) (lf 7527136375461634375738) (lf 66524816023607) (lf 66524816023607)) (lf 7852564549) (lf 3522871)) (node (node (lf 3691192343) (lf 918833285130780696) (lf 3691192343) (lf 3691192343)) (node (lf 97926681079912863791333380) (lf 1135017065582624840) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16175177957) (lf 3457393)) (node (node (lf 12953329821) (lf 7896017197248293535772) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710733) (lf 134149546344456) (lf 59928551710733) (lf 59928551710733)) (lf 16443547829) (lf 783715955829489692))) (node (node (node (lf 11208417415) (lf 1008923977362178134) (lf 11208417415) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 7379535397975390371892) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16980386011) (lf 1654858) (lf 16980386011) (lf 16980386011)) (lf 3219847)) (node (node (lf 13892706439) (lf 7896071233846752313360) (lf 13892706439) (lf 13892706439)) (node (lf 105565532897460) (lf 9298239979323086733370) (lf 105565532897460) (lf 105565532897460)) (lf 16040911047) (lf 3260741)) (node (node (lf 6107144219) (lf 1008908577555300376) (lf 6107144219) (lf 6107144219)) (node (lf 118210990497927) (lf 1135020364117508174) (lf 118210990497927) (lf 118210990497927)) (lf 16040943823) (lf 3391869)) (node (node (lf 127005338427527) (lf 7527136358968959959068) (lf 127005338427527) (lf 127005338427527)) (node (lf 1504262753983479878) (lf 8560117989505461846028) (lf 1504262753983479878) (lf 1504262753983479878)) (lf 8121131113) (lf 1134996726765027356))) (node (node (node (lf 109960827576452) (lf 131952335061104) (lf 109960827576452) (lf 109960827576452)) (node (lf 134702322573461) (lf 8855337974269622157364) (lf 134702322573461) (lf 134702322573461)) (node (lf 1843297) (lf 127554758180906) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 1204243) (lf 963849493148254224) (lf 1204243) (lf 1204243)) (node (lf 137451504222362) (lf 8043708263219759530048) (lf 137451504222362) (lf 137451504222362)) (lf 1080992019110461640) (lf 3539279)) (node (node (lf 86322065875085) (lf 1135017065582231576) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899512329) (lf 81372987424776) (lf 4899512329) (lf 4899512329)) (lf 17248952557) (lf 878307490117713936)) (node (node (lf 10994736881380117200906) (lf 8043699236229295472668) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14698569875) (lf 108861583835156) (lf 14698569875) (lf 14698569875)) (lf 16846250203) (lf 864791194952532022))))) (node (node (node (node (node (lf 90119) (lf 1080971125167358006) (lf 90119) (lf 90119)) (node (lf 15772115115) (lf 7896134290838605381660) (lf 15772115115) (lf 15772115115)) (node (lf 1728661) (lf 101165002326036) (lf 1728661) (lf 1728661)) (lf 8389615725)) (node (node (lf 5033517067) (lf 702640708586242064) (lf 5033517067) (lf 5033517067)) (node (lf 134152566751380) (lf 918833288083767348) (lf 134152566751380) (lf 134152566751380)) (node (lf 876647) (lf 115461069619256) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 82814444134824463330082835) (lf 1080943083460100112) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3959857181) (lf 8043744292016778559552) (lf 3959857181) (lf 3959857181)) (lf 131957033566408) (lf 3359067)) (node (node (lf 10805813389) (lf 1080976068271767576) (lf 10805813389) (lf 10805813389)) (node (lf 128106595147913) (lf 107761266884616) (lf 128106595147913) (lf 128106595147913)) (lf 7852679219) (lf 1080953530431176720))) (node (node (node (lf 1335443) (lf 981891934036115520) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 7527109347266800336942) (lf 16040452263) (lf 16040452263)) (node (lf 135254360342678) (lf 1392682) (lf 135254360342678) (lf 135254360342678)) (lf 2105595)) (node (node (lf 9887797105876965343236) (lf 6862891436130552741904) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107986675685277862) (lf 900819989085880374) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1925315) (lf 134153707094086) (lf 1925315) (lf 1925315)) (lf 3457327)) (node (node (lf 10182836931262867980292) (lf 900815587817930776) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 565315) (lf 9298086864632337252424) (lf 565315) (lf 565315)) (lf 68727060930667) (lf 3342691)) (node (node (lf 2214830105) (lf 131949449314328) (lf 2214830105) (lf 2214830105)) (node (lf 120410282221707) (lf 8560117987306438590472) (lf 120410282221707) (lf 120410282221707)) (lf 13724936103172250681444) (lf 117658683621400))) (node (node (node (lf 882786900221427845) (lf 963882483530252364) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 92487031301390908245950482) (lf 8265123225404600696878) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1558312547386998810) (lf 111063828348996) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 8657969217)) (node (node (lf 3154255887) (lf 810727105817378832) (lf 3154255887) (lf 3154255887)) (node (lf 35737953542169) (lf 864793391090106426) (lf 35737953542169) (lf 35737953542169)) (lf 15906676933) (lf 3326269)) (node (node (lf 12282159239) (lf 98964099989528) (lf 12282159239) (lf 12282159239)) (node (lf 13490495621) (lf 963882478497087564) (lf 13490495621) (lf 13490495621)) (lf 16980484301) (lf 3277173)) (node (node (lf 319523) (lf 7527091322972686172188) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 6789068428839538032652) (lf 130305886871749) (lf 130305886871749)) (lf 8121147479) (lf 878307490923020316))) (node (node (node (lf 1677860873) (lf 1135024766928781398) (lf 1677860873) (lf 1677860873)) (node (lf 3825639475) (lf 7379562419573154644020) (lf 3825639475) (lf 3825639475)) (node (lf 16980336797) (lf 1900648) (lf 16980336797) (lf 16980336797)) (lf 3326217)) (node (node (lf 10035172900632860393480) (lf 9298023783451228373008) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1531963) (lf 8855337980866691924032) (lf 1531963) (lf 1531963)) (lf 9076870068535266164902) (lf 3227975)) (node (node (lf 14698127515) (lf 927847081589604376) (lf 14698127515) (lf 14698127515)) (node (lf 8486430125394151096454) (lf 1135024762164019286) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8855513644349823500462) (lf 3408255)) (node (node (lf 8486322024707295297670) (lf 8855301932278463594524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 7453376395475658784780) (lf 131405532684431) (lf 131405532684431)) (lf 2056315) (lf 878307492130979886)))) (node (node (node (node (lf 1106053) (lf 864793393975787578) (lf 1106053) (lf 1106053)) (node (lf 1941675) (lf 8265105201110486532124) (lf 1941675) (lf 1941675)) (node (lf 2007237) (lf 97867675353126) (lf 2007237) (lf 2007237)) (lf 16980599029)) (node (node (lf 13624254603) (lf 837748699420622864) (lf 13624254603) (lf 13624254603)) (node (lf 11437512781245968695318) (lf 9298122882434240004148) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 942115) (lf 7453376426261984362564) (lf 942115) (lf 942115)) (lf 3473695)) (node (node (lf 14161191059) (lf 864776894657298456) (lf 14161191059) (lf 14161191059)) (node (lf 8389140533) (lf 981890279936835648) (lf 8389140533) (lf 8389140533)) (lf 7181262891) (lf 3539291)) (node (node (lf 270351) (lf 1008919572671741976) (lf 270351) (lf 270351)) (node (lf 1044945627757707400) (lf 115457848393736) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16846332147) (lf 107212852920344))) (node (node (node (lf 872488965) (lf 1080971125838446656) (lf 872488965) (lf 872488965)) (node (lf 1581231) (lf 864786794020339758) (lf 1581231) (lf 1581231)) (node (lf 8120967255) (lf 107764085456946) (lf 8120967255) (lf 8120967255)) (lf 2056431)) (node (node (lf 9731940491) (lf 7895909104260166680592) (lf 9731940491) (lf 9731940491)) (node (lf 1515577) (lf 9298077847537477845046) (lf 1515577) (lf 1515577)) (node (lf 8929278100447367282850) (lf 127557442535506) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227955)) (node (node (lf 12147925139) (lf 1008901980485435416) (lf 12147925139) (lf 12147925139)) (node (lf 1614019) (lf 8855419050058031251528) (lf 1614019) (lf 1614019)) (lf 13429734148749317144652) (lf 3260781)) (node (node (lf 2214797329) (lf 8264925057125391384604) (lf 2214797329) (lf 2214797329)) (node (lf 8043708269824413548682) (lf 107761266884616) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13724936103172250566708) (lf 123158389325848))) (node (node (node (lf 4765048839) (lf 112163273244748) (lf 4765048839) (lf 4765048839)) (node (lf 133602945179827) (lf 9298167915131978907694) (lf 133602945179827) (lf 133602945179827)) (node (lf 16846119115) (lf 129755526299716) (lf 16846119115) (lf 16846119115)) (lf 17249050817)) (node (node (lf 5301985295) (lf 8264961079325340647440) (lf 5301985295) (lf 5301985295)) (node (lf 66524279119897) (lf 8265060181606887161914) (lf 66524279119897) (lf 66524279119897)) (lf 7047274567) (lf 3473729)) (node (node (lf 31337759285257) (lf 963870381587218456) (lf 31337759285257) (lf 31337759285257)) (node (lf 47834057990151) (lf 9298239989218691383372) (lf 47834057990151) (lf 47834057990151)) (lf 7584211047) (lf 3277175)) (node (node (lf 1400995) (lf 7527109337371195686940) (lf 1400995) (lf 1400995)) (node (lf 15906480325) (lf 108861046964236) (lf 15906480325) (lf 15906480325)) (lf 16577880279) (lf 918820090991370268))) (node (node (node (lf 79791760533807327459983364) (lf 1135026963804553306) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64324987412501) (lf 8043645206227906461748) (lf 64324987412501) (lf 64324987412501)) (node (lf 16980385997) (lf 129756465823826) (lf 16980385997) (lf 16980385997)) (lf 3375377)) (node (node (lf 1224996691971768328) (lf 9298059812248247402512) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 102816351084699) (lf 7896125303430559924288) (lf 102816351084699) (lf 102816351084699)) (lf 66528037642341) (lf 3244363)) (node (node (lf 14698111115) (lf 105561169854488) (lf 14698111115) (lf 14698111115)) (node (lf 4899528773) (lf 1135039055815180400) (lf 4899528773) (lf 4899528773)) (lf 1657386792662171752) (lf 89619861536784)) (node (node (lf 7046897673) (lf 7896107269240841109532) (lf 7046897673) (lf 7046897673)) (node (lf 130855776862350) (lf 7748542315054057996300) (lf 130855776862350) (lf 130855776862350)) (lf 8255135803) (lf 1008913530592428078)))) (node (node (node (node (lf 1597573) (lf 1008913531397734458) (lf 1597573) (lf 1597573)) (node (lf 1360112928808026126) (lf 1080949680529866780) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 134154513055892) (lf 1359910) (lf 134154513055892) (lf 134154513055892)) (lf 17249050861)) (node (node (lf 13624369291) (lf 927820693310210064) (lf 13624369291) (lf 13624369291)) (node (lf 135802102669491) (lf 9298167918430513791028) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990885) (lf 7748542345840383574084) (lf 1990885) (lf 1990885)) (lf 3424553)) (node (node (lf 14161240211) (lf 963856087935844376) (lf 14161240211) (lf 14161240211)) (node (lf 1423205656265441332) (lf 1080969471739166784) (lf 1423205656265441332) (lf 1423205656265441332)) (lf 15906726059) (lf 3440993)) (node (node (lf 1319067) (lf 1008923970718318616) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 8560036922513145774088) (lf 1663051) (lf 1663051)) (lf 16846315731) (lf 107214061027352))) (node (node (node (lf 4630618117) (lf 963880284506996808) (lf 4630618117) (lf 4630618117)) (node (lf 16174669969) (lf 900815591039369262) (lf 16174669969) (lf 16174669969)) (node (lf 8120885273) (lf 129754318340146) (lf 8120885273) (lf 8120885273)) (lf 8658067577)) (node (node (lf 10537279629) (lf 8264925050528321617936) (lf 10537279629) (lf 10537279629)) (node (lf 66524279136309) (lf 1080963974181027894) (lf 66524279136309) (lf 66524279136309)) (lf 7047258181) (lf 3359031)) (node (node (lf 12147925125) (lf 819754091852234776) (lf 12147925125) (lf 12147925125)) (node (lf 1613893) (lf 9298167929425630068808) (lf 1613893) (lf 1613893)) (lf 16175177963) (lf 3375473)) (node (node (lf 6509830161) (lf 7379508363183486566428) (lf 6509830161) (lf 6509830161)) (node (lf 1679437) (lf 115457848393736) (lf 1679437) (lf 1679437)) (lf 16980549861) (lf 13087211544))) (node (node (node (lf 13355786375) (lf 113262784872526) (lf 13355786375) (lf 13355786375)) (node (lf 102816619585683) (lf 8264961099116549947444) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126020317460381850) (lf 115462009143366) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1157563658807279808)) (node (node (lf 11745222795) (lf 7379562399781945344016) (lf 11745222795) (lf 11745222795)) (node (lf 8120639513) (lf 9298086856935755857978) (lf 8120639513) (lf 8120639513)) (lf 16577798375) (lf 3178821)) (node (node (lf 84626873552489231146975240) (lf 1135007169977434136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 127007486189767) (lf 9298122896727891165262) (lf 127007486189767) (lf 127007486189767)) (lf 16175194347) (lf 3187075)) (node (node (lf 3691307015) (lf 837755300651417628) (lf 3691307015) (lf 3691307015)) (node (lf 1062962225558880396) (lf 127552744914956) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16577650871) (lf 1008913529384468508))) (node (node (node (lf 900799099506311300) (lf 123158389522528) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7852171285) (lf 9298023803242437673012) (lf 7852171285) (lf 7852171285)) (node (lf 1679517) (lf 7453250308979743342630) (lf 1679517) (lf 1679517)) (lf 3522833)) (node (node (lf 10805715085) (lf 918813496874467344) (lf 10805715085) (lf 10805715085)) (node (lf 102816283967642) (lf 918839885153534016) (lf 102816283967642) (lf 102816283967642)) (lf 108807751488355205487820872) (lf 3408207)) (node (node (lf 1946378253) (lf 1008916274136809496) (lf 1946378253) (lf 1946378253)) (node (lf 4899528713) (lf 76974940848136) (lf 4899528713) (lf 4899528713)) (lf 16175194349) (lf 878301992559493136)) (node (node (lf 1400875) (lf 9298059818845317169180) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 91269397528596) (lf 14698602707) (lf 14698602707)) (lf 16980598971) (lf 1008913530995081268)))) (node (node (node (node (lf 1597575) (lf 900827140743299136) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 8264952088618760306734) (lf 11745452199) (lf 11745452199)) (node (lf 5839052823) (lf 134151559610406) (lf 5839052823) (lf 5839052823)) (lf 1056879)) (node (node (lf 15944059559947) (lf 1080943082922508304) (lf 15944059559947) (lf 15944059559947)) (node (lf 100617327796375) (lf 7527109351664846848054) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990887) (lf 8707809066472044118084) (lf 1990887) (lf 1990887)) (lf 3260715)) (node (node (lf 29139004497941) (lf 1134992876326060056) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526433) (lf 8855355999663247949896) (lf 12953526433) (lf 12953526433)) (lf 16846250155) (lf 3539297)) (node (node (lf 1269903) (lf 1008926169741606936) (lf 1269903) (lf 1269903)) (node (lf 99740291233316286277107722) (lf 9002812823478508863496) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 2007157) (lf 109964249595928))) (node (node (node (lf 13221568645) (lf 1080973869248479299) (lf 13221568645) (lf 13221568645)) (node (lf 131954281660560) (lf 8265069182209072152622) (lf 131954281660560) (lf 131954281660560)) (node (lf 8120770585) (lf 127555697705016) (lf 8120770585) (lf 8120770585)) (lf 8658034801)) (node (node (lf 13758603405) (lf 7084360451406527102992) (lf 13758603405) (lf 13758603405)) (node (lf 3825655833) (lf 7600923351756606799930) (lf 3825655833) (lf 3825655833)) (lf 15906709733) (lf 3359035)) (node (node (lf 5838675991) (lf 927840484519739416) (lf 5838675991) (lf 5838675991)) (node (lf 11953940559313576148996) (lf 7896134317226884448332) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980517101) (lf 3482023)) (node (node (lf 12953329809) (lf 8264952078723155656732) (lf 12953329809) (lf 12953329809)) (node (lf 59928551661581) (lf 9002956938666584981512) (lf 59928551661581) (lf 59928551661581)) (lf 1135041812513980596) (lf 819744752848519196))) (node (node (node (lf 13355901063) (lf 1080981571400237142) (lf 13355901063) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 8264979113515059462196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794253) (lf 115462277578826) (lf 1794253) (lf 1794253)) (lf 3260675)) (node (node (lf 13892968591) (lf 8043645186436697161744) (lf 13892968591) (lf 13892968591)) (node (lf 105565532897460) (lf 1135009369001230394) (lf 105565532897460) (lf 105565532897460)) (lf 16040911015) (lf 3293509)) (node (node (lf 6107389979) (lf 102262634922008) (lf 6107389979) (lf 6107389979)) (node (lf 127008023109831) (lf 8855446079352376918102) (lf 127008023109831) (lf 127008023109831)) (lf 16040943791) (lf 3416479)) (node (node (lf 819750800901554310) (lf 7600923335263932383260) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1504262753983479822) (lf 9002839847275296391180) (lf 1504262753983479822) (lf 1504262753983479822)) (lf 66528306077753) (lf 810743601377476654))) (node (node (node (lf 1138699) (lf 131954482544752) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 9298059832039456702516) (lf 134702591025301) (lf 134702591025301)) (node (lf 193522637217824) (lf 134151828045866) (lf 193522637217824) (lf 193522637217824)) (lf 3326229)) (node (node (lf 3422724115) (lf 9298122862643030704144) (lf 3422724115) (lf 3422724115)) (node (lf 1126002723126591642) (lf 8265069192104676802624) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 131957033582820) (lf 3277139)) (node (node (lf 10537361557) (lf 927853678659469336) (lf 10537361557) (lf 10537361557)) (node (lf 57729259970569) (lf 91268592222216) (lf 57729259970569) (lf 57729259970569)) (lf 17248952553) (lf 918841536031588368)) (node (node (lf 12550791339) (lf 8265060165114212745244) (lf 12550791339) (lf 12550791339)) (node (lf 133605361377491) (lf 111060607123476) (lf 133605361377491) (lf 133605361377491)) (lf 16846250171) (lf 878307492667850806))))))
set_option maxRecDepth 524288 in
private def p24665 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c7437946fb8e3a1bea364c71d0e1919d638e86748d071c74341400d8d920032363c6c90d8d19b6364866c8ccf1b2433346b58d921ad2335c7110cd51c0638887008e7b1cfc39e46f98e7e1be2353c73f0d4d041e3af81068e6b1d7c3ae47098ebe1c22349c7650d25197e3b2865e8e0f1d9438346f58eca1bd235fc7650d7d1ade3b286b68b9b1cd42e647278e6a1d1a361c7350d851bbe3a686ee8e0b1d6438246918eae1a421cdc757073518963b486248e4b1db431247238ece1892390c76b0c491a4e3b186248b9b1d3c2e644918e461242348c72109211a3e39384908d1b1c9424841958d220652344c68f032919e634981948ccb1a340ca465f8d120652083c679020d0036332800c8cb3197c006439b8cb20032195c32b07350e7e195839e9a77073469d4d45839e35126bdc1b71a2933de3248cf69a57143c6954cf5866633d2683c3331a0d34362cd8d0c99fb0ccc67e4cdb864e336a5f6c33317d9013e194804e99e30cbc678407d865e01f21a4c32f06910ed619983b4875f0ccc1d743ad86660eb215ac1d1056907960e681e483c307340f041e7839a079a15bc1cf056d096e0e8825a84bf074412f4401866a10020efc1cd03bd0da6198836884c70744131425d83a20972130c1d104c1082e0e7820a86d70cc41b5436786620d9a1b1c33106c50d96198836487630ccc1d843b386660eca65ec333197935761988d5c89a707442694535839a14d26bcc03d1a7a04e23a9c4c10b7d1a063a986809aef0b1c0f284db0721078e27281e28d171a2c0ca4d7580720cfa6b9c1271ae3349c19f4d41820235026b7c4c109fe35b624f85be8d5b1ab43ab87450b551a5e3a986968d731d4c35c4d6b83fe0bda6b4c1650315359e2d5833f1acb1b7c3a44d6381fe35026b0c67d0e91357e02a80610721357603084e506d5356e06d80d700550cfe193833e997705b465d4d5982de03440d14d57897e140a6aac5f705f1156626d85028aaf15642ab84ae8ea31d4c3a8494b85ae0b04169894a9aa7136c27f4d5180aa353e01e80749a830c9c01c81251a4e0cfa551caa31a8135360b180b10315352e325853f0c3535262e9835b0851351e181895e9a8b0ccc29084ae9a87268c033890295470b4415f8aa29a83255415c896e9a7f005c00f80749a7b006c03a4d3b80aa079269cc4e309be18ca69bc1ff05f1091e0e582469a6b17dc17d4ad395ee280c1818ad29a67193c19146e5839a136c0f046a38dca1a8a698c0c704392f1e2fb82fc8ac7158c2af84ae966b19442404b29887e2ca252cc437086210d459a4a5582aa05445e342b1856234c46998a5505aa2962699c2bb058629d2698c2b1128e24dc15e8938873b0cac287839d1a5534be01b83409a5b163c2c882f89a57072404381fc868312ec1a046df8e221b7a33ec7110cf934a62bf85790c65349e370867f8d9219fa692c49d093e180a691c495092e180a163c4e5058d3486317835507d1347e317862d03b60ab468ec1a10459346e06a83ec9a3319540e183229a2f154c063821a9a2b191423f4cb9817e02dc0588cb900b200aa675c4b919d532d632a8cb49a2705440924d11810e07ea687c7570d5932d60e18480993b30ec0f48c129937327464d84bd1969327625c84bb1939343608c84009a1700cc19e4d098662016c06f836a83c70734030822703c5341e04783ae99eb059c0b183ae99571d94351468588fe05ec38a875f0d0917ce2e48cf48be317cc2f884ae992b14642b34bf3839a078a5f6c08f07610b1e0e682c697c72fb464d8be319292fb65f683bb07722fca5f6ccab077e2fb2682c4c109fd340e0ae844697c70ef41dc8be29a03154c2b94cff8aa6075410e4ccd81be333267ec08f076533ee0dc8cf708fe1b4438dc71d0e3533e615c8cf783720c7267ac1d50aa608740c9829099e717fc2ab863299e301141a444d38b36046412f404f89a6013c1a94cef812a128c250849d041605a40154ced8cb61b5a19cc327067133ae304853299d30c9c1a04ce78a1a14ba672c6090a61338e19e853319c31b6c396c74d0e59337e30485ac8cc319843a385ac99bb175c0a582a899b712f401c834099b304040934cd78bae052c213467b8e6a19ea03ec043069101ee03e800f00f5334e1998cd28a6b136c14c805d03c914c629a84830a613356667813899a7148404c83b099a317fc17c4ccf821604240d14ccd8aca0fb2665c56507e132e60be81830162068c08481cd018200ac0be81831971331e02f802a8d37331c34d46ed8c4a15cc3b186e58eca1cda371c7570dd9196e32d86e2800b0014001826d0dc9318e1088c62984b14342858c2499931d5c34d4729800a000428681fa8dff198437f465d8cba1ca2372c2e90b0e0922358c6610d61198e32e86e4873b0e7433186a0998f1d5c39546f18c7215ca017c02f17a5198e33186f0998b1abc34ec74d0d39330e0778cc18e3219ce39f8672997f05140a4802a859f051c0a1802a8593031c07642c780c2079215bc0910442082a15ac279021a097a158c2b1056a0b3c15b894a856b0ac455182b512dd0ac616482b1058e25525a3c989169610c45a34cbd82c6059c1d94267987a099c6194cbb8c4e081417e4c39985a09cc1338c38985b310c1368c2c997301740d1433b864e0cea65bccb7197200bc5e24cb996f232de018803516e5) (q (ReplayFast.packedGroup 6 0x383c4c04e539312393e7278aac968f10645a3842f086e2612728c49d0761393e15d82c315ed1c766b0871c9c9b1bfc3744e4b886e10f447d4e4991fa22842188902832b033c0ca4e47911a0af44484e4589ca01840f34e4380320302720c44919f938fe02b83689c7b02140554e3b879a030271cc1190b36098a71bc5150a9138d61c48e33807e0d221e9c3d3069129961818a649c63020c0554e2f86fa0cfa4d9c9b513660c144e24e2d8bba053a715c379099e012c1944e298b1604141fa4e2780aa077a712c5530ae1388e7118a67060a2972711c309061e2aea710c6d30e490bb62f7815f05d916562cc85949c3f132403e4dd1819e3742073c06701cd387638d86c908fe06342234cc78346044c6634e1b89d20e3a068c0d101a600aa70ccd950639385e2ea82ac9c2706dc34241418b9605041484b67887a10c45b34c0984a20bea5d4c5c9058617925b0cba902a23022594c2c3027a29662e4829092ef29644d189770866265a52cca5916522d824bace1312e9385621d84391239362e2788d8a9c2710ec7094b2b829610aa4bace15165610f44ba4e15885e10c44bd4e13887210b44cd4e1182c2062a707c43d168d044e08b81130345245e21789169c1b0fdc2114e0b826a062a704c1650345288606e855b1441381e0b282fc9c0b159406f83ee9b3303646cc4dab8bde36aa701ccab0d960c72283c1a90c72028c3b445058a0a124c2834e019b86330666080ea9bcf05946f34dff87ee109a6fec4c50b7d37ee0a182a49bf31be438c4df7829610a235ec6bd0e4937d606480c7148137ce389847e9be3006c09c4def8cf21bf26f5c261055137760b581a28eaf1c6431087569b8f0fdc66b4a9d814e2a6633686e08cbb197436c4a958bfe081c17e4a91807a342c0154a8b807a2a1e685807494eb070459a49c38d9205742f48195083a11124a3c6e5058e0e4a0a7c947029e11b454a414f950e053a4a3c14f047229d44a38a9508d6270a543c239128e29d24e1c9c3153a0c4453a8239029d28861ac83ee918f11fc6608dc6829f231c53a814f144211cc54a89478c92251a531c7090e2928860a7846d153a231c53a863d152a251e67d82d1128d231e1178a2104762a640a788c714c62a742398ddb1529298e11d8a99045e28842a988c7018e053c6ee8639152a11c4543852b0ae21d0433a894708df06bc164c06701d9053e46389c3035237ac53a8def153a0b2404e814f153208cc5108dc70ce61c646f8864908fd053e6f78a9d029e37ac6f782c91be62a744e18a6308de2a52531c8c70352027446383cd1af6333438c8a8b0ce61a1606480ea859337bc54e82c9029f2a1c6f888c71386028c6f58a75035219240a7868515310b266f78a9d1bd629d44e185470606298c164839d83fe084a164cdef153a37ac53a89c3118e06a42378a95060619241db8a21018e11fc67d84650e261c645488cab0e0e19cc0ae82c903d234c410b86210aaa0e742234df38ad208fa6f7cdeb14ea0c444e14deb938608ec1178a99144237ac54e8def1be311ac54a4def918e06a46f6c6451bad37ae463822f144208ec54c89c3035218e46e08dc3196a2a523b4c52b0ed137a60ec82570055379e0ff8bc68d47154c67f86a30ae1058e0b081630055379638486f69bc713cc0358d809bc305945e347338cda1cca6efc20b0425377654c88c71442376e3228dd9836e375e6e08d7a9bab173c3194dd3873237462aa83de9b9f17ec17d85958b2a18ca6e6c5550435372e65e83f09b93147c1054aa38bfe0bf23b4c0c70aa62a8a342c47f0e3208cc6e4414f814606a43228d7b19861c6433980eb03221a143b48a7519f6053c4a347698352028c6bd87190ce603ac06387689b9328843398dc7818e03aa6e2c6310459370e31d847e9b831c6439e86730e2632ac06385531a0234c40f680ec9b7f07dc68b406980d203b26deccab0cdd36ee2f78399088d36e616782aa9b6f033c1f04db58c02115a6d9c53d095d36c605a80af005536be1fb84569b2715446c94dad808203026d5c15f088d36a61a183d69b4f01545f94da589b62fca6d1c55107bd368603580ec9b3f13941b44d9d833e03ea6cdc5e9088d36661d2809a8c3f0d541f785758c6210a22b7c5750c3e15ba6cbc1c10901365633a86d09b2703241ef4d918982140a6c7c73d0ae51d0e36987429b1b0e6c36b4d8b8aa215ca6c4c47f1b0f1c6c3a04d85847201ea10ec5550439360e26d8d3a9b0303b46bfc94b0ae535f62f484449aef0eec6244d67824e00240554d2f9af6344e66080ec9a231c6c23f4d0b80a2014c0d14cf989b2338e25f84fe9987330c6bd4cb9832a1c82551c0eb0ae2252e33b87428edb156c1f7476b803201d23b4c22f14411d9e25e8d668ecb12fc6a947638ab616023afc35508511d762f48d028eb3032407647578e7a15c23a7c1190b3609823a6c04119711d1e1938ce28e7f07346bb4685835a1a122f9c2c10be51c760188d128e230efc697439d810e0e72386c94b15450d0619383408dab0c9c685450f8a1e34421a9c64919f109160e5824483f307240fc41fd839207f20fdc1c903f50b260da82c886530ca41a942498396092219ec32706790fd619683f486a30ca41a846798daa19e2369c6d50da51af636a86bc8d571b5435546778daa19da0cac71d03291a1e38e86868de7) (ReplayFast.packedGroup 6 0x3eae095818a9f531ffc15e87989f4f18dc58a4fa590620aec4044fa3860e2aea7d0c24b1cf53e7e2d9824f05053c860888f209f3b081404d4f9b9d561d3c20b4f99812a3e2a7b3c3311ecd3e5e4f28ac306162c525b2c305139d2b5e1818ad696bf0c144e6499996ca2d7c4cc89a096bf10f421b8b5e933310bc4cc4f9589ba0daa1fec3fd08ad3e4e2c8825e9ecf0ccc7b38f9181aa0faa7c7c6410c862c427c6c1b9035a06cc4874f8b8a36082a7c4cdf712e93e1e26e83629e7f034c0a38062958b2c644f3830b158925de79f898492eb25d44bb4f459ea63d124ecc301061a0c3c4ec4f818c863e027c2c96b034e27927c1c01904153dde2c88f769eaf12fc7ab4f818c7a2db2558c5c915613d9e2508f669eff14641d84f7d811602240d14f7b801e00440704f79833a0aa27bbcf51082d3dd60a58f5105593dce0cc82a89ee316cc2ce47ff8f3a0b0c3ff4f6f8b76186a73ece7d07153db637d86d09ed7127c25285668bdf36ec2f7872282b7056c0ca4f6985520a9c0a38bf29ecb18bc31882591eca0ab21fcc3f9084d3d9e25385669ecb067417f4f6386aa108a7b0c04102713d7e0b28f5d84960bea7adc1cd03a20a9a391c7090e453d6626a84fe9eaf135427e4ed98ac23b627aac25305f53d4e19a833108453d460e883350b3612ba7a7c33707ad3d3612782a89e9717bc0af8444815302a436b4f498b36105a7a3c15117ed3d1665f84289e870fe466b4f4181c2068a79fcb1d087e2d2a79ecdbb1e7737946e943719912320c1b88c80828317a40a04f3982960ab279bcc6b180209bc61946bd80ae0faa0a0c5cb0d7a050279ac24b050d3c267848b33087e2da2799cc671e633b7c6244f2f849634d4796c19d05593b8e09e8ee29e572e34624837f18cd3ca6667814c9e4f10ec21e8ae8868b0d14792c5bd09953c8e1aa85669e4304540d14f1f86ea324a78ec14b055532965dd8cb106f2329278dc19908513c660cc84808f5305a43d44f17880a335a78acf0b00c215945d94b6596d2269c2188b649e270b5c4b64f1180ba0792787c74f05593c36624837d17193c2e0308bf29e1310ec21e8b389e0f10142114f058022006403c4cb98b9204f465c4f0380aa014c156434199c20d02780c36f18a93bfe77f8b8706de2e2277fc37706fa311277ec3bd07bd3bee0188b868bdb17b41cf40ad821a097a054ccc90a1d00060568001015119ee1c380570cf515ae38c873d0ad53be66248ef7877e2f4a77ac1bb03153bce02b83669de3161c07f82489ddf125c24982931d12006c131474d839a1d326f4c1d11bd11d1e25d874699bf09dc66f4e8b89723a2a733c3b91ccd3b5e0db8ed69d6300dc7584e77897639da6e9c0cf1ba536ee0af8dba8e230c9c388450f8392143a40eceef1de2207418187dc9de30c1418887c29ddf203c419830b0f893ae625b8eb89ddb020c28681fa9dd712f47174ee988920eca773c3a501b20faa6fbc5d71bed3b9626a84d70c653a5626d8e949c6b130c71a407d898601f2771c5c9051d37e60ff8e9a87c311fc6fc83e09dc3128424c84fc9933017c1b24bb389ba0d9a5d7c05b03452eb60dd80d303450dce5d68baf06e60de464c4baf97662eba5d6cee117662eb2770c37319213b7e1b88c5486e70dfc1b98ca297672ee41b88bb2968f165413047a981aa068a3d3c7a70f5212ba5a1c1ab036a06c44434981968e2d0c21e898090c3218421888749dbb293406389029db70c0418189be9db315742574ed7818e33046bd4cfb8c9233ea76ac0c90aa20f82769c09708a20eca768c1bd06453b3e2a88ea49d9b161c1234ecb8b2216fa764c03b00aa3b1e07a80749d8b0c0c0934ec38802105a760c29304be006c7444a8d807601e24a0c941151a250a4a0c42f087a25021e9c4c700860f4a661c1b7198539560e484b31ca9197632e833c9d7f0a4c0ef4ebd8dc219b472c4ebb821a04e266cccd919d13ae61bf86d49bdf37bc1ef4eb7807a3ad602a80789d6704341304cd98dc219b40554b558b0a358466c46ff887a2d5232cc6ff0cb1198633086dc9d630eec6744eaf894a1002741ce830dc13ab604c852107693aae2c88260824b04946b0cd610b5937360678dcc9d5306b4751cea308fd1c1669381208db31c1436c4ea78c8e15440da8d8f9b1e0c72752c6451af63a8e6c385729b1f363c367410f821e1002750c29305b52a3621b8a8c9a1b0cd46864e9f84720b9274ec05706c93a6e300817105f93a66188830b12b1399e2858e4b8976399a6cfc0611b3d36760cb8d9c9c93392c72447018cfa1c04092843707e93a5e26d8e889d2b087c5f94e93807e2e3233dc4d906cd19a6093867b0cd13a4631885809d1f14541d84e8d8a420eca745c27719be05e43a4867d19b13a2614981e49d0f17dc30d4e858526097a741c67f02493a061df833c9cff18b431485b90c352cae2eb8b2a9cfb0d8c1b58057072939ee102816d05ed39e621f8a129cef0ee428585329ceb002412447558da61d52739c7270e5d39061e68e408d6b092435a868e9ce3190c18e4e6f8422186a736c01300420302735c6df067e39a61b6807a9ccf33a4670852e99bf161466f4e65894a082a731c6b90cc9398624e85489cbf04341314e5d894a16fa72dc49d099a2fb41ec83509cb3020c0534e578a4202641054e558a1a1a42707cb471686))) (q (ReplayFast.packedGroup 6 0x182425c852c9b6714dc6d94e8d81323a321b3c06106cd230649d806711810d9e2728366a0c701b4035888aa0c3174c214505f893a1254281505d80ce24422c9c5970b2618ca215c5cf0c66165c215505b92e6019c47450598b1e1634319505799fa17fc29082fc9b4306d46d05055825604c46ad421d819e0872829c55503aa34c27dec5391f7941462a88570a09306d4824504f836a032432385511b0141361aa875f03420fba825c1b500ce412670c80eca08f0d5470250458aa6031c6f1504389c218ca81fce23207d37166e282aca083016c1b2503f95d60c04566503d9c3203aa81dc4f11d4d40e603588c8a05f0d8c1b4805b07d901de02b807681a3066c0cf80b71dea3eac09880d09fbb14741d64fc989f213ec2f84f0f829637dc66b8cc71e1d04a61728cdc824737346e886fb0d51000e094800302453f0e26c83870a013e9e25f849d09fd3aa63228ea887bf06441ef4f97898e0f3c2a44f8f866240e2604c0991cae30240154abf93be2afc1858b0494330c1450c4f799fba3e5a4f8cb3715ca0c444f84c8999020dec6444e2f806238ba66fc4b919bd3a2e01a8e8a9edf19047d34f67835e3f0a1fcc5cf07f13d3631f8f8e9e3b17447a64ee385863b8a6dbc5551b6d3bae0198eea9e17175c78e4cc789ca3c2a5d9c331198d1ad60e586b48e03040438044dfa05e137c5d98f6f0a7e18ac6cb90331e0a18c407980f904623d9c2dd8289050600f47bc80571f913e7e2dd82889edf18bc3158f9f1edd40e626e84aea06f40e481b8af6a0730b4c16b8964a04f322c5ed83bf19013efe67083389f3f16ec29f8bb30a863d642888525037e18ac118828305123d9c0e884111b2e0e2c26e8f231f7e3e7c38690269d7b3af419e503785a226225d9c23d17652186009801b00f11ed681b88610f6940de81b87ad086e216a81bc43d085e1e9a5d9cbb3205d40c634b86cca0532bd4568830314013dc62dd828697673dc45d985650472137c7f685610a86151c31885111e0a0b8c7ba903120513dd67ba8cd6976718ac6cb8f7109be2ecc11c90359f120b8a819c015003a01e25d9c0571765328e1b7837b19453dc611c8f7089ab13542b34f718a863d647b8503188c20eca7b8c2af1ee20b8a815c3551bed3dc630c862b1b2e1444292902b0aca15847b390310716104420182871ee207447df50318a4a0d54813502b8c56365c8158df7204f409c4cc4b59886e2d627b8c24f1ee140ae26e902aa053158471f8f909fdb01548054f57979a05e45fd4e6f8072300226fc23d09bd2b3e16989a28b3b0c0c56744df8c5e18ac7b78fed1eae167473786311fce08c47b38c7b039a137c8168f4d1f7d1676317862b0b7608e47f68f5705c6151c2a185111cde08c47b3859d0ace34e47fb459da052073431786310ac216748144fed9fda40be317862b1edd40b626f81e0a05708c42b347438e863fca7f6c5431eb208c47b38fed18f6073426f8fbf1f3e0782813c54b08f23e1478a8d891fe33fc45894d898c8a36242b84fed8a863d648134f159fda3fca2cecf1520160a4c76c8f9100323ba42ce456b8c8a15ac23f502784623d9c2a18511047239bc81390290ace13741c950299fce18c42b082e3055a093c0e884aea04f078c1c9502584f60ab2811cc41172607a460e5021877e1d1a80ad01517251d0e3a18fe8a03f13d427989a69fdb1d0c7f641bf837e34ca80ec1e9183d406e5eb81ed179140660ec82e2a0234044171501798c207b460a5015983a07b46384e6f8b7618bc3158e6ea0270a24808c293050d403e207861a98f731ec5c88b7f03d62e12806c4bb096e31c2805c4df17e5402663483b918b9401e26f822717e52e762c28587173940166268c1303da2e1a801c5850b59400625f85009d4719147514fff9ff630f263dcfff03de07a463d4fff991207b463c4ffd95c20b444b94ffb971a3fe60f48c169fef3f7c5c64fe59fca2c827fac4f509e62d32614cc2903da30327efcc6703da305a64ac3e319293de60e88f788b7316e42654f859fbe3e127c6c1b105aa3fca7c2cf8d1f093e960d881ab12211ffe3ff8fa49ee318bc3188f708bdf201442a884b102e21a42e485ee9fe7191c18e4ff1961210dc4b54ab18b8e2ac27f7c42912e93ea615e82d512991ffe7d482d50ffd3fb632385709b0f361c2b74feb887a10fc5724fe98c8e15b27f3c199034203ea7f2c43d12e53f8e4f8843d12213f86198832f07193f7e7c681b1035624627eecfdd060a0c444e94fdd95b20c0c50a4fdb81720f5a7ecc119082d3f5e2f4815d088937fe6ff847a87fb05ac1fe4fa59f4a1eda7eacfd5060a0c444eb4fd594360c0c56f4fd3898a3b2a7e8c3bb19093c8e26e8f229f33234c473451b8a36082c7cc809103453f3e4738313117d234e45388a90616234a2d9c5b3050d3f36183830913d53e9e3218fa69f9703240638a3e9f933d144ba4fc7807603027e2c31315b1229e1828311114d3f0e0d881a71151323664485dd19193f0628885489f7f14447dec543095d3eee39a860a9ef33c840154f1b84963de417d4e479e361202465cfbb1c8e0b5416188ca9f77239445082bb11a13ee67dc830f062222927dcc8b5061a23227dbc36100c53ed6317862b0c353ece22f8ec29f6310c45224faf887a10dc5214023802a008c0604fad86b2018a721c00f1c85) (q (ReplayFast.packedGroup 6 0x10f43d587a5100e1e3c23b8e0b10021e82403c43d06620cd421281a106663d4c31883f10f4a067431684570f56170409d8777051e1adc36586bb035a05740ca87c10f2d20163f08f530b820cc419a8b2b0c5210940cc87ff02761ddc14786b70d961aec0d083330c620fc40ce862d08ae1ebc4348855100a1f5c0d3815d0f8206543f74805895600a419984771c16212c400c25f073230c23e8c46908da1f423f0cf530c520cc419a8f1908491f06738845c8f330e643ae477786620cd421281991ea618a45958799101210f44028b351b2e11b4234846b100e1ddc3e08801101a0c44283845d0fc11ffe15787fe8c3b1c6c364861c8d5b107c32f4247897a161c3568246905704141748249198a34aa413c16505ed1ffe19187fe904b18646fe48238476048a408ca6513b11fa628583b90a5d1f9e12582a7054a18b486147c78aa615443f490e910891e762a9855110ae43a43f9477d83620b447f944678c5a186a091c4670f3a20d4014801f004a005c3d181230ef91e8e19883331f21048e3ce88350246118441341239e762094415879d106a11743f383991ba63cf437b86f510221c24389861d0f8e37840fb81228c3b340c30e8d7088cf117411f879d106a007c00b8029004a119c3bec4750f45119e411877d1e7620ac0db845d0fce119c4138dd30dea1c4c23f86411061119e3ce84669e771e74235883490473f84412479d90461e744154cc1818e20be0db8cc108fd208e87788230f3a11a4415479d906210f43ce4823904611743f3833106660cd418588111b6a3cec4128fe1105e141c7c8877c9e77209c411845d0fce0e6479d875c9fc30cc419990e488bb08c422e4d818c7e360270dcd1308fd3606064855109e236026f2c29b03c9378e0db8d88976b065c1914bb1976221dc322887e976318fc320887288bb08bc22e481f88621e3a238cda31bca340a233c46110691176119845c88cb092c141445da1d2209441785510efa032419783311a7e117441a863921ce43ac415846508ce03b46f18675103e1d0470d857288cf06a423887c688cb20bc41a8639065e0ccc85088230a562ec45da905107761d0433a80e888bb34fc417877d08ca209c22e806b1fc2207a232c77d21ce20bc87488250aa20324232882b08ce368c37e867701da06a4877c46d0f8d119e014801f004a005c1cc84690f4511960db864501da19d43a0857309e220c222ec4670f8e119422e8823105643b60518cc2a14b0cbc19890a5071543a62b290e8a1d70324697c1b71a5d43a6198833301be0fc2873c77d00ce1e72872c55b07d1332e06f8cca9d6312f475850e38a563622532c311136527664d989d914c9438616b82d312e1437e30b86110c65437686e843f0872250a86eca7b087a24ea7cec24b05c9311e0b68f9c97a32f4401b8c46a1b7144428986329e833df47a050d986b63dd62eb8f74a1af151429d84ae95bb09fc1724ac58796063a50ccccd09f927565628a1913aa0c4456e4a198606286272ec4951cb943560958286990b0ee464243ab81b20eaa627d00d189e12cc62640d781ae025c0d14ac986262b22869c3fb082d3a1e3278e86a1a311ec224c449082d433e1fe847aa197300c1358c349e870cc41ad8f43095d427e01c833c9fbb08546634e7585d239d40fe43ab87560fb279cc619211535c60d6847e8dd735c4001468b8bae3ce2333c2070bfe0bfa27ed09f1ab9123e28e844f0765122617d8e5687eb127c24b84fc8243113c7ee4107820e1a2a037c15102020cb401a804b06ee106c1fa848f09120ca4375867f0cce0034090809f00dd0fd60a88101006a012c20d83f521961c0a866c32d0096106c006870307e9432e33f86670242028c0374d959b2a03a24e5c13d1cc63b8a34dc5330d3634aa4d9c9b313b23f344e550c9881e0a1a863c59504c53ba624b8548831f3ba420b40e981d2063c07750c5827a19e22d1c5a30a52182a861c19d05f543061cc8a62a17f174415582ad049e0b92531c47f14c6111a7aac5fb1ea9361e6c38d7a9b7b075406385531a6236f407650bd85b23c2a85dc62f0c5642e67728d04a16f0b2c16b814e904309e417247a39046208401547a18f461e8401550b589e207ca123c105048d35de6bb8c5ca16718c47f682aaa16314541d94f299e52068a7e8cbdb1fa23202052ca99014942be0e78212a15b0efc63450ab897e429c2a44f1385a63c4a854c9a705a22c5a853c49d092a13fa852c4a1093213fa851c4a3093613fa850c4a70932152284fccd7058d42766fb8cc71e15426e12682a4a13318bc17d4ecd898613641c185029cd7058c0c540ab806a05e40554abd86162af2359c0ff1d9a39ac3595097836206d444e50959f7a186a801c50d0a652a7654e86d49d633ac46b29002a127131c71b50918792423e02180c0a11b066459a416b82de05aa834c03b20d142061f4908107d9422e2628548a1130b6468c508782e2180417d5085898a13042c050838eaa1792839c333098a41ca826c62b0c5241320b5c16b005542060cf83e508ad41fe01e80789b6b05c46da45fd8a4a0f5a2fcc5f90bfa12ba83ec55b07d941ee06a83eea0f3135c2e784aea0ef087c66350758462331a839c515095d41c602b838500f141be2038424a0db0d541c6506b80ae0e2a834c08f0055419e044808f07d9091e2c58246a0cb) (ReplayFast.packedGroup 6 0x5c2d34329819206dc70d404d809a0032066c32f06620cd41cd80cd06520ef41958be487370cc419a8237083a0eec5fa841b17d50cae20d8be086530cbc1988333066a0caa066c3bf0772033211bc32f06620cd464f841b1925032e197833106f63c7a026c0cb009903361988333066a2f9c20d8bee819700a400f8025065e005c199843708661e7c23584690f420e6c19783310195013619783310f6e10d4420846b08d20134065ca7506510136427832f06660e6a006c195001a032c3e88029003e009400b80cd009a1e82066c0cd046e11dc3c74237887a11dc3eb40cd88ee1f6a065c3311ea618c41998335084a06841f8819d0c5a115c3bb85c102ea032c066848d08f608dc1ed83251762110c43b886d110a21fc3ce85e90e421c6c6b84443834e0cc419983f1087a0b0c434885510e621ec0ae85510bd232e434980cf0d961f043f743db907610f4420432586620cbc199838b048715ec1eb4237865e0cc419987af0f4a1e7c0d6838b07ae13a429281cb0af61eca0e5c5510ad50336014801f004a005c241877708d2069c1988f530c620ccc19a842503420fc40ce862d08ae0664314884f10922114428815d0c6e17a459a8d97109a1dfc3e380c91971032e2358029003e009400b80cb08ea1e82065c475009b212c21e884e801b0cc40ca8f530c620ccc19a842503420fc40ce862d08ae04ec595804d064a0cbc06580cd1762090c25081a7039621dc43688571ae20e643898bd10e0e00320e5c3b706660cd422b8241087a2154439855105f617ba066c7e10329032e19881951ea60cd421281990c521204026819507b60cc47a9863106660cd421281a107e20674316845702760c9419784a1034e032c43b886d10ae0e645e8800d0e161c1c37c87131ba211fc3f9864908b9032e09d832f066610f4434885507322f440ae81a7064a0034385870f0df219e46e880c90fde08dc3c2400d82ba072c68184430c4204147148def0e06032c066800c8943072c192832f06661ebc3db87ab0f4a19040d6815d073235c45e887130e0e197c22180cb019a041432c8e2887b70f6c121c3311ea618c41998335084a06841f8819d0c5a115c3bb85c104861ebc3c787b70f561e94320847907321eec2f48e1d0da21c842aa879708ba06e415e831c84870cc419a8425033a3d4c31687770482128421e87d709561fdc12182fb102d12ae0cc819d1c1512861988f530c620ccc19a842503420fc40ce862d08ae21dc3ed886d10ae201438987071b760bec40d448d891a10ec21f8876891b1ebc21c87b687b70cc419a908d08490e7e23687c8832b065409188630956126425384a10f4e10f41cf4195832a1f4c35688630956126425384a108d60f6a1cfccb510b90656236885d0956126425384a1073d01362558499094e12840ca804d091a1f4c236885d073f0e7c43144d18052007c012801709a211dc2d3c84b08621e82246c04d091a16261ee887708621eda283c47909a3207c3eb441d86620ccc19a841c891b11b43c784370fb51076656841b19410d3e21b848c809b1074026834f086e05dc24680a308d61eec3b883111b2e1954091448d8052007c0128017090711a43d0441f996a048a20ec04d069e0f7621784370f5d0d3e02681950956126425384a1069e0f6e42e839f887a1e9a1a7c34f08d6219a1a7c32f066618142348847069e1e0453a839ba1422f8a1a7c34f10be141c188845d0fd50d3e1888822809b0134234846b069e11740918885109e1fcc11d823910fe141c3c5434f86222212083c469109d01360ca8333066a013408388591b6a1184409830b10cd041e02683dd020e05de19a817708362f520bbc331179d041e08381768657325c20d8c8e82ef0ccc19a81770836317a0bbc3310666314a083c179085a0cc4083841b02ee104c5fe417788360cbc1988c45010a0cc401b83bb06761b5c36e86e30e4e0e7c241848b18b61d9c18985a6820f0cc419a8c5702f205dc21681ad083e0cbc19a8c4b010a0c9401b83bb06761b5c371839f065612341a783db020e0e6a1eec333066a21a46da8461102e0c2c43d404d832a013420e885d10aa1ebc21a83dd107510760ca804d083a10c421684458f4a0f743cf441d8956126425384a110a61e9c21d883707bb1e8c1ee43e181463b5a1eec32f06620ca669f838c809b05740ca84ab0932129c25083dd08ea21dc0d6841d08ba048c30e88670fd617a431d8dc30aaa033c3d387130e3e0f8421d87070cbe1a4c8628445009a13442c485cd0dd20ca230ec431035a057411c877101921eec3cb863b0aaa18741f0441d883a1ab61888866883b10c420e461d8d5a37ca20ec3110f750f760ca8877051f05740d6828f095600a400f8499004a129c25080170f4e1e841cc841d0f2e1174324847f14c61c4c31086f50e0e0f7420d8442883b0e646e98555019e1bdc6f78709083a110a147c43110c506561988333066a2cac7a984250b8218a43168631027606740cc81a108ae0fc43ff8777051e1aec40087b710da215c40387db034e05740ca87f308ba0c44442847508d6213c43b83990c39201e1988335084a3d4c3db85c102761ddc14786bb0e3606643148805090221da402c1b308f2370c442480186620cd45958f530c5210940cc87ff03420ccc31883f1033a18b422b84ab0052007c0128017100a)))) (q (q (ReplayFast.packedGroup 6 0x1b3436586b919560a343118d30802b06d407780c7060600541a94483839e001411d81cb088e07446aa80ef039a203c17481d5181d072e0e584830476128c3fe44838396111c0e881cf000a3554241880f05d21262241c2390905072e0e581cf000a07446aa830309461fea250c1b9036e06b43e282390ee5126e2dd82e4888f073c61341cb89461efa00ac6d10cea0394033879a800b00140e5801508da20720e5c005088e126c0e588788937111c0e7849b047a12a4109857b19f60abc25044a98c9206e4077809d09520c144638778895303bc463878c893700540778215047e005440e849b0952073c05b85070425111e00a881d093612a40e78833105218ec223821309a208f4283c4770a9113460778215039a1dec11f80c7036e15ec23f8fdf1a25111e077809d016e33043bd41cb860a2052053c13505c9001600a81d1039e072c17c82f709a2179c0ac819702ca141c419880b10de1f7415c81ab000a111c38786d319ee3fcc43c8b3511010016077850709a2202c0ea8015106607440e782f702ca1f7417381cd072e001418687f90ad6169c664872b1cee304c20890c8800b141c268880b039e03bc0ea81cd181a141c00a883303a2073c17b81650fba0c343fc84d11016084407781d5057200140e68bc91822307c0bc827f17ed00161738d2b0d3e1ac4350866b0a0e00540e881cf05ee0594268880b04220e5c07781d5032e0be431381cb039a303c5e48005014e16222d3c1cd039e30346958c148abf00dc718450781de00540e881cf05ee0594268850703aa157a2c4c48108f5029e0778215039a073c1db8541047e038c72c80a7010a31da2b5c1cd1839157e0e68c168a0f1ff418887be802b08e400a44d183a207340e782f905ee18b4796401581de07440e684d1002a08ec283878d110206dc3dc8067086236f4432868b1015141e11d84d1002a141c43e843d0f61141e26880150a0e1e2421e876e8a0f03bc31d8dd889a308ec2368469093612a40e785490046084a00ac7830f5a019c11d8875003a005443880750f5a428c0e680ef03a213c421b8b9710b607543458802895b13c42b944a383a2073434584ad093612a425187b4894f19142a88d7f1c2503be077823301de08c424144a198ce073461e81eb182d12660e88c32891b03248244483803a073400a807521463fda238cc3304da31aa22ec343071509a66198c3d04d23002222c7d506062052221c77b0ef20c0c3b94433836a3fca20fc45b07690f7680d8b7287b701ac5dc439f85a2412a1cdc39908e103be07784430f7903be20f87e3073608f43ba846d0fda0e7c04e83db0fca06d4324847f0e3219cc0e68cfb1ff203ba1cfc39b07b61f94857853f060a1fd21cdc1d1073610cc1cf87e308861ef422283dd0fbd11161ed83010fc9110e219839f0fc60f6c18187e488670f6c21987e487370f6c3f2839b08671fd418883050f7a1f8c20fc1d1039e209a1cdc41f07b61f940e881cf1aaa0e6c219441f883e10ce1ed823e883f073c05b8619042510760cc832287bf06bc033815687bb04d414343db8f261fc421e8cb50fd9072e0b881ca873f07440e78d54873708c43de83030fc50dbe2af822c866b13c419a434f8c5a18a45da82fa869b15947bf4335837215440ca433383120cc60478dac865f00e40808705067d0cae53d8cfb14cd0c961878a0485ff07b460c428f973a2e7c2c58bbe848700cc3a34237861629da0e5c1d1039e180417f41958c8e363a0bbc4bf0a91057e25e833e824717dc6a5410782be4302066c1a107e1032e1258280804b1bec364839907be366a00bcfbb0e29003600680cd0b120652006c00d019629d4012801708d2048a065c0cd032a0cc408383b7214a3b8423590a102ee10cc43f88850a5608dc065836f195105de852846b10860e7c188841e824711b40604107820e03341a78194819b033423680cd02460cc4006832f071a02dc69f40cd86620cd421281991ea618a4006832f019a1204091838d017234fa066c331001a0094197801701821f840668123891a0f6c3cf40cd81ea0e32026c58b105500a636c833a803f13c4376400d809a007c00683dd10ed007e0068431085a1e7c006801f019a0edc0268499094e00a42a48507003e00340668499094e0edc0148549086210bc20c846102461dc4051817682471e8c3d2828f0f5500a619783310716003400f857b0199007e014801f065e0ccc1eb857b0396048c00f41cb8052007c026800d039620ec1218fe110aa0d34197833119463242121c32f0666090a0e5c029064a007a014c01f009a00341978331039600a4091838b107610d43d74123801a10b41978331071611d423b845f10861f24091883883970134006887308ea11dc22f88830fb221ac091c42d08620c4422e81230c3a1112067c1f7042500a6026802906561fbc274801f001a0cbc198833307ae0e6c7c88855019e10743a081ca883b1ebc268847508be069c43d89c310d1072e29281cb0ada18e423a887a873714942748785018e15bc23a847708be1d0443d87d710d206a44e1432b809a00a400f800d08ba11d4268831110f5072e2a8855310aa43a43f7402989d2007c006832f066600a40e585fd1b0d072e2188770805313a40068431003e013419783330f460f5c29287a509a206b40e5401f809a0034014801f004a) (q (ReplayFast.packedGroup 6 0x2d7e01c8bc496a742dc5a982c5059a25ba5a9cb53029d21a601f9070828b051443448418ba621025acc1eb18252d4e16b82d312712cae6bb8bd295cb131c7194ae38c961604317900e959f18a47484a91805629ee6678113082d29d61558f9d0559299614c82e294ab0b3c17149d9a02e2e2a2c2c585020243324e1c3431c1d263e16b82d113d126361ae802a929f0b5c1688ae88a3b1474301490d9e023122463c005005522c62c38c6a8eeb175c3ba851f0c65229e6348bd3077a3172442cacf12d5220e04a802a910325d47c483670d1521fe2b5841690fb107448f487b8c96186a43cd0590b2a0a1a43bc599050521d64b58feb162521ce0a7893d087a2a0a15dce5305763ea44b242bb8576393a438c43912dd21be0d788b0906b20c41544833906a20ca436c831055921ae29184ae90d30fec2124867925e3ebc52648658c8218dc5b54863898241642df485fa0b2164c20b485d89b24182422ccf31089216e29186ba90b304bc015485797460df464048558c5a148c4184853a1b6180a428c4e7095d213e82c8dfc829b00640a643a5874a0fb2426c05f06d1212e3ec81de909320c431948378c66175c41b45cfa19e00aa269c4d30b9d211e28988458bf612ba421cdd50ba612ba420c35b09cd20ee3018632907306cc44848378dee342241aca5502a62dc2419ca5516e90b0e2ee8bdc85770aec1618aa0906317542e884ae8f4739243d1482d8b92253a415c51d0c650536010814c9053348c31948238b2a0ad23dcc7b915c9049e6b08126903f334c5f1481d800a1a7e325869f0c35206e2718de49033165415090db095d205e0c38181034520164028c00902b4044172481385263912408c0f701e2068a35ec0510d79203e5e98c27006a3962406c19f0342046a405d0dd029d202604d802a900f081c291466b806a19f43358d66900b09d463548038a060b9417184d7204920062d384248fff08f42824669820205e401a866900011ff617782128ff7165412f47f987121fe4282445588aa1fea3fcc23d0ff11fee28e83b48ff30e2403d469b8a1a1a6a3f1c2b903aa1f8a3fbc2f504151fd62fa81728fe7134c79b47f182da1fbe0b4802a8fdb10b453647eb812e0eca15dc2bb05aa2ab23f2c14302351f8e0f9903119ed1f8635d8f44869f092c1a747df9a8a145c1eb47dd8ac61f6e1a9822c8fb3017402c81a28faf067c67a8cbd0aba0fba2cdc1190b363a123eac4bd1ae91f4e04a81a28fa306f46b447c980763b1a3e3c23d1aa51f1602a8da48f8733b419c42498b1609223e0c4d907191efe1c684d909fd1ef610f82128f77125c27f47b995c610c44b1407d87a201f23cfc4bd0f3d1ede2c28e548f6b354c15647b391ae229c47747b19b4a08cc6a947af9a1a105a3d6c23b0a091eae02a8e968f4f309430487468f4b0994170441b86ea106a3d1c89d113210bc45047a1801e37c23cfc26f1ac51e7626c836a8837106c3c08e4d1c511e6e2828797847a01ea3c9c57b0a090b2e16582c512c51e3e01e81388f1b136c280478b9d5e0ed23c4c57b19c51bae01c86ea8f0f08b411f47858072049c693833a8f070d0c1c647818836013a3bfc5ad091633aa3bcc77913ed1dee66d80391d05007e2e3863f003d1de65af89da883b3a644868305121d0d3e16c834f1e360aa4313841c8ed700443b5477780762a1a3bacf750ee7331c6fb47718ee21bfe37f8993085e263237fc4310dfd1dc65a98b59131d1dbe2c384b90c1214342d687451992343c73a47699d36098a2e7c5cf028a10923a6c4c11d951c8631c852b1c4915ce32285728e2b066c240460187ee10920cac5530329017e02f8bae82e305c43008f5c8e1f03740154709817602c42d3470582ba06b453145cf884637dc2e7825e8e0708cc72b40258aa2009237bc4dd208500360068c088ddb003486b46e9801a3ef2371c00d20d11b6600690948bf300342fc46bb801a41e20b5c00d02d51ad60068e6a82c700340b140d1801a0342358c00d20a91ab60068db88d3f00347e44659801a36ca310c00d1db1158e00685628c3b00346f445fd801a2a422f8c00d1b61155e00685568bdf00343a645cd801a17c2167c00d059d169e0068cbe8057003401544af801a12ba2cbc5510a5618e42f480250ec2182a2c4c941029d15ae2cb844b0801141e07f85870d6913466148b80895300dc19d42eb892e0baa251c6390ed10cd6169833489430c6c408449981923682241c1b9212d111e0479090888b050c84d4443878e424a1d5c55d07550d4e006821501de356a175c49f1eed0a361808fcc839705847d5401581ba3eb2002c01508f20012011c23b05c50056002846b03a2073c0028d5501de111c0e580230472005440a87d50f060bac17481a9018e21d44e587ac802b0a342508023047200540e5844703a2073c0028d5501de20643c382eb05d2031c43e89cb0f610a360118239039e03bc2a9828d0426027476b87731d5213c43c4428d81de154c250835280470a340e881cf000a355441484a1002a20b407784450426027401180b91dae110a011c1cf0942111410980ef0aa61f140e680231d5203d42748ff6888b03bc2a983538a4a3622146c1d1039e00146aa844503960ae467d40158396111c0e881cf000a3554077823b0a7e08f41098443013a120c22280150f860ba40ea82b906a6) (ReplayFast.packedGroup 6 0x14171883100ae353c69e82e510d20684156827b1b7102a602b8d4f091208fc002820f03c60b8c1b680a90a72150c4188ca910362c2611688378aca3e5240dc23f0452437a054c23f042a1dac107821110d2206c1168fc1069a12c45958c490672309c0548c5c903715d432b823f033e066c0d08229106e34240c5862d1bfd078e17282e300ae3b2440d8cc7052641dc27281e30462353c10981cd20262c2432b888310f21bb2584c5b30dd1220e845865721b521ee04c8b088ad73a3466644ab852a3c8444181a28913122402b823d00ea00ec17282e3070e21a41198541198e0f5c567894f04261c0c12590c314e9122602b823d00ea00ec3b582e505c60e1c2448b350ca2065c0cc8233198e15ac6b882131f161602244c057047a01d401d802d1a9e34f43b582e505c60e1c4348233198e12ac72a8acf129e084c43d827b0ee60ab40ce848916132f8c707487b929e21ec143824b1cae2f8c5848ad3087a3de272ac233198e00142bb857d0a6e14f443c8ca9095e0d5c7478e539656383a255c2330ad20b9417184ab129e084c7af8e57189231a47338c5c89570b9417185770afa14fc29b853d10f232a4648827b095515ae59a81990ca2015c11e8d4f1a7a001417282e310d215dc11985370a7a331c654883110920ab42b5827b082d33b64b4842f12dd0e8e1ab83a3095d214e0ce8cec895712ac002857d0a6e19644188e1710a6394a255cacf09560ab2729c1991c1515761f5907b0aba3b4a5a6cb4d082d286650c8cc69bf73c846fd4e4f8c6221526b6c4931ad924de49b814e9c9b09847b58b469ae700e46b94ab9857e2ae2420c8410b99377613d84ca82c300840b0493785ae24da0b0c2cf1bba068c0b0847a9c933c847c94e31829e13d42788a7c9aef3fd46bb4b4d889a1002159c2b312a92d164c38b45086e2d32714cf390c323972712c46b1ab63552415cc49215a2f4a098c64f0261146628c882a9c373974845493b837635a2165c2cb1276299a709ce9d1c7e158468d4681821a3f621efc68107bd24de16089368aeb124c730442b8aea10aa6f9c3eb088611848584dbb9b7605da404c4f509e62c5a0b5c54908f6144c0b545cf8396058c404416b82d6026c2e74df189be3f026f7c8311bd3137c86f4de585de378673282629bb31dac7a24dd59e2642a26e9c9a31b7b0afc55a4dbb893a12542804db99e923eca2eac5d50bae20c41d1836a9b6b41ac03a4b5f806e2d7a6d9c165182536866d08e569b633a348438e568cd705e433543b5a14e0ed26d0d0871d591eee24f87ba9b1f06ec0c590df10a5362e20b8fb3080211840bb4abb86222aea08cc1cf023238e4102802a9453293c1858a289b1313cc27a8a16814b05e40524d7f8c420fba6bbcb2109e22c7a6baca0109e2280a6b8c24b05f6359e3168a749ac706a46c04d6190621ab25a8cb5115ee0c445014d5b894a3ba2478c89511ee10dc4784d3d802634f26aac41708b2100269fc4f111ed349e56984f12051348e143824d1f65344e617826b17f5340e6a88820993b0a4c2ca8c9c99eb105c14381190ed21002679c24b05f120863b5803d00ea1ab44108f0299db06640c5476f84da1dba35ac0050d6931162c8876885d7129417545fb8bf63112432c63f10c91d3613d874c99830f341994bb58b322ed265fc005095d32e627186328d6709bc3594a9d80662a72562c515158932b631f8d8a995343646fb45a38c7e168a651c5d71e1d32866668cc6993f061c0c08776993b14f400286590aae139a51eca13141e10dc48c49ad947a26b41858a2699170b5c472481f876e207a642cc85191500362908b9d0019325e74d8d0c883f107c1eb486b800a21aa649ce39082d324620b84630801323e63b8e0e900b201461e4c7787ae117c1da4c5794f22c8c18989ec93cb3c0c5d749bf98ae27941878311137d24ee168893a906b3dbc31d8b1a854b20d40e682a498bf317c5f282cd15ed317e5f28a68875f0eb41d7849d00322fca62dc2d305a224ca4c9c2d305a2264a442c88505a20b5c58949e594e20c4c4f24c57942a2c541868a9698a711ec226841683a30a9415581d110611ab67ad86ac88af100c22b4c4b99c214b22c9c593084d311612982f89613256c4c5830b12252b265648b0914e20c1c5614b099db60c3452f4ac993ca3b6c4e9443592d610d45844237846e296a146c28d159130c62d3842698530c0c566486b8aae21aa438cf2710e2258a60cc1b312c930562308172954f28dc0ea8aa6982702541054c11936e299c1888a7e981b112c20b40178c76005c23f4843908618ca604cc3318ca31740268c2697eb025c1d74bef89f612ba5f5c6091779214e0b3885297cf331c1c74be5858a0b4c0a74be1998e31ea5eec5f710f504c62fa8632825704ac098802a90a718cc0b2885290b718b442d4bd589763efc2974ba1993a2e825e8cd3903c114763198593089e14723b9c7730d15253e313862f0b0107064a7896305a625ea07dc1c101f52f164188a74977f067404d82ce814b00dc05284a882df06740b7859905592ed6179811504c52ec617e81690ff60be20b7c16f02da180a5d7c2cf0056068c08a82ac829b05340d14b9f850e0a540d14b9d82d61faa32ec2871ad2098a27bc4b70cba13da5cbc92f171707544a84b7587263e225b8c01906d510ae2159061095d))) (q (q (ReplayFast.packedGroup 6 0x5fc3d0409b801a026c6fb82e2865300ec76487da8137026c69e82e30ae20ca41c4857b09f615e42c5820d068a3b240028821198221522c5c571065215fc2bd838905c6001400682af0b721f1434f858b090211b40d281970332066c3b682131ae211a40fb881f064e12ac35acb51135a190c7018dcc8b17026c2b883290af616e43e284fb09f20e241718d3d068a353c2c58a210d1b207c109458b85c6001441082130ba220c43ef8e0e868b21fc6948297050d0ca62b882e301361dac002800d0b1616e4194803b1d920b3c85f820d0baa3b244a78acf000a0d142ab84e710d5175601d876b193e38ea194c2e3159e1dac00282af00ca0e2c01f8075059e01545108a7504263e2c2c086350ca21e8c2ea8ff106521bfa2eaccfb1f9641222dcc2330ae1162e2b8809b001a15f42bb82e3000a14dc29e88311a063274143457185c6026c69e876b001a0abc11f858b09d20e2485387bb0b72175401d820d0ae2348c64880c08bab08fc702876b0baa0ec45f1866991e20c9c5a28ea7095517563b58c768b73162c3dd90a70712026c11f82e31a7a083c2b88d8a8b17003404d823f05c634f43b580050b1600fc03a82cf06a6015485f85b9068a16ca2dcc20f098e158c11645b38ac608b4101883110a1162e006838a8ae334f43b58005007a354413c82cf030b0d4c6e2417f807a06140bf8a8689572bbc4b2836b886e2bda04dc09b05c902a60ce82ad043e33bc6d3409b86d60014039807101f203cc07a80a900560254705809a87d722c4619409b81f203cc1b5807300e20014054802b012a068c006809b05c612ac0a58287046203d40798099188e36a41f5857108d6104440f8e0e8ae3104411e80f51b5203cc1f581f7103e12265a2832716a226b46e683c199561cdc656436b81360d3607a8212864b04d435a416b893a34ec1b7409b841e01cc038800501f203cc07a816b0d6a333c015841102c6003404d838b0796145411e847902ed05ae107800d05c637dc039800501e603e417280a905c603d411e816b0f120e2485387bb097e3d6426b84db1b1609e41568bbf0796437c0bb416b80e601c400280f301f20b94054802b04ca0b8c292823d001a0e2c19b84c7068637c41f7816b0902116423586350822100c7d08324864f2d0459f843712fd0c9611e89d501ea038c19285510ae21d04379832707820f0c1cc8c0102f2078c43e843714190c9e6938caf17e219a46054325957e3f54123887d086e281a123c31115ad05ae006823d05ca0e2c1a184c71be201cc03882e302d61044143829721bd05ae079823d000a03d471b816a814b029453489b906222a220e3c07308261ad20b7d077042505862f487048153333c7908286814b029457c831313b902961868324801b02a423480a902c2365c326862b0c4e18a41188cc708da01cc07c80f301ea21a41c380a509120b9413282e300ae00141098baf095600340108fa104121dcc68d8be31cfa127c22c840102de09fc6938c4d18e22f5c6308c6d18e61824758416f800a0a1c0e38d27189a00dc5eb4161814a02a42448057047e01d401d8213040607fc235846910d20e1c17182e5047e087c0b7805700ea00ec0168d4f1a7a00140b0827b038f313c132846d068a16d425784cd06ae207c66984051a4e31346388c1b180630d46308c6d064e071c5a8850b0b161c043464161850e093c6aa40a58152122417282e3070e21a402b836d0422083c002816101e603e4039823108da365c66386290c9a2ebc7d0846901e603e417182e504ca0a2c052827904fe101c4ea824718a2308c6268c2f0bba0ba47ea8ac6848f319c6198c6518d613c412340a5800a2ebc0528515173a422c5cf40a580fe038c5958d27189a300c0528bd682c3001410782110152122417282e3070e21a402b823f0ed6353c0b085390a860f8c418856321bd0586234816083c73f544f4416185ca0b8c0b0846d06d608b4315834d106e12040a581e3032e35c21b5c2e505c6067c0d080df1ae23a3c0f1cb2b1a4e319a0b0c575000a404c2da9073080a2862054c48905ca0b8c1c3886900ae078c05481610b7200141b580f501e603e40398231042612ac3b985b307ae395c2ea8f2e8b6700144148f7086d70b94434838705c6015c11f876b00ea353c01d8213040605bc1b583e3849e16ca0b0c0a905c621a402b83e301ea03cc07c80730462001410984ab02c20f5c6d08e5701320b3c3d4802a82c30b8c002821309561dcc0b04829999e20a20b0c213000a0584414c87b00550f8e244865710d20e1c05481e305ca0b8c02b823f0ed601d46a7803b0426080c111887902de0daa1d3c345095d0dae0028345095e0d5c40f8c8e82df1a2c6ee8ca8815312240f182e505c6015c108820f000a02a407980f900e60f8c2a285470a7620c46548657175e3e840b7819d177e36641d3836b1037349437b416f85c620c485f82ad1f1e05ba1f1c0a9000a0b9417183e30b9f14e42a18dee8a23184c306884887c702a4118807301f203cc002820f04220e1c24481e305ca0b8c43480570cae15d440d86310a222ebc2b383e3177e173c6ac847a903715d4039800502de1dcc73e8d1b0a2a38dc8458b9d050e068c17b8ccf0bfa0a741d4882882df0a547908297034600ac86d816f0c6502a6107848903c60b8c02b823f0152151429d8ca91612) (ReplayFast.packedGroup 6 0x331c1b886b50476218c4ba865108da11a4235876308b20ebc2884b158466331a584ce6d1ec129962d885b7095d25c605d80b10d59229e0378c7a90c701bc1ca48579efa030235dc0050b9a352a2c9c85d095e1aec2c943afa04e341c4b0406f92e211b411983af00de1e8430fcda51ffd01be4b8846b0ca212042bc83af10c608ec5a98469033211b4119823d0c3e3b3420184251ffe136c5f98e4300dd187e4b8846b0ca212042bc83af10c608ec5a9845908d2066c0cc846d046608f442f841710ae187c5328c568c3f409c4b08e6d1c82341c200861f20bd0ebe4b8865108b211a42358481033611b42bc823b046608f47ff84db198e2fcc1f78e43075e229c208838d1dfe2f8c28848a792e2194422c8481033208cc7ff86e51e3a1ad426d8bf30036100423485790336331c1f783af08da08f4721846b04762c24207806f114e40da584cd55071a3642574cae905a2322a574c89105a622820aac15302aa2df256fc99312cd2b5e44388910622228a037c06f095623c456a8b611066019c5d58b7b1d162e9256ac98b0622244a568c207095d2b161418e5f05112b0e25d8c4b067d2afe211897492e32afc119897112e92afe61e8a7f0822103c11d828916a52a5e3048b5492e31ad47ff406f9746320c6438c0700de2f6a4b0cc85190121f67bc841d087a078a20ec41d10fa25c4181896094ff08cc532c38d198e3ffa0f1cfd503c51f6600d87d894bf2e8c0a88c0694430b044a64a198a3e180a1b1c36706c528361f780dd1b4927de77284ae93cb130c6a944e190620aaa1b1cf0b06c6326427082aa81bf159406f822c935b2a8c257497b857e2ab240cc1db103123ce28f8d2891633f9458e487b80ce23ca43ac57b17c521c66998197178d216631986f70bb11f6600c81730fb1129e25386fe888320c415340298052110242acf690dc921464bc84f112f520de50c83929053067c11648219e42098a40dc17300bd1f7e663838c8f53019c0d78d808b5f0b044a845a996da10dc5b144858b5e12142d4476d99423572382c13710b10b0e1618bde8e031f646d246c599ae0b1c211842509c63c4235ad09d03be331c0f0814920c1194e3298ed08d3f3c84130466b90e221d2159d0b7059a0aca334c29b1fda369c319849d1ada17dc3068dde84d730041358c328bab0c1c1898ade8b732f345fd8f570b6719ac36283148b172f640bc8c048ae32f240bc8bf6891327542d984f103c511367f9831d1e9a2da21bdca5f060a2a5a0f1c1e3158e0c2c58d41719f421fbc17b409b86f62bac18989da801b026c20782e5013616ec2de85b504f60b8c006807b047a141411880f51e0a40cc226846d0912084c234858b0d1605c472b8e1317c614142b841718d1605c410383b3095e20c47098e1709ce067484c458b80f608f428280f504260b942dd85bd0b6a08c40799033198e35fc40f85719e6614465918ae1062227b2244c00d00f603d4172809b089a11b42dd85bd04f60b8c11e8231055e149410784890d1611a484585751c6e334471f8b2b0a0a35dc81489ad0aa612ac7998fa50e8512262dd823d0462369c234857488b72ba42788ae6889b0b9404d827b05c60034226868b12e91136006807b05c608c4110ccc71f11026e17282e3001a01ec07c80f31e0a40cc04d803d04f23adc4f2868b0c52365c4ba409b85ca0a1c17282e31e6a003403d823101f203cc07a823d10c23c1414b809b089a084c7c5820b092a147c719863308ea11dc32b845b044111361e78ae481370abc00682e305ca0a5c14a807b01e603e40d1824f1e6a08f4282823101ea026c1098e571fb62f8c6bb8c66883f2b5457c83031409026e79a807b01ea2184782841f08da05cc6e3809a883f37a4292823d0cae105c562844d02e6363c23b854b165635dc2b8897710e206e43a1437b861e0c344fb432790360da2110c29503461ff40b941c786f6319a0c2cac306122c52054ce23207e29fa04dc28705d62d32006c0a9047a026c00682af05c60b9413d8185041e37dc0e387f9007e2b3c7818074838f083c10681f7046608f4002838b09f213ec2bf857920b212bc6a287df040e0fa45f183270956383c235846d16861ad20c2c09b001a02a4172827b05c608f40028185042600ec03a8f030c5218c484285d510a9061611e8005098a15ec29b88311e0601d401f838a8153026c0c282e305ca088410781f701e603d407c8071038e09ec039800d0462107c34585110b16365c23586290c4e02a417d840f091116ce4ea84f11fa912267c8823101ea3f6c5f184888b1700146d0809920f618c44f245118d1608c410780f301ea103c002838b0f7613046bf8da1103e3f6c707441f81f203cc14d8a650152068a110c18501ea084c006818501ea03cc03982e305ca026c00284c504f608c4110841f214e1e247ac85111c2e42ac1e58bbe883f103c1c54221898a01c480387c51b4e0e2c24e8511068615220c2c09b001a00143b58d3d047e381417182e504f606142c5820f0406088410f841f0ff200fc26485b314aa42fa20fc2e31bee0abc1c5881f09d216e420f86688b7337dc647458b800a1dac69e823f05ca09ec0c282e3042613142c5838b007e01d452a835300aa37122c5c7891aa63d6468e8e16830b0b8c01d8ec9041a29540c2457195a22bd41828b4e8137026c17243459a9e)) (q (ReplayFast.packedGroup 6 0x175450d830913ad274e4e983071f8929862788a60925b10bc21e892c94f709e48434a5d95323ae23c2c1790f0926de2b28848936700cc01c8b78910737a430b8b8491031da423d40b1816202ec015410b80823d8475d810b05ed1f0652e8a67060626da3dacd9f19ae39123bcc067125d1cee73d8bbe8dff067c0cd818a86f71a0415643699a5a37f2175c91d1166285c50d89b1035e18e482240d385d61f0479580d285e7107421f81e281af0a5414b82f30c65034e06b836905d6083c65a839508da026c0b880d304f633442348f3881a7035c23480d282e31de43da86ff1575034e1b480d7196a0bac1ca846d0aea026c107821105c605c411f80fb01a61c3a0b8c00504620dec79a824b026e05c40ec8ff686f712241bd8bb88dff0b9c185877889432b9c59d828d862227ca11bc237136612841464237894208dc4d944e383be1b946af4221858e3d0c6ae40d785d6035c53d8505044208bc7fb82c703c2077c271805d1fdd088617180d78e7608444418a7b0a7615141b482eb000a083c16c88310cae035c13d85b50dda1bfc7c440d794f6141417580d7046208847fb40d794f614141758ff711061cec23b82d9038a08fc53d800505260a6480981d9025e04dc01580d7199a2202441ca7b0a0a0b84172822f05d62b6239dc36905d615d46718b75110608bc16c873a91070b8c1b4857519c60bac5d5888305363fda5d5cb7506d229ec175857519c62eac09a90131fed2eae23d8dc712e92dd61b4857519c60bac172822f0e762b665ba8a65998e3fda39dc1e11fed1c3e5f98ff68dff0b8c27286f7055a3f9c56c465d93321e8c32e856f1f961cec3a087370d7219d4655846f1755197637f89991d9e1e8a0e5c1cb0cb9036606c870e939b01641f7436986d2184c30680050a72299469c82eb179e3fda180c301139929ee1758bd886d311ac1b44567969a3acc238436985d62f64617831f064208bc1b482d908f2141453d4369985e08bc190831f05d62f6428285390a860da423c856714f71fd47fb456786422f6428280051062159c5ba436985d62f64282836916ea0b821b4c2eb185e184423c8461045e0c8418f8bd90a72150c002820f198e1bdc37482e110923dd47b283e714f60da2617c005185e3a7c2e782e2985f0bac5ec85050a72150c002823f0c22185c7fb822710920b8a614c5dd09092b6656c82e29847325c3a74c1182f2300a607cd390dd12ff65c2842697bf30d460781ed1705159e30890df0dee159a5ecc39519f20e32068cfe71b3a06ec06881a2979f3b9467142f383460bcc34f4bbf859e0ab2420c62f10811f0667187c10a092b6668f823e8f6b30a457547b390621ed21bdc41d00da019c3d9418586f60614187830115b10dee1bd8a70976b13c42b74baf89e23402414c2791d411f7600285fb05ee158c414425184a21f725d5c92f169e17cc4a84ba583c2212c5da8d38973f2e5463981ed183d26e618f8321090119a605180e88843230c5428a811ac626e2175c2eb196a0032175c5b905d610845b18211001a1dac190822f0cd2104c714807b098a151c29d8ecb195209ac2c442eb9a7a10845b182eb02fe1e3a175c421001a08bc69e807b05d61f1425f87bb214e32a46c542eb882e1084006822f1a7a01ec5b1838b198e2e7c1758773172d0bae190820f04220a5c175874f21b61f4474d840108f6150c6544b9f8716105c00285450a76117c7a18d0d172f3cdc2c4442188420db450a41c7838e312250acd850019108621085b984720032210c065000a1494157800d00f61dac1178421007a353c02b8051071613a425f8fa70f761f846bf89990f4615bc39d87411b0e1a5c33a8fcb03e611bc5cb4421801a0c7c69e807b05c2084421083b7142a13142dd8e37165510860068321063e34f403d82e104ca083c2dc8a1504f613142dd85b5211638dc2ba90ab21b60e2c2ec842118112856002820f04220a1c20b82eb1c7233d432e876908f61ba45e3819d1a9116e6006822f1c4e0c6c3b58d3d00f60b84132820f0422151429d85b904f60f2c2028c088b7309940028287082e36e47a88e3908320d6c2e982e71e8a00b42dc833b0dae1b8432d86c7062a15c40278bfd179e16ce0bc85b293a7285418489d28fe71fcc20b4b9d806e2f4a5c2c62d0c62210a3f5c5150fd52dee790825e96e3381416380de96c70b640064b6181be0b1c6654b558dee12ba5a7cab5149a3b7467f4a6193822a6c1858a60969b31ac13b8c009207240c0518a12967f0b4c48e459d95e616744ff4adf8bfe33ca4c9c99316060b5c56f481b830e06047a0452f967e14ba3fac1e11a7217dc0f081df109634e400c801b0fe90c9e19380190036206a4d6cdcf15a226b21a0c3410a611f4e04887d2935b373c4d6484d821a2d1a1b4c369109a00640b94b4587562dc2220c24f0881286600d80e11e4105261788a1881bb052406e487790ee2b1240fc81f206d037606e8fb691533ee47e788a88137026c6084b418a1a392a59fcce106792c8e0d08bbe933b024c0d14937a16e24f41668988886b10d41eb48a783522272431c1b7035a221a159c2b3126d1ee60198b84886b117c756406f80de15ec63d442d8f7210d421d842d12d10ebe4ce89a5085e26aa1b8caf715e610f44b2406f86e201bc4538233198e08ec4318f3303810dc603788a70466) (ReplayFast.packedGroup 6 0x204c144828304a2159c43b87bb15890e963f583a4908f201475d8c38907720140568c3890332c8c2704567849e159c41887e70ac620ea3f5c35913ad094e35c84371dc62722128c005047e083c086813706a615141298251188e1bb40ee870484a3094c128456b8686034a2b3c2271031145e05e804687fb15ac06f43e38366218a161c25f04ba04545e341858fd6267485840a58422061445a80a502ee0f1c0de82d9039611e46ad42a5893e17447b44185830a05dc09a80a4830b0a240bbc0a508da02940c2817701a6131c2a485170a26381c6ad84030acd05de0c290ab138602940c28d5b054a30e475981650aea00141078e071546211c0bb84c710ed0a960c290ab0d8109ce3148b84830b11e4052410784e630f2052c3fd041e041c05282a5098e0b0c6ad85491f8221c445a8321030a0f8c79b822f11ab0b84651858890e30b0c855857507fa041c11788710d8320144e142c3854a131c1fe820f020e08bc052864f0a721b04699819703322f1c208800512061fd446a42a585860a94855857501a60ff4083822f10e1270e210814e90e31e846bc887085870a9485580d307fa083c083822f014a234c69e82c31ab6098479b814f08f643446298c0d1b5e2502438cbf318f50a9606983fd041e041c11780a50c9e14e42a18d33032e06645e38871000a240c3fa88d31a7a270c15290b3168d270e12d8b968feb1ad43fa490389fe354c3dd84d710ba0aac12e8b9690e3029408383fd01a6193c2a18d330332083c0cb8bc710ee13fc7ac884d1872053c6a4894087fb029443886c1020e0b6406988b5050e083c1fe48718512104443848d397c20e42438c8712156210a43bc38b072a015c6a74871851210440838d330332083c4388543051208bc469862d10ee0aac6a98d5117cd234e083864f179e210e14481371b6a0e52210c42119190b0e74d847a820f029408382c30512204e5a98c3c8bc7354c7ff42c388220b0a139c27318d510862f085e319650b0e11f82c3014a204c210823690270b0c409484183fe3aca409c5430f7f35e430ec7bf07290b0e11f80a50586041c141824b10fa029416181070506093c0868005026e150c374856303b6083c3ed42c38e1a029416144219bf211ea161c107187905b642382fc814b32d4161890316a611ac42083c702da1dac69e8fc7041e08fc0528cdd11a63e5c71240a59ab609846fc90b1014a3f44263803f1f8218743ed416d92062d4c23590ab10820f1c4e1846b120608fc10782c31026131c2a48fc1046e2a8c0cf816d045a0d1c30e42c392062d4c23590ab10820f1c6ad857510861dac69e8d3b1f8e097c107823f01be3cdc0a782c3084222a2421c90316a611ac8558841078e210c4e1cf37191a053a421c20f2156356c12f825d022a2a8c2a484c71085240e42083c70511234e668823690870e441638c7a9083104423590ab000a21043b58d3d007a41ac0154841882211ac409d0ab0729108640980a3084224f2409c9b5138240ec4dd47f58856210479188428d831fd43608539116a034c26388d3102623565a68588902732a46fb88130ee5234e11783c68feb0b84360c46b01a6100c1e3864f045e0b6418f87f50c222f3c107821111a622d414385390636001406984c70a4a1b0446a81111a7a2ff443389990f46270c1ee85530146378c51e46c184ca14e430282e7178e3b4c18b86c10d8e33243a58c5d1a5631fc6148c7c91ab0b640028525218e098c3188f6b0846036446a83850ed637ca46ac54b13321e8c4e183dd0146378c5078919086e240a469c34701a5108e7918422916b104406945678ace162466b82e091030d6c21143c7820e11b406983cf078d110e7cc88d311aa0c0c45a43c7878e0b92205c19f15450f1e06984c7020e0f1c2358549041e0b8c56f82f2878f0f1c17243df951e10dc4a443c781a60d0c1ef828701a60d1c1e384c71f82083c808888087bf034c1a384c7078e3f04221820f081604bc1718b63215608fc41b87da8327191c18e839f0d9a064c1ef43c788d6041e0698107078e083c17284c7026a11dc23c8287069215246ad80130a26381c131865715750f1e08383c715b22d3440543fd88860f3c7cb847b1ab6144c1fe4ad981a62b641e38287041e195c22183cf1f2e11ec6ad851315760ff61fe876895b3034c08384c70a8e38cc1e3850520223fda1e3c0d3098e041c678820f008a102c1e38ad91d7611c46044ad981a6131c0838cf1078e102c107826504f2302252dc3570ac20fa2440c23f05c609343ed43e3957609720c2c51319a22aec5d8410787c6034c1e78f970a26356c2638fc10822110c1078211055e2b6444086ff1c0e118c5a683ed029e3d340c28cfb14ee29a445f8a5b14de29ac0db85eb020d220632b847b1102421c11b4ad987c6034c7cb84110cae0a1c1718abb852e436a440c881052e18ca440d0cf11010f8e17280d30822185c3088bcf000a0034171839307c61bdc37446218c420fb254cc4031437108c21286291e3108ae11581de85e70bcc0b84a138d0236e24ebc0d907dd25de4bb8439087626221d2c02b01b20e92371c0051cda1b8a496c24b1ace0be23ecc7d917e519fe178884c800719fc001486790ce275c496893293af219c7d78fb081c3096439d405b80b60382358c6b10dfd108603384208bab284c1898b6c8613))))) (q (q (q (ReplayFast.packedGroup 6 0x428c6bf8cd304250f2e11887f901ea2f8c15780f901e608f43e287bb0796112411c870c889342746fd84491d850f2e3fc80f502ee2f8c11e90a71da6428c07c80f3199e17f404c821282ef1fe407a823d07960f5c0028505214e1d9403980d3047220640bb43cb9026117c75683cb069907f628681fc90333f6c25f820f1031204e079823d07de3b9c3ff90bb01e601cc07c80710ff208f48518a90837306e457981b1130906e60dc8c18901b2bec5168ac11e7a2c1a137c26f1de11f7e29f80d28a231f7c288411b833e046a14dc29b03c1202646b831111dd05ee0d480a302f51fde0f68f468feb3f8c4fa4347868e011a3f7c4f316dd1fb6022879c8fbf2d4421f87c195aa25923cec4c306911e2e1e980d2884f100c2134785898e034a3bacb9102a2300a26ec4dd19290de65de8cb306f2329a39dc37917d11bb64fa89ef086e24420a4c595029218ca360c4491d1919862fb864d0c350c0604d8d350f8219841868300812b0254319851f0fed1aee6c489f509e227ca030c1cd00c200aa0b6c00502d91a6e7438c148cc33e8c4ed45fb99a217ea1dcc3b90d3514ce25c853319c2336a32ec4f1154d11462288bf488a7367c11680df1f0d045e25e8660812f045c04b84530f1512d625a8c71097231ca25ac4b5096631d231bccfb0fda299a2fdc5fb095d116e404845a8abb00147aa8bc7152a15d4257449b87020dd45c44377893631641bb8b9089370e0474940d581aa1572241c48309350dee241837b035e238208dc1a102360362305c1a7114d17be11987728ba31f143ef40e181c215ae11d82e48a3315fc28c451d91a2075445d437b8906126c4b542ad8b8e20b2070c0a5000a0dec13c80e1047608cc106800d10ee0e3427c84fb0afe15e458a82e30ee60ab41e6856a855b393c15681a1028e41f43ce40e186f604dc09a8279014a0014109823b046621dc00684f909f615fc2bc838d05c61aec58a851d1a8a395c2e880e08a3b02945f183d7047600341c68b1504660b8c10987750ad20db40028e0f166a065c0cc89ad055a20c42848be30c150dee119823b082e15a4052836d000a00341ca838d09f213ec2bf8579162a0b8c35d8f3510be12bc28485ef050e0a5c14a851d1a520dec690835d10361384305c60b03b62e1a305cbd503b62e4a2f7c23b05c60a1c109829711e515ae002808f09a621e414384af052e1462270d0091891134e09a8dac87f700841fd8c30895737dc269437b8c6621fc0a1837a893706dc41c440da1b62d5217fcc6d05fe2e3a205cb43121d0f5631b860a86d306d470c80e486b70bdc73d87ee86af246448b891c858707848168d2519710a9e171806e84fb28a44d7414d8416304c048814c84cf1084083814e84a704b42f7416b8f3a0e32052c16b014a15042b541db883a019c22140a583b605ac11d80d3081e076c11d80a483bb019c4a141db82d6076c0ee857b001a0946207839483bb076c0b5849b03b605ac0698415001a08fc2048347098a083c8558fc11c6e386c13d88370585076e0b583c70afa14f429f85370aee15ec0ed8005046600341718395072620c44248347198e077459a8197033211646b890bf0c05077617181dd1e6a21e4301846310f90776171800504f204d439d887c83b70b940b541778e1a30f20b5c16b0a8a1504107821102ee094400285b50dda076c13281dc846f07ac63341dd86860edc202836d046d076e2da8343000a04dc097827d081a094c2b187db1aa2076c0ee873e84a7216c2928005047e346430e88770f8a3f0c2748f5909ae0a9c4eb865c82d705ac11d8251081e05ac11d817704a216ec8458513215613147e08e370aea16d468c822f0422083c12982670502187469e840508f631148408dc71cf9099e2dd90ab10ed094e09a86ff10a61f4476881bd05023c84314826305560f545f9416b84ce103c002816b02ee099c2da86590af614dc29f82330a7a084445a876b06ae11b459a81a5033221dc1c584591a920a0466390b1048213843868fd116a212ac3218bcb063a2b543668bf902f2094a1abc16b046615ec45a876b000a05dc13385b50cb214dc108838b06ae0d6c1d88e5284cf05ac2bd817705121044421416b84a2103c0bb820f04a216ec85584c50a9238dc2ba85b5047e187466688771a7a39f41408f1702d6102c1314237989231945e98c0102021e120f7cc3d171a07bc633417782ee08dc11785410a8e083c1288d6f1fa637f41b482a5056611dc133814f14c230fa11bc1770a82151c107825108ee08da161c22d101a1f6a0bbc177098a083c00286c11c36204c29c860d0c2634cc1178d19179e06643fa88810b62138416182670b111b062be853f0aee213a0bbc1770af624ec360499d86ae35fa49dc41110ed240e0498d7e916b0e3c663806e910316c43068613181d08de1b4823690e320147598c388dc7390c37146b1800a1ac2431c0951bc908ae02c822a90b7174c4404803816e24ea22ac09708a91efe3228dc08db3130440145678c62216a22bc5f908ad141e13785068a77001436c43d58eca357a128c0a508ee094465a83d5079e0f2c29280050a761514107822f01a6159c144813710ee101c09784e909fe354c7ac84d7074a220440c865c8acf1efc4028589213a0acc61e4251814a0f2c11f83cf01a6151429d854707aa0014234845f0cae) (q (ReplayFast.packedGroup 6 0x25dc4584533898a07342c88fd3095e18343098d3887a702941e943a38746188213bc277077e182429943e98afe15e42bd80050d8643941f7803b033e084c1f487028ab7156c7028a0c8a03130c280473b895a053a16dc1bd05b5102e3fa8e151cf224620d3c1a71ece102a2afc4bb0abe339a395c60f0c2a34e2357c4db10a91a7602a8eb7003e353a283c4ab184513364858067114909be006831f150d07f682d806b00da2252005c4b905d2143413786af0d3a07f400584ff099a141a38ec3bd0e390ee625d83b88c070efc30141259f6a2062018c1510062049238ec50b010a33ac39980aa810f0ba404381fc8e23282c18289d08ddb0d0c07046b79ce61212359c1bd0315182e1c68504835706ac73846038c1212e43bf45338ac2122c29945f39a7e23d22f5c4370f3d173e00f80748b7303fc6b9415f8b0e045e08b815e8b3b41744554561897216b46b287108a5f182425c850d20061cac6648d0f0b0e39d2292c29910950e3e6638da5071d146660080311719144665586b70be512b631f84ac89cf33c4144412581fe161c092425b833a06640d08f21052a2f1c12d4101820209dc38e8cde80e3001403843fb89761fa21d9c01307f5007600e83b289cb07344404483803e1e0a1d4c54707510dde318837686f70dec23e8482835b06b430544df822a218a24dc53d0f09114e0db87be889b12f4359444b84ca1fca220ccf7089910ae25d852e87d300144d643b3801e1faa195c2cb06550eb61d989030759069e0d381a9035622421e0c49b18cd0ea61d480d701490ea61e083a915c214fc1f48b210a0a0b4c61f43e98a7e35da1e0c3a915c214fc069847913da0f041868a7887830ea4570853f163e191c2a1852519e211e42dd89ed051206ac1e3897310261b3c39e82311462154c6bb8fe8875308ec58f82390a4a08bc5188553196a2c7c4748de316390d7e076894b0ae50d362b083ed03360fa41af8d1b14b633341a68974874f319c25b8c48869b2cd465a823e864b3cd474f424f8a32429a110c26505c908265bb873b17e10166721805900ba205a0f3cd9f01be4104229416982d22ae44d5416985ae0b044ab41639ede08ec432415b806e336209fc3e7071503e65ac8c3a81e7079c00c880081af03cc25f87c701ad03ce06b80050c2e184400f85390a860e4c1108cc7136e0b1a06bc61701ae184400f823d179e0e4a06bc0d7003e31ec11e8cf881af184430b8e9f0dee1dec208800501ae1ba200fc5b9003d035e26f887880e7165406b401f803e30f2038c7f1178d007e11c80f501f203cc03880730e1a2d4c002801f03a605a4104824f05ae0c944c98231145e331c10e86a91bee2c2c09f815b02c627a20adc1a702b5093e11e8dd5041225bc079801f03a600145a9870d055e08c412789251b4e124c4ce899307820872104c07300e203e407a800516a60b4c1688209123a058e0b18e0a864b03cc038801f200e41d41f7420980e601c407980f9060605a60028b530e1a026412582090056333c08981690fc908265a98fa10e19007e0028b530e1a0abc0388073088a00ac7d0801f0133026416882d7158d02664af82d312b1007e03982af0e1a2d4c2228071000a00ac04c8f0b047a375410482d705a643844b485eb003e0b4c16b854b0aa2154c4c98925199a0e941d483fc84131c345a98073055e1114038800500563e8404c80f501f20c940f14099800a2d4c38682af0132129424b844081332d4c38685cf069a01cc157870d16a61114038802b09be03d40bb80991a36083c104842b10d2112c27383a6889739fc418424f849e0a92215c3d7103d0a6e31686291a720a6a1bbc629052e1fea153c36506ee0c0c153437786ee256a206c1d5144d0af632382bd0b9238842194365881a0d944ff441f93fe1c544f6440d95a610f448942a7854e107c1ffc46b06e10dde153841f08d62b4c21e859c86cb0a9c235841e854f0a9c5b289dc854f0c4455e42738ca212040cc8cb5047a00141b2853d0a7e14dc5fe82730856100c1bb83f90cb21034272807b0c0629d4153437787fe112c206436588b211ac32884810336065c2368cb5047a14f429b8911041e084417b83650dda0704288809b1012028c12582e317950d9611e807b0af63cac1a4800f00220ecc83e836506ed2446235846d196a0bca479cf3505c522d6132874e8ef708f4069423585261b9411a82e284eb09d43bd450189b20e0c280407782ee0e1c03b48a7814a4002361c57913ad0df60a8837d0dd50c66361831890ff36542194709800a1c24429485f8466082a427cb7d16ee2ef47458bba90872a0c4218a8490933d141fd898c8f0f08343c348439d9e230a41cc6150c1e41644fb48378c861792072c1b501c920b611e8559103701ec03748198c9616022afc7330abd1e262a887888f6f15442a98a4081af035c5bd4765892e124c760432d865a1eda38ac7650e29038611e80e087330e646c941278b0e03fc093481385a20c723ffc6390a56414238ac355209a1c541f74789819206bc16a8f8d1e2a1b4433a86fb1dfa03aa3b2c3550c5718ac3188e4682d705ac1ca417782ee0e1c3ff4177847200340bb8c3c88cf1b34224c69703e90f2e314846682ef05dc1e584bf047a42ac3c48f5909ae437a1e5c177079608e481b43cb82ee1fe407980f517c60f2c260823d0f76) (ReplayFast.packedGroup 6 0xd0c021820d08f23ed44f287bb1cda390c20887db051201c4143823f05b2098a1b4c07d014a0da4127809d098613a463584ff07ce100c42d43e793321e8c6348609094e0f262d489a4870b1d146648c5d0a1e309a1b4c07d0686010c2618cb508da030404489e51eb21e1a03ac07513110d961b28369086e2b5a1b4c8af11fe0c4446e43659212239418888b285870d941618915132a0c444b3436596ae2bec1888a06858710dc5ae8b030622282212ac5671e89093e03e83830986093c52d90e509fd093e261804300fa0e0c16183650792111c09a8287049a09540a2846319fa12742ec824e86cb00144eb86c31eb10b0e03e8383098608f47ac907a82cf212c0b382c2855b0ab44aa85cb13350d7e0db835e8677080c11f429183aa34c4311829085ab00142da85bd0aad0af615e82af0afe3b4438682d50fce08cc23688851e1608f457484790bfa219c32480c705a602641cf830513550b562bf82af1da2136c1198b150f8a0b540e08503064b130c77f42d5857a08cc3e28135055e0a2458a82c7881e0e3215ec23b16a5087630786150c65075e4c0902b0c1901d603a808188da01ba03ac233125201d411e8233125222540da831b206e39c43658cab0da21b24366869703ae02040ba831b054d075e49481d3198e156c10e897e810313a481b8081129a07540f840818ca208f400284f909f60f9c052908d14ea18c441882070a4611ac22c839713161d744c14075847a22540ba81b5063640dc73886cb195602943288581159e1d8c2a5897f1a62414c0e9894d211a29d4153406f80de27ec5018437122501be03789130fd6280a037c91300de27fc21e8a0280df32d41928a030f9a27745a1864312260b5418e86cd0da21ae436482bd0ca22cd40cb819900de37dc3158a1b138e0fcc771824108b22a644fe838b1e9613ec2c98667139d01be03783850e2a19ec1ae8325115a27e406489dd1406244c16a8643083e0da415e8b43063a1b3435c86cb06da1f2c3e7800d00ea21dc0168365138e0b1c09e8b291dc6075c07c8bf90cbe03fc19d80811b190d96119909c80df0c944ee8a0312260b54321841f057a2cd40cc8b43063a1b3434b842709d23b340f981d300de0b8c2eb8a7506c9109e19282bd166a06641ca80a5159e109a20fc3251226019c45642bd93ba0c945a18a030c86244c16a831d0d9e1cf436886fb115a1c544fc80c908321f2c3e78a01083e15448288da31d4e3b543bd850b09d613bc1a58e2b010a37dc3738663138e1bbc24885ed05790c9650189130fe6244c11e8a011b2e11ac32a8a05064a277220fc8ad1402191c24689f8864b280c3f581b114060b547f986d10d921b2c31c87cd0f961f3c20f84370a52149c4fd871513f215443d488ad003e365c3148459076627f42f486930b8617142e4868f138e19b46fb8cd700020d7420383f3080a17c47a58833064a273a20fca0305ae15a46ba87e913ba06c43a1855113f210dc21e843f083e27ea3f4c7e914051fce21e89fe8fd310f43f447eb887e27b2193c1ff064d1fa665a89fe8fcb07ac60f47c7836e06a448c47bf80ca07ba35bc6090d6e41923cfc2d919451a3658a8ff688530fbc0d084288ca702ec023458d8b1e1634694462784f63a7a12bc02104ae082a2b1cd3917e503be10a80ef0ac517f67f88ced086210f4585455f80e63cda28ac4c120b212ba1f4cee50a050a8e01b84bb1d010a76151829d00dd06ee11b81bb0a2a034415783e90ca606f419190a70f7618a4313855f042605fc3c1455f9a7a0abc10689710eee381c159826302fa0a021f4c2af01a211b403d83871a7a0194002837b047e2ba438684fb09f20fa44c987590cde1bd4346820d12e2393c1cb8dd118b6249416b8a2e8a2b08dc068876b055e40dc49b85150ca606f419187e7214e18a410589710425145628a82d7144114564bd8988837738d411b40d18472034400f8f0510c203d400281bb08ee157c57290371656145465e85fd1de9157e2af80d102ee08da2afc47701a2007c07a817702ea3ad401f882b1ffa20ac6338f3109e631a45e98c4920ee157c61340d184722d4c05b800501a11e164be82d115d51e0e1068db30315123e317848f07d91dfe2198f6d1da91dee0da903c8c43188407c41ab8c86420c0d54659846e30f207cc0f9189908de11b8c168c43188432c83bf0cff31c40f58c1c8cb32f5c0f58bc88c4331041df8bca8c2730445eb457d814a084a29bc22f0a6d15de3c78d79003e218229ec057151914de726802114310cae3e9820a80d306bc03442db998e402c83d412188da15f42bb857b042208f4052823b00f614dc29e86ff02423cac195826b03de3fdc14982db00e50486108853d0dfe14dc11e80a500f615f42bb857b0a82001443c86591fee2c5469c83ef02422cac0fe8b8c8a7b14dc11e823b014a15ec107853f026a08f403d8f2b1fee02a4413882903dd14de2be8211047a029429e85370a820014678885308062ff44ba43e78c5a21121bbc06712c90b763b58fc6856b18244a441cf84f204341bb81cf0c420ad414a87d305ba184c33f85050f76429c75982f105de18cc2fe81a307ce135233fc5790cfe34a216ec2791d3e15fc19087bb108208fa15ac279056a0c8416e4621863e0b92309c1ff044621321f3c3e701b201141c642b5856a208c2bc87ba8c1b))) (q (q (ReplayFast.packedGroup 6 0x1eec282840d1a7a09bc006828704c605947438c528abf0a242adc55700ee05dc03284e90ab6157c2b38e05047e0c7c2b78b4d15062a144618a1d06bf154c1af456f9a9e1e8454587d70d79159e0bb8345169a2a022afc17709d20d145a688428ab7041c439435f818e0d7a2a8c0c90aa20d7a2abc55700ea00f461e81531801155e3cd83870a4a155c85c8e0f0c5a3c1a2abce35007a1e6c01d85570022156c0068177082e429c70783f707d23a1c23d455b801a1f440bb90a707d1155e0bb80a48a73003c00c81d90d5914be21e8b368a4f03b4339868884b3129412c820a88cf24644ae830b1349103602280a4866b103454f425d83de1e347ff415f958a097209cc26510e1035e0f08c7a808b007c02280d720ea3fda06bc045003e0e4a022c0d7003e08f4022834317b1011611e90aa804f193c326814f004e24e4016c43d14e1009e32782e516a619343148589004e202c0a784791f0a192c302863508ce301c09c878f005a011422086cd0d721d4419a836d087a2a4c278815f080e1b120afcf0b1742295c771815f1751119e32685891016053c325833502a210f45498ff309e2119a19ac14f0c9619344a18945066a413449f43a389b608fc10f849083930e8c6bf41bf837e186a041c50d158500be6358b8d18d22f4c613802f1dda072404186a10dbe3bac62483830806104462a8c650b0a3002292c32100190ed61f783b50715143e3f78b3c8a1712745a24509a14e1eca16fc2e1029e37dc4a0412982520b7a27dc7af050d13be3a9858d1add09b6136852e89d7192441a419385a2064a269c5ff100d131e31f8bae88a7067429243b38926114a01acb5f0069081e2ff820686d3191c1b44027804e0eca00ec01b0039128e1a7892c889b00e42264423905a14120d8c6310845064e0d8819288830c6c220449f8cfe310224cc4c11071123600285fa86b700141ad4453893e26720fec265107507ae62187e518e5075e6038c0303d62fda0dcc821050d06ae39084a30e6e02746558dbf0425039680f885081a3418c460407581ca01d40eb87c080eb03944c581d712ca07f4182895b03fe24a40d581b9130a01d44c38cfb1a2a114c068889487fb342c03c41fd81ca262c0eb8965035626141878305127a256c67d816505ee092c15d41d7847226240d58985112a06dc03a8987045e24a40dac4f10aa63a8a0d5c46d00de03944c58cb5062225920b6c165049635aa072c0e512ca01d44c38989206e13c40b6859f08d611e44c2806f066a06ac4bf85c903ae25320b6c0e5206e25940b68cfb130905b60b680e508e61984153416d82da039481b81be82db05b43ef40e580ea261c07284f11311039611c8075130e08bc4948553112a11ac752898480eb08ec81b8075130a259467b86d10e36192411e8895036a11fa03ac0e5098e01d44b240e581ca25944c2903719f503964b2807512ca40dc22c823d112a06d44c48e710da219d4274865112e607f41fe8499125225fc06380e5013a15ec240819b091a41f21fec6d10cea1b3434b823d112a25cc0fe849903e625fc0e983fc898f25cc11e807b03fa262427a8bb881df03bc805416d82da08f4052816d04e618321d4c03f00f105b6263816d014a38cc1d48dbb09a607bc273c40f078d134e1d4857502da02946dd84c70692003c719822f0e1d0ea6263816d014a0d240078e330a0a0ea4117864f0c22158c7fb43a982da029428284c71c663fdc27283c709ce35dc62f87bf174d05b6108820f098e08e411883a91c6633c46ce8ef502da2f1c153416d898e15d40b682a687530db41d484c7003e15d427f8a650725129e10a8da685bb03d416e4491842615f46ab4185830a1236746821288af13e45f74207840e0be2223c5790a29109e5ce8c48806b2f3401a8bfa88170a1c17240798b9e01e20aac15514bd0fa6117820b0af9078e2b7894b0cd106fe0f180d708d6078c23c81bf000a150c29c866b12ea102c441830d1015078e23c80a507d20ea40f18619042211ac205842117b6028c47641e38af6185c3088ee5000a078a1f4c6170c220db421384bf07d1109e1b686190a86151c6448411083f139c235880510150a7e1fe821f16e10a16314862d0c62381c5a341cd8be23f9a084c109039a136c02e81e50286052c6d2823313ca1eec6aa853500ba107c26d81e502960a7c08481cd050a16220e6c4c100ba1ec2084c4db00ba36941198d0500ba3a5426d8da5046208cc45381cd0332068429a810903ca0a7c109804101620a0c66a441f80ba107c26087b0883f136c02e81e5053e14d4616441d9e6e0a1c0a743e780723bea1e9c40f0c390e266928ee486d3190c31e8b6e86cb03d43bb42c384ca157c402424f969a31ac6008c69152e319211ac289050e3c8414a826283c71eec37441639dca1bdc1c8402b80fa010c0b18389070602bc11c8411000a03c407b8287051208d4790802b1e7e0b8a0b1c16308220a220b1c369047601f41a184c302c61ec440a801909a5058e03e834306d208ec17182c3070637dc15782330af6207427c8569000a093c1c4809d098609940f18e43028e11b403190bf18d61e8c2fe80c3095e31a43bd850902c61ada161ce6d049a43520f1c0050086027401580b1011e022c7d081a708ae0d9416180c901d619cc367841d03c60a9c21b8e7110190da61b483d300fa) (ReplayFast.packedGroup 6 0x8c260840f084504c64d280671209046e1f6816a822b05e45ed40618cde19d46558741095a15cc5a7405d906e1d54738404d842a0532011c115047613046a98023076e020408a804d0c9e018423585b10b76001418f82e109fe42e4853861d195213642fb85f5082a0eb41a682390b12193c29b826a809b13bc08a823b022a341401183b702361d34030805d080a103c23d885b009a113c1908ee4809b266413280a517c6027411c820d045e1e8c02688670a563b5c1e4411b996a0452026cc2b18c630dc0268c6e822b04541728023023616d403084c109f23514106840f10e9046e08a82e504f6130403084f9091a16ec006805d047a076c5c64115822a189c260800505c61424171800d0286051c00281cc822b13046a9800d00c20014172823f15ba0b8c6828f5904f6385c0d0822d0f0e08041a382ce804704540c790a700460b6408d402380c2063c68284d90046045485382e3196a120c2dd834309ae13047ac815f026209ec00280a5055e13a430e80650ed61494772831f0bce081c17b836503ee31dc702842907661e8c4cc88670186345c2a98d2f0d4a1a9c1e486970c7207cc31281d515622ad2103c61d00ca02940ce82f51a921f7410987a31332219c04e8cc30aa603a41e783c8831f045413d813100c213e40028207088d057e098811504f6130426d815f043e12320afc06100460d0c2e8413182620454011805d0b7611a443e4131826208ec853413182360c8408a8023000a13042da85bb095e117c1c4411b822a008c0308005098200341a185b508ae187208ac02308ea13ba011c11509b2001402e811b0e9a008c7078cb51a0a0b9432882d50a2a081c15340238982045426c84ff02361d3401184c1022a13642f784fe823716ec2358e0f1e2e0b8208ac061081e0e34040810984760032030c4c10ab21eb403085050ca23c6436c40618f5a130428184d92069017602e847909dd0176260805d0a06135c26c840508da2afa02ec47700ba018411d82e308da09ec0528213046636c43b9840f10ea383a030c4c100c1017623b84c100ba018604083d280bb017413d823b0bde0b8a02ec18700b9017e11e87a30ee217f4064877b09d63e0202ec4f9000a111c252847704fe09ec2078181080a0d941c6850b00be05ac02e80bb023501762bc857f091e205c694829d10b1009e1f38bfa8043008423a806080430084098805c8043125c0138479021200841304109804e125c25f8fb50796045408482b1187904c610f8231042a1d9425f82130986125425884790c0a11d45848f370262023c0c74131870a31ac1f585ac804311d4010405d892e009c25f8fb5079604546d286e50036017413082e50551045626d8479045e04c46d286e50fb2006c02e831f1bd501860308283022a08bc091c2d90dc9045603082830a6a0a1c23c84bf004e12540918115043e084c020885708d6126a08ac3c7003201646ef410985522d4c08440618986018411d822f022901860138eef092e11e4010815f04c2404c0308123898608f411881158ba21412030c027097e125403083a3042608cc7c18e9480c312fc7da84c308f236b472190671b4a08cc2828081071a101c27e4021897e004c010801b1b4a3a5411880c10425009e09184bf1d0e136c24b841f0bee14ec1068bc705f204542828cbb098611e42e88231004e02f4038806100aa0e32013cfc71c8636b439f8e8920262014013453b8a0a130c1d182310ba106564cc8867032a17f220fc5f70a750c961b6841f09b608cc6638da7064a156220fc541083e0db403e8f0c83730b640dc454186da1e5a20fc541083e0db426084230ff23ffa20fc47506da150411e881b0fda130c20f454186da15ec82f84750a822f742b5879d0022217c109456b847a0db403d8f0c8a8316ec2b542c9818e0b22273c13d0521039e06380e6879f252c37843c7847e3694805881884e70294206825c81a71fc417e40a5814a09cc20780d2814b09cc05283cf196a0f1a139c541014a166c1394121978a0b8a052c40d02420f3c06984e7014a0c7c1178cc70abf0a6c29fc4531fdd029629f83cf014a285229fc55f1fed126e18f81c48243150429f83cf014a157c107812100f611ec74d858d0a82157c1e7849b014a01ec11d8cf1081e20547fb458d847616322afc57b079e157a2cdc0a5079f011411e80d3079e08e417184030abb335c4ba43cf808a08e4006823d0f16034c24d820f079e0b94235846d1b3a157417944478afe111a1f1c1ad07c621ba2c9c1ff01bd16360b8868d1e650f6e27a83da8b0b067c6e5456783da2de22adc27b0b35155e07a803b1bb10ec610a909c873b2cfc4874081810200ec2ab8cb502ee34f43b58079047e0d4c0608053102d02060bb876b0ace155c71a83b117c60e7404043b18f360e1c2ab8cb502ee08fc70290a707610e760ba8557196a05dc11f85671c6a2f8c1ce82a68aaf159c2ad855705ba06f42c0c18106c9155e2c084950ab600ec2ab8e3502ee083411f80771c0a0b745f68d3d1d92003419489610c6225c4386458182ee156c11f820d1a7a3d64194455b8ace156a2b7c177070e01ea2b3c1770abf0294282455b9c6a20ac2ab4073863e01ca2abc55702ee1dac2ad84c100ee001485387e11c1d156e2ad855700ee05dc6a7805320de383a2adc55b0aae38d40bb855f16c6)) (q (ReplayFast.packedGroup 6 0x484118801f072a174402e8c6918ca305c635810103d2300405b8c3c810731a46138c6b0c12020a05bc121189200cc02980b7016a01141b680f101ee3354132827f04f231ac63483eb0c12045a029c121003e049428c804506da038c624805302e60cf4370866d17a630040bc800082e701144154125808a0484415817304ca0494022812100a6109c624836d067a31a436e86db17a631ac393872d0c0505ce00f8121046208e47f38d9d02e60e3c1728ffe82e72eb43d04125803e048402e839482430cdc005411f866e326c25d84b700ba32c2082c0371d7903ee3fe81a281e70a54724409b94ba0002048c0a5051102361d78b670b5101f603a811f00dd017e3da89751f1203ca029cc9b00ba313a028c105049100662598c688017002c2088c488017312400581731892006400587f90cb208bc006402f8512053a005c019189201440f78fff031e017410f8215001600ac11981ef098600bc12e400b9ffe087c6138c0103de01740c78c69098600c402982330a02002c2838c3280a30144624405398d601f45c64051881e2e340528c6918d6100c03e403183de01746354019800a3124028803100a6006402f8ff700ba130c1c1808d063e0c8411d84ff0f763b9465a8b4d01223724178828705bd0246048820503722352046c4c300ba02342bc857f09f2026c28f8d2908160a5c171409b895e1654205408d841a13a415790a709fe08fc7f3812110ba0adc19580fb034a065202fc01920ee0b1c02990770032017c1c98321063e0a6c26187011aa615e404a405f902a014a00cc053014a02347fb907700be124c24a84c917e607841068b4d20260064149819b0416073411f894f024a0bec0b2841d11520f6c04d41cd900636741e0830080bf014c0468ff700be003c75f826b081e0a1c0cd8ebf0815066e11c823b1c6203445dc405f841a103c1a483c5069211dc02980a508ea066c0468ff7053641dc0028f45080611a402f8c5d03e6073418f855e839b07344f841f386f20e041048ca50e3a302a0e6c2af19f610b20cdc053011a3fdc83b82af002200641a48ebf03be11d423b826b1bee0a6420784690fa60a1c18f8637137d023602980a500ba31a40cd808d0806017c03e8c6a8337014c261805d0a06417c282820b0476102c26b82f11a51014e0028fff03de3a5402e818f0032006c5a6828918d631a437284c309b6055402986af07960ad2029c25915a20982018c0511892014c018805d03dd00c67ff81ef198e063c0188c68831f130c2bd827280632e34635860909720a245a6807d0a0e00c203ecc0102023192029c05118920294029805d18d2063c03e860918d501f6052805300ba2d3403e802b042501f602e80a50336073440e807c839b1404255846b0b11066e05282af1446084c04e819b0a0212ac1ef814e833708f411d88c914ee031c3bd8643029d01f603e8212831f0294634805d169a31ac30484b9031e00c660080311865063e5cc876f1735014e7fb805305260b8c0a4c293063e0c845d240539fee331c052839300a6253c17c823b014a2b8c1718f8908da0bca029cff7198e0e4c0528053047e084c05c8e1f1029014e663839305360c7c65a853e80a331243fc803f031e052405283a9003201440298213142a0d0c50a801f102e423a0a4c1490cb1063e62487f9031e05cc11b418f989200fc3fc8869187a31546338173182e063c0cd87f918ce103c6358b4d1c59066e1ba827b16c631ac26f85dd154e007c137418f82e6305c3fc8c6710d23154619826b083631940c78409050d063e3fc8c6710d23154619841b18ca053c20485dd18d505ce01f814882bf00f403c414980aa01e2074d01d1885017e4278bb680bb001402f805d09823d64853849880c314ac6c3405f80ba429c0c78cb502e6052404e800500ba1304274815f045e08e427f805f09ae136403285570f46266443380e90aa601820afc173029200140af805d004613046a9805f007635820c7c1730292063c1068148831f01742608f5900be05dc69e8329047d05ce3fc802300ba13042f1416b86ba0e320a4c05d0292020426083d30a0905260af805d0046130427483b702920c6c65a85051eb213fc3dd8d531ade08e42068da909ae1364117834308be09941da861d0186066c0d084131e0e019469e832305560a0413182130c6a0b9c0fb816b02d2266443387a30aa6086c1af8cab0d561cdc2b686070e4a176c6de82ac82d7301c2d98bca829305ac260805d0a0a3d6427f840d08d2135c109845f0cae05220b5c02308260a04277415f881e053402fc05f00ba182a0a6c019002201e202fc05d09b2341202ec57f047a00142bc9059029a115c260857b09f2103c0118a7f00ba11a402f85210afa15fc2bc9059029a0174234840f0046001422b84c10af613e453f83cd00bf08f469e876b000a15e41eb87c900a6014440b820d0476134c43581c50bf205cc1b2405d829a008c2078a7f070e00142bf857920b2115c2bd84e900be057c43a82330476134c2e8903700ba11b4153405d847a01942cf8e0f06f601742e08f0682bf08f4002857f0af241640a684570a42017c27c849080bb383c1b88f0b00ba2d2c55687e31475017e0a68023081e29fc1c3823d1a7a1dac002857b098202747e3803b0f920af4236823b08f20834361805300be18046838254829b) (ReplayFast.packedGroup 6 0x38e00088dc81ab000447040d380022392065c00111b102e600088e6816f000444d40a18002237a04fc20d05f1026e3b98974810716dc30e402180ba008203fcc7b00ba03a45ca40778006141201cc31f00710166052821300a7087c14d823f05b20c7c190822b205a014a024cb3d0a5e25f201bc0a317a5007e0008077165e00dc59d85e9003e2ccc31d88eb036e012458f80592182298c5928397199a28d40638e010776002a02cc01f166606dc6e187190ce6064404d80ec809300dc23b84a1006e2cec47583b708ee27cc03b8b2f02ba007c59981b7107a20fc6e187130e321c7c3838673045e3f5c51a800b018e19e407580ed0092040c04f80a11b1a12a201bc05908f227cc23a8b1f01c6028c5e98e43042201fc4f9830d060e2b9c565864f045e17dc74380370ac601747fb407f88f227cc23a8b1f01c6028c5e98211041a29f42dd800b066e13841988e6f0105007e03f801f15ce11b4146409b80ce25e203bc45900ed01ee10782fc80ef2ccc59c843d12f1016600088ea80970004206807a808b029463d403985b2212a01bc005007608340694019800201ea001c003003200dc0228c01041a00e2001c23d003200dc1068007000600ec03b800b066e15a46348c27121a330428684e117a900660058337000e012c2b48019084e016405c40198032000c2bf85790096002c003823d041a02dc6358c69184e026c6608609109a317417383b8816f08340258b4d001639bc00c8003000e08f42b48c6b18d22e340418609064a40e200cc00b066e001c0258c9b0ad231a400c820d18d62e3461386090a1a14b439886df1dd5026e025800b066e001c11e8c6b184e30cc66084e104d9006600c8fff000e31a413280030096002c5e9821301aa073c63583eb00bf18242b040198466012c00583370006001c2b484db162a0784809801917a6026c6358c691dfe02da00cc04b0006136c119800703c2404c6d28b1500160cdc64d8045047a15a472183b700be09e400c8c690a621cc436f8b8d1dfe1b5202fc0030466369411e80451c86012c26d81e12026003c00282830dda101c234805e808b000c02e8007008a032c06a8b4d00160cdc64d8e6f017e05d42b48c6b18d2300412781810c12399c0938c5d1866118c82b874e81ab002c001800717a601746358c6904ee3002022c17500160cdc00385690096062404d842718d631a43048ce50e660112065c00300ba0994144800b066e001c64d8175019608ec0068b8c8197002c1be8c00817331a463586090681026e2088059800e20aa025c05d00050116022800704262f4c71e805905ce0c6402540598e063172025c0070ad21cbc6728c68808b001c109800300ba02e40834039800600dc00387f9047a309c01c83b70dc6138201cc00718d2312401c8569168100c674d8e0708f5000e0018c66803300c43048c68800701145e984e9006e2e340658007003201646008179001642b413b837f213e07b404d8c6b0dc2305c0f78067065e000c0258c6480b3001c0228059082220aa02cc00b000e011401b8b8d019600642b4837f0daa1b6c3968ce5082631aa025c55b04d50116274804b00b201141e0405980b231244348381171901661b684e9066e3b7c29e8f2a8097032c1068c270a1a15a40258c0100162f5419b8007047a0352025c00b023a012c5c6803b01960834613850d047a15a4737842b076e0b740c38181150d012e27480f11802019428c80cb041a309c28680070466006411e856900163fdc19b842b1c5e2c541db84e10dae315402c865b0096396c5f940f18822032c1068c270a1a001c11e8569189200cc21580d599821382065c00718d100de11e8e69006d02e65a681cf08e100de01b87f91892001c02e856917a631a4635882b016f0a8c36d872d19c900de0848036808b071c1ba8044806f08f4734800717a600dc856800a806f08cc5e980b7000e2b3c4a78569001600dc806833d0db61cb46338c69187a10ac1fd8531090e317430284f70e0619642ef8e271b4e31ac78d8d6c816f001c2b48bd3016e00dc00540b78016403419e86db0e5a309c6738c68816b263c1ce40af800223b204bc64d037d02560518684803f007c03fc46b1675007e00f846d13e5007e59c823911d606a400f831314fa42244bc822f154a28d409e81d51652031c731405388a602540d1401f82ba11645974007800e02942bd81ee800f10343cb4001847a007c282812118920004633837f012e0e9c029801f047a038c7ef8bd318d23be483a82a3153a041462a86d7000e01fc0428c27099e196c62e83510a420f6463b8d76812f000403280a503dd014e00080650462025c66380531fed025e00f823d0a0a00040328ff7047a007c05c821118ce35dc0028231015e02d405b8097001502de07b8811059e212a04bc33709c203542284053847a007c28240018002002a022c86918a900065c68001066e007c7828a15046203d41db81771656196402a8bf305b63942000cb8d02ee0cdc00f80e301ea3c1450a8231047219646d383a70d3a41d4713849d18023ccc84f86e10cda000416580cb0416203a000d09f0dc219b40718bdb022a000200fc01f171a014c05780b5024203c407b820d000a02dc08985f1000a01146248033003e0db41c6839517660d641ae805d012e04066248c6918d613843d340b7808a)))) (q (q (ReplayFast.packedGroup 6 0x90c2828ff68487001c302836d001631a46128b8d09c2090a14cc00305b20a6418340fd88f211d403c820d08d603f47b8834d05c20b7c0a5829f081e01741ca8974853f3dc42358b9684b700b467d8ac881fb03040458089049e01c4003834d05be096c14a85bb01fa0b8c7da864f10f101e623a8479049e01e211dc23b0a4632fa148d0150c122e7a0bbc075068210f4033817684eb01b4074426d84ca35b2135d0c705b22d1a133c06d00d6041a116c94900ce08b2047c08f0181024e00c8ba280b7024c02d426184ca1e8212ec609011908ce1328f6081c31c0435640cba17a0b6411786b4815301d4054836b15dd02a6054807515c210fc57b40a981520dc466b83f31bee0d2c38a8aed04ba01bc065845908d62bc457c8fd70e161be476a8af50466101420180e121390976236837081532a841b880cb08b22bc403a82bb035e04f41ff8261145602a4337846d15f22bc4037825d03fe2af2054c0750576032c550813d06e2116405481af15e2098451580cb053e1d645764261818e11b4037815d0d12199435386b90521097e338866f0d7232ac148425d82ba032c383865f0eba03241cb8b6115d908ae10a8198805b08ac12f89b5005a0f640018a7301920984534825d014611645388645105d0986115825f136a06a4016800314e603242348a710c8a11fc38c867308de24e212fc02d07b2000c23b846304b900b60a78939005a29ac0a7825f12721c5421b8a6c84bf053c533843f12710976534822b14e629bc53583990dea1cdc12e87ff14ed09761158a6f14e629a453583990dea1c4c6bd8a710dfa19dc2398095136908de064839a84231384153420f841625144a18075045e0f8449041e58ef207ca04ac1a9012906660018236832f0624163412b8332114a088c265108d035e713894681530ddc065404588d201d2003c40d008a006400380a50a8a097204bc63f0ad901ee206879304ce025c08880450a8e029404b840d00320174262807b0b7e35b411782a501ad025e0958007081a13142df83f50b1e01ec00c820f05f2048479580a880f7001c03d819704be079404b84691ab5025e04b81e5881a084204bc07b032e097c7c9859902220ac423a8007014a025c6ad4197881a065c00d807b03ca124c1354111838604420cbc0a5081a006463d840d0f2501ee206879300f6099c2c88dfd0a6612741364111814a1954191407b84ea08440528793000e3c2c1a483611ab601ec1b186290556051c0888c7b20fe2b946aa407b84ea001c1b08d5b014a1e4c0cb8199055618b463d886100f609821b1c48104210d86235821086931644412427588d208463c9821104cf02941334211808a13142a38eca8123015c83f4045800e09d4108840d041e15d402280a50692099c04881ef1d6e196213ac40d0a8609ae00380a500320972022c0450257017405284e50cb10116003840d098a083c02e80a5042215d47e085491c6e386c289840508260a04095804510a610944ba412b88f6433c8408c4506c63e22022d02f02563bcc1b3804482570fb41d5836102561bfa11acf55152a32fa07ec2350345013e2c785ff197d00a602e87f9000602042b7802904ca3cdc2558a1280531fe46248029014a326c0018081076e39bc67486d70cb631ac600890d18aa09ac07e8419009e305a135c7f9189200a40528c9b000602041db8e6f19d21b7439386d70cb631ac600890d18aa03f460b804f142631ac1f58c330bd616aa07ec7f918921eac6c18c33051609aa014c7f9189230f47378805000602041db8c6b1802054c13a83650bc203f43b380290b0610647d9436586da0062094c97d00ce06e204fc2d9045e077a013c9b3004d01662dd8059013e11e411f85911e2e097a04fc5f7013d016602c8479047e3aac3b982e080b311e411f8eab045e04a2000c00100b1014e0008052866700041994131800204c2002c00510910d66000908e80b7000402d40d1800203421a8c00107c50d36000849a86930004248434580020fa219dc00106750d06000887a816300140584331800215f20e4c0050391069e00081a682570014095432f800a21b2192c0010be509be000826e86330004266430d80021672183c0010f0d0c060028bbe85fb00041a242f780020dea0d6c0010359076e00081da85eb000428e42f3800a0e92175c00110ed0b7e000885685b700144eb42d580023f1a06cc00501b10b3e00082ea8597001438242c780022c2215ec001115105fe000817e856f000457442b58002110a156c0011a790a7600088f08527001452a428d80021e8a13bc001198109ce0008dac84db0014374426b8002113212cc001119509560008f7a849f00047214249800a3d1211fc0011cd908f60008d42847700142e64239800a169a060c001018108de000823e838b00040e242318002227a116c001119108ae00088be843f0004462420b8002222a104c001111d081e00088bc83e7000445b41ed800223e20f4c001112d078600088da839b000445141bf8002235a0dcc00111dd069600088928337000447d4195800223f20c7c0011201061e00088e2830300044664177800223da0b9c001119d049e0008888824b000445d411580022272089c00111310426000888c820f0004450410580022422081c001110d03de00088d081eb000448340f1800222e2074c0011121) (q (ReplayFast.packedGroup 6 0xd3418c84c11aa9047e11f802d1ec21ebc79b4025842227ac4ef802513c502e605c80931609045640a8288822717a411b410989f600b2012c0250ffd01ce1908072820f0a0c61c802c820704d401640e9859600b206dc28104d200b2068c2870059016e1f2805a819b0d9c7f740bd900a02de144802c812f0d3c0164025804a1d02015c9ab08d6268a00bc017020600ac0d68231022a345438c873d012e03a408384c701a1025e01581150636025a015c46b039a32d4015409781d20adc67d402b81d2005c1888102802f025c118846d022a1914015802d020e11e40e685a508ee01d42958463016e17a42cb801707aa07a40c687610d9238746be8397051a0fcc1aa8f63084a18c4066409788da069408a8439020d00ae23b802b08f20732015c0bd023e041c03a8097022a00ac2cf80db02120b64217822f213a044a08fc5e908c602da06dc5c9046214ac32283d50eb61a4c2a980d1845e049a015c135017a06f403a82310a56025c08a8645000e0a1c146870901960fe408480d104c638e48698e11055a1b14015901481a306f4118822f1c12049c06186a2812f01d4118846b039a14ac05e8231211208bc0838109024e13c42a985110e6e025a05ec23100ea14ac31c813508da02f43ab82310a5603a408a82f7017a1c7c00b83050da6167c10482870496096467b40c581b602c435840bd8462045417b8d14812702544a58cac805b024c0b1802c8127031405e8469012502f605e877d01a1024e05e80d1023e056c0a7819300de1e2404941938da219d418880c508d6047c0ad89c5151208b4334409381a2053c08f8093018a10dc0c940bd823e031423580bd06220ac20c9c9bd0e2a26ea068c0c508d6252408f83111215024e5f2831b05ca0344049415b82b6058e65a80c482b7047c062846b0579047e23680c5829e047c062843d0415047e0ad80c5023e053c21e8920823f047c2a981630e821cea0b1c11f018a1c6c6bd415b823e03146bd871f0da608bc0168b530865047e062814f087a083a062c943216e058c10f800700160afc08f802d018a087c13b800703ba2eea062c9430c8e019c0c9839f10fe03140bc83bf02b50afe0b1821f128608bc15f427782c6087c4a18277057f287c063846f0cea1d04263814e84ef08bc0068c3c840701dc1b941a181a20c4c18640f3834203ca01bc20308be034c22c846313d200dc1b8420388c22c6c06981ef08b22c4c23189e9013a0c2c76b8ac71bf228ba017c805084200ba0e3ccb50331012e19b804b204d06e608d810906be248a0c7c2d70582046c0848dc11245060e16b85ae82fb022415f825a8123041c15f80f680970cdc048401b8016006c0148337038e012c00d8c6b00521774633404b8036300463587d50dba1c9c0258c69169a1824242401b80361f22048c27709c1006e00583370122101c6328c6b097a006c02a805702fa305c62a824f0f020edc3e1409186da0244486417d830605f468580b08253019c0c74003800613d41b5404984060dba001c97d00921e140018b3700920abc68c40498372007c1ba8aeb08661b2c35f86d10cea1b3434b8049035e04a43ac8b27167a0b8c21b90b5165a074c6e381990b26037c3458b31159a07dc12082ec86eb000c65a8b36809300640948ba2800711f4024400180060002029c00300a5007e001801e8103000c040436b8006143a1b4c00306d10cee001833a864b000c192430780060c1a1b2c00309a90d8e00186ba86c3000c22d434d800618721a4c00309b906c600181b0859f000c16740e5800603921a0c00308810c8e00184888633000c3dd42f98006429a16fc00313310b1e00189d48577000c78442b38006354a118c00304610ac600189c08557000c56d42a5800624c214fc00316010a660018b5a84d7000c4c8425b8006269a121c003142108ee0018ab2843b000c4d0418f8006063a0c3c003030d084600189e6841f000c4a241ef80062c5a0b1c003152505460018b108237000c4a941118006246a07ec003161903d60018a5081e3000c07a40ef800603c2060c003155502f60018a9a811f000c525408b80062da2044c003156d020e001896c80f3000c50b407180062d2202cc003135100ee0018b188027000c5b5401185ce38e2007c071017602f4020803b00260044235805908c2003a02cc003000e14140218ff712ea016440a8b4d0d3608bc01c880a8087000c28281ee801f01c402080430076003c2358079010608bc30f88d28107000c7cf8b531746301c0a8808901062012044c02d19f6250a03cc071017602f40208043002611ac0038079092a125c2db8cfd082e100404482e505c63cd4108408988d6001c7da80710082004c3278e87045e09ac3cf8f7105c101e60018071008600ec30e40718116083423c8475049e023c03c846b00e216dc2d8840f00ba02240778c7a811318543078007043a08ec2e9816312e901c6001808b08f211d4106824f00e208fc03c846b000e3ed41e5811101120b1c0608ba3180e096c18c8151041d03061598b530c9e34cc5a38f72811311ac0038fb5011611e423a80c1011208341278071047e023c03c82890506101c20880fd023625d207ec0030d8a335c183864f218d022e001847908ea03040458089011e093c03c820d08d6001c07e8413032e101c2088fb5069a0b7c14c8f290d8a) (ReplayFast.packedGroup 6 0x242034c2af004a066418382d305a20ae4318853912a9001e034800b00f637b4041843b0aa6000423e80071a2a1c4c6558089019e0862044c00b08fa001c218821303ee373405782f5032a40ac0f6408380f6005c6ed800a80f701ec23e82de80f7002c000807b00d203c416486710d7219bc65580830dea11f46fb834b1b6e0a641aa80a8810703c401d84e7011101ee12d8001887a01ec005847d00020b7c84e86b50076046c0ea8c78800301ec000826b0016005c06386410106002c320847d000e033c2aa8017018e01a410d8d110d510006157807b002e002c0638439003e11f4003806905be0d54815814502360b8c17081d50116084c18f800103ee085c35286a90d7219d452c80ed027601943e980dd118e0b2c1a3408b8016005c063864101070274417407b80d206d4005407983ee07fc68b800a80db08bc005406b85b200b2030c08b05ae087202fc5bb005900763e380168017002c0cc801d196a293200ec00b00be294c051800b00be294c00e80f51266019c87684791361017e00e800b01ea24cc0d7806700be01848718d1521da000c03d854b0f6e1c4c69789b10e0e030c0c88431148a0d541f883971b36118c524405f88fa001c00e800b01ea24cc033805f1af6330c6978713013a06446fa870701060e5c1d08d9b14910076092800b803a002c0f2808f08d2017a005c01d0192019c3c8879500f202b4036806b08fa01a4047863f09e23a946c38d7b0c4615342a785290e2e1d4400586d50dae1a442d085e5055e063c84e8866815b023c051c47500bd023e00e807909e2023c0e381e500c201b405c8d86811f066400e8017087a32d40f2401d838e007400180a2803b02b4047863f038e0074069892f05ae10dc521902b06aa30f4011892f05f206643728a2505c217240a280d5016204dc16d40b1944a07cc0d78121082e02c414383f7135e036c0ae8a4681b70d5412089cb01860fba058c355028a06f423b85850316020406e80b081ab008c31881b10ebe0fcc0ce80d50e120d543188e0d148e152c09089af20da020423a8a4f0bd21c8c7eb40d58c5e001c09a82791f6a0bec13e40d3815a023c27881c70192219c06a80d30a963a9206ac0c31a5d034e1aa83ee819310f400b40ad811e13c40e380ad087a005c2a8892a815b24bc0f987a9147d00fe0c182d7058206e200ec08f09e202b41aa8bb9071605341aa803f07520924318801c815b071c433408f838e0a9421e808e8147249c51b843d146502861e8838a812b05fc6b4407b946e13c400f407981de019c152406d840e019c49a4069836e06cc00b405f838e28e403a843d14750166206805d00b20174096802d063207f461c8213050a094c4b840598266041c18c8eb3015a028c0b28ed1037a18a40ff820501c101161238710807705f416b82c1023500ce1478b87172a2dcc02f8b92805731245c680330201000e035836d003200ec001804500560db403684f301ca08bc68c80f501e2422415780c7011204f412f806880070114015836d003201b42358199004a01641688ba305c601ec279800306220c1403c816d055501ee1b680d280b30db400c807701ca2ee2022c36d00ee13d41b68094805700ac21f802b00d60db400c80c917460b94036846b008a000c082822f14a6031c23784490ce101161b6802d062601142368362808b00b418982e50caa070c170836d08d601ec00c8077178218245e18405081e11b422c820319ae0284167402b80da00b423e804500560c4c236891c808b00b4036846b008a0164189846d022101161b6807700da006403580c917460b94072846b00f62f0400b863f008a08bc49a9045035211b448f40458a560112064c06d055e34645a9406d819213d41b680d300d701ac036801681a701dc04a40c986da01dc00c8267015213cc5dc40a98576096a049c049055e1c340498f0b08da25d2049c04900ee00640e083c11b3e02a401282c5005a0abc38680370bae42742368007012502a601282c50205012601282c5005a04d4157870d006e06640548445018a012405e85bd03a102a60cc8135006e103404982a101b5024e0ec82a9049a02c43de40839e9e002a01bc143028e02c442940258106009401b84f1012602a406480171d9e259a064c025010600dc049843d015303544b587a915fd024e01280930332411c2fe4037804a020c58980d312de019c0548b03006e0662054d0eb01a500de012808305ee034c4b78067019202a401b8b0f1626191423a8ccd08ee2c6c1cb816113d1032601b8b0f162619140698d7b21da1c4c6e08d2f13d21c1c517819101922c0c66683971b3636ac58d8de7158d02e600780b88043008415940b99dee002a051c1ff0331020e01281ef02a210f404140938cd600960498025014606fc0338962814701ac13a40a1864e079a04ac0191771024e0128019004a0d8401dc07717210096012846901510096236845906da11ac071803b004a024c58d8b0f01a6044c581409389e202e42958bb50e821ce434386750d921bcc39a8313012a028c04981a903c603ac1e18afd00ce06442f48fd702f6168c6a0409583c21e64050403b830e084401d829f01fa1e6438586730129038e38a8127029e034c0718437002d053e5e980a313c227a421b890e824f0edc09390670aca0662093c23f0e2a09cc1ac82d5072a))) (q (q (ReplayFast.packedGroup 6 0x760718051006a00bc61e801d00f609c40eb407b894e1cac136405f9a1a3a6c45a402780da009c04b808a803b00fc02880e31a32039402f807b187a018400e80970762009c0eb815306ae0a3423381791dad009e0a684a71d9212741a2401d80c20194045816903ae18e40a9803b002e00746eb802680f7014463d807b01c63f741c8407b807e01ec02880e500be038c68c840d0686032c0aa801d015901ee02880e301aa31ea01cc07b0071018603d806081cb014405e40e380da00fa028c40d0025013e21b819a807f1034027402d84ca00fa015c21500a1002e005802b0059007e00f802c8173085405c802c80f7085403d405984ca0162044c21501110386132811e800f08540034083842a020a000c2150001037e13290b6818b00b4062800a8197032c01640db84ca3e6a06bc2150669035610a80d681a7085412b40cf84ca065a066c2150375032610a8782818f085419540c388ca00b2060c21506c902ae53d802c814708542e840a184ca15da04fc2150361026e132810a81333cd40164095842a1dca049c1cb0059022e10a8e26810f0d4c005408584ca3aca03ece05001501ce126802c80e304bc016405b84f200b202bc2010015015609b802c80a707fc005404f800600940cc8035187a024c05a804503fe0c0c04c4045855a066419883291d921f241148068807304a410e403582420e52004c2c50049000e0098a15000600d423c8013008a00d41ba846d008a08bc004826505c2011400980390522013c04d4039880a157201ac03500720114009831f001209941708975001e11d42308cd7029618342018010807301140098375001209940d08b8c806b26e4022401380720024132805300260bf418f8581029a1f4442986ff08f20c8418f8265045e084c1a2851b1cba0b0a009c039001209942bb803900261f2416e805708b9004e01c805306420c7c1b6800904ca048462780550426016c03890cb006a32d423a8007002501c615680f31f260a5c0458eaa806b00d46898db1067e2f8c36d807d00de1cb46028bff062639da02dc2ad04ca3cdc22582971f360a540454055845e014e0068038807f03ec34f4013802613c42ea401380260c4c12140399fee00241328039007e10440b78390807f101c0cb86c5007d00e6004805304ca013c79b840f0071014e00482651d42094479b405193a60004184404f829208941138072808b08840044039872208bc663402b849607fc251819d1ad5009e10e84f1134500460c28be2801300b40048027045e0c7c0908c4f00060044015820d012a395c5f18135005a05345b182ad1bc205d403286b302b211dc2368039008a01d2015c02b1b090116005832500e20284000813d155900e66268c350b72300a008c02d001200440138d85045e04841908039041a0bac0168b631b0a0484022827b009e0e2c1eb834900b6368443c85bd0391013e0058db117c601bc309857103aa2ab427880c0808b00b45b18d8502420ab40a682870996378405182f10dee0e2a01cc009004e3614090802b842641ac3e44027801a002200fcc93050d004602a809f00190026016800904f209fc008820d00a640541ee8bdf05222e7c2c385610822401200ac2b502e20b1c3bf801500890046016800904fe09e4008901509a22f7c3b78b9e80230024016827f002208bc19082d90072331c5e88003205a067c1f7812108aa00aa008c009005a084c020818904f2030c1ad800f009d00260168009041a014c80a801104f6009c18d822f05b2000c20783dd00a2401415186e10cda1b1c04289d91cae0b9c1ca8315003e184c32e8570810b0f7465b80851c7a02ac30985670ae101461db83bd1b622762013c011005a0024106805303320cec0ff802d0b7600b413d804f0b7a214c19782e2802300b4004820d00a60f7480a8cb705222e7c0908f2b200a045c2459020801300b4109800904f604846278f2b004e004411782d900a20edc0639005202a13445ef833d0dae332404383cd13b1031e65a84e303be40b4663829b025627340664051805a004416c8321063e08bc004827b0242313c2dd80c7104e059c02840c7801200b4109801104f60484627824f013e01462688bdf05d2101480280271e560cfc36b8d0f00a20bfa027c1db06462e42008c02d001209ec0908199042a0b8c145801117262e0c5bc8b8101fe0ba428681f9198a0912008c27b042616ec1718199002200dc7fb8199044a205a008c1db1a6e347c792804e801300241098011005a0a1c11782d90016052406340118426003c090801102ea3cac25a802d022a03248028c030eea1baa008c02d11e6076a004c02d050e2e4c5c88b79172a2e042ee86090a1a1adc24284ed0e8a1d243a58cc9065a19f43638b8f001208540cc831b05b2004418b40098a1a002c0fd81f90e5208bc0048ec50049031e1488b9f001e031c60d877503aa255a064c11505222e7c063c7f70bba26aa038c07109e22d2a047c19901be023a061d0190331023e0ed808e8173048c0cc40b1842a36c2056c0ad1c1d02be1b4831c815b023414681ab05bd02a60ed808f0ebe3552051c4df046a3782050c1af018e149a048c5c70bc9023e01282b5058e0114191904e8117006417882ef0c66068c09f822304aa0ff2044c0f7000205ca01fc0a1079a1db201dc03b045e002c01f8dd306be) (ReplayFast.packedGroup 5 0x9bc036817f029a0ab434d80a103ea01ac34c869500221a0c33a8cab06a2055c09e808901ce02741098007068a01e411d4005800200a40094001801601b40028001196a003410681890136003c015400d80021e940058005001a32d40368013055e13a42068213000e07dc0e78b8d012a00e411e828d1a2e18fc23a80670d4a04c44cb87510b4a0242006c0050002004c005806d024210340678213039e02c45c68be30f4a01d404a80670539000620680130046002c0028001001a02cc65a804100da02e4035800f01d2004400a823906ba41ba00ac28d00ce2e4c12e8b948023020c5c589a5183a182460f400d800a00040c48013001601b405c805b00d604842068273066639ec0078cb509c201bc00681d501ae0c2c5574001881a002c109801300da02e4002805b00d60c6417c831f004604840388055000232d400384750022101c04f82f30869004602d82af009a02ac0878033047a00e4098863f0aa60044033804e8023267c4a88b8b0282265a000c12101622f8c65a800d03aa2ab40008aa8801b05dc5bf4005801a002c00980231e6e0c6417c831f064201b409087a5052a0a5c008820d1efa003c34080db000a3a6c28b80bb0029001620b800500bd005609080e1196a37fa008c013024210341098047005a034c06380d905e20304319400d80260484005806d004601ac18c82f9063e003423c86530192353404980bf00d6118c236801f021200c43168004801b004c090802301a20034008851701661a04509816b118d0046006820d0026002c01180d100d60c64206823f04c61da47438cb508f500360098121001601b4006840d0426011c05c802301a201ac20b8a130232037421a400d881a002c1098013024201b405c802300d61b0400f8be31d0e01bc03a857103aa162c0c08aaf00ce2faa005c00d0016029c008400b844208ac00e82e300160054106800f011d00560088055002608ac0388087003a0b8c005840d0426015c02d82e3004a008c157836d00aa03a4149830100c60f2c1a58014803b004c01282af09d2074c01081a7015e40c40f840118442004c011801101a20484115865305c60c640398037052e0314090840d1922205c00280570425004611082e30026008c0688297052a01cc04c81a70242103401282af09d200740e283410d9a1a5c0fa81db08ea003c2308011054d0076090831908d602a2009c40d007e0074009803500a230f4036869d08ee0332009c01d006a028400e8035081a004c34e814d0826127c1b684b5084207ac30484850e921b7c09080f906720edc1398620803b00fc2068051003a01b401a8c3d005e11dc066807b004d)) (q (ReplayFast.packedGroup 3 0x1b468c8c3903fa04e408683b11d0e08cc130808d04263a5403f860920450016003806d000a004c09080a31ff50016000840d02420012003c01300ba00040038c3d002602041c38121081a08ac03e8029007a041c086869d02be011421a808700d1001e006800700150036009805d000204842068005004a012438680b505a20b4c0618d46800b0db461d87b90009002e009805d0013000405e40078002004c02e8107024210341b6802500120c641158c411876021418787b90096014c3a3850d184100166208c43016e182402587470916045a000c01300020be40058cb500ca008c15784e9081a001408e803d0d3a) (ReplayFast.packedGroup 2 0x8019008600040528077000500060038013000a32d40008c3d00ca13a403680610012037c166801706be268a004c01309d20004003800500ca30f465a803b05f2053402e809700360d12002c01300ba002400280010026016418c8007081a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24665 : (runProg 6 (evenMask 217) (s24665,get4 s24665 0) p24665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6205 u18 18) u40 40) u82 82) u104 104)
  have u95 := (R (R (R (R Z6206 u18 18) u40 40) u82 82) u104 104)
  have u47 := (R (R (R (R Z6207 u18 18) u40 40) u82 82) u104 104)
  have u111 := (R (R (R (R Z6208 u18 18) u40 40) u82 82) u104 104)
  have u30 := (R (R (R (R (R Z7241 u18 18) u40 40) u82 82) u94 94) u104 104)
  have u44 := (R (R (R (R (R Z7273 u18 18) u40 40) u82 82) u104 104) u108 108)
  have good : Claims4 f s24665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4436,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1052 86),Z5162,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2135,(R (R (R (R Z7046 u18 18) u40 40) u82 82) u104 104),Z2135,Z2135⟩,(R u127 Z3166 127)⟩,⟨⟨(R u1 Z199 1),Z4726,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5551,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R Z7645 u40 40) u104 104),(R (R (R Z2505 u104 104) u108 108) u111 111),(R (R (R Z2505 u104 104) u108 108) u111 111)⟩,Z3434⟩,⟨⟨(R u1 Z415 1),Z4898,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u30 Z1501 30),Z5729,(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R Z2696 u84 84),Z3704⟩,⟨⟨(R u110 Z706 110),(R Z5023 u76 76),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u44 Z1838 44),(R (R Z6749 u18 18) u82 82),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R Z2906 u104 104),Z4028⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4518,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1158 88),(R Z5429 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2229,(R (R Z7190 u18 18) u82 82),Z2229,Z2229⟩,(R u63 Z3238 63)⟩,⟨⟨Z258,(R (R Z4749 u76 76) u124 124),Z258,Z258⟩,⟨Z1382,Z5599,Z1382,Z1382⟩,⟨(R u113 Z2532 113),Z7774,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3524⟩,⟨⟨(R Z481 u42 42),(R Z4952 u76 76),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u88 Z1650 88),(R Z5759 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2745 113),Z3765⟩,⟨⟨(R u79 Z751 79),(R Z5051 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1899,Z6819,Z1899,Z1899⟩,Z2966,(R Z4086 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4584 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1235,(R Z5486 u124 124),Z1235,Z1235⟩,⟨(R u44 (R Z2266 u42 42) 44),(R (R Z7236 u18 18) u82 82),(R u44 (R Z2266 u42 42) 44),(R u44 (R Z2266 u42 42) 44)⟩,(R u63 Z3270 63)⟩,⟨⟨Z295,Z4816,Z295,Z295⟩,⟨(R u20 Z1403 20),Z5657,(R u20 Z1403 20),(R u20 Z1403 20)⟩,(R u113 Z2569 113),Z3598⟩,⟨⟨(R u15 Z531 15),(R Z4973 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1737 u42 42),(R Z5794 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R u86 Z2795 86),Z3831⟩,⟨⟨(R u79 Z793 79),Z5112,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6881,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,Z3018,Z4140⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4686 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1286,Z5529,Z1286,Z1286⟩,⟨(R u110 (R u106 Z2380 106) 110),(R (R Z7269 u18 18) u82 82),(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,Z3324⟩,⟨⟨Z349,Z4855,Z349,Z349⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5708,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,(R u113 Z2634 113),Z3641⟩,⟨⟨(R u79 Z645 79),(R Z5001 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1809,(R Z5858 u124 124),Z1809,Z1809⟩,(R u127 Z2849 127),Z3878⟩,⟨⟨(R Z965 u84 84),Z5142,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6992,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,(R u44 Z3087 44),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4464 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 Z1059 86),(R Z5170 u124 124),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2170 106),Z7116,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u30 Z3195 30)⟩,⟨⟨(R u65 Z221 65),(R Z4736 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5558,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2515 49),(R (R Z7670 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3460⟩,⟨⟨(R u65 Z434 65),(R Z4903 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1507 30),Z5739,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2700,Z3735⟩,⟨⟨(R u110 Z715 110),(R (R Z5027 u76 76) u124 124),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1860,(R (R Z6755 u18 18) u82 82),Z1860,Z1860⟩,(R u49 Z2926 49),(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4538,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1165 88),Z5450,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2240 u108 108) u111 111),(R (R Z7199 u18 18) u82 82),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z271 u22 22),Z4757,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z1390 u95 95),Z5621,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2536 113),Z7794,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3542⟩,⟨⟨(R Z485 u42 42),(R Z4957 u76 76),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5775,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2764,Z3794⟩,⟨⟨(R u15 Z760 15),(R Z5055 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z6827,Z1912,Z1912⟩,(R Z2988 u42 42),(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4604,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1260,(R Z5501 u124 124),Z1260,Z1260⟩,⟨(R u110 Z2326 110),(R (R (R (R Z7250 u18 18) u40 40) u82 82) u104 104),(R u110 Z2326 110),(R u110 Z2326 110)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z309 15),Z4825,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1407,Z5662,Z1407,Z1407⟩,(R u113 Z2575 113),Z3613⟩,⟨⟨(R u79 Z556 79),(R Z4978 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1761,Z5811,Z1761,Z1761⟩,Z2800,Z3848⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5121,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1957,(R (R Z6901 u18 18) u82 82),Z1957,Z1957⟩,(R u63 Z3025 63),Z4152⟩⟩,⟨⟨⟨Z159,Z4696,Z159,Z159⟩,⟨Z1291,Z5533,Z1291,Z1291⟩,⟨(R u110 (R u106 Z2385 106) 110),(R (R (R (R Z7276 u18 18) u40 40) u82 82) u104 104),(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,Z3376⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4859,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1452 30),(R Z5715 u124 124),(R u30 Z1452 30),(R u30 Z1452 30)⟩,Z2647,Z3647⟩,⟨⟨(R u79 Z656 79),(R Z5006 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1815,(R Z5869 u124 124),Z1815,Z1815⟩,Z2859,Z3884⟩,⟨⟨(R u20 Z978 20),(R Z5146 u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R (R Z2024 u104 104) u111 111),(R (R Z7002 u40 40) u104 104),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,(R u63 Z3127 63),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4472,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5187,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u110 (R u106 Z2180 106) 110),(R (R Z7176 u18 18) u82 82),(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,(R u110 Z3211 110)⟩,⟨⟨(R u65 Z232 65),(R Z4740 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1366 u31 31),(R Z5579 u124 124),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u49 Z2524 49),(R (R Z7734 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3465⟩,⟨⟨(R u65 Z446 65),(R Z4911 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1516 30),Z5747,(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R u113 Z2727 113),Z3756⟩,⟨⟨(R u15 Z732 15),(R Z5033 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1868 u108 108),(R (R Z6761 u18 18) u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2947 113),(R Z4061 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4548 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5464,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u44 Z2249 44),(R (R Z7219 u18 18) u82 82),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u86 Z281 86),Z4764,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1395,Z5639,Z1395,Z1395⟩,⟨Z2541,(R (R Z7830 u40 40) u104 104),Z2541,Z2541⟩,Z3559⟩,⟨⟨Z502,(R Z4963 u76 76),Z502,Z502⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5782,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2777 u22 22),Z3816⟩,⟨⟨(R u15 Z764 15),(R Z5100 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1920,Z6846,Z1920,Z1920⟩,(R u106 Z2997 106),(R Z4110 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1267,(R Z5506 u124 124),Z1267,Z1267⟩,⟨(R u110 Z2330 110),(R (R Z7256 u18 18) u82 82),(R u110 Z2330 110),(R u110 Z2330 110)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z328 79),(R Z4836 u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u20 Z1411 20),Z5677,(R u20 Z1411 20),(R u20 Z1411 20)⟩,(R u49 Z2608 49),Z3618⟩,⟨⟨(R u44 Z580 44),(R Z4987 u76 76),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1788,(R Z5816 u124 124),Z1788,Z1788⟩,(R u63 Z2814 63),Z3860⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5130,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u110 Z1968 110),(R (R Z6909 u18 18) u82 82),(R u110 Z1968 110),(R u110 Z1968 110)⟩,(R u127 Z3057 127),Z4156⟩⟩,⟨⟨⟨Z174,Z4710,Z174,Z174⟩,⟨(R u30 Z1300 30),Z5538,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u110 Z2389 110),(R (R Z7290 u18 18) u82 82),(R u110 Z2389 110),(R u110 Z2389 110)⟩,Z3394⟩,⟨⟨(R u88 Z382 88),Z4870,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1491,Z5720,Z1491,Z1491⟩,(R u20 Z2665 20),Z3668⟩,⟨⟨(R u79 Z660 79),(R Z5011 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1821,Z6713,Z1821,Z1821⟩,(R (R Z2883 u24 24) u40 40),(R Z3976 u76 76)⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u24 24),Z5153,(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨(R Z2029 u111 111),(R (R Z7019 u40 40) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u127 Z3151 127),(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4502,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1151 u24 24) u31 31),Z5191,(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2189,(R (R Z7182 u18 18) u82 82),Z2189,Z2189⟩,(R u110 Z3220 110)⟩,⟨⟨(R u65 Z239 65),(R Z4745 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1375,(R Z5584 u124 124),Z1375,Z1375⟩,⟨(R u113 Z2528 113),(R (R Z7751 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3514⟩,⟨⟨(R u65 Z452 65),(R Z4917 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 (R Z1525 u22 22) 30),Z5751,(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,(R u113 Z2738 113),Z3761⟩,⟨⟨(R u79 Z743 79),(R Z5044 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R (R Z6786 u40 40) u104 104),Z1873,Z1873⟩,(R u113 Z2956 113),(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4572,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5477,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u44 Z2259 44),(R (R Z7226 u18 18) u82 82),(R u44 Z2259 44),(R u44 Z2259 44)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u86 Z289 86),Z4810,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u20 Z1399 20),(R Z5652 u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,(R u49 Z2546 49),Z3575⟩,⟨⟨(R Z506 u76 76),(R Z4968 u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1733 u42 42),(R Z5786 u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,(R u86 Z2788 86),Z3827⟩,⟨⟨(R u15 Z768 15),Z5106,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1930,(R (R Z6866 u40 40) u104 104),Z1930,Z1930⟩,Z3009,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4676,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1274,(R Z5519 u124 124),Z1274,Z1274⟩,⟨(R u110 (R u106 Z2375 106) 110),(R (R Z7262 u18 18) u82 82),(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,Z3317⟩,⟨⟨(R u79 Z341 79),Z4850,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1421,Z5704,Z1421,Z1421⟩,(R u113 Z2623 113),Z3633⟩,⟨⟨Z618,(R Z4991 u76 76),Z618,Z618⟩,⟨Z1798,(R Z5833 u124 124),Z1798,Z1798⟩,(R u127 Z2837 127),Z3868⟩,⟨⟨Z960,Z5137,Z960,Z960⟩,⟨Z1977,(R (R Z6915 u18 18) u82 82),Z1977,Z1977⟩,(R Z3068 u124 124),Z4180⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4718,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1317,Z5542,Z1317,Z1317⟩,⟨(R u110 (R u106 Z2393 106) 110),(R (R Z7336 u40 40) u104 104),(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,Z3403⟩,⟨⟨(R u88 Z396 88),(R Z4881 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5724,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,Z2679,Z3684⟩,⟨⟨(R u30 Z688 30),(R Z5018 u76 76),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1828,(R (R Z6731 u18 18) u82 82),Z1828,Z1828⟩,(R u88 Z2892 88),Z4002⟩,⟨⟨(R Z1045 u22 22),Z5157,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u106 Z2112 106),(R (R Z7041 u18 18) u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,(R u127 Z3162 127),Z4418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4454,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1053 86),(R Z5163 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u110 (R u106 Z2167 106) 110),(R (R Z7050 u18 18) u82 82),(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,Z3175⟩,⟨⟨(R u1 Z200 1),Z4728,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5555,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u49 Z2510 49),(R (R Z7653 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3437⟩,⟨⟨(R u1 Z421 1),(R Z4899 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u30 Z1503 30),(R Z5730 u124 124),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R (R Z2697 u84 84) u124 124),Z3706⟩,⟨⟨Z708,(R Z5024 u76 76),Z708,Z708⟩,⟨Z1847,(R (R Z6751 u18 18) u82 82),Z1847,Z1847⟩,Z2912,Z4034⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4520,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1159 88),Z5430,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2236 u108 108) u111 111),(R (R Z7192 u18 18) u82 82),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u63 Z3241 63)⟩,⟨⟨Z262,(R Z4750 u76 76),Z262,Z262⟩,⟨Z1387,(R Z5606 u124 124),Z1387,Z1387⟩,⟨(R u113 Z2533 113),(R (R Z7779 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3536⟩,⟨⟨(R Z482 u42 42),(R Z4953 u76 76),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1655 u94 94) u95 95),Z5760,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,Z2750,Z3767⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5052 u76 76) u124 124),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1900,(R (R Z6822 u40 40) u104 104),Z1900,Z1900⟩,Z2976,(R Z4088 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4588,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,Z5495,Z1236,Z1236⟩,⟨(R (R Z2317 u46 46) u47 47),(R (R Z7237 u18 18) u82 82),(R (R Z2317 u46 46) u47 47),(R (R Z2317 u46 46) u47 47)⟩,(R u63 Z3271 63)⟩,⟨⟨Z300,Z4817,Z300,Z300⟩,⟨Z1404,Z5659,Z1404,Z1404⟩,(R u113 Z2570 113),Z3602⟩,⟨⟨(R u79 Z550 79),(R Z4975 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u106 Z1749 106),Z5803,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u86 Z2797 86),Z3832⟩,⟨⟨(R u79 Z794 79),(R Z5113 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6882,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R u63 Z3019 63),Z4142⟩⟩,⟨⟨⟨Z139,(R Z4688 u124 124),Z139,Z139⟩,⟨Z1287,(R Z5530 u124 124),Z1287,Z1287⟩,⟨(R u110 (R u106 Z2381 106) 110),(R (R Z7270 u18 18) u82 82),(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,Z3326⟩,⟨⟨Z353,Z4856,Z353,Z353⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5711,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R u113 Z2635 113),Z3642⟩,⟨⟨(R u79 Z646 79),(R Z5002 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1812,Z5859,Z1812,Z1812⟩,(R u127 Z2850 127),Z3880⟩,⟨⟨(R Z966 u84 84),Z5143,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,(R (R Z6994 u40 40) u104 104),Z2015,Z2015⟩,(R u44 Z3091 44),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4466,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1075,Z5171,Z1075,Z1075⟩,⟨(R u106 Z2171 106),(R (R Z7155 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R Z3198 u46 46)⟩,⟨⟨(R u65 Z225 65),(R Z4737 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1341,(R Z5564 u124 124),Z1341,Z1341⟩,⟨(R u49 Z2518 49),(R (R Z7671 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3462⟩,⟨⟨(R u65 Z437 65),(R Z4907 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1510 30),(R Z5741 u124 124),(R u30 Z1510 30),(R u30 Z1510 30)⟩,(R u49 Z2706 49),Z3738⟩,⟨⟨(R Z718 u94 94),(R Z5028 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z6756 u18 18) u82 82),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R u49 Z2932 49),(R Z4044 u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4540,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5455,Z1167,Z1167⟩,⟨(R Z2241 u111 111),(R (R Z7200 u18 18) u82 82),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z272 u22 22),Z4758,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R Z1392 u95 95),Z5622,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2537 113),(R (R Z7801 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3543⟩,⟨⟨Z491,(R Z4958 u76 76),Z491,Z491⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5777 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2767,Z3810⟩,⟨⟨(R u15 Z761 15),(R (R Z5056 u76 76) u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1913,Z6828,Z1913,Z1913⟩,(R Z2989 u42 42),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4608,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1262,Z5503,Z1262,Z1262⟩,⟨(R u110 Z2327 110),(R (R Z7251 u18 18) u82 82),(R u110 Z2327 110),(R u110 Z2327 110)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z315 15),Z4827,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u20 Z1408 20),Z5669,(R u20 Z1408 20),(R u20 Z1408 20)⟩,(R Z2593 u82 82),Z3614⟩,⟨⟨(R u79 Z557 79),(R Z4980 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,(R Z5812 u124 124),Z1765,Z1765⟩,Z2806,Z3849⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5127,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u110 Z1958 110),(R (R Z6905 u18 18) u82 82),(R u110 Z1958 110),(R u110 Z1958 110)⟩,(R u63 Z3037 63),Z4153⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4700,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u30 Z1294 30),Z5534,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u110 (R u106 Z2386 106) 110),(R (R (R (R Z7277 u18 18) u40 40) u82 82) u104 104),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,Z3378⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4865,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1455 30),Z5716,(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2652,Z3651⟩,⟨⟨(R u79 Z657 79),(R Z5008 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1817,Z5870,Z1817,Z1817⟩,(R Z2880 u40 40),Z3885⟩,⟨⟨(R u20 Z979 20),Z5147,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R (R Z2025 u104 104) u111 111),Z7007,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,(R u63 Z3128 63),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4492,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5188 u124 124),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u110 (R u106 Z2181 106) 110),(R (R Z7178 u18 18) u82 82),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,Z3214⟩,⟨⟨(R u65 Z233 65),(R Z4741 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1369,Z5581,Z1369,Z1369⟩,⟨(R u113 Z2525 113),Z7739,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3467⟩,⟨⟨(R u65 Z447 65),(R Z4912 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1519 30),(R Z5748 u124 124),(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u113 Z2731 113),Z3758⟩,⟨⟨(R u15 Z735 15),(R (R Z5034 u76 76) u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6762 u18 18) u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u113 Z2952 113),(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5469,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u44 Z2250 44),(R (R (R (R Z7220 u18 18) u40 40) u82 82) u104 104),(R u44 Z2250 44),(R u44 Z2250 44)⟩,(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u86 Z283 86),(R Z4766 u124 124),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u20 Z1396 20),Z5647,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u49 Z2542 49),(R (R Z7831 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3560⟩,⟨⟨(R u106 Z503 106),(R (R Z4964 u76 76) u124 124),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5783,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2778 u22 22),Z3817⟩,⟨⟨(R u15 Z765 15),Z5103,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1922,(R (R Z6849 u40 40) u104 104),Z1922,Z1922⟩,Z2998,(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4628,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1268,(R Z5508 u124 124),Z1268,Z1268⟩,⟨Z2339,(R (R Z7257 u18 18) u82 82),Z2339,Z2339⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z331 79),Z4838,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 Z1412 20),(R Z5678 u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,(R u49 Z2610 49),Z3619⟩,⟨⟨(R u44 Z581 44),(R Z4988 u76 76),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1789,Z5824,Z1789,Z1789⟩,(R u63 Z2815 63),Z3861⟩,⟨⟨Z917,Z5134,Z917,Z917⟩,⟨Z1969,(R (R (R (R Z6910 u18 18) u40 40) u82 82) u104 104),Z1969,Z1969⟩,(R u127 Z3061 127),Z4168⟩⟩,⟨⟨⟨Z180,Z4712,Z180,Z180⟩,⟨(R u30 Z1301 30),Z5539,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u110 Z2390 110),(R (R Z7291 u18 18) u82 82),(R u110 Z2390 110),(R u110 Z2390 110)⟩,Z3395⟩,⟨⟨(R u88 Z385 88),Z4872,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1492,Z5721,Z1492,Z1492⟩,(R u20 Z2666 20),Z3677⟩,⟨⟨Z669,(R Z5012 u76 76),Z669,Z669⟩,⟨Z1822,(R (R Z6714 u18 18) u82 82),Z1822,Z1822⟩,(R (R Z2884 u24 24) u40 40),Z3978⟩,⟨⟨(R (R u20 Z995 20) u24 24),Z5154,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2083,(R (R Z7020 u40 40) u104 104),Z2083,Z2083⟩,(R u127 Z3152 127),(R Z4364 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4508 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5192 u124 124),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u44 Z2191 44),(R (R Z7185 u18 18) u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R Z3225 u94 94)⟩,⟨⟨Z244,(R Z4746 u76 76),Z244,Z244⟩,⟨Z1376,Z5585,Z1376,Z1376⟩,⟨(R u113 Z2529 113),(R (R Z7752 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3517⟩,⟨⟨Z455,(R Z4918 u76 76),Z455,Z455⟩,⟨Z1606,(R Z5752 u124 124),Z1606,Z1606⟩,(R u113 Z2739 113),Z3762⟩,⟨⟨(R u79 Z744 79),(R (R Z5045 u76 76) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1893,(R (R Z6811 u40 40) u104 104),Z1893,Z1893⟩,(R u113 Z2958 113),(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4576,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5479 u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u44 Z2260 44),(R (R Z7228 u18 18) u82 82),(R u44 Z2260 44),(R u44 Z2260 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u86 Z290 86),(R Z4811 u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1400,Z5653,Z1400,Z1400⟩,(R u49 Z2547 49),Z3578⟩,⟨⟨Z512,(R Z4969 u76 76),Z512,Z512⟩,⟨(R Z1734 u42 42),Z5787,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u86 Z2789 86),Z3828⟩,⟨⟨(R u79 Z786 79),Z5107,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1931,(R (R Z6867 u40 40) u104 104),Z1931,Z1931⟩,(R u106 Z3010 106),(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4678,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1282,Z5521,Z1282,Z1282⟩,⟨(R u110 Z2376 110),(R (R Z7264 u18 18) u82 82),(R u110 Z2376 110),(R u110 Z2376 110)⟩,Z3318⟩,⟨⟨(R u79 Z343 79),Z4851,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5705 u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,(R u113 Z2624 113),Z3635⟩,⟨⟨(R u15 Z621 15),(R Z4993 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1799,(R Z5835 u124 124),Z1799,Z1799⟩,(R u127 Z2840 127),Z3873⟩,⟨⟨Z961,Z5138,Z961,Z961⟩,⟨Z1990,(R (R Z6975 u40 40) u104 104),Z1990,Z1990⟩,(R u44 Z3081 44),(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4720,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1318,Z5547,Z1318,Z1318⟩,⟨(R u110 Z2398 110),(R (R Z7380 u40 40) u104 104),(R u110 Z2398 110),(R u110 Z2398 110)⟩,Z3417⟩,⟨⟨(R Z401 u104 104),Z4890,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5726,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,Z2685,Z3686⟩,⟨⟨(R Z693 u46 46),(R (R Z5019 u76 76) u124 124),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u44 Z1832 44),Z6736,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u88 Z2898 88),Z4006⟩,⟨⟨(R Z1046 u22 22),Z5159,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u106 Z2113 106),(R (R Z7043 u18 18) u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,(R u127 Z3163 127),Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4456,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1057 86),Z5164,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u110 (R u106 Z2168 106) 110),(R (R Z7051 u18 18) u82 82),(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,Z3177⟩,⟨⟨(R u1 Z201 1),(R Z4732 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1337 u94 94),Z5556,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u49 Z2511 49),(R (R Z7660 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨(R u1 Z426 1),Z4900,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u30 Z1504 30),Z5731,(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R (R Z2698 u84 84) u124 124),Z3726⟩,⟨⟨(R u110 Z710 110),(R Z5025 u76 76),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1848,(R (R Z6752 u18 18) u82 82),Z1848,Z1848⟩,(R u49 Z2920 49),Z4036⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4524,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1161 88),Z5439,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2237 u108 108) u111 111),(R (R Z7194 u18 18) u82 82),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨Z269,Z4754,Z269,Z269⟩,⟨(R Z1388 u95 95),Z5614,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2534 113),(R (R Z7780 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3539⟩,⟨⟨(R Z483 u42 42),(R Z4955 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1659,Z5765,Z1659,Z1659⟩,Z2753,Z3773⟩,⟨⟨Z758,(R Z5053 u76 76),Z758,Z758⟩,⟨Z1901,Z6823,Z1901,Z1901⟩,Z2978,(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4592,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1256,(R Z5497 u124 124),Z1256,Z1256⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z7248 u18 18) u82 82),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z302 15),Z4822,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u20 Z1405 20),Z5660,(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u113 Z2572 113),Z3603⟩,⟨⟨(R u79 Z551 79),(R Z4976 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u106 Z1752 106),Z5804,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u86 Z2798 86),Z3842⟩,⟨⟨(R Z810 u76 76),Z5114,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u110 Z1955 110),(R (R Z6884 u18 18) u82 82),(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u63 Z3023 63),Z4146⟩⟩,⟨⟨⟨Z141,Z4690,Z141,Z141⟩,⟨Z1288,Z5531,Z1288,Z1288⟩,⟨(R u110 Z2382 110),(R (R (R (R Z7272 u18 18) u40 40) u82 82) u104 104),(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3327⟩,⟨⟨(R Z374 u24 24),(R Z4857 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z5713,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,(R u113 Z2636 113),Z3644⟩,⟨⟨(R u79 Z647 79),(R Z5003 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1813,(R Z5860 u124 124),Z1813,Z1813⟩,(R u127 Z2852 127),Z3881⟩,⟨⟨(R Z967 u84 84),Z5144,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2016,Z6995,Z2016,Z2016⟩,Z3093,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4468,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5178,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2172 106),(R (R Z7173 u18 18) u82 82),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3208⟩,⟨⟨(R u65 Z226 65),(R Z4738 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1363 u31 31),Z5573,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2520 49),(R (R Z7672 u40 40) u104 104),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3463⟩,⟨⟨(R u65 Z440 65),(R Z4909 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1512 30),Z5744,(R u30 Z1512 30),(R u30 Z1512 30)⟩,(R u49 Z2707 49),Z3739⟩,⟨⟨(R u15 Z726 15),(R Z5030 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R (R (R Z6757 u18 18) u40 40) u82 82) u104 104),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R u113 Z2940 113),Z4046⟩⟩,⟨⟨⟨Z35,Z4542,Z35,Z35⟩,⟨(R Z1181 u95 95),Z5458,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u44 Z2247 44),(R (R Z7215 u18 18) u82 82),(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u127 Z3253 127)⟩,⟨⟨(R Z273 u22 22),Z4759,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R Z1393 u95 95),(R Z5623 u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2538 113),Z7806,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3553⟩,⟨⟨(R u106 Z492 106),(R Z4960 u76 76),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5778,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2775 u22 22),Z3813⟩,⟨⟨(R u15 Z762 15),Z5093,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1918,Z6839,Z1918,Z1918⟩,(R Z2990 u42 42),(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4612,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1264,(R Z5504 u124 124),Z1264,Z1264⟩,⟨(R u110 Z2328 110),(R (R Z7254 u18 18) u82 82),(R u110 Z2328 110),(R u110 Z2328 110)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z318 15),Z4829,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u20 Z1409 20),Z5671,(R u20 Z1409 20),(R u20 Z1409 20)⟩,Z2594,Z3616⟩,⟨⟨(R Z562 u76 76),(R Z4982 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1770,(R Z5814 u124 124),Z1770,Z1770⟩,(R u63 Z2808 63),Z3854⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5128,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u110 Z1959 110),(R (R Z6907 u18 18) u82 82),(R u110 Z1959 110),(R u110 Z1959 110)⟩,Z3042,Z4154⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4704 u124 124),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u30 Z1295 30),Z5536,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u110 (R u106 Z2387 106) 110),(R (R Z7280 u18 18) u82 82),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,Z3380⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4866 u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1473 u31 31),Z5717,(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R u20 Z2654 20),Z3661⟩,⟨⟨(R u79 Z658 79),(R Z5009 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1818,(R Z5871 u124 124),Z1818,Z1818⟩,(R Z2881 u24 24),Z3886⟩,⟨⟨(R u20 Z980 20),Z5148,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R (R Z2027 u104 104) u111 111),(R (R Z7009 u40 40) u104 104),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,(R u63 Z3136 63),Z4354⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z5189,Z1129,Z1129⟩,⟨(R u106 Z2182 106),(R (R Z7180 u18 18) u82 82),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u110 Z3215 110)⟩,⟨⟨(R u65 Z237 65),(R Z4742 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1370,(R Z5582 u124 124),Z1370,Z1370⟩,⟨(R u113 Z2526 113),(R (R Z7741 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3508⟩,⟨⟨(R u65 Z449 65),(R Z4913 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5749,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,(R u113 Z2732 113),Z3759⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R Z5035 u76 76),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6763 u18 18) u82 82),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u113 Z2953 113),(R Z4063 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4552,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1216 88),Z5470,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u44 Z2251 44),(R (R Z7224 u18 18) u82 82),(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3264⟩,⟨⟨(R u86 Z285 86),Z4767,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1397,(R Z5648 u124 124),Z1397,Z1397⟩,⟨(R u49 Z2543 49),(R (R Z7832 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3561⟩,⟨⟨(R u106 Z504 106),(R Z4965 u76 76),(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5784 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2779 u22 22),Z3823⟩,⟨⟨(R u15 Z766 15),Z5104,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,Z6861,Z1923,Z1923⟩,(R u106 Z3001 106),(R (R Z4114 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4636,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1271,Z5510,Z1271,Z1271⟩,⟨Z2341,(R (R (R (R Z7258 u18 18) u40 40) u82 82) u104 104),Z2341,Z2341⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z335 79),Z4848,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1413,Z5679,Z1413,Z1413⟩,(R u113 Z2621 113),Z3620⟩,⟨⟨(R u44 Z585 44),(R (R Z4989 u76 76) u124 124),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1796,(R Z5826 u124 124),Z1796,Z1796⟩,(R u63 Z2826 63),Z3864⟩,⟨⟨(R u20 Z922 20),Z5135,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u110 Z1970 110),(R (R Z6911 u18 18) u82 82),(R u110 Z1970 110),(R u110 Z1970 110)⟩,(R u127 Z3062 127),Z4174⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4714 u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1304,(R Z5540 u124 124),Z1304,Z1304⟩,⟨(R u110 (R u106 Z2391 106) 110),(R (R Z7292 u18 18) u82 82),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,Z3397⟩,⟨⟨(R u88 Z391 88),Z4873,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1493,Z5722,Z1493,Z1493⟩,(R u20 Z2667 20),Z3680⟩,⟨⟨Z671,(R Z5015 u76 76),Z671,Z671⟩,⟨(R u44 Z1826 44),Z6719,(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R (R Z2885 u24 24) u40 40),Z3990⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z5155 u124 124),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨(R Z2107 u42 42),Z7025,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3153 127),Z4366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z5422,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u44 Z2193 44),(R (R Z7186 u18 18) u82 82),(R u44 Z2193 44),(R u44 Z2193 44)⟩,(R u63 Z3232 63)⟩,⟨⟨Z247,(R Z4747 u76 76),Z247,Z247⟩,⟨Z1377,(R Z5586 u124 124),Z1377,Z1377⟩,⟨(R u113 Z2530 113),(R (R Z7753 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3521⟩,⟨⟨Z459,(R (R Z4919 u76 76) u124 124),Z459,Z459⟩,⟨(R (R Z1631 u24 24) u31 31),Z5757,(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u113 Z2743 113),Z3763⟩,⟨⟨(R u79 Z747 79),(R Z5046 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1894,Z6812,Z1894,Z1894⟩,Z2961,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4577,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5480,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u44 Z2261 44),(R (R (R (R Z7231 u18 18) u40 40) u82 82) u104 104),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u86 Z292 86),Z4812,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1401,Z5654,Z1401,Z1401⟩,(R u49 Z2549 49),Z3579⟩,⟨⟨(R u15 Z518 15),(R Z4970 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1735,(R Z5788 u124 124),Z1735,Z1735⟩,(R u86 Z2792 86),Z3829⟩,⟨⟨(R u79 Z787 79),Z5109,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1934,(R (R Z6868 u40 40) u104 104),Z1934,Z1934⟩,(R u106 Z3011 106),Z4130⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4680,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1283,Z5522,Z1283,Z1283⟩,⟨(R u110 Z2377 110),(R (R (R (R Z7265 u18 18) u40 40) u82 82) u104 104),(R u110 Z2377 110),(R u110 Z2377 110)⟩,Z3320⟩,⟨⟨(R u79 Z344 79),Z4853,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5706,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,(R u113 Z2632 113),Z3637⟩,⟨⟨(R u15 Z622 15),(R Z4998 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1800,(R Z5837 u124 124),Z1800,Z1800⟩,(R u127 Z2846 127),Z3874⟩,⟨⟨Z962,Z5139,Z962,Z962⟩,⟨(R (R Z1998 u40 40) u47 47),Z6979,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,(R u44 Z3085 44),Z4186⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4722 u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1324,Z5548,Z1324,Z1324⟩,⟨Z2454,(R (R Z7471 u40 40) u104 104),Z2454,Z2454⟩,Z3418⟩,⟨⟨Z406,(R Z4892 u124 124),Z406,Z406⟩,⟨(R (R Z1497 u94 94) u95 95),Z5727,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,(R Z2694 u124 124),Z3688⟩,⟨⟨Z702,(R Z5020 u76 76),Z702,Z702⟩,⟨(R u44 Z1833 44),(R (R Z6741 u40 40) u104 104),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u88 Z2900 88),Z4008⟩,⟨⟨(R Z1048 u22 22),Z5160,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u106 Z2116 106),(R (R Z7044 u18 18) u82 82),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3164 127),Z4426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4460,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1058 86),Z5166,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R (R Z7111 u40 40) u104 104),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,(R u30 Z3186 30)⟩,⟨⟨(R u1 Z213 1),(R Z4733 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5557 u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u49 Z2514 49),(R (R Z7667 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨Z429,(R Z4901 u124 124),Z429,Z429⟩,⟨(R u30 Z1506 30),Z5738,(R u30 Z1506 30),(R u30 Z1506 30)⟩,(R (R Z2699 u84 84) u124 124),Z3733⟩,⟨⟨(R u110 Z712 110),(R Z5026 u76 76),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1854,(R (R Z6754 u18 18) u82 82),Z1854,Z1854⟩,(R u49 Z2921 49),Z4038⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4536,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1162 88),Z5445,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2238 u108 108) u111 111),(R (R (R (R Z7195 u18 18) u40 40) u82 82) u104 104),(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z270 u22 22),Z4756,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1389 u95 95),(R Z5615 u124 124),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2535 113),(R (R Z7781 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3540⟩,⟨⟨(R Z484 u42 42),(R Z4956 u76 76),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5767,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2755,Z3774⟩,⟨⟨(R u15 Z759 15),(R (R Z5054 u76 76) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1906,Z6826,Z1906,Z1906⟩,(R Z2986 u42 42),(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4600,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1259,Z5499,Z1259,Z1259⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7249 u18 18) u82 82),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z308 15),(R Z4824 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1406,(R Z5661 u124 124),Z1406,Z1406⟩,(R u113 Z2573 113),Z3604⟩,⟨⟨(R u79 Z555 79),(R (R Z4977 u76 76) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u106 Z1753 106),(R Z5805 u124 124),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u86 Z2799 86),Z3847⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5118,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1956,Z6889,Z1956,Z1956⟩,(R u63 Z3024 63),Z4148⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4692,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u30 Z1289 30),Z5532,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u110 Z2384 110),(R (R (R (R Z7275 u18 18) u40 40) u82 82) u104 104),(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3359⟩,⟨⟨(R Z375 u40 40),Z4858,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1447,Z5714,Z1447,Z1447⟩,Z2645,Z3645⟩,⟨⟨(R u79 Z648 79),(R Z5004 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1814,(R Z5862 u124 124),Z1814,Z1814⟩,Z2855,Z3882⟩,⟨⟨Z969,Z5145,Z969,Z969⟩,⟨Z2022,Z7001,Z2022,Z2022⟩,Z3124,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4470,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5179,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u110 (R u106 Z2179 106) 110),(R (R Z7175 u18 18) u82 82),(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,(R u110 Z3209 110)⟩,⟨⟨(R u65 Z227 65),(R Z4739 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1364 u31 31),Z5576,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2522 49),Z7733,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3464⟩,⟨⟨(R u65 Z441 65),(R Z4910 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1513 30),(R Z5745 u124 124),(R u30 Z1513 30),(R u30 Z1513 30)⟩,(R u49 Z2719 49),Z3741⟩,⟨⟨(R u15 Z728 15),(R Z5032 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1867 u104 104),(R (R Z6758 u18 18) u82 82),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2943 113),(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4544,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5462 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u44 Z2248 44),(R (R Z7217 u18 18) u82 82),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u86 Z276 86),Z4762,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1394,Z5624,Z1394,Z1394⟩,⟨(R u113 Z2540 113),(R (R Z7820 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3557⟩,⟨⟨(R u106 Z495 106),(R Z4962 u76 76),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5780,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2776 u22 22),Z3814⟩,⟨⟨(R u15 Z763 15),Z5098,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1919,(R (R Z6841 u40 40) u104 104),Z1919,Z1919⟩,(R Z2991 u42 42),(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4616 u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1265,Z5505,Z1265,Z1265⟩,⟨(R u110 Z2329 110),(R (R Z7255 u18 18) u82 82),(R u110 Z2329 110),(R u110 Z2329 110)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z320 15),Z4834,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1410,Z5676,Z1410,Z1410⟩,(R u49 Z2597 49),Z3617⟩,⟨⟨Z579,(R Z4985 u76 76),Z579,Z579⟩,⟨Z1783,Z5815,Z1783,Z1783⟩,(R u63 Z2811 63),Z3855⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5129,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u110 Z1967 110),(R (R Z6908 u18 18) u82 82),(R u110 Z1967 110),(R u110 Z1967 110)⟩,(R u127 Z3056 127),Z4155⟩⟩,⟨⟨⟨Z163,Z4706,Z163,Z163⟩,⟨Z1298,Z5537,Z1298,Z1298⟩,⟨(R u110 Z2388 110),(R (R Z7281 u18 18) u82 82),(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3392⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4867,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1490,Z5719,Z1490,Z1490⟩,Z2658,Z3665⟩,⟨⟨(R u79 Z659 79),(R (R Z5010 u76 76) u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u44 Z1820 44),(R Z5872 u124 124),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2882 u24 24) u40 40),(R Z3974 u76 76)⟩,⟨⟨(R u20 Z990 20),Z5151,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z2028 u104 104) u111 111),Z7010,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,(R u63 Z3140 63),Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1150 u24 24) u31 31),(R Z5190 u124 124),(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R (R (R Z7181 u18 18) u40 40) u82 82) u104 104),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,(R u110 Z3217 110)⟩,⟨⟨(R u65 Z238 65),(R Z4743 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1371,Z5583,Z1371,Z1371⟩,⟨(R u113 Z2527 113),Z7742,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3510⟩,⟨⟨(R u65 Z450 65),(R Z4915 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 (R Z1522 u22 22) 30),(R Z5750 u124 124),(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,(R u113 Z2733 113),Z3760⟩,⟨⟨(R u79 Z742 79),(R Z5043 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,Z6776,Z1871,Z1871⟩,(R u113 Z2955 113),(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1218 88),(R Z5471 u124 124),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u44 Z2252 44),(R (R Z7225 u18 18) u82 82),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u86 Z287 86),Z4809,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1398,(R Z5650 u124 124),Z1398,Z1398⟩,(R u49 Z2544 49),Z3572⟩,⟨⟨(R u106 Z505 106),(R Z4966 u76 76),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1712,Z5785,Z1712,Z1712⟩,(R u86 Z2783 86),Z3826⟩,⟨⟨(R u15 Z767 15),Z5105,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1924,(R (R Z6863 u40 40) u104 104),Z1924,Z1924⟩,(R u106 Z3008 106),(R (R Z4116 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4644 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1273,Z5517,Z1273,Z1273⟩,⟨(R Z2347 u111 111),(R (R Z7259 u18 18) u82 82),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u79 Z340 79),Z4849,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1414 20),Z5686,(R u20 Z1414 20),(R u20 Z1414 20)⟩,(R u113 Z2622 113),Z3632⟩,⟨⟨Z586,(R Z4990 u76 76),Z586,Z586⟩,⟨Z1797,Z5827,Z1797,Z1797⟩,(R u127 Z2834 127),Z3866⟩,⟨⟨(R u20 Z925 20),(R Z5136 u124 124),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1973 u104 104),(R (R Z6914 u18 18) u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u127 Z3063 127),Z4176⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4716 u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u30 Z1307 30),Z5541,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R u110 (R u106 Z2392 106) 110),Z7299,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,Z3399⟩,⟨⟨(R u88 Z393 88),(R Z4874 u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5723 u124 124),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,Z2668,Z3682⟩,⟨⟨(R u30 Z679 30),(R Z5017 u76 76),(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u44 Z1827 44),(R (R Z6724 u40 40) u104 104),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R u88 Z2889 88),Z4000⟩,⟨⟨Z1023,Z5156,Z1023,Z1023⟩,⟨(R u106 Z2110 106),(R (R Z7037 u18 18) u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,(R u127 Z3154 127),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4516,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1156 88),Z5427,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2198 44),(R (R Z7187 u18 18) u82 82),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u63 Z3234 63)⟩,⟨⟨Z249,(R Z4748 u76 76),Z249,Z249⟩,⟨Z1381,Z5589,Z1381,Z1381⟩,⟨(R u113 Z2531 113),Z7757,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3522⟩,⟨⟨Z471,(R Z4920 u76 76),Z471,Z471⟩,⟨(R u88 Z1649 88),Z5758,(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u113 Z2744 113),Z3764⟩,⟨⟨(R u79 Z748 79),(R Z5047 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1896,Z6817,Z1896,Z1896⟩,Z2965,(R Z4084 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5484,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u44 Z2262 44),(R (R Z7235 u18 18) u82 82),(R u44 Z2262 44),(R u44 Z2262 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u86 Z293 86),Z4815,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u20 Z1402 20),Z5655,(R u20 Z1402 20),(R u20 Z1402 20)⟩,(R u113 Z2568 113),Z3589⟩,⟨⟨(R u15 Z519 15),(R Z4971 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1736 u42 42),Z5790,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u86 Z2794 86),Z3830⟩,⟨⟨(R u79 Z792 79),Z5111,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1943,Z6873,Z1943,Z1943⟩,(R Z3013 u124 124),Z4138⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4684,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1285,Z5528,Z1285,Z1285⟩,⟨(R u110 (R u106 Z2379 106) 110),(R (R Z7266 u18 18) u82 82),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,Z3323⟩,⟨⟨(R u79 Z346 79),Z4854,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5707 u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,(R u113 Z2633 113),Z3639⟩,⟨⟨(R u15 Z634 15),(R (R Z5000 u76 76) u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1808,Z5857,Z1808,Z1808⟩,(R u127 Z2847 127),Z3875⟩,⟨⟨(R Z964 u84 84),Z5140,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6981,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,Z3086,Z4314⟩⟩,⟨⟨⟨Z194,(R Z4724 u124 124),Z194,Z194⟩,⟨Z1330,Z5550,Z1330,Z1330⟩,⟨(R (R (R Z2478 u40 40) u46 46) u47 47),(R (R Z7473 u40 40) u104 104),(R (R (R Z2478 u40 40) u46 46) u47 47),(R (R (R Z2478 u40 40) u46 46) u47 47)⟩,Z3420⟩,⟨⟨(R u1 Z414 1),Z4893,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1499 u95 95),Z5728,(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R (R Z2695 u84 84) u124 124),Z3703⟩,⟨⟨(R u110 Z704 110),(R Z5021 u76 76),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1834,(R (R Z6748 u18 18) u82 82),Z1834,Z1834⟩,(R u88 Z2903 88),Z4016⟩,⟨⟨(R u86 Z1051 86),Z5161,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2121,(R (R Z7045 u18 18) u82 82),Z2121,Z2121⟩,(R u127 Z3165 127),Z4428⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24665 ok24665)
