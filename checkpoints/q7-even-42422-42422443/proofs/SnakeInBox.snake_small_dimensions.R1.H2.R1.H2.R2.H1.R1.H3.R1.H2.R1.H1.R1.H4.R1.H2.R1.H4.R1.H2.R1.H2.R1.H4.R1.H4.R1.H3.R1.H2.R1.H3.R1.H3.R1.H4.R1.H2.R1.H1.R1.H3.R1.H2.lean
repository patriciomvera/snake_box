import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s34411 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 990910671452045348) (lf 57349)) (node (lf 58827831894059) (lf 1135020364117164048) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605092909203) (lf 1135026966556016730) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896983) (lf 1098987173548294214) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403029131) (lf 112163273506840) (lf 8560172053591711318066) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 981868288093667352) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 118753631862792) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 972854491231649800) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 8707836083671761879100) (lf 5838921751)) (node (lf 2072765) (lf 136353133035566) (lf 2072765) (lf 2072765)) (node (lf 1990819) (lf 122608700391460) (lf 1990819) (lf 1990819)) (node (lf 3195139) (lf 1098989367538040840) (lf 3195139) (lf 3195139))) (node (node (lf 270351) (lf 927825091356721168) (lf 270351) (lf 270351)) (node (lf 50033081278475) (lf 963872581281824826) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943819) (lf 891817741525762098) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 8707809035685718540300) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1138823) (lf 3539325) (lf 7969822193439333613606) (lf 1138823)) (node (lf 15906349197) (lf 9150287705672744402968) (lf 15906349197) (lf 15906349197)) (node (lf 7852499013) (lf 1135020364117311566) (lf 7852499013) (lf 7852499013)) (node (lf 66528306077753) (lf 1098989367538212938) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1206980094170578948) (lf 927831143905607708) (lf 8117414170323392626744) (lf 1206980094170578948)) (node (lf 1405189058732695606) (lf 918836589034422300) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 53332555816989) (lf 122604942032908) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104664527037) (lf 127550328438792) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330428900450345598984) (lf 13423108192) (lf 9002920942854914785348) (lf 10330428900450345598984)) (node (lf 1597507) (lf 837769593765707830) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 127556167467044) (lf 16443613413) (lf 16443613413)) (node (lf 3293453) (lf 828739301008506892) (lf 3293453) (lf 3293453))) (node (node (lf 1826971) (lf 85769423388688) (lf 1826971) (lf 1826971)) (node (lf 8634058124478226456770) (lf 136353133035584) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726093) (lf 1044940129259290680) (lf 15906726093) (lf 15906726093)) (node (lf 3342663) (lf 1044926379994693668) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630814725) (lf 107212584452112) (lf 8707854085975643488294) (lf 4630814725)) (node (lf 11289920815357025861650) (lf 9150422813661565763608) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798002144061571270) (lf 1135043453861691488) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641107641) (lf 990910671653404760) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 113259295359110) (lf 138551552344110) (lf 7969939296925250109496) (lf 113259295359110)) (node (lf 33539064422427) (lf 112160655802396) (lf 33539064422427) (lf 33539064422427)) (node (lf 1135028616763637916) (lf 909832137485139980) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 909407) (lf 909824986230177800) (lf 909407) (lf 909407))) (node (node (lf 10537361555) (lf 113262784675918) (lf 9002920943954426413126) (lf 10537361555)) (node (lf 918844288368394372) (lf 1117002670965456950) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 1004413778718703654) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 7231925394598193938444) (lf 3260709) (lf 3260709))) (node (node (lf 6509830161) (lf 100062001020944) (lf 6509830161) (lf 6509830161)) (node (lf 990904631520952460) (lf 13691846768) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13577380161132323242088) (lf 1004413780731969604) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408215) (lf 891813885987192868) (lf 3408215) (lf 3408215)))) (node (node (node (lf 891803995751956615) (lf 119857706909712) (lf 9002893906963499352106) (lf 891803995751956615)) (node (lf 1548473) (lf 1135017067461705752) (lf 1548473) (lf 1548473)) (node (lf 12691900407449987498008) (lf 105015306240008) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16980599027) (lf 1098999263142862940) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161240211) (lf 109964250529850) (lf 8117450201319434911804) (lf 14161240211)) (node (lf 1548349) (lf 100059853537326) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1062926485121916940) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 945859281344233480) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164998020239958042) (lf 1135026965952036954) (lf 8560280160873489334360) (lf 10478164998020239958042)) (node (lf 8486466157489772093634) (lf 112162668806202) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16712016101) (lf 909832139498405930) (lf 16712016101) (lf 16712016101)) (node (lf 3162419) (lf 7305793435686459179020) (lf 3162419) (lf 3162419))) (node (node (lf 1315106069256880132) (lf 13691846672) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998018190) (lf 138551887888480) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 1098986069003329604) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 1098981670956531748) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 548869) (lf 3375481) (lf 1044956066809085988) (lf 548869)) (node (lf 12550758539) (lf 119853210615824) (lf 12550758539) (lf 12550758539)) (node (lf 1089988771729391762) (lf 136353133035632) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 972888583004946506) (lf 16712130803) (lf 16712130803))) (node (node (lf 13624270987) (lf 107212585041944) (lf 9002920932959310135346) (lf 13624270987)) (node (lf 135801968418967) (lf 1116976278525575192) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 122610311200776) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 1098955282677071880) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429659287) (lf 119857706909760) (lf 9003002003250161090620) (lf 14429659287)) (node (lf 532543) (lf 117655261069358) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 111063492804644) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1098993765584617480) (lf 3285391) (lf 3285391))) (node (node (lf 778267) (lf 83570400100368) (lf 778267) (lf 778267)) (node (lf 12175328519691862294538) (lf 1135009369001033786) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15772246187) (lf 1004423675128807474) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 8707836057283482812428) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1204363) (lf 3441023) (lf 7453331373773036159014) (lf 1204363)) (node (lf 61026049810447) (lf 83569326538776) (lf 61026049810447) (lf 61026049810447)) (node (lf 1761367) (lf 981902372954128470) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 1004421478253002834) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13758472331) (lf 981891931620196380) (lf 7748515317645549535288) (lf 13758472331)) (node (lf 12416639129) (lf 109961632284700) (lf 12416639129) (lf 12416639129)) (node (lf 8389402717) (lf 765688908842614796) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345000124) (lf 882796790993436680) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14563877015) (lf 138551888470140) (lf 8707809066472044118084) (lf 14563877015)) (node (lf 680003) (lf 112162400370742) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 129749620613156) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 972854491231846412) (lf 3424537) (lf 3424537))) (node (node (lf 1564815) (lf 102258474074128) (lf 1564815) (lf 1564815)) (node (lf 8634058124478159274122) (lf 1117005965339246656) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135037413930598604) (lf 882808887433527356) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3293515) (lf 882798990016725028) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1105927) (lf 100066497314832) (lf 7231952432688632627242) (lf 1105927)) (node (lf 16308953267) (lf 927825091357048856) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 118760074371160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445854497302812360888) (lf 1044957723592818776) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1204243) (lf 109964250497078) (lf 8560262128882793775160) (lf 1204243)) (node (lf 94902964506261946789871642) (lf 8043708243428550230044) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794719) (lf 945832893937762316) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 846777889042399240) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 981902379597906006) (lf 7969939306820854759498) (lf 12550627475)) (node (lf 1630279) (lf 112162400763958) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1004423674323501094) (lf 15503777959) (lf 15503777959)) (node (lf 3211559) (lf 6936804511016068513804) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 109963645501456) (lf 1335331) (lf 1335331)) (node (lf 1062970472097415308) (lf 981897981886939214) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7986896947) (lf 972885284470063172) (lf 7986896947) (lf 7986896947)) (node (lf 3359067) (lf 990893079265738788) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9739988966106397196292) (lf 10939662352) (lf 8707836073776157229098) (lf 9739988966106397196292)) (node (lf 134153036562610) (lf 112160387498008) (lf 134153036562610) (lf 134153036562610)) (node (lf 136903761928345) (lf 107764957872136) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846315739) (lf 1062977070374420584) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286291) (lf 927848738104918074) (lf 7453376421863937851452) (lf 1286291)) (node (lf 68723839311901) (lf 1116992771199516718) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 1099000914021089292) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 1062952873400696840) (lf 8658067553) (lf 8658067553))) (node (node (lf 10537361549) (lf 136352529055840) (lf 9003074076237361938520) (lf 10537361549)) (node (lf 8486466157489704943750) (lf 1116994970222854202) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1044940128319766570) (lf 1925227) (lf 1925227)) (node (lf 3326259) (lf 8117450174931155845132) (lf 3326259) (lf 3326259))) (node (node (lf 10847144907794593103878) (lf 136352864600080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7583948817) (lf 963883583645859918) (lf 7583948817) (lf 7583948817)) (node (lf 13724936103172250681444) (lf 1004413780866187334) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3211625) (lf 1044942872669356068) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155659) (lf 3539321) (lf 1099005860212703268) (lf 155659)) (node (lf 1548459) (lf 138546787385360) (lf 1548459) (lf 1548459)) (node (lf 5973368901) (lf 963883576398102606) (lf 5973368901) (lf 5973368901)) (node (lf 16577880279) (lf 1004423676739420234) (lf 16577880279) (lf 16577880279))) (node (node (lf 7453250302387237781643) (lf 1134996726496591896) (lf 8560280139982768406578) (lf 7453250302387237781643)) (node (lf 9076653869361651826838) (lf 85769423536156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029675210) (lf 129755190755336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 101158828146696) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 13087146048) (lf 7969885260326791331908) (lf 14429642887)) (node (lf 1564859) (lf 136347495694382) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 115455096930340) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 1044956066809085960) (lf 3178761) (lf 3178761))) (node (node (lf 1319067) (lf 837755296490422288) (lf 1319067) (lf 1319067)) (node (lf 113813212455051) (lf 13422559296) (lf 113813212455051) (lf 113813212455051)) (node (lf 13429788193594314408036) (lf 1098983324385181746) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227973) (lf 9003001976861882023948) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597587) (lf 10939293712) (lf 8560136018197622521894) (lf 1597587)) (node (lf 11142328850567594819598) (lf 900819991233216536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103367511432038939215052822) (lf 1117010363385905238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955257345633878072) (lf 1044957723190165586) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 918820095354028164) (lf 1134996726765027356) (lf 8707746009480191049784) (lf 918820095354028164)) (node (lf 136901614297241) (lf 85769423683612) (lf 136901614297241) (lf 136901614297241)) (node (lf 12839492374438441861148) (lf 1004403881369075724) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1056891) (lf 846770192460890120) (lf 1056891) (lf 1056891))) (node (node (lf 972878685320454294) (lf 13691805792) (lf 8707836088069808390212) (lf 972878685320454294)) (node (lf 1728707) (lf 100062001102902) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 134155384815652) (lf 7449927719) (lf 7449927719)) (node (lf 3490077) (lf 1098955282677268492) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 6442827792) (lf 2214830105) (lf 2214830105)) (node (lf 130306960629963) (lf 119853210615872) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040943823) (lf 990895278490615868) (lf 16040943823) (lf 16040943823)) (node (lf 3260753) (lf 1062942977795899428) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4764803079) (lf 10939269136) (lf 7453331375972059414570) (lf 4764803079)) (node (lf 133602945163411) (lf 83570400428056) (lf 133602945163411) (lf 133602945163411)) (node (lf 5973401625) (lf 76972189384712) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 1098997069152944216) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 5570453523) (lf 100066497658934) (lf 8707854095871248138296) (lf 5570453523)) (node (lf 138001394393259) (lf 981870487116922908) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827035) (lf 1004421473555382284) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 945857082320945160) (lf 2056431) (lf 2056431))) (node (node (lf 14698373275) (lf 117660831318102) (lf 9002983996548232970314) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 9150512902146787754038) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1621357445551800420) (lf 1062972118746890278) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3244331) (lf 8560117989505461846028) (lf 3244331) (lf 3244331))) (node (node (lf 417827) (lf 1135009369000722448) (lf 417827) (lf 417827)) (node (lf 7449731143) (lf 117661166862422) (lf 7449731143) (lf 7449731143)) (node (lf 16443662547) (lf 1004423676336767044) (lf 16443662547) (lf 16443662547)) (node (lf 3318163) (lf 882808885621522468) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1188963496839159812) (lf 138549404860432) (lf 9003074050948594499626) (lf 1188963496839159812)) (node (lf 31339772698647) (lf 927825092565123096) (lf 31339772698647) (lf 31339772698647)) (node (lf 1117012018962432152) (lf 108858027065352) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16846119099) (lf 1099008064269221996) (lf 16846119099) (lf 16846119099))) (node (node (lf 1286277) (lf 981891933633462330) (lf 7969903270327254335548) (lf 1286277)) (node (lf 1423205656265465884) (lf 13690732590) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1876131) (lf 122606955348004) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 972885277557686280) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832378013) (lf 138549404860528) (lf 14832378013) (lf 14832378013)) (node (lf 128107668906181) (lf 1117002671233892410) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 1062942977796333610) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 8117459182130410602508) (lf 3211577) (lf 3211577))) (node (node (lf 15503515783) (lf 13690994704) (lf 15503515783) (lf 15503515783)) (node (lf 184725470298128) (lf 1117005970976735310) (lf 184725470298128) (lf 184725470298128)) (node (lf 139104933028069) (lf 990900776048754758) (lf 139104933028069) (lf 139104933028069)) (node (lf 3178861) (lf 990900775847247908) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3391869) (lf 6936777503711955402790) (lf 1138821)) (node (lf 15906201741) (lf 6715317487938654404632) (lf 15906201741) (lf 15906201741)) (node (lf 7852417093) (lf 981897975981359182) (lf 7852417093) (lf 7852417093)) (node (lf 16577650871) (lf 1062960575552520266) (lf 16577650871) (lf 16577650871))) (node (node (lf 9887580933094851559428) (lf 878304192388087836) (lf 7231970454783723536440) (lf 9887580933094851559428)) (node (lf 66524816023607) (lf 918834390011133980) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 134148203995144) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 111055640756232) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759301641) (lf 113263121031246) (lf 9002902928456405270596) (lf 31337759301641)) (node (lf 11806492703664705601592) (lf 837769590544482358) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6778560549) (lf 122610042732580) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 1099005860212703240) (lf 3326217) (lf 3326217))) (node (node (lf 1826977) (lf 927827290380009488) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 113263388508224) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441399517284) (lf 1004413779926663224) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211591) (lf 828753594659684388) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 13691543619) (lf 7969876236634862157862) (lf 2483101701)) (node (lf 63225878470707) (lf 819738701508034584) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804250415303) (lf 1135026961187078234) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 1098993770618060882) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3154239495) (lf 6442999854) (lf 8707755016679445807160) (lf 3154239495)) (node (lf 16711622809) (lf 109961632677916) (lf 16711622809) (lf 16711622809)) (node (lf 139103053652125) (lf 1004410478438940684) (lf 139103053652125) (lf 139103053652125)) (node (lf 1007727) (lf 1062942977795899400) (lf 1007727) (lf 1007727))) (node (node (lf 6107144219) (lf 138552156905596) (lf 8707908145663846449220) (lf 6107144219)) (node (lf 112713432342661) (lf 112163609296950) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040927463) (lf 882810541465698342) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 8707610877302113878028) (lf 3490079) (lf 3490079))) (node (node (lf 2214797329) (lf 837769590141796368) (lf 2214797329) (lf 2214797329)) (node (lf 121509793800333) (lf 136347495825472) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211053) (lf 891820484734795844) (lf 7584211053) (lf 7584211053)) (node (lf 3375445) (lf 990889780730806308) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355835527) (lf 13691805712) (lf 7453367404769078444074) (lf 13355835527)) (node (lf 16443187379) (lf 963880281621315608) (lf 16443187379) (lf 16443187379)) (node (lf 8120967257) (lf 14965571592) (lf 8120967257) (lf 8120967257)) (node (lf 8255332411) (lf 1044956066809110620) (lf 8255332411) (lf 8255332411))) (node (node (lf 1728659) (lf 1135007172595253302) (lf 7305793462074738245692) (lf 1728659)) (node (lf 9224227824150620029098) (lf 1116978477548699676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537184) (lf 1044940126306500620) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023647) (lf 1062950674377408520) (lf 2023647) (lf 2023647))) (node (node (lf 33537319477261) (lf 119857706958938) (lf 8117540285406610391122) (lf 33537319477261)) (node (lf 127008023060679) (lf 1116992771199860790) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 882810541734133802) (lf 136904835915977) (lf 136904835915977)) (node (lf 3440943) (lf 7748479264659274694668) (lf 3440943) (lf 3440943))) (node (node (lf 160531180961796) (lf 6442975248) (lf 160531180961796) (lf 160531180961796)) (node (lf 131405532684431) (lf 1117012567778066522) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 1062957277017636932) (lf 16846315731) (lf 16846315731)) (node (lf 3490145) (lf 972880879511109668) (lf 3490145) (lf 3490145)))) (node (node (node (lf 5033271307) (lf 878304192119652376) (lf 7305757427780161077298) (lf 5033271307)) (node (lf 65424633258023) (lf 963853889584152600) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 122609103093768) (lf 67626072694859) (lf 67626072694859)) (node (lf 70926889558077) (lf 801717702841434120) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5838675991) (lf 107214866874426) (lf 8117513251714218213436) (lf 5838675991)) (node (lf 12685107357) (lf 13422559278) (lf 12685107357) (lf 12685107357)) (node (lf 1892515) (lf 122607894986788) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 1098986069003108360) (lf 17249050873) (lf 17249050873))) (node (node (lf 121508719730829) (lf 837753097467133968) (lf 121508719730829) (lf 121508719730829)) (node (lf 1044953874296258756) (lf 1117004870257147962) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 828760194346844210) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 8560199054298754662412) (lf 3391803) (lf 3391803))) (node (node (lf 1908921) (lf 963883575726948368) (lf 1908921) (lf 1908921)) (node (lf 63228026183699) (lf 117661435297878) (lf 63228026183699) (lf 63228026183699)) (node (lf 1135043461982863588) (lf 1062958376529264710) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3309933) (lf 972892974139195428) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 90117) (lf 3539313) (lf 1044953867785797668) (lf 90117)) (node (lf 10994520702000933650442) (lf 117654187327504) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361344659) (lf 13691125856) (lf 133605361344659) (lf 133605361344659)) (node (lf 7986896951) (lf 1098987168514957382) (lf 7986896951) (lf 7986896951))) (node (node (lf 11476770955) (lf 927848735823216664) (lf 8707746006181656166450) (lf 11476770955)) (node (lf 93696104730989123407757334) (lf 981868289167409176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 122610042732552) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 990868890009567240) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10268893331) (lf 13422321728) (lf 9002983988851651575868) (lf 10268893331)) (node (lf 16980091037) (lf 113256140750894) (lf 16980091037) (lf 16980091037)) (node (lf 8929278100447367282850) (lf 108864469516324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 972892974139195400) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 963853888912556048) (lf 778273) (lf 778273)) (node (lf 12175328519692063694914) (lf 981886979791339578) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943787) (lf 945860937054306354) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 9002956940865608237068) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204359) (lf 3359103) (lf 8707691956389057855526) (lf 1204359)) (node (lf 129754989936780) (lf 9297861658262689251352) (lf 129754989936780) (lf 129754989936780)) (node (lf 1531274456747098180) (lf 1117005965339525198) (lf 1531274456747098180) (lf 1531274456747098180)) (node (lf 66528305946681) (lf 1099000918181838922) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1206980094371930116) (lf 963859940924637212) (lf 8560136028093227171896) (lf 1206980094371930116)) (node (lf 1405189058262908952) (lf 837755299040804892) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 8389369947) (lf 860278797688422412) (lf 8389369947) (lf 8389369947)) (node (lf 139104664395965) (lf 129749620129800) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10330573015638421454856) (lf 13423370336) (lf 7969939303522319876164) (lf 10330573015638421454856)) (node (lf 565315) (lf 9150422830154240180278) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 127550328922148) (lf 15906676933) (lf 15906676933)) (node (lf 3326221) (lf 846753699786424332) (lf 3326221) (lf 3326221))) (node (node (lf 1237135) (lf 1116978477548142608) (lf 1237135) (lf 1237135)) (node (lf 8043708269824413548682) (lf 138552156323904) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484325) (lf 1062972119954849848) (lf 16980484325) (lf 16980484325)) (node (lf 3162443) (lf 1062940778772611108) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1155205) (lf 89620666875920) (lf 8707908129171172032550) (lf 1155205)) (node (lf 92487031319406406267060242) (lf 9297996766251510611992) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8191327264458147414166) (lf 1135043453861691504) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956185305) (lf 1004423677678944344) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 9346855575561) (lf 837769597188259894) (lf 8117513249515194957880) (lf 9346855575561)) (node (lf 32439015923739) (lf 112160655933468) (lf 32439015923739) (lf 32439015923739)) (node (lf 1135028616763637916) (lf 909804096918732812) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 115457138689183988937637950) (lf 1044932977064558600) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 113262784806990) (lf 8117513257211776352326) (lf 10537361547)) (node (lf 8412634141899923931268) (lf 1135017069474971702) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040911015) (lf 1004418176765280294) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 8560090967907697573900) (lf 3309861) (lf 3309861))) (node (node (lf 6510092321) (lf 1116992771199516688) (lf 6510092321) (lf 6510092321)) (node (lf 1062962225558880396) (lf 136353133691000) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1990771) (lf 945863686705791044) (lf 1990771) (lf 1990771)) (node (lf 3424599) (lf 909828284765110308) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271623) (lf 119859854393360) (lf 8117477213021594533930) (lf 13745036271623)) (node (lf 16443220153) (lf 927853683625541656) (lf 16443220153) (lf 16443220153)) (node (lf 136903762043081) (lf 122607492284424) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599019) (lf 1099000919389798492) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161436819) (lf 112162669617210) (lf 8560172059089269456956) (lf 14161436819)) (node (lf 35738222026781) (lf 109963377033262) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1062972117002059788) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 972880879511109640) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280076) (lf 10939662432) (lf 9003002018643323879512) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 981886979388473402) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241481) (lf 1004418177033715754) (lf 15638241481) (lf 15638241481)) (node (lf 3195187) (lf 7453367388276404027404) (lf 3195187) (lf 3195187))) (node (node (lf 1368103) (lf 113263120072720) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 136352864600176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389599349) (lf 1099000917779185732) (lf 8389599349) (lf 8389599349)) (node (lf 3309923) (lf 945863679390810148) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 90119) (lf 3424633) (lf 1062970465587003428) (lf 90119)) (node (lf 15772115115) (lf 1135026961187029008) (lf 15772115115) (lf 15772115115)) (node (lf 1089990970752647314) (lf 138552156323952) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 972888576562495562) (lf 16712130791) (lf 16712130791))) (node (node (lf 11476885643) (lf 89620399128600) (lf 8117540267814424346674) (lf 11476885643)) (node (lf 7010591510958326464662) (lf 1134990677303492632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 127556167467016) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852565098911132447113276) (lf 91262015537160) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12282159251) (lf 10939531328) (lf 8707908141265799938108) (lf 12282159251)) (node (lf 516155) (lf 119853210615854) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 111057050353700) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1044953867785797640) (lf 3293443) (lf 3293443))) (node (node (lf 188431) (lf 1116976278524854288) (lf 188431) (lf 188431)) (node (lf 99740291233317385788735498) (lf 1135009369001164858) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224444023324234301610) (lf 1044940128856637490) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3547567) (lf 9002983962463372509196) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3473791) (lf 7748479278952925855782) (lf 1335435)) (node (lf 11142112669538808283150) (lf 83570400280600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48934106587207) (lf 981902374027870294) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 990907373118521426) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537246853) (lf 89620667432988) (lf 7969876246530466807864) (lf 10537246853)) (node (lf 16711622839) (lf 112160655540252) (lf 16711622839) (lf 16711622839)) (node (lf 6510321693) (lf 860285394758287372) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513899808129212) (lf 1044926379994693640) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14563942553) (lf 117661435977814) (lf 9002956971651933814852) (lf 14563942553)) (node (lf 1614019) (lf 927841584031465526) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 129757338239012) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 990868890009763852) (lf 3490073) (lf 3490073))) (node (node (lf 1826959) (lf 4295344144) (lf 1826959) (lf 1826959)) (node (lf 121509793849541) (lf 1135020364117164096) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 1004410481660166204) (lf 1957999) (lf 1957999)) (node (lf 3178833) (lf 945849385739436068) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1006706695) (lf 107214597963792) (lf 7969822195638356869162) (lf 1006706695)) (node (lf 12550824083) (lf 963853888912883736) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 122610311200831) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 1062968272133914712) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3422740499) (lf 112163273752630) (lf 8707836081472738623544) (lf 3422740499)) (node (lf 94905178124558541550665754) (lf 927827291588378652) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1004418175020449804) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 882806686598234120) (lf 2105567) (lf 2105567))) (node (node (lf 14698111123) (lf 117658683703382) (lf 8117513259410799607882) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 1117004869988712502) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870068535266164902) (lf 1044940128051331110) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 7231952416195958210572) (lf 3309863) (lf 3309863))) (node (node (lf 303139) (lf 112162668757008) (lf 303139) (lf 303139)) (node (lf 1695823) (lf 113263120220238) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 972885278027612228) (lf 7718199347) (lf 7718199347)) (node (lf 3391835) (lf 1044936275599491108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1188959098322862084) (lf 13087146000) (lf 8560280135584721895466) (lf 1188959098322862084)) (node (lf 1499191) (lf 1117004867975446552) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 107758515421192) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 1099005865245966440) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537345157) (lf 963872585778118714) (lf 7969885255928744820796) (lf 10537345157)) (node (lf 1423172670715281436) (lf 102261024309294) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 1925349) (lf 105014500835364) (lf 1925349) (lf 1925349)) (node (lf 8658067521) (lf 1098981670956531720) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832345243) (lf 138549404860512) (lf 8707908158857985982556) (lf 14832345243)) (node (lf 119310502125765) (lf 112163609329722) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976939) (lf 1044928579018416170) (lf 7449976939) (lf 7449976939)) (node (lf 3359031) (lf 8560172032700990390284) (lf 3359031) (lf 3359031))) (node (node (lf 10847144912192639614982) (lf 138551887888400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7584096273) (lf 981897982155374670) (lf 7584096273) (lf 7584096273)) (node (lf 139104933028083) (lf 1004418178912763974) (lf 139104933028083) (lf 139104933028083)) (node (lf 3228009) (lf 1062957271447273508) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 1099008059235991588) (lf 548883)) (node (lf 1400973) (lf 136347495825424) (lf 1400973) (lf 1400973)) (node (lf 7852466259) (lf 963883577471844430) (lf 7852466259) (lf 7852466259)) (node (lf 16577880247) (lf 1044946177043005514) (lf 16577880247) (lf 16577880247))) (node (node (lf 1155085) (lf 1135014318682636312) (lf 8707908135768241799218) (lf 1155085)) (node (lf 9076653868811560468630) (lf 6863008536317934354460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8191345281055680184474) (lf 129749620613128) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245757) (lf 103358119837704) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 136350381572160) (lf 8117459212916736180292) (lf 14429905047)) (node (lf 1564855) (lf 138546787385390) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 122609640030244) (lf 7315693605) (lf 7315693605)) (node (lf 3211529) (lf 1062970465587003400) (lf 3211529) (lf 3211529))) (node (node (lf 1319063) (lf 85766202163216) (lf 1319063) (lf 1319063)) (node (lf 129207314784459) (lf 13422690368) (lf 129207314784459) (lf 129207314784459)) (node (lf 13429788193594314408036) (lf 882810542673657912) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293509) (lf 8707908114877520871436) (lf 3293509) (lf 3293509)))) (node (node (node (lf 7158066364012550996100) (lf 89620667195420) (lf 8707709970787567370278) (lf 7158066364012550996100)) (node (lf 91277957943849737030778894) (lf 918834389742698520) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119311441748167) (lf 1135024762163822678) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 1062964968028889170) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 9002893914660080746552) (lf 1171471)) (node (lf 1515673) (lf 1116978477548437532) (lf 1515673) (lf 1515673)) (node (lf 139103053766861) (lf 860290892316508172) (lf 139103053766861) (lf 139103053766861)) (node (lf 1056887) (lf 882798990016725000) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 13691543664) (lf 9002983993249698086980) (lf 1269787)) (node (lf 1613893) (lf 100063074844726) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 860280998456541222) (lf 7986798663) (lf 7986798663)) (node (lf 3522845) (lf 6936723446222775697420) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 7516569616) (lf 2214830097) (lf 2214830097)) (node (lf 121509793849485) (lf 7516979264) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 1044938474623066172) (lf 16040911055) (lf 16040911055)) (node (lf 3293521) (lf 1098971775351734308) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2617434119) (lf 13086752784) (lf 7969840210036866383914) (lf 2617434119)) (node (lf 133603213598867) (lf 1116976278525181976) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526963769431) (lf 122604941836296) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 1098997064119607384) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 107214598307894) (lf 9003002001051137835064) (lf 1237139)) (node (lf 102816351084699) (lf 981870488190664732) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 990868890211549196) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 972878680487821320) (lf 2056415) (lf 2056415))) (node (node (lf 8043618171440365453450) (lf 1117010368419266646) (lf 9003002010946742485066) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 963870382258569270) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621361843598311524) (lf 1098983323579875366) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309867) (lf 8707691942095406694412) (lf 3309867) (lf 3309867))) (node (node (lf 1368227) (lf 13422297104) (lf 1368227) (lf 1368227)) (node (lf 131405532717255) (lf 1117010368754810966) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1044942878508122180) (lf 16443662515) (lf 16443662515)) (node (lf 3375457) (lf 891816085010481188) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1138699) (lf 138551552344080) (lf 6936804531906789441586) (lf 1138699)) (node (lf 65424767508519) (lf 927825093638864920) (lf 65424767508519) (lf 65424767508519)) (node (lf 136354006106264) (lf 122608834625544) (lf 136354006106264) (lf 136354006106264)) (node (lf 9298289549712696230074) (lf 1099008059235991647) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85772108710020) (lf 102265520914490) (lf 8117477222917199183932) (lf 85772108710020)) (node (lf 1548475) (lf 6442975278) (lf 1548475) (lf 1548475)) (node (lf 1925351) (lf 105015306240036) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 990899676335603720) (lf 8657969249) (lf 8657969249))) (node (node (lf 12684861581) (lf 138551552344176) (lf 12684861581) (lf 12684861581)) (node (lf 1044953874296258756) (lf 1135017069743407162) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449960491) (lf 1062972119015325738) (lf 7449960491) (lf 7449960491)) (node (lf 3277113) (lf 8560181039900245147660) (lf 3277113) (lf 3277113))) (node (node (lf 1035927981061849222) (lf 13691125776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728595) (lf 1135020369486250062) (lf 1728595) (lf 1728595)) (node (lf 16980582645) (lf 1004423676470984774) (lf 16980582645) (lf 16980582645)) (node (lf 3195245) (lf 972888576092618788) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 7231925408891845099558) (lf 1204357)) (node (lf 1548429) (lf 6862891440528599253016) (lf 1548429) (lf 1548429)) (node (lf 6241853509) (lf 9298140911126400680014) (lf 6241853509) (lf 6241853509)) (node (lf 9150697582724241866934) (lf 1062960569982378058) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887580933094851559428) (lf 89620667170844) (lf 7305757431078695960632) (lf 9887580933094851559428)) (node (lf 66524279136281) (lf 819740900531290140) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 134155384815624) (lf 1810525) (lf 1810525)) (node (lf 141304224719037) (lf 115454224138248) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 48932092846103) (lf 117661167542358) (lf 7748542345840383574084) (lf 48932092846103)) (node (lf 96718788228421268288241696) (lf 900822192269770806) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906709733) (lf 120959097602084) (lf 15906709733) (lf 15906709733)) (node (lf 3178765) (lf 1099008059235991560) (lf 3178765) (lf 3178765))) (node (node (lf 1269911) (lf 963856087935844368) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 117661435084864) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639378441600868452) (lf 1004418177973239864) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3227975) (lf 846767993437601828) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 10939662403) (lf 8117450189224807006246) (lf 4630585349)) (node (lf 11289668611578869858322) (lf 819738702581776408) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 119311441649815) (lf 9298276025712291807322) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283625) (lf 1098993765584724050) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301985295) (lf 13087014958) (lf 9002902921859335503928) (lf 5301985295)) (node (lf 1531963) (lf 1117002669220626460) (lf 1531963) (lf 1531963)) (node (lf 138553297944780) (lf 891817738975625228) (lf 138553297944780) (lf 138553297944780)) (node (lf 1007711) (lf 828760191729549320) (lf 1007711) (lf 1007711))) (node (node (lf 3959644179) (lf 963883583041880142) (lf 9003056050843736145988) (lf 3959644179)) (node (lf 125907571875973) (lf 981894682144096310) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577798375) (lf 1004410480183771174) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 7231889365801174908940) (lf 3178789) (lf 3178789))) (node (node (lf 4362346521) (lf 100059853537296) (lf 4362346521) (lf 4362346521)) (node (lf 130305886822541) (lf 138546787516480) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584211049) (lf 1004411581708681284) (lf 7584211049) (lf 7584211049)) (node (lf 3391829) (lf 1098976173398310948) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11208417415) (lf 113262784528400) (lf 7969876238833885413418) (lf 11208417415)) (node (lf 1548467) (lf 109961364111384) (lf 1548467) (lf 1548467)) (node (lf 6510288921) (lf 105014500835336) (lf 6510288921) (lf 6510288921)) (node (lf 8255266907) (lf 1044957723861254236) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013723795) (lf 1135014320695902262) (lf 7453367414664683094076) (lf 12013723795)) (node (lf 9224227824150620029082) (lf 1134992876326617116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1044912086343999500) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 1098979471933243400) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 119859854442586) (lf 9002984000946279481426) (lf 51131384569869)) (node (lf 118210990497927) (lf 1116992771199991862) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712016103) (lf 882798991828877354) (lf 16712016103) (lf 16712016103)) (node (lf 3457327) (lf 7969840193544191967244) (lf 3457327) (lf 3457327))) (node (node (lf 160535408844834) (lf 7516717072) (lf 160535408844834) (lf 160535408844834)) (node (lf 1071978770998051014) (lf 1135026966287581274) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 1062957271447494724) (lf 16846315699) (lf 16846315699)) (node (lf 3514795) (lf 990895278289027108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2885902347) (lf 89620398735384) (lf 8560136024794692288562) (lf 2885902347)) (node (lf 65424633258007) (lf 963853890657894424) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961290) (lf 115455096930312) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 828739301008310280) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691175955) (lf 1116994973108994106) (lf 9002956967253887303740) (lf 3691175955)) (node (lf 16980091067) (lf 136352864600110) (lf 16980091067) (lf 16980091067)) (node (lf 1990891) (lf 105015977410596) (lf 1990891) (lf 1990891)) (node (lf 17249042680) (lf 972888576092618760) (lf 17249042680) (lf 17249042680))) (node (node (lf 8117414157133615939724) (lf 83567178874896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127557845983430) (lf 1135019268766662714) (lf 127557845983430) (lf 127557845983430)) (node (lf 16846266603) (lf 882810542271004722) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 9002920912068589207564) (lf 3506491) (lf 3506491))) (node (node (lf 15570763942) (lf 981897974504865808) (lf 15570763942) (lf 15570763942)) (node (lf 102158438020456222074355730) (lf 1117010369023246422) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 1062958370959122502) (lf 2023543) (lf 2023543)) (node (lf 3342701) (lf 990907372917112868) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 155653) (lf 3277173) (lf 1062968266563715108) (lf 155653)) (node (lf 10994736874783047434250) (lf 117655261069328) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970954113218) (lf 136353133035616) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798647) (lf 1099000917913403462) (lf 7986798647) (lf 7986798647))) (node (node (lf 13624254603) (lf 981891931351760920) (lf 9002893911361545863218) (lf 13624254603)) (node (lf 100617327796375) (lf 83570400690200) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139091) (lf 120959097602056) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 1044912086343319560) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10268893319) (lf 13691543616) (lf 8560280145480326545468) (lf 10268893319)) (node (lf 16980091037) (lf 113257214492718) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 108858027065380) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 990907372917112840) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 981868287690473488) (lf 221207) (lf 221207)) (node (lf 12175256455500754599946) (lf 9150566947541339553850) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846250187) (lf 972882534818578482) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 8117540246923703418892) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335431) (lf 3383707) (lf 7231970444888118886438) (lf 1335431)) (node (lf 25841409253391) (lf 819738698689396760) (lf 25841409253391) (lf 25841409253391)) (node (lf 1531287651155116114) (lf 1135020364117442638) (lf 1531287651155116114) (lf 1531287651155116114)) (node (lf 66527500640313) (lf 972892981051457618) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537246859) (lf 963877533110681628) (lf 8707709980683172020280) (lf 10537246859)) (node (lf 1405189058732695576) (lf 837755300114546716) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 6241869853) (lf 1004393985764278284) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345131228) (lf 134148203511816) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330573028833030774806) (lf 13423370352) (lf 8117513256112264724548) (lf 10330573028833030774806)) (node (lf 581699) (lf 9297996782744185028662) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 127558314950692) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 882782497342259212) (lf 3375385) (lf 3375385))) (node (node (lf 1564823) (lf 1134992876326060048) (lf 1564823) (lf 1564823)) (node (lf 8634004080183119200394) (lf 113256140750912) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 1099000916973879352) (lf 15906676941) (lf 15906676941)) (node (lf 3195211) (lf 828755793682972708) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13221601413) (lf 107212852920336) (lf 6936777505910978658346) (lf 13221601413)) (node (lf 12550856883) (lf 109961363849240) (lf 12550856883) (lf 12550856883)) (node (lf 9076798002144061571222) (lf 107764958093380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 1044953873624399960) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1140973577) (lf 878304194132918326) (lf 9002956965054864048184) (lf 1140973577)) (node (lf 67623924949035) (lf 1117004868243882012) (lf 67623924949035) (lf 67623924949035)) (node (lf 138553297830044) (lf 1004413776973873164) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105595) (lf 1062947375842476040) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 1135020368882270286) (lf 9002956972751445442630) (lf 12550643867)) (node (lf 1026930679425286276) (lf 963882482657837110) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781959) (lf 1004421475300212774) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 8707664920497642422284) (lf 3326245) (lf 3326245))) (node (node (lf 10805813401) (lf 1135007169977434128) (lf 10805813401) (lf 10805813401)) (node (lf 1062970472097464460) (lf 138552156946556) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251)) (node (lf 3277145) (lf 945857082320945188) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13745036271621) (lf 10939531280) (lf 8560199070791429079082) (lf 13745036271621)) (node (lf 2007225) (lf 963882480644571160) (lf 2007225) (lf 2007225)) (node (lf 119311441666201) (lf 122607894986760) (lf 119311441666201) (lf 119311441666201)) (node (lf 16980599003) (lf 1062977068226936936) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537345171) (lf 112163273785402) (lf 8707746011679214305340) (lf 10537345171)) (node (lf 68723839311931) (lf 100062001020974) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 1098983321835044876) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 990895278289027080) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164998020038606860) (lf 13087146080) (lf 8707908156658962727000) (lf 10478164998020038606860)) (node (lf 8486430125394151096454) (lf 102261024358458) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016073) (lf 972882534281707562) (lf 16712016073) (lf 16712016073)) (node (lf 3227955) (lf 7748515293456293724172) (lf 3227955) (lf 3227955))) (node (node (lf 30239724199943) (lf 13422559248) (lf 30239724199943) (lf 30239724199943)) (node (lf 7584096335) (lf 138551887888496) (lf 7584096335) (lf 7584096335)) (node (lf 8121131109) (lf 909835989198389318) (lf 8121131109) (lf 8121131109)) (node (lf 3342691) (lf 972885277557686308) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 1098999263142838308) (lf 155655)) (node (lf 15771984011) (lf 7516979216) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 1135043459230433400) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 1004421477716131914) (lf 16712130775) (lf 16712130775))) (node (node (lf 13624369291) (lf 107212585173016) (lf 8707836078174203740210) (lf 13624369291)) (node (lf 9076653869361651925158) (lf 9298275989428408090648) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 127550328922120) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 93461307228168) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429642899) (lf 13087014976) (lf 9003056046445689634876) (lf 14429642899)) (node (lf 516151) (lf 119854284357678) (lf 516151) (lf 516151)) (node (lf 7047258149) (lf 122609103093796) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 1062968266563715080) (lf 3318163) (lf 3318163))) (node (node (lf 778263) (lf 1134990677302771728) (lf 778263) (lf 778263)) (node (lf 120410416455883) (lf 9298276008120105762874) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1062954527366152242) (lf 1941613) (lf 1941613)) (node (lf 3178821) (lf 8560280119092047478796) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3506559) (lf 7969840207837843128358) (lf 1597579)) (node (lf 11142328850567594852390) (lf 1116976278525034520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254343) (lf 9150566962934502342742) (lf 65426915254343) (lf 65426915254343)) (node (lf 113643491687329514818043960) (lf 1004423677276291154) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13758472325) (lf 107212853477404) (lf 8117450199120411656248) (lf 13758472325)) (node (lf 12416639129) (lf 927827290380304412) (lf 12416639129) (lf 12416639129)) (node (lf 68725987057693) (lf 1004400582834143244) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 1062940778772611080) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14564139161) (lf 119860459233370) (lf 8117540277710028996676) (lf 14564139161)) (node (lf 1630403) (lf 963870381587300406) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 134153237332004) (lf 7047274567) (lf 7047274567)) (node (lf 3375389) (lf 1044912086343516172) (lf 3375389) (lf 3375389))) (node (node (lf 8191210140627507527822) (lf 13422149648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 130305886871749) (lf 117654187327552) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584210991) (lf 945859282216828988) (lf 7584210991) (lf 7584210991)) (node (lf 3211601) (lf 972870983906312228) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1543577607) (lf 102265520603152) (lf 8707691958588081111082) (lf 1543577607)) (node (lf 16308986035) (lf 981868287690801176) (lf 16308986035) (lf 16308986035)) (node (lf 6510288983) (lf 129755190755423) (lf 6510288983) (lf 6510288983)) (node (lf 9187586568371679461560) (lf 1062968266563772504) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 3422773267) (lf 927848737836482614) (lf 9002983986652628320312) (lf 3422773267)) (node (lf 94905178124558541550600218) (lf 927827292662120476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 972882532268441612) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 891813885987192840) (lf 2105535) (lf 2105535))) (node (node (lf 12550627467) (lf 117660831187030) (lf 9002956974950468698186) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 8043708257722201391158) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 1044957720237375526) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 7748461250260765179916) (lf 3326247) (lf 3326247))) (node (node (lf 319523) (lf 102261024309264) (lf 319523) (lf 319523)) (node (lf 5302214727) (lf 113263120351310) (lf 5302214727) (lf 5302214727)) (node (lf 16577896691) (lf 1004421477313478724) (lf 16577896691) (lf 16577896691)) (node (lf 3490139) (lf 1062950674377408548) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1188963496369373188) (lf 136350381572112) (lf 9003001993354556440618) (lf 1188963496369373188)) (node (lf 31339772796967) (lf 7896134288639582126104) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311374549144) (lf 122608700391432) (lf 119311374549144) (lf 119311374549144)) (node (lf 16846250203) (lf 1099005860212703327) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286297) (lf 963877535123947578) (lf 8117459208518689669180) (lf 1286297)) (node (lf 1423205656265465914) (lf 102262098051118) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1990885) (lf 122606686879780) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 891820483057057800) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813389) (lf 138551552344160) (lf 9003056064037875679324) (lf 10805813389)) (node (lf 128106595147973) (lf 109963645812794) (lf 128106595147973) (lf 128106595147973)) (node (lf 8255283307) (lf 1044957720505810986) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 8707745985290935238668) (lf 3424567) (lf 3424567))) (node (node (lf 12282290311) (lf 113263388508176) (lf 12282290311) (lf 12282290311)) (node (lf 184725470445646) (lf 113263388655694) (lf 184725470445646) (lf 184725470445646)) (node (lf 16712114419) (lf 972886377539240006) (lf 16712114419) (lf 16712114419)) (node (lf 3309929) (lf 1098986069003108388) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 6936741474914936373286) (lf 77978150488493595035746308)) (node (lf 1941675) (lf 138546787516432) (lf 1941675) (lf 1941675)) (node (lf 6241804357) (lf 9150548944137946316878) (lf 6241804357) (lf 6241804357)) (node (lf 16577781975) (lf 1044946171204460618) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944059559947) (lf 819744752848519196) (lf 9003056040948131495986) (lf 15944059559947)) (node (lf 1515577) (lf 819740898383806492) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675162) (lf 129757338238984) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 107756703219720) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7896026202252887867526) (lf 138549404860480) (lf 8560181070686570725444) (lf 7896026202252887867526)) (node (lf 70922862567481) (lf 136347495825454) (lf 70922862567481) (lf 70922862567481)) (node (lf 7852564549) (lf 118760074313764) (lf 7852564549) (lf 7852564549)) (node (lf 3227913) (lf 1098999263142838280) (lf 3227913) (lf 3227913))) (node (node (lf 1319055) (lf 109961631989776) (lf 1319055) (lf 1319055)) (node (lf 120410282221707) (lf 136352864600128) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639371844329750628) (lf 1004410481391730744) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3342661) (lf 9003056020057410568204) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1089541) (lf 13423370275) (lf 7305793449980110340134) (lf 1089541)) (node (lf 1466419) (lf 7600878297068635340824) (lf 1466419) (lf 1466419)) (node (lf 135804250415315) (lf 119854284406874) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 1062972121699680338) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3154255887) (lf 6442827811) (lf 7969885253729721565240) (lf 3154255887)) (node (lf 2039993) (lf 112163609083932) (lf 2039993) (lf 2039993)) (node (lf 121510733389981) (lf 882810539720867852) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056863) (lf 909820588183601160) (lf 1056863) (lf 1056863))) (node (node (lf 1946378251) (lf 13691125827) (lf 8560280149878373056580) (lf 1946378251)) (node (lf 1459221259480481796) (lf 1116992771199598646) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7986798631) (lf 1004403883113906214) (lf 7986798631) (lf 7986798631)) (node (lf 3359007) (lf 7231871351402665394188) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 136347495284752) (lf 4362346525) (lf 4362346525)) (node (lf 130305886871693) (lf 136347495694400) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877774) (lf 1044957721713770556) (lf 131407344877774) (lf 131407344877774)) (node (lf 3342673) (lf 846774590507466788) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4765048839) (lf 13423370256) (lf 8117414162626811232298) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 1134990677303099416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348761) (lf 12818087944) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 1099000919121363032) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269907) (lf 100066497790006) (lf 8707908139066776682552) (lf 1269907)) (node (lf 138001260109995) (lf 9298140883638609985564) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 1004423672578670604) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 990893079265738760) (lf 2056383) (lf 2056383))) (node (node (lf 1286173) (lf 1135024764781297750) (lf 8707908148962381332554) (lf 1286173)) (node (lf 127007486189767) (lf 981884780768084022) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361844068098150) (lf 1099000915765919782) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359023) (lf 9002839847275296391180) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 13690732560) (lf 1400995) (lf 1400995)) (node (lf 113813078204559) (lf 119860189986906) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 1044942872669577284) (lf 16577880275) (lf 16577880275)) (node (lf 3408225) (lf 909830483788398628) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1812045835) (lf 878301993096364056) (lf 9002839868166017318962) (lf 1812045835)) (node (lf 65424767508503) (lf 9150512885654113337368) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 111063492804616) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 1099008066416705644) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 107214866743354) (lf 8560199080687033729084) (lf 1237015)) (node (lf 12685107357) (lf 7516717102) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 122607492284452) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 1044942872669356040) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832345229) (lf 702645106632753168) (lf 14832345229) (lf 14832345229)) (node (lf 118760746303684) (lf 112162669068346) (lf 118760746303684) (lf 118760746303684)) (node (lf 8255266859) (lf 1098983323848310826) (lf 8255266859) (lf 8255266859)) (node (lf 3309881) (lf 8707754992490189996044) (lf 3309881) (lf 3309881))) (node (node (lf 1515687) (lf 136353133035536) (lf 1515687) (lf 1515687)) (node (lf 6107619411) (lf 981902380201885782) (lf 6107619411) (lf 6107619411)) (node (lf 16712114405) (lf 1044943978019749958) (lf 16712114405) (lf 16712114405)) (node (lf 3244397) (lf 990902974870536228) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335429) (lf 3441021) (lf 9002812839971183280166) (lf 1335429)) (node (lf 1941693) (lf 702645109048705048) (lf 1941693) (lf 1941693)) (node (lf 7852499033) (lf 113257214640206) (lf 7852499033) (lf 7852499033)) (node (lf 2039929) (lf 1062972121162809418) (lf 2039929) (lf 2039929))) (node (node (lf 1206973497100812292) (lf 112161126055964) (lf 7748479288848530505784) (lf 1206973497100812292)) (node (lf 66524816023577) (lf 9150404801462079504412) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510321755) (lf 105012755988492) (lf 6510321755) (lf 6510321755)) (node (lf 141304224653533) (lf 118753161674760) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31338296188937) (lf 119860190535770) (lf 7969903274725300846660) (lf 31338296188937)) (node (lf 11806492703664705601568) (lf 918836590779252790) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443580645) (lf 120952655151140) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 765688905285795852) (lf 3195149) (lf 3195149))) (node (node (lf 1269903) (lf 981870486713761808) (lf 1269903) (lf 1269903)) (node (lf 129206509461643) (lf 13690994752) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104127639757) (lf 972882535221231672) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260743) (lf 882796790993436708) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 138549404860483) (lf 8707745999584586399782) (lf 2483134469)) (node (lf 11289920815357227327522) (lf 837753097870065688) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 135804116164807) (lf 136347495825504) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 1099000918718709842) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 13892706443) (lf 10939662382) (lf 7969903268128231079992) (lf 13892706443)) (node (lf 33539064487979) (lf 1135017067730141212) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510666272924) (lf 891789698409218060) (lf 121510666272924) (lf 121510666272924)) (node (lf 974959) (lf 846774590507466760) (lf 974959) (lf 974959))) (node (node (lf 3959644171) (lf 981897981551394894) (lf 9003074065242245660740) (lf 3959644171)) (node (lf 125907840311429) (lf 109963377377334) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257863) (lf 1004411579695415334) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 8560054939110678544396) (lf 3195173) (lf 3195173))) (node (node (lf 6509830169) (lf 109963377033232) (lf 6509830169) (lf 6509830169)) (node (lf 130306960629901) (lf 1135043453861691456) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194665) (lf 909834889686761540) (lf 7584194665) (lf 7584194665)) (node (lf 3424597) (lf 846777889042399268) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355901063) (lf 117658683621392) (lf 8560172049193664806954) (lf 13355901063)) (node (lf 16443220147) (lf 109961364242456) (lf 16443220147) (lf 16443220147)) (node (lf 8120901657) (lf 122606686879752) (lf 8120901657) (lf 8120901657)) (node (lf 8255266875) (lf 1062970465587028060) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161207443) (lf 102265520652346) (lf 7748515319844572790844) (lf 14161207443)) (node (lf 9224227824150619963546) (lf 1134992876326748188) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 1044957718492545036) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 882808885621522440) (lf 1958111) (lf 1958111))) (node (node (lf 10478020867438799962124) (lf 119859854573658) (lf 9003002015344788996178) (lf 10478020867438799962124)) (node (lf 127008023109831) (lf 1135007169977909302) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 1004410480452206634) (lf 15638257865) (lf 15638257865)) (node (lf 3506479) (lf 8560136003903971360780) (lf 3506479) (lf 3506479))) (node (node (lf 1315106069256880132) (lf 136347495432208) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 999912930287337614) (lf 13422690400) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 1062972120760156228) (lf 16309182643) (lf 16309182643)) (node (lf 3539297) (lf 1044938474622779428) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033517067) (lf 109964250251288) (lf 8707709977384637136946) (lf 5033517067)) (node (lf 65424633159703) (lf 9150548914451132366872) (lf 65424633159703) (lf 65424633159703)) (node (lf 104575551798932480008470554) (lf 122609640030216) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366077) (lf 846753699786227720) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838659603) (lf 1135009371618508858) (lf 8117540273311982485564) (lf 5838659603)) (node (lf 139100906021021) (lf 13690994734) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 107764957872164) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 1044946171204288520) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 109961363521552) (lf 270363) (lf 270363)) (node (lf 127557845983428) (lf 927843784262795322) (lf 127557845983428) (lf 127557845983428)) (node (lf 15906726091) (lf 882803389875388466) (lf 15906726091) (lf 15906726091)) (node (lf 3277117) (lf 8117513225325939146764) (lf 3277117) (lf 3277117))) (node (node (lf 1400875) (lf 113256140750864) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 119860458422362) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147479) (lf 1062972120894373958) (lf 8121147479) (lf 8121147479)) (node (lf 3285391) (lf 1062964968028782628) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 1098997064119549988) (lf 286725)) (node (lf 10994736881380117200906) (lf 1117010363385823248) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 981902380672499858) (lf 138552156323936) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 1004418179181199434) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476787339) (lf 89620398997528) (lf 9002902918560800620594) (lf 11476787339)) (node (lf 135801968418983) (lf 1116976278525444120) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439131) (lf 120952655151112) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 1062926485121237000) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282175639) (lf 117658683621440) (lf 8707854098070271393852) (lf 12282175639)) (node (lf 1564735) (lf 117654187327534) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 122608834625572) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 1044950569250865160) (lf 3252619) (lf 3252619))) (node (node (lf 221199) (lf 83569326358544) (lf 221199) (lf 221199)) (node (lf 12175328513094792527882) (lf 102262098362426) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846250155) (lf 1004421476105519154) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 8560262104693537964044) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597575) (lf 3408255) (lf 7305757421183091310630) (lf 1597575)) (node (lf 61026049810471) (lf 83567179055128) (lf 61026049810471) (lf 61026049810471)) (node (lf 1531287651155116100) (lf 9298276019115222040654) (lf 1531287651155116100) (lf 1531287651155116100)) (node (lf 113643749955258445950943320) (lf 972892974609006674) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 112710479093899) (lf 981874339434151964) (lf 9002857885863061717048) (lf 112710479093899)) (node (lf 1515703) (lf 9150422815860589019164) (lf 1515703) (lf 1515703)) (node (lf 68725718605853) (lf 860280996711710732) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 828753594659684360) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 84628054252200188107210760) (lf 136352865214584) (lf 8560235113882099269700) (lf 84628054252200188107210760)) (node (lf 614467) (lf 109963377115190) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 129755190755364) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408153) (lf 909804095509135372) (lf 3408153) (lf 3408153))) (node (node (lf 1826967) (lf 100059182383120) (lf 1826967) (lf 1826967)) (node (lf 8634058123378647646346) (lf 113257214492736) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980484301) (lf 882810542942093372) (lf 16980484301) (lf 16980484301)) (node (lf 3244363) (lf 846770192460890148) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1613957) (lf 10939121680) (lf 6936804527508742930474) (lf 1613957)) (node (lf 12282388627) (lf 112160387104792) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 115461539487826) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136904835801273) (lf 1044953867785855064) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1140957193) (lf 100066497396790) (lf 8117540271112959230008) (lf 1140957193)) (node (lf 67623924883483) (lf 1135019266753396764) (lf 67623924883483) (lf 67623924883483)) (node (lf 1826911) (lf 945860934504169484) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 1098976173398310920) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 981902377450422358) (lf 9003002008747719229510) (lf 14698127515)) (node (lf 1026932878448541828) (lf 112162400632886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16577781927) (lf 990896932522786854) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 9002812825677532119052) (lf 3162407) (lf 3162407))) (node (node (lf 10805805208) (lf 102258876825616) (lf 10805805208) (lf 10805805208)) (node (lf 8707854107422429315212) (lf 963883583377424462) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852679219) (lf 1004418178778546244) (lf 7852679219) (lf 7852679219)) (node (lf 3342681) (lf 972878680487821348) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9739988966106397196292) (lf 13087014928) (lf 8117540263416377835562) (lf 9739988966106397196292)) (node (lf 2007229) (lf 112160387366936) (lf 2007229) (lf 2007229)) (node (lf 136903762043033) (lf 105015977410568) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980598971) (lf 1062977062656868447) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253523) (lf 927843788759089210) (lf 9002893916859104002108) (lf 1253523)) (node (lf 68723570860061) (lf 100063074762798) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 1098955282677751820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 1044938474622779400) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164998020239958028) (lf 136350381572192) (lf 9003056061838852423768) (lf 10478164998020239958028)) (node (lf 8486466154191170060422) (lf 102262098100282) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1117020816129425608) (lf 1004423674591936554) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277107) (lf 7969876222341210996748) (lf 3277107) (lf 3277107))) (node (node (lf 56628540203047) (lf 13422690320) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510206993) (lf 1135043458961997944) (lf 6510206993) (lf 6510206993)) (node (lf 8389566565) (lf 909835982755938374) (lf 8389566565) (lf 8389566565)) (node (lf 3178857) (lf 990899676335603748) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548871) (lf 3506553) (lf 1062977062656868388) (lf 548871)) (node (lf 1053944578863022218) (lf 136347495694352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241853523) (lf 8043744299713359953998) (lf 6241853523) (lf 6241853523)) (node (lf 16712130743) (lf 990902975072010314) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624500363) (lf 1116999920173121560) (lf 9002983983354093436978) (lf 13624500363)) (node (lf 9076653869361651925142) (lf 85768349794332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 127558314950664) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245805) (lf 97859890610184) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159239) (lf 10939662400) (lf 9003074060844199149628) (lf 12282159239)) (node (lf 516143) (lf 7516979246) (lf 516143) (lf 516143)) (node (lf 7852630117) (lf 115461539381284) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 1098997064119549960) (lf 3350935) (lf 3350935))) (node (node (lf 86441664369572614215221262) (lf 85764994203664) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509478091) (lf 13691846720) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930667) (lf 1062972119552196658) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195205) (lf 8707854071681992327180) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3539327) (lf 8117414160427787976742) (lf 1335443)) (node (lf 11142328850567594852366) (lf 6863008534118911098904) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 103367511432038939215151126) (lf 117655261151318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 1044950569250971730) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 13758603405) (lf 89620667564060) (lf 8560172056890246201400) (lf 13758603405)) (node (lf 16711622839) (lf 85768349941788) (lf 16711622839) (lf 16711622839)) (node (lf 8389369885) (lf 860288693293219852) (lf 8389369885) (lf 8389369885)) (node (lf 9445872510601273245884) (lf 828755793682972680) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 119309428072601) (lf 13691543648) (lf 8560262135479863541828) (lf 119309428072601)) (node (lf 1663171) (lf 981884780365217846) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 134148203995172) (lf 7047274535) (lf 7047274535)) (node (lf 3391773) (lf 1062926485121433612) (lf 3391773) (lf 3391773))) (node (node (lf 1318945) (lf 117653515911184) (lf 1318945) (lf 1318945)) (node (lf 112713566560397) (lf 1117010363385823296) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 972882535489667132) (lf 7449731119) (lf 7449731119)) (node (lf 3244369) (lf 990885382684229668) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2617319431) (lf 107214866432016) (lf 7231970447087142141994) (lf 2617319431)) (node (lf 16308920467) (lf 83569326686232) (lf 16308920467) (lf 16308920467)) (node (lf 8120901719) (lf 105012755791880) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 1062972122102333528) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5570256915) (lf 981891933365026870) (lf 8560280143281303289912) (lf 5570256915)) (node (lf 103916399648923) (lf 963856088607408156) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 972854491702034444) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 909828284765110280) (lf 2056439) (lf 2056439))) (node (node (lf 14698111115) (lf 117658683834454) (lf 8707836091368343273546) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 927841585239539766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 1062954526560845862) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 7969822179145682452492) (lf 3162411) (lf 3162411))) (node (node (lf 352291) (lf 102262098051088) (lf 352291) (lf 352291)) (node (lf 7449731147) (lf 117661166731350) (lf 7449731147) (lf 7449731147)) (node (lf 16846332147) (lf 990899676537126980) (lf 16846332147) (lf 16846332147)) (node (lf 3277149) (lf 1098979471933243428) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1188963496839159814) (lf 136352529055760) (lf 8707908131370195288106) (lf 1188963496839159814)) (node (lf 31339772796951) (lf 8043708241229526974488) (lf 31339772796951) (lf 31339772796951)) (node (lf 136354006220952) (lf 108864469516296) (lf 136354006220952) (lf 136354006220952)) (node (lf 16846250171) (lf 1099005867393450088) (lf 16846250171) (lf 16846250171))) (node (node (lf 1253509) (lf 981886984287633466) (lf 8560181066288524214332) (lf 1253509)) (node (lf 1423205656064114716) (lf 1135009369000722478) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1876163) (lf 105014769303588) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 945863679390810120) (lf 8658034785) (lf 8658034785))) (node (node (lf 12684894365) (lf 136352529055856) (lf 9003074085033454960744) (lf 12684894365)) (node (lf 128107668906183) (lf 109963645943866) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315742795) (lf 1062954526829281322) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 9002893890470824935436) (lf 3506487) (lf 3506487))) (node (node (lf 15503646887) (lf 117661435084816) (lf 15503646887) (lf 15503646887)) (node (lf 184724396556304) (lf 113263388786766) (lf 184724396556304) (lf 184724396556304)) (node (lf 16980549875) (lf 1004421477447696454) (lf 16980549875) (lf 16980549875)) (node (lf 3342697) (lf 972886377069330468) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 7231889380094826070054) (lf 1106053)) (node (lf 12684976269) (lf 1135043453861691408) (lf 12684976269) (lf 12684976269)) (node (lf 7852499027) (lf 981897974907617358) (lf 7852499027) (lf 7852499027)) (node (lf 16577781943) (lf 1044957722653294666) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944059559941) (lf 837759151358033948) (lf 9003074055346641010738) (lf 15944059559941)) (node (lf 35737953558553) (lf 900819991501651996) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 134153237331976) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 108856349065224) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1253401) (lf 13691846851) (lf 8707755023276515573828) (lf 1253401)) (node (lf 11806208975238779568160) (lf 138546787516462) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 118753631862820) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 1062977062656868360) (lf 3293449) (lf 3293449))) (node (node (lf 1564833) (lf 112160655245328) (lf 1564833) (lf 1564833)) (node (lf 129206375243915) (lf 138551887888448) (lf 129206375243915) (lf 129206375243915)) (node (lf 1639378441600868458) (lf 1004411580903374904) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162439) (lf 9003074034455920082956) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 13691805731) (lf 7748515307749944885286) (lf 872488965)) (node (lf 32439284424723) (lf 8043600154838469885976) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748119) (lf 1117012562409160794) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456473) (lf 1098993765584617535) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3154239499) (lf 10939531310) (lf 8560181064089500958776) (lf 3154239499)) (node (lf 16711622809) (lf 109961632546844) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 882782499154460684) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 990885382684229640) (lf 1007735) (lf 1007735))) (node (node (lf 3959660571) (lf 13691805808) (lf 9003002007648207601732) (lf 3959660571)) (node (lf 125907840344261) (lf 1135007169977516086) (lf 125907840344261) (lf 125907840344261)) (node (lf 6912794663) (lf 860290894061338662) (lf 6912794663) (lf 6912794663)) (node (lf 3440927) (lf 8560036924712169029644) (lf 3440927) (lf 3440927))) (node (node (lf 6509830173) (lf 138546786975760) (lf 6509830173) (lf 6509830173)) (node (lf 130306960629957) (lf 138546787385408) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 891820491177246788) (lf 62129856946281) (lf 62129856946281)) (node (lf 3277139) (lf 972875381952888868) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 13691543568) (lf 8560136020396645777450) (lf 11208351879)) (node (lf 1515699) (lf 112163609051160) (lf 1515699) (lf 1515699)) (node (lf 66526426882073) (lf 6375637000) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615675) (lf 1044956072647655516) (lf 8389615675) (lf 8389615675))) (node (node (lf 1466515) (lf 107214598438966) (lf 9003074058645175894072) (lf 1466515)) (node (lf 7010609527555859234970) (lf 85769423945756) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6510321753) (lf 1044912086343737356) (lf 6510321753) (lf 6510321753)) (node (lf 2023663) (lf 1044936275599491080) (lf 2023663) (lf 2023663))) (node (node (lf 33537051025421) (lf 1135024766928781398) (lf 9003074068540780544074) (lf 33537051025421)) (node (lf 113812943986823) (lf 100063075106870) (lf 113812943986823) (lf 113812943986823)) (node (lf 1621361844068098148) (lf 860285396771553322) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408175) (lf 7231970430594467725324) (lf 3408175) (lf 3408175))) (node (node (lf 1466531) (lf 113254932676624) (lf 1466531) (lf 1466531)) (node (lf 131405532717199) (lf 119860190117978) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 1044957722250641476) (lf 16577880243) (lf 16577880243)) (node (lf 3440993) (lf 945859281344233508) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2885787659) (lf 837759151089598488) (lf 7231970451485188653106) (lf 2885787659)) (node (lf 30239992635415) (lf 9298086838244058185752) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 111057050353672) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084845) (lf 76968229961736) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3691192343) (lf 102265521045562) (lf 7969939299124273365052) (lf 3691192343)) (node (lf 16980091067) (lf 136347495432238) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 105015708942372) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 1062957271447273480) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832607389) (lf 819738698689216528) (lf 14832607389) (lf 14832607389)) (node (lf 127556839325892) (lf 112162669199418) (lf 127556839325892) (lf 127556839325892)) (node (lf 7181262891) (lf 1099000916034355242) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 7748542315054057996300) (lf 3359035) (lf 3359035))) (node (node (lf 1908903) (lf 138552156323856) (lf 1908903) (lf 1908903)) (node (lf 7718232147) (lf 117661435166806) (lf 7718232147) (lf 7718232147)) (node (lf 16980549861) (lf 1044957722384859206) (lf 16980549861) (lf 16980549861)) (node (lf 3260781) (lf 1098989367538040868) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 6936804525309719674918) (lf 1597573)) (node (lf 1941645) (lf 900805697581842456) (lf 1941645) (lf 1941645)) (node (lf 7852466245) (lf 1117005965339394126) (lf 7852466245) (lf 7852466245)) (node (lf 66528306077785) (lf 1098989367538040895) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1206980094371930122) (lf 112163273539612) (lf 7969840217733447778360) (lf 1206980094371930122)) (node (lf 1405158271937331224) (lf 900822190524940316) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725987057755) (lf 76972189581324) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 120952453365768) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48932092846089) (lf 119860190797914) (lf 8117477227315245695044) (lf 48932092846089)) (node (lf 11806492703664705568800) (lf 837769592691966006) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 122610311200804) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 801717702841630732) (lf 3244301) (lf 3244301))) (node (node (lf 1564827) (lf 85768349646864) (lf 1564827) (lf 1564827)) (node (lf 129207314768011) (lf 13691125824) (lf 129207314768011) (lf 129207314768011)) (node (lf 16980484331) (lf 1004421476508172344) (lf 16980484331) (lf 16980484331)) (node (lf 3293511) (lf 972868784883023908) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 89620398407696) (lf 7969885243834116915238) (lf 4630618117)) (node (lf 11289920813158002606098) (lf 900822190256504856) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 118211661586583) (lf 138546787516512) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641238745) (lf 990910678095855704) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 13892706439) (lf 13087146030) (lf 8707773031077955321912) (lf 13892706439)) (node (lf 33539064487963) (lf 981896879422521372) (lf 33539064487963) (lf 33539064487963)) (node (lf 138553297944732) (lf 1004411577950584844) (lf 138553297944732) (lf 138553297944732)) (node (lf 974943) (lf 882803388063301640) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 113260637192270) (lf 7748542346939895201862) (lf 6107389979)) (node (lf 1026932878649893058) (lf 109963377508406) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15638257831) (lf 909832139229970470) (lf 15638257831) (lf 15638257831)) (node (lf 3227941) (lf 6936777489418304241676) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 112162400288784) (lf 4362346513) (lf 4362346513)) (node (lf 1062970472097464516) (lf 13691846752) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8657969261) (lf 909834883244310596) (lf 8657969261) (lf 8657969261)) (node (lf 3490133) (lf 882806686598234148) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13356032135) (lf 117660831105040) (lf 8707746001783609655338) (lf 13356032135)) (node (lf 2007219) (lf 1117002668952191000) (lf 2007219) (lf 2007219)) (node (lf 66526963769369) (lf 105014769303560) (lf 66526963769369) (lf 66526963769369)) (node (lf 8255135803) (lf 1062972122370768988) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 109963646361658) (lf 7969876248729490063420) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 9298275991627431346204) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942181) (lf 1062954524816015372) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 909830483788398600) (lf 1958079) (lf 1958079))) (node (node (lf 10478164982626875817996) (lf 1135026963804553306) (lf 9003056058540317540434) (lf 10478164982626875817996)) (node (lf 118211393151111) (lf 109963645550650) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899593) (lf 891817740988891178) (lf 136904835899593) (lf 136904835899593)) (node (lf 3522863) (lf 9002857861673805905932) (lf 3522863) (lf 3522863))) (node (node (lf 1315106069256880132) (lf 138546787123216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1071978770998050958) (lf 136352864600160) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 1098986074036666436) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3162467) (lf 1062952873400696868) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597722763) (lf 112161126023192) (lf 7969876243231931924530) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 9298122867041077215256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825608357357961242) (lf 118760074313736) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 882782497342062600) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659591) (lf 1135009369000796218) (lf 8560262131081817030716) (lf 5838659591)) (node (lf 1548445) (lf 13691125806) (lf 1548445) (lf 1548445)) (node (lf 1990851) (lf 107758515421220) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 1062960569982205960) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 112160386777104) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 927843785336537146) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1004410480989077554) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 8560235083095773691916) (lf 3350935) (lf 3350935))) (node (node (lf 32438747488267) (lf 1117005965339246608) (lf 32438747488267) (lf 32438747488267)) (node (lf 120410953375891) (lf 119860458553434) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147447) (lf 1098987168514752575) (lf 8121147447) (lf 8121147447)) (node (lf 3375473) (lf 1098993765584617508) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p34411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1102221c4d3088512662688498892b134424a449389a2124a24bc4d1092d461e1979186a50b0cb4942528185624a0293ac46524e9494e1989252a383134c8e047a386261e8a944c04723354a1e09287d70e532034394476d901a1db229fc5470a7e19228d3c523234d4a1602f854906d14a0e0eb86670cc20952940c3130c1e041c147527f89921bdc26c527da40a49ca93dc2e324ed49e633284b70d5110261988408a4ef12ac92e52758212497a939c1b505c61f0609b816082ff1bbc266926f07ea1f243e5882510361f4c3e0922b02fe10ba938c6ef08b212ac93081b70fba0584399c78b0e6549760e1925ca4df04fc32f83f508fd49b633382d8a4d7134c235526988ba11642278a78a4cf0c4c083828aa4cb1324377922b0c4e498e3eb880b901a202a930c4c9036e12ac26c44098bba102292fc4d30c2a0d64223440981c6102292ec4c90dee13648e8831ca4b70cbc2c48502a38701148e142db86220b6a1a3c3ab068d45d653e917507ea30c292cc0d90815495e92b8415081e3f9292bcff908363f8a92ac4d308dd494e26884d3080949462a385430dc108fe0e8823ea49f0cc406c8408a49b199c16d524b86621022924c52d00a2154c03692478fda1c5e3e88716a23344641e69120a48b02d4118470f8a6a172413c84e703d61c3c3f242dd86220b72921c3110cce0b72920c14502f548fe2858552a47b073c03b8202a477073c03b8206a473115c22a8bdea46f1b3c362864ea46b1b9c3435233821211123a9c3270aee1d4c91752318622173c2e982d8a45f073c03e82068f271f443c941918322066c0984f059e0a3c5420c8ef2a45b13cc27a8672a457116426c52298b5a0c3c05a822ea44f1bac18d46af815e029435780570065489619185110669488e06389f0a44300e40ee521f80ee47a290ec50f0cfa166290dc5130ae2073c03b91e1040a46b439d52198cc61be43705217865a135426983688ec3204c3b05215a42a145c289913ca42b3fac2878feca427140c2f585a8881b038c2064281861a0a02908c03b066a01a4907c7030f1d473e18491cea41b00ec19a425180660414128828ea41702141d1520987d60f944f652078f021d564128754a40b1f54397c81b0e5d480e08481308cc7198c3308502a40316042da51fd8b0a0e941d0802b0cd2140a8f8c085074d478e18286aca3a31e1c3ecc7db0fb1473e0e1831ea39b197c09f82ca926b134418886710dc11fd627391e30b31077e28681de8fd314dc02a83508e270774386c06b0e0f1cf4381c8150e251946381865121921d0c38687930a3e42ac1918fc70082473a381c6512192147c85591cd1f8d194676987e90e0642f43288523219614147e381dd0e7e1c1c3fa856f126a3b4c7e387e90a0a194429190cb03ba1cfc383871f0e0642f48e890cd0cfa427c8f8821b1e9d47c603c91e6926b16f42c946519da63f1c3f4850503ba3b4c85587e90e0642f419385050e861c343c983348c9b1944363864c8fd300e47e34703a3a243342828703064642ac2918fc7219647f42de89348e0714148f890ab0a463f1c86581dd0b7a141439e873f0e061c1c3f487f523ff15442708594a3fb0eac863867b0b7a47ee0ee91f98b2e47de8eb873ea3e347c48e751f5a2ee16428f9c04302ea02c28f8c5050f261c343a181dd1f8d47be0ee91ed8e7e1c1c38f91e8a3d719ec2cc51e9806e479e063809ca3cb087c7a751e38fe2204c3ef41db8396076a8f0c1cb007a07828efc56f0b2947762b88594a3b70cd42cc91d98f22475e40387f4a3ab16f42a851d1a3a23f1c29290ab239b01048e651d38e8607728e8c7430e1a1e4c7e385252156010419191cf8a0a0cd28e6c50503b91e8e30c8113051d1bfe3d186ff23971cec0ee51c98f46204c3c651c78b7a16528e2c4ff09da470e1dc8346a38318640898444a37f1e8c409871aa37b18cc31d86e0a37701141a151b9824e18bc8dbc72b0fb6203a31bc6650929166e31b86430dc1165e2cd84dd0b2d46d62b78598a347047c311898a868b0cac1b88344a33f19bc16c517789c215423a6c0d501a606b21a0c32b06811abe0b4816d014a06b4069874c8d5b1ab436286ae8e9b074c058803302d205b48bb40098012000c8d143df89aa0f7a387c70f0e991d2e3a5879f8fa21e7a3a7d19f0e9d46ce40987a2a3630cac1a347978dfe1e5a8d7c79710261f9a8cdc32b233546b6409874ea0b31e643d24007800e000c2b882048f6f15c42b790588e131c243db51ab801200048d4c52d069d469e1db8346a34b1c0c3f447678e121d9a3ccc7030f31468e2b783868f530cac1a247498e9220543b14753870e1ea43a951a18b321e8c8cfc8130fe1467640a8748a33714941a347a98e1a1ea28cccfbf04c23f423a3c8130e8d1d463b288070ea1465e2978552a32b04340888032820b043c0858032820704140818032a32719940a38494a32313441c683de863b0c2418e518f810e083a53ec45b08b2113453e518da31a103c20d90a8a31b42ac20a90c0a317064c0cd817aa31329ac602845517f5461e0a18147074d46160ca819d02f5460e2108415218907760e581dca3030fd4495517f8d9a1b140a282daa2fb428c2de90a4a2f72efc1f589e0a2f3015c8bbc05b035945d68ba8459089e30a28bacc37089a30b28b9c045075e0d1a8b8c1c30635) (ReplayFast.packedGroup 6 0x4d3e01c8517269b01b49a5c70703b94d262a68376a68f05443388494a61f1ba498742cb826e195c16542fb85f6490a9a2c60702020a0a9a1c1050066091c147534184960b6a99fc29b267b03dc2ff8282a1ab4cf486a862322dd4cf630f862521ad48e652d9239179d4cee22c8a5ea673044c2244127837a049a99bd33717a6117c52c533788a6115452f53358bfa18aa999c45f2311037607080dd03592d1607b80f916894cc632a84a324694cbe0a282dca65b051c1c98496a65712a4509c45b24b927fe4ff8c3d14260f9c61149ff93fe0fac1f48c1e93ff283c1f289fea653050c94cc0bd25314c2e080930aa64f0fac5ef5325859a1de63bc8782a5bb0bf496e52658386499295fc4b3257d4c8e0579322a63f4c7c4fa5323860a169c25c82230d5a0f1412f808f0b12083c990c14524994c7e60283eb18114c760df92290dea1d5498dc781063d4c6602781ea8ef71dec0b053178d9e184c30c924f09294c56085828aa48302bc17c9240a627044c22353118212111a987c4d9241a1a1a986c331065e124a985c60705014c261ca814f092d4c161c69304a60f040430391a8a60b1b143649303892e4c060ce83de970b195c32a8b84a5ff1ccc0b1477b8e621dea97ec10922e14bee09c847ea5f3067424b52f7a34a139a97ac09d0e461e52979d1a50f1d4bc636a86aaa5df01148d352ed8cde082c16e52eba41a1362974c7290f0a0c7a950c66525414b9e1ab83dca5cb054416d52e3863a058c970c7310f0d05060a0814300654b7e2e8924ea5bb051492152db8d8e1b3c35552d98e461fea96bc20f04454b5630886e0a5a7175c37052d18b5e08ba967c553259b469439e52cb8b0e083a964c66f05b94b1e37e91caa54f0ba495352c583fa48a2961c5250f514b06375831d0d1203ae402878281cb03ac0728032a57f199495ec14725414aee8d287f2a57301141a052b78e8a1e5295ac10505214ace3388498a563041c14752af86fe0f12956c04301611cce3998820a557041c14852a98a460cfa953c6eb06394a960a38496a54715241b344818272129c32a8480a5430e3424b529f8a264a76946929ba3ee166294cc39101214a5e1c6929582a219c424b529386a60f72948c1b524df1bd418e52658dee0c72401c789100549163958786a45704e432a83f508fd489e2d78230a42720144115211834604c2906c8050fa947f619a87930e6d47ae1e483c3071a12fa8edc7e10fa546a60c787e4a2eb0db4223517186a6111a357c0430d5d09461898250905f1484909482d8646476a0bfc5fd02fd20ae22c9264905349a48ba470f839a1c3a412c3232421206e01c871290331bbc91548158a1e47aa409c4cb24dd1d4e03e8752868f0cbc1a3480d861e4912403c309244d2006191920c8fb70c948d447d18a2e07720efc1cb03bd1f3619791fc8477074411d41d98396076218fc309063d08be187822e840f073c1034205839e08121c5c32707150d2e192834a86a30c941a84283861a0a0a0f5c1cd03d507a60e681e884630c3c118422b861e08aa1c3c327070d09fe186827e84670c3c119422d861e08b2101c1cf0405090e0e8824284830744120423d83a208f23c5c30922e10c6e184831a86330c2418c431786120c5a19ac32306690d36192834c869f0c941a743fb86520fea23ec4cb08f91206265848088f7132c23d47898f161e223afc78b0ebd063e3ed818e8f7f1f6c3df47318fb61cc23bfc7db0f991cae3ed872a8e8b1dfc3a247238efe1c8a38cc77f0e311da63bf8768802b1f4400a47b38fa21eca390c7d10e411d6e400875a8f7b20343de47c3901a1f0a402c81b10311f2e40d87ca8f77206c3dd477990361de23f0c8250fc11c2e412870a8f9320943e44777904a1dda3b5c8250ed51ff63fe88048f9f1ff43e747c58ffa1f123bec7fd0ef91dce3fe87728f5f201c3d747a7900e1e9a38fc8070e3d1eb640a87ac8ee320543b847df90261f7a37ec8130df91b0e41586c2904f20bc3614823904e1b0a3f2c82d0d851f8e41486c28fc3208c36144e78fc2139a3efc7df09cd1ce63f284e68e6f1f8c273418f8e72063a39ac737031d1c2e39a818e802b1c2c00a47058e0a0052380c70100291bf637e801483c3072c28781e0a51f011c8d842c986160b22165c30b05950b3618582cc88ff132c23f442f899a10ba218c4cd08610e16193838487130c9c1c44383864e0e0a26cc4c909b1469e19591a6a4ff070c93f526d862249b231bc4d10c6d470e19591c2a467134c919525b83aa496a926c311249949661989258a39f1bdc8e7522f8aee48ba905c32f241510362ee840ca3e30cbc8f8528d8a2647828e6c30b23991fa619287e8a38b01148e251bb865646ea945c51f0689467e188919ea32712dc8c943e389aa0f8a8b9c32f22e50d0e195834289231344248433f86560cfa1d4c32f07510e8e19783a287430cbc1d043dd89aa0f721edc4d507b50f8626a83e0851b0c4c146429186260a42149c31305251016198840485bf0c4416f42d986220b6216bc31105ad07ce0e981f2a31f07548c744078662101a1b3c32d06cd11262698448888f134c223444589a61112145c31305150a3e189828e84ab075c12a420f83aa083a1b4c32d06d10d96196836486c30cb41b04363865a0d8a1d2c32f07490e9e19783a688170cc4205444189a6)) (q (ReplayFast.packedGroup 6 0x4fec6e983ad1c260f3403c8386a7f746ac01c8334a3db4ebc66c8c8b27f6384c03c91ed2356144c91053fba75e46ac66c8513191600e46ab8d6903ba01dc8f653f98e4247a29f8c5710ade35a46ab8e12a3574fc49fd5059857a4df2004c3cd001241648d553f1a8064fc400093af18c2316c69b83110dbe06a46908d0327a633f49fc83af19de0f8468482170b7a0f340578cfb16fe2e9c1718acca8074fc463093fb27a6502a9fdd3f1193a00dc62a53f198c24fc49fd9403281733f41dd8d26a8074fec9f893af18c2316c69b8d211a0633f41d79402a813329c6ab8cc0a80b14b42a853fba7f6349c9d78d2118b634dc681940519de501e2b89400a80b4ebc6908c5b1a6e340c6ab94039a1215bca00c5070a5a16f42a892bb0b294fee9fd821519dd4ffe1e687daa7fb313c0288cbaa7f74fc49d78c6118b634dc6908d0319fa32741d680771a120f342bb83870f4a1e643ed805118a94fe61d783bb1a12349c2b783cd00fa1f6c9fbd059070d4fd600b87a8a7e70f343a953f1a75e34842858c5b1a6e0cd43c791a50f2a1c643c687971a0631546c0c0510a5a36029f7c5d124950d1628e8344a7db1a048fb4c6198b607dc63053d380824f4a9f5cb2705362e529f4c4fb041d4f9e31f8566a7ab01dc03c8d591aae36f29dec03b0f2a1e3c38c91a500da0a6c91f4c6198c24ef49e7d3cf0a1a142c67e53cf9ba6146469053bd98c2316c9e793d51ba601049de53e5843a09a29f1c4f30b514f869ec8268a7b70f341a753d598b631849e793d5276b4ed43f753d598b631849e78d3727b636dc296855118d200e462d8c61279e076c3a187170e761e5c69b8db70a5a4f529efc0d10df94f2e29093caa7bb00e463453db98b631849d593cea7b30c4418993d781ae09529eac05100d60fa41a753d1a36e04929e7ccfd27a21e5c3c693cea7a333f469093d127a634dc681852d279e1e5438c8c5500a236029e9c03b18a94f463f68793279f200462a53cd82ea03ca9e5c5f909f616a29e4c5210d3e17e29e2c041278a07729e3c05100d94f1639e91a526cd4f0e6c681dca77b4ef464553c18106083a9dec1dd23131d0c3c988009c7301dc04e4e01a7661ce26c8c4f303e5363601d87430f2648926c5c1dd0e761d0c39e87970e2e46946c0c7db00d635be1f485509ac300e439d81de9aaf0c4469fc589011e083a630cc5b1a6e0c44189928f09d2141427584ed0a3e149429181f300920084011820f04aa318469f8e011cd636446968e711aea0c9429681d1007215c40ee873b0f2e1f7c1a885cb0852492c71c4d3f86220c4c12a820f1ac236046798d8b1aae3634192852d039600e42b881dd0e761e5c3ef83510b8a34fa6b0c311041e1b7c0d493bd1ac234847328d69007215c41f081dd074a1cec70991b3079a01f41c34d61864a171c0e88311041e14b49e087970fbe46243ed8d6f079615bc1d28d60a7831cec3f38551277e16f469353bf8072077a8c4c52d064a46229dec311041e37d46818df91abe16f401c857103be4cce39f91d70b2946263cb87df0fb615dc2b883cb074a3862630cc97192231bc6458c5518be31842b883250a5a072c2e387df0e76076a532d18917ee4ccc53253af83ee316a9b8c577070d4b3e5358d839b062d2a8c4c4292312114c22b8a669b070a5c14d8ba09aa7005c8d84d4f8a1a4b3c0ef4d4b92ee0a644bd4d478a2e39aa69fc4292496360a69cc0150e8534de1898d338a92017c0f94ceb804207ca651c57d23e1316e9d78d3918b6011c8d893af1a72316c9448d530daa1b3428f85231a96353c35285bd1a6e302a62dcceb18b64ebc69c8d531a8e34cc6a783bb075a328c69f8079277a1d0c39080a102b64dc29dec1d919d534ce9d78d3919d634cc65183af1a7e34dc8fbc51303ba47dc8da4d379aa6351c33d8d369a6734cc67585131aa6351c946873f23ae166440a8d378d0234da9ddc02101614ece3a281dc9aa733ac9d993ad1a7134de69b82671aa54ece02391a71a9e4ecc9d08d4b0b7a34cc947850519d64ee62ca93b78ff64ed63a281daa76733ac9d78d39008e469c1d583b91a9e34fc65185131a6600f4946807927631cec3a1873f23661c848eb8387013a0fa42ca53af99d64eb628c93ab80824ea60ee93a78e861e4c19a53a5a5c205829d1c11f00d94e8628f928ea73f01e49cec7430e4202829cdc52d06954e6624191f0a72f031c035539580f247a29c9c1dd0e7e475c8e353918a4a470a3b7c76f0e560492570c7410ffa17a2513cae10536289a9c7c3bb23610cfe1b8833ea71b17442fc538b86220c4c9c4c0e30bba09529c3c57d0b514e1628f9383808a46c29bcc7310eb94a2e023928a9a6715c49bc8d32a703475c2c9537f83b24dd404e434387760d0a9bec003000a081c3a8824096672ee414d8b32a6f701dc0505379862215a42b7820f011e34fa9bbc2bd0ae248ea9bac71f0e7d4dce2de8556a6e3087469b454f8b2a13842a7536f8a5a01441a8536d83f64dae0d2819726d20dc409853698a3e4d729b3c52d247d4d96219924ea6c710cc1b793618a7a0d9a9afc1a5032e04c262dc03918b54d7602387a8a6b7174492c53598616195c3f053578ed61e024f1d35713c62f2c1f489e493c70fac1f289e2a6af279c5e683e717b94d562008448a5a7176c96953538cae1a229a8c19b0931) (q (ReplayFast.packedGroup 6 0xe8c1d0801909d646c2a32d4491cde1064718546389a613442065459851e0a4412492d183de140a615c0bb25a129ee26984d518565162536c4d309aa29b453c83e514f5518636986cb251e05dc94485230d4d517e26989ef09a61354a2f83e717d1517e2698bf680d301a404d945d8e3e1c52a2dc09d0e3e1c12a2cc4d309aa304461783e9140530ae615945387ca0fac4fc4c2b89a6135460983e71409303e26984d109aa30a461583e5181d03ae0758686a89f4d2c03853b3a76633442088ccb2893134c2689454a767513c66e850b28a6495430e94490fde4ecc6505453a8a63282a2bc5d124a5514e0ee87430e2e514aa2ac0d9080d1036198840ca8a3514465f545389a6135408b8c53278e01b465f804f28a34a14652544f80823282a26c4d109aa512e2be83a0a893142c26984d526ce32fc94291971949511e338815105b9511617482e714794a8e02f92a2a4c7132425485e31032498c315524d85ee4932a21c2ad052151069798550a87f01540f453b183ba01e42b793b0a87b14f41b251d38e42474aa1dc665092150e62be83a4a86f16241d354358a0e330496681dca8670ad42395431818e028a067c079013901d619480cf00ea1bf2a17c73f0e7a475c8d285050b7a165c2f18556a85b12ec0a384c4a857051c24c47138e26002c8f4542988e6183423654278de246a2a12c56f238d508e297804f03d1508603c856f070d507e0aa84c2a83b14b4028834e98b714b462d541b8a5e4c62a0cc52d0aa5505e36786c7282317dc35353398c324ce28d0c0790ade46841c3540d807a00e473f537d8412053416b4cc781a20904a0681dc89bf331c26f81db0e7646b43b09410998f08f49be87670e820762659ccab198e099c659540fa33a1cf2663c265008214640ee873b235a1d84a07940923661d1c37f8caf04da506411f84e509c6170c2e581eb198e002ca0b54198dfe004400680d103d6331c27085d1282f496423a8388a81f1bfc15e940f282150562e8941389064962a08c23d047613940088206a81f09941368caea81b1d8439d52e3836a4b8aa05c519280701040ee53ff84da0a8a9fec01104814f363a187932733146402083349a371e244084765a35633f464e876519ee099469680430832107c2108d0f1a2a346c06c812d279937961d9939898cf09043b48738966b1bc4592c62b10221e2418f4a998de20c7a3b2cc9d04361d9467986ff04da0c441898cfb042633bc15e8b25152605d468d821f0d02349a3b2c76519e61bfc136829506220c4c10d8cfb04d22a642f98d0f16462cd420a82e31a3605d454e4a9999f633cc188831304d217cc5918a99057a319c67747658c3a087c67986ff04da0a543b28b1d843609a23b2cd271532343c2e580d1082a08fc68d876502ea475c58e826719f62a4c15e8cef1bca4fee27584fb0bf12a4e188831316322c941748a92963b144433a8b1d19de4f6e2b88598963b14446f285690b312a6669386d50d9a067c06c85d108162a6468d84971aae33bc58e93cf84ce1aaa58ec3110626099c67d8681057a2c9254cc5d101b2102c6938311062605d41338cfb153212cc2fc84eb0a3a37946908cef0b7a0af45904a9986220c4c54c8b2905c62c728d5d1ab279e097c69653cfa3564e2c687841919f94f069c584191a1d4ebe3a381e8a35746ac28c8517274f097c6ef51ed89ea13b42b351ab84be4f6427d825b275632d46f28d5903b61cfc8eb8da71bbe087c6ec8571243937e617285e8944b0a6414e8a249bcb0c449e04d619ac21bfa6c5c04f00d935860f181fa9947006c01480b0876b0ed46514c67862215fc9e04c618e8a077a62dc05127b51bfe8d586ff0a1a47b462d81dd0e7a46946608d8b18c2319c1d783bb1ac2324262dcd8b18c2319c1d783bb23da46ac37f850d18b634dc6fc8de50b7a15bc6afc59519774ecc3fd4c6798ce47b48d586ff0a1a077439e91a51976330629691d4997746ac8f686ff0a1a316c0ee87430e421c5c69b8c6f1976329e8f480c7001601aa633cc6723da46ac37f850d18b634dc66f8df9274e3242642c7430e2e4e5a633cd8b18c2316c10a8ca7075a0edc8f691ab0dfe143469b821d03ba1cec3a187970e42319c65d93fd27fe3302633ce3926f6031c642815b18cd329e8f691ab0dfe143462d8d37194e357c62f93a780a21c4e06387129c3301ac92385509ac31bfc8d58c5b1a6e37e46b08e190a5a01441e68797069d362e8f693a718d21bfc62d8d371b6e14b48d5850d00a2362a9d3d1ed23561bfc28681dd23561bfc28693a6a56f4adc0ef51eda356010401e8039189e31a463083bb235600e401e80410dfe318462d8d3718d2313c6378c91075e002463a4df586f61ea237fd3af23563184645803923da4f3c37f8e650776503237fd3af191647b49e786ff1ba64fec3ca8745244246aa37fd3af27e247b49e78c5b1a6e37d464591ab007231841d78e13079a500c6b4807d0dfe0e1aa01c21323d91bfe37f91aaa79f46ac9d78c61279e144c1dd8e64a3db4ebc6458cd923da3994a0184dd2815500e9d791ed1cca46ac645803918c2500c10a8d690aee384c1d6940d9ba6077495b93faa8174ebc62d8d371bea014463084db279e0eb470983cd00f24fdc1a75403a75e47b47328cd92356322c01c81dd275e316c69b8df518c21cec3a191b30f26) (ReplayFast.packedGroup 6 0x39d432485090b8a18846958d250e821ff42f48675082612fc72780ed24a905de0bb84d128d537de29785509adb1c54a3788291bee38f46b6850b1a0138f601f803718d935b638a8df71c7a1e543918e6f28de51246b64e6f89a21a7c25f8155014201e46864e4989a21a7c25d4e3d9bee51bc19a8d009bef51246fb4e31807a31826fbc03d105214349d488290a1a072c6fb946f1b82371c6f78d7f064e172c692873b0fbe15dc10a8d5c9bef51bc414946304be08546b681cb0a1a00f4692873b0e861e4c19a8dc11bc6371c6f78d5d064e17142bb87de9adb340469884191a2533b6297852d17f333b49428d069793070c37b831f23a249fa1fcc6fd07f21f7a4fec04f006e0cd43ca8719272d27ee26884d5079a2f2238ac71509a213545fc8df72892392471e8e0506d635b46f58c7d079a031c4fe849d13f535b638a8bf91bee392471e8e05082e35b2702c6cb09a61b649358e3108d935b61b58e051ada326a71ed4491cde103c20e8e3c9cdf395420b8e289cb704b492a4e49a892381c20b8e229a83134c26a852f0a5a35049428de89bef2fe438a8df7289239242108e3c9c932fe438a84151bef51246f184171b8d37be26984d50a5e14b46aacd3b250a36ea6a2c4d309aa35149428dee97ff134c26a8d55250a38125fcc7151cc651247168df717f251b420c8dd097f35124716882909a6134472f85bd17fe0fd45fc4df79cc6024c6fb83c49c6304b43244df7a89238b47088e311ba2011c29187a90826390c1b58df69c63024c19983c09baf134c26a852f0a5a35366a492851be51c5604988290e2a35341e094571c5a134426a945f07ea2fae5fe8beb07ca2ffa6a6cd4d00f236d46eb850b007e0cd43ca87230142385e26884a509562ff26ebd457012606640d084d11b8e11dc5fe84a90956300455f830502f536d604983c09a9b515c7038e11082a370238ad28928ae024c1e28d4d1bae1c547168db509a6134464480c714120fd45014db59c86069c269819908b6113422c8c89018e260c50382b902611c56a2b8e171c52135c03c809309a6135471883cd1bd64a146a18c7d009e00dc063806b1b6a1c54252871f013538c60cc81a109a2135460b84a509462b2c61086a102f5385e23b840f1c2e031c6414e17812636d62688db5095628226ebce071c1a103c7084d4d81264a241e294571bae381c7088c791a9a031c26983f5093a280a6ebc525008e1ea41b594571bae38b46fbcc891ada37ca6ebc525008e1ea41b5945709aa353423b8c7d1bd6031c1e6849d13f935360498199251206846eb826702f635326ebc4d1095612bc2d38c389b6b06640d084d1133a28240bd84a90d42282a6a6c4d115a22afc25485a715a9349628691e099bb0af49174c8f87625132537c80b0fc5266e2698bcf07ca2f42414c99b1c9239bca2b8e311052103c72d482994de266c7248e6f1a4a375ca2b8e31022e134c26a939119ba519c70b882902aa36d46fb92851a9a323c0278e69806e031ca18945d00d536d621583cd1b6920a626984d1097e17cc4144db589a6135422d8c10933739bc6928dd70a4a515c7188a6f022e134c236836b191e37dc023899b1cb64e441a38cdd1c2e35b606383cd1ad9266e6928dd71cde29bc08b84d308da0dac6fb94831b6a1494a2b8e310da61b2c24d899b271e45cc73486ab1c2e1a041e694649337126c7378c8f290636d4a2b8e3109a606640d084d119ba05ec063815b13360fd44ce548384ce39ba692d3ad1a4952061d9920aa8fb015429b834ea8d34a140fd546589a2135460d8bf308ee0ebc70b538f808a148c9c752ef808a469c9774ac989a213541e68477159139bea328e6f1bad494e3d394209cdf39bc537811709a6512471884170826396c724946f08da4bbc1b58cdd1bee323c0638d6d079a519c70b4d6d89a6134426a89f907ea27ea39ac7c30e69115607c81bd08aa1ba494384d894df494c5378dd70a2235b470b856f14f6512471883f5191e00ec400878d0f2a46cc38c8389001601b2977c6d30d9613441dc84bb097a05e43534a6fa89238c453d83f5289238c49778e6f1ada385c53786cb0db2134426a84131c9204b4324926b06d637dc1e68c1718320fac4fd52efa5de39242928c8f24a6011c3d4836b1bee51a469254718e221c543cb91d7069e136c2cc54698a2600e49a593c6a5df29bc0d38199089609940985253a8d2494c66e8e6928fa39bca408e5b25de51c2a40d47d082e39baa3ed25319ba39a4a3f947d1cb551fe268869f077a12eaa3ece6924a6337420a8dd728f70eec94452539cd2494ca3d8e5b28fa375ca2b84151c6151f6a3d8e5b0a4235b470b84d109aa515c7188477008e1ea42078e4906d6323c6fb80c7079a27eaa3dc69f14de1344a3cc0ed097d494e7348e6f24a6396ca248e3128de51c620c8dd6a8df0edca36c523251d494e7379449082e38c26b6c4d309a235b471884d524a60ea40148406a4a735b471884fb24a535b626884d51ada337490583b3075e51b26b6cd2528de39a4a3a8d6d28e251de3908743251951d626884d528e7023c2c483a8a8e300f471c80c7191d51bea2683ad076251b66eb84151cb5519e1d59466a8d71a8c25f4a838cea12fa537ca7b289238c453784d107ea2a0c5404a6f89a213541fa8a6ea8d351247184a8387ca2a0aa33c4d109aa)))) (q (q (ReplayFast.packedGroup 6 0x515c56484d109aa153463e871518a651ec8e18e6f192a322463c85bd079a11dc60c435186a20fdc285854d00761c544fd8ca12786338a1fbc54d0e2a314a1a8c3510a1615344fd94491c6a344c02081dd1b1a31f21a8c3511592142c269854d13f634ac02081dd278a1d0c30e871708de045c9e38c9486a32b241a8803b008231621a8c50b064a19046398cbf0f2e0d443ef81cb03a2097c67a43518c820fdc2e5835100a2097c6314cbf8f1a0cd2639c50b0ad215bc9358d0d03ba363463c4c5d822e31ca607d39125dd2fe626b85bd079a30723cfc79f0e852b2656484d309aa2fe25e3c4d309aa3552564c54d0e2a306c2868c5d0c82134c26a9449159233b49428d35181e36ec4fd8bc71bf9303e2a687151836512456484d509a6143467692851a6a0ca462e803903961904199947b1cde32fc6fe8de908ee15bc60791d507ee4bda69acbff082e10646f992ef1b7533b62a69449159234f46768bff082610646a28d3b06d63812676c54d28922b2438a8c1b008631743208ced1a7627ec5e38d5099db34f429291c30f5235241b5840f1a8933169fa8362997f36ec6f992892722519c1db8c1b1bd237f40ee80790ade51aa639c61d24a91d8e02185251be91906296852f0a5231cc6a286411bde32b469e81f50ec532b626984d506d60d82320c52d0a5e31cc6a2876328921904564841917fd31ce296852f195a2ffca2b8c73159210446f74cad8a5a14bc2098ca5a8922b22639c52d0a5e1534a2b8ac9081e1c546eb939118351d8e296852f0a9a1d8c6a2871518365124564840f0822104c6eb8def27222ffa633c17509792b2626984d51a864a146f547638ec6097c65647638a5e14b46338c5d195a518c26d85290a9a2ffc310871518362b243b18039022e077465287431aee1c5c9c78c731bde10646f54cad834e1b64147852f0a5a136c2948ac90ec6045c62e803903ba1d0c38b8c731a7a01b4642c04903e531ce90b804900d9317626984d518e64a1462e47638a5a153456484d3190a4954236861d0ec635dc6528041007237bc1b58c72994b136c0ee873d234a4dca642c54d0d96134c36c864908dd319e26984d51b2e4a1469a4c2d8396319c3ef80052395306e26984d528a12b2626984d519d927ee38a94490ec6344c650947b28fe340420a8d1e8c83190472d4767a8d20dda3b1d4490a421c544148763272e2b246428cb9199633540239289075a1ea4662847713f60f343b38cbe95931874a3d8def0a1a154c3f7874503ba00e463649fb89a2135460b85f30952306a3b1c8290a1a4eac56494490a421c5441489fb0ec6011ca37947b19aa1ea4665876786d6103c66847638a1a51246f78dc71a7609946ca825f1afe172c068826d047e1d8c3b3919d0e8207ac00081dc969b00e4027934c93f72b24a248715169a4bcc6e3826513f52d36a248715034e1b6426884d528de4a241d6947b19aa097c6628ca5197e332c13283cd195a0a4c23b8cb104da2d32564d4490e2a4e5c5648ccb28f6371a564c4d509a64a149cb82650e2a06640d084d113f6321465f8cb919aa4a241d68cc504ce0f3423b817b182e12ac56449fb89a20ed4a3d8dc11b2a36ec61683bd1ba211dc1bb89fa985b51ec6dd84d1076a370441484d31c92374423b8c2d1b9a0ddc2354c2d89a61344312842b18594e5e41493938a1a4eaa979d3b319710d0e2918045068549ae26884d5010a0ea2905c0450f5139be26884d5075e482a5e3c80125e647524cdc4d309aa266c5e34e3d86d61ea2642d3b328de32e2630ce1d08ee38d238ac71528ea3184642944d075a38f46788c59289a0eb4414926b0e461e547378d009333267c4cc83e5134149ae0638e38a3f7056c0504c85990a318438a882928ea33c42b88507238e1fe4390921f18b1363e979923e9ac700dc9244c859a5631864148c611ac632126bbc4d309aa14bc2969396990b00f464a93a9190a077a6b9c04f1035358e6b18571007a20a428693929ac71c54a3a8c610126088ca3a803d1ae620a49358d631ace363c28685bd23f6134425384ad1869358ea3a944902ee358c6bb945f075610646ae545f89a212f26c7c03d0a1a134426a8d8ea4d700f428684d109aa05546c7c1dd0e861cfc39091d7014201cc1d48569238d318601e88290a1a31843ca83351b1d318601e8c611051363e268871509aa15f41d48073289a0eb4647803d105214346e891d3007a02840ad821d1b5535b61e6947c9a831d8411e47158e2a35b46c78d410ade49ac41485072892521433a85990ff21c8406780c728bd521638a8d6d1b1e20a4283926b1a8201e426884bf02aa028439187fb284951ae26887430e7e1c84a354d41a4d620a46c785071a1a07746a0882894f710ac53d4d418e7a46946a094838a0e4752a35d1d701421664541c1551505519603c8507284a4b648f4545f8a0e134c63c8c7d00f215bc2de94250fe21fe48d9872128420e2406783e707ea30ba935c03d006e31626c7cd8f1c3939be28583349b1f01e419394491c6a20a473782571a56363c0e5803d1a4a034439d926b0df94ea626984d500a2013c9cbcdfd250a3542935c1f5192a013c6a84e6fa89238d441484d309aa368c737825f1a56363c0e5803d1a4a03442e5873b0dfa1d8411f826d1aa24a146fe8051192939be6d194491c6a20a436586d909a2) (ReplayFast.packedGroup 6 0x33d49a154cb899a532aa83c583041d541628e94c0a9fb13a4a7e5503804a008400b81ed020a01825b3cbbb15620b9c5b3533794b60a745ef5239a66e48e2a80ccf504a11acea5886b2a9ff293c0d88aaea9fb13ac2da4b538bfe2d4aa7dc511254d53ce36f86d10dba1b24a7954f9810201fc0d654f786ee0df42328368a9eb119498854f3a4a207caa78c0e7006553be122924d29db066c14754eb88b62f7aa74c02901e5537e14d94dea9cf18848b154e5853a5392a69d4d30e49539622e8806a9c70cc49a38960a9c317f407c93d1a7a218baa6fc6e50362537622e85e3299d484e32a9212a9b71b4436486a7077a1aa2950c2f5049a4a82a6cc76f050152ae15494aaa9af0ff42ef54d5a88e12f2a69c1390e15534627a84fb0b69208e0d888230635201e0dd82e9095e201c411c7850f0e1ca43988822a99f03dc2ff9496a5cb093497254cd895e4d4aa65c5fd26b153261a984409aab06f46aa54c7828a0bd49e2c24505b547560e981d70519208e9e281248f9713348ea86550f96208aa62c4af0ef70b2c17381370ef5530e3989272a98314e42b354bf80721c349df4c638b66318aa5ec24d05b552ee37285e30c5546de8db8ccaa973010c07954b78e920902a5ac6c90dae0ad42f68648a9671114220811106c952c6198832d088152be0eb83310bba140a025c04b00d552b6124828ea957092495846b3a32a111a318c2350bbd18b631886b30c5952a636486d70bea0adc32454a785ca195ca52c5e30d0d528e06081aca94306dc4c9549f8966125aa43c447290e1102a4ec499033611229a9c6870e671ccc0b052eba5d64d4a8e8c2b523a1526e1539494a93312dc9525497a7a218aaa4ac2450f45524e0898292a9230404217548f825a0df2a30c49728c1523637484a909b1522e22e8be296b70a7414b8b5aa91312b4174878aa90f04342055485848a4932a3dc19b05251c063818700a8d7125c248814b249551a62fe8430a8c34964919545f81ee0492a28d28506ed513e08881f2a89b14b46a7516980a245a4a0254438e9a0452a20c5ff053618baa1fc039289d50d61a985b4a8631a0433e90d2a84b05440a4840aa83b00e49df80510e1950460898290a75f4ebc39d540d807200f474340078fe21fec8d68745000e0772a00c537287d474e3e5878282fb00f48e98e3882cf00f48e9809e82cb05940be8166a7eb1b443649410a4e304dc93853c5830a05829e1ca57171e0a745e153b997262cfc14b8a5ca7670ee41a0539789661a92996d32d1512116c61e537394a6116c5da535582a20b7a5d3cba707ce2eca9a5c1bb26770c6c99acd1b0c5d4cb622e845915094c4e02e843b06cd4bce22d933aa5df1c4403552bd8bfe03dc8d451d18d921b5c2fa85610c911e2e93f91d10f1545a6923806a814718848b4409f8146000c04f52a7807601ac907d20f10014a860a282da94df29bc3175093857a424a935d44106691abe0e986ae80cf00e403352638a264ee2663c5cb198d094627f8250905b14444164dd78c22375a659d1ab1965492603b91fa9aab1b946aa51c7806e50c2229c507238d05fe229817e9a8714e46a14a7da4d229f2915c4b928c133062838cc0a42f14448da51fd8a0e50928eac4a524552066264881899eb043c67a51cb820e510a8c9c0412819396e308935485970b9c1654e49896a4cb271ac1b5254d387625992a09c0f12d495e478b8dee1e2a702c4d1232537f66fe8e0511fa0b8c4584e0585ca0ba444b4dfd91ba2454173889a9beb142c4004def80ee15c41024deb89060e9a6ebc50109fe4654019835b088d36361c880bd07b9361e30c93129aef14e429d86e09aab116493142818bfe0a026a8c14709290d8e02e83629a8715e428d85029a7b12d42054d3b8dbe1b5c2698111088e34d602c81ac99eb07b41484ced87d62f02671c45b12f9019e9a58066996732cc65a4ccb8376049265fc1b5037e06ec4ba435188a60d42543c4c9099a30c253eca7d150e29f42288c3098e7162404784b9096e0e9a631c5b10a0531862e985f898331b2436886a497f3199c12282f705b6066c1454a0593f20f945024a7b836e05824cdc1b702c50fde14c8297150d0d4637793348693171c11f40098a9a00241a483510e2a33421a8c34928ae15341a88a7b15910d4638a8cca86930d24292945706a22b249c883f72705135e292938287ef39bc26984d507760fdc7168e111cbe16f41e6842b18250fde26a83f718c2103c5fc8e0687ef103c2688e350b7a135c61a435186924e44737945700122b2426884d51c1a390c7148477271e393c2de83cd18310d260048ac9064a19042a683510a161c544fd944904be0d246688d191c9e38a46c381cb0082172c8fe85690ade49ac70643498a9a51240048ac906a20d241bc8ac907ee142c02083350f1e46949b3844f13350fde2088d1286a300246e68ac91a0251246e3842b0a1a3734564834909a61534636837900722f3c22d8459249100262a6835107ee00244fd8ddc80130d441fb8d011592153438a8cb9286a00246e0926b0ad250021fbcac907ee0144292945709a213542a6871513f6318c6958ce30072470c7378e5f1c3a31841e6941d182e30643d083eb0e3201aa631c54d0e2a0fdc2838ac919821f9c3f787970e8a50741e68c6324423282631c5071cde488468643f78a4a)) (q (ReplayFast.packedGroup 6 0x11caea8e731c7646c428f8e6d0b7a13246014e3babaa3984ae88de1008e0cac26784cd0992576c1ca8393071a24fc60891952bbe394c2078e3b07fa2f2c19583372a55577e26784c91ce657446f0928b1cda16f460e55dd853a525aaedd5d51ce63984ae88de1099e132c26684c91852305c1c895db251639b42de8c34abb7011c729840f1c76036492c84ed1bae1ea2aecd5d11bc2133c26684c90f321eb41f685bd1cda380e1b68c991c06575e028834cabab57446f095d3808e148c1d691b0aba34eb46974791899e13249cc879107dd573e0ba8085016156ce26784c92b6557368d6807b040e04ec37e55cb8b9608faae4c6250aad560e25c9582ab8f15bc1c455c5806e01aa9dec52f009e1e349de87472631350633e850f0b25137e13681d909be1cec2728d40ab8717ac2f88c62ab830c4c30786e0a86f023ca1b436580be0d92adfc60d0c9145e68bc81f286cb15241b255bd8c2a111aaddc5d90baa1b82adcc6110dc2176422455b7882e3f8aadac4191ff556ce9cc83ed0f231ebc3c854058b9e173437052278caa128c34151af98660b945c04d9f8176489a6cecd9f1b3a06b23edc7850f8651a41f39405235e1f6a305c51b0acd182630586090a0556c62d6880caa431a9c866c59f2a41430686090cd083242aaad7c5fd08ae18ba158c2b1255556b630695ab86a645c40d183e0a37f033c8df9420ab5303e437895a7863e1e143948ccaa8d303e422b9468a48b0d4c1bd455fa48a55022acc5590abe198a201c29d239d01c6306844680df100c24c400180e2000403755a585ea4cbaad1c0452b43147c3d4559f888e1acc053918aab3b15f41d4559b8a8a1b82acccd770acd565e1e283c12b2b148c3d4515f882a10848af5593837e0c72ac8c4a307ea4572ac7c1bf16455616ac283daab1b1744202558b89ea159aac4c53d0acd561e1b0958586ce01641ef5335a66a0c7aac1c3050b4e1ab2ac0c047068155fe15692b0aafb0c043564009801220a269cc1cb009e34e40ec555f8336068c04845398a724f9a9a0c32d2af92d960478d3f268200ca56ec2e515b91cce3998b6495a712ac24e8ad2aab32f845c882e9156d05fe24e817eaa73160ca9c55578a32557aaa4c1752ab154562c69548a95b1bbca8a4b5b8dda2d6aa55c61329594b9633892e4a933184ca5552a18cd64a82a08c66529314c8630c94109cb7043472d4e498cda392217ec2fd26410fe619483f897a7555c5ef844d17a555f62a08502aaf700f49bf555788b2555a5bbcb9f16ee0b8c561557992a20fd44ae43a18b020e82abbd0df275a3f62abac5390b692c7e1718b749007200caa04a9b95360b8c58f557395960b8c5be5571848a49b2a9cc5430b69200e4019538aadf17cc239537180fa4dc27d5c2bd198d3ea67d98fa908323eaaab6c421082a3c22ab5c70703b155a62088ffeaacf145480855658a5e520aab1d53b04d15586286916eaabf1444285900eaabb14342898519227110fe21f8498aab7112423755598086543aaabc44f179d5556239846b02121122aa9cbcf08a2296aa9fc2e32a7d28d614c8a34aaa3144c40d520187a64802aa7c411083e3c22aa6c56f2539552e2e285e8aa3f1774a8f537f80ee4dfa660c51303b91f9e3f38cc0aa93144490a55479dd2442c7ef90e5256f00ec95b8df4a9ff17dc2934cbf997e53faaa2c29d14cd550e5f18299167d54fe09b92e2a99f11ac0c84b2b85362caa54ec29b299d286650c8a9caa5b54b4602550b83760a74aa05373a6e61174a9f54ffaa1653faa96c45d14cd2c8e378952d063d286614e8a189473070c0dd888687ef0fdc591829d147153ae286817ca5e74bcca758a5aaa831bd418f4b538bfa2d4aa9fc459149d54f6223923894670a6414e8a3284ff17fc13f553b81ae03caa9cc6f50b8154de2f98648aa6b14bc6a755338be6192aa98c6f50b82200c9375459aa1e177a592c6f10c3a17fc1fb8b24a5a30a9c8ea945897670a9c8ea8113282252b49684b8d86ee2ecc1be4b59865a0cac1bc4aa3865a0cac1ba47338e660b941748aa28e672e241718ada8d13195c09b868888ff195409c84a708fd1a263998688953b2a7414b8a2096470fdc5ac4a4194820a5c5914aa7971a0b941748aa6971b2b7c1718b8ca86b1504a1a552f9322277aa44c19b0346024408146dd8dbe1b742c1820f2912021c0d6530f8bc61164254930eaa5b346c316405580aa07aa4e3c4af02c126464c8899305ce271aa95d25f0a0554a61a98448aa2b1bc4a8a499185ca0ba44c8552785e60b72a92c65516c5548e0a282f905b554862d18502a5fb119497e551f81c6102aa8ec6d10dae0bcca76c24529da0b6a6a5c5ff053229424e1c3eb173d26ee4e18d4b053a0a6c4dd49c393ba262c14b89c2aa370d7c03054eb88ba53aaa8cc35700c14eee00b93baaa2f0fac4f5549d8da21b5ca4e4a19943a0a6450c4a2f947a0a6451755158dca2eda975c4ad25d5544e179824526f954462f7824904d15226045950696f711cc3284b65955e2d941738bb695432dec56382e515412deea4482e316f5543e06c80f2953f0b9454f533b88660dda5d9c35308dd2d6e37786f117652946378933a947728ec14c8a5096672d6c599534b8de24d2a386c0390e1a076281fc051009e40faa86cb9317c60a7452e550b838606dc0de8a1caa13) (q (ReplayFast.packedGroup 6 0xe2e1c58dda880b00f43e8438b843e32dc6358037018e085467f937f1ab50d2e26784cb00fa15dc1c5433d899e132c26684c918520d4c60b409b8696141464c840501360cf42de846109621c8c3da81750f62342c04287c5808a02c23dad3bf285e0cf2391c5bd0e4634749df873f0e7a475c8d2855109c2086c6a08db08f63133c2648e0307da1e7e3d687a48e4716f426784c90cf60fb43d687b30fe61fb48fa44b18b7a133c26483af07da1eac3da91b30e8a380c9df8d0a88c30d2c64c840508c2101464c844b06960cf42de851f099e13342648bdd185e491460e4461867a16f42308d2f0f2e1f9a230c4c9190231c41b58bdc867b148c694809b09da14142308e4d19264efc258833d1cb9118623087c70e8a488464944b7804603ca258c04507720d041b58c931bf61e7c9df44618c3e13342648461083a104c08b8e5d2a9238ca19ec73b0f2e34bc6fd841d082e39349b28e328137148c25885bd19c234a401e833d02aa324c06384cf09920fbc3da87190e465714005809a89630cf42918505099e132425883ed0f561ecc3cb87ed1a5e12dc6fd836b1c9a187c2ab44b7899e13241f687b50e4605543d884b7238e315a3d8cd6b193d12c65e0833d02aa148c26784c9066e0fb43fb87b50f621d143e787c50962349467044b18996132425b84b119a51f1626584c91a523474258c67b09610cf629184ed099e13243fc8d29193e16f41f687ab0f621e5c8d987c51a5e339c6828d0b067a345c5e083ab1a3a105c688841d2735345e26684c906d6345c30f8461022e104ca878d10867b0cec19e8bc08ff3148c3fc8ce10b7a133c26483ed0f6a1d149df8c509ad7314401c8cc10e761cf43cb91a51a5e155c65e861f06d6333a3fcc523096e133c2648d250e861ecc3c8c3ef018e324a25bc4cf099216f43c883ec880b0d2c28f840519b6147c2918d231cce4a3428f84cf09921d0c3d984b707dd1fde26584c9096a2f5225bc0c7191910161a5851f0a46399c2828c99080a0ee41d78e591c2a19ec70191b30fe246d2202c34b0a3e148c7338505193210140aa84b70fee396225bc4c902f212dc6d9867d180d1fde26584c90cf612c43e787f7042616642b88d6a880b0d2c022851f0a46399c64c84cf099602c403980851c2a15bc1c591b30fe2487410d8db2869710141a595cf19fe146c6ea84cf0992394c692434b8696101464c8ddb0ff2577c3f88cff2bc20eccaf155e1abbe1fc439d95e12bc736fc2b7821b243a36a2af0c505010a05d4058803503b9577e8d98e031b7e576604283b323e51fe62028ddb0ff232da729ce530e851fe667f95db099e13241f787918f6a1d14946434b880a326426784c91b9e1e446ea95d9196e0d2c3fc8e538f66576c1f7434b8a36376c33d84171b8a141426784cd0992166427095db07de1eac3cb834b1b7210747298dcaabb7031c63555d9880a31ac2028c990f22375428d8ddb19fe141401c8dcf0cf6084c6ad81e10ae24a6a729c36f1ca51e462028c991b9e1e4420e8dca8f23373c3c895d5882e37123cfc79f1a5d1e462768dcf0f22376c27693651b7233fc69787a10e8a087c6928cb6ab9f087c65b4791899e13242de841707da37143d587971a5e36e420e93651b95101664c8791080a573c21084ed1cba398420f87ab1c821e5c6978df108324d947154e61899e132473055cfabaa1e343cb8d2f2b9d575e10f8c9eabab4e642108d1cab9f573c2108df0ab9f107cae795d52ba2106410f8cc8abab087c66755d189da4d92ae7c505099e132401f83350f1e1eb41f780c72ba938c66928d109bcb349468b44058f22326427685051c62379401f841f08320cd43c68797236634bc6738d111a0a342c68b8483086610126f2cc99083232643c88e31193e13b42758505099e132c6888de51a16107c68b93651a0a34bc1c2c79b0f2e1e9c3c6838500060cd2718c7910a9a32642938e31083213b4a05873b083e1e5c697821f2bb112de26584c9096e2ff2718c50500820cd4718879499cf133c2658ce68f23326427695cf0a36575c3c695d123661e446498e03083231dca098c7a8f23126c3c787ad0f1a46cc27584cf099210643c88e0307de031caed8c9f1a22379468555db8a0a4eaaaecccc9197a4d946674e6d8b8e08f23c8c4eb099e132c7368791018e3384739838500fa35c61098d70abaf14144008c9318ae010491255d1aba257562108c86aba31e343cb84ed099e133420c841f0842390471593652bae37c2ae7cc8d2b9e108472c55cf8a0a106471784ed24b254ae26784cb09063854400878d2366380c1c28e6700f201f466d82191ad539b67368d22a7374d9468b4e739cba338470d8de51c6539b628d8d289ca713b4274843306ce008c9254e3b818e5712710c0192361380e26784cb0ade0e0a6f0c7190f6934be26784cd2735339e03c8384993357446f08d2f1c4238ec3d584cf09920fbc7018e732ba237849c78c99018e339a701d5d11bc2394c736851f1a5e388402384cf099613342b783830f4a1e6470187a89ca757446f08d2f1c4238ec3d584cf0992394c7398e618b7a0fb2729d5d11bc234bc7108e3b0f56133c264938f19ce0fbc0638c989c77133c26591b307060e142b780791ce64e3c6734d2faba237840238e3b28de0eac73995812bb234bc39e928d2b9e339a71dd5d11bc2) (ReplayFast.packedGroup 6 0x19944a0893f098e1c8c23986430d4a350c37047cf87fa318a395c3db07be10cc1ae819d067e1262203d49d07b50cfe334866d0a05018e031838519320cfc72c840708423752203c4070f9d0cfe203809b067e026c197872b080e018c64c89f917ea13242038063193210846699223190d2fd626784c917da132c5fe892f17ea10642108e2a93f31cac2038063065e026c64c8dcf13f232dcaea84cf09922fb42658bfd125e2fd621983ff07fa010c62649f9880e1324aed89f08e57101c3e34727899a13245d686bf03061ad43954407899e13342648407071a304426784c9080e0e3439387f3983e118c5e54727880e0e340318385013632643f987231cb2133c26484650bc6108420b872718411fce203838d07260cbc22583850136133c264893f0f6a1fcc2328a710f220a6c5d98b4e8fe7101c3f3c38d13c51e4635f8183031a1ad49e8472b853a4cd2393cdd51c5e0eb419c91e32a1d101e26584c9080e30dc091844b070a1fb42328a810992132c61a862f97621afc0c186b5053a18bc68d95408e4739642108461a6ba3752203c4c90246118c2658bd48247132c26484cd1851018e26584cd0992018c0918c29099e1334264838d18210fee1b5836f08c23752091c7c700c7132c26483fb17fa018c1c284cf099a13241d583b31baa32dc091836f1b7231ac063805107de2fd41a6412387f61fb2031c3fb00c611943f6406387f61c8c3938407011a0e9c1d98c990a2a133c26584cd09922a04091880117aa1e34504833d0f2e018c1a687908247132c26483fb15021c9c203819b08960e140c1818d0d6a1f9c070840b02461cac40787ed08c630dc3f99441052a52ac5aa47ed899613245ea47e787f61c8c3938407011a0ea40ce819b065e026c3f383e108720cf41ae84c9099625640cf84c702d61fb23fcc33d17a91fce35f8183031a1ad48dc47ed897e486423947e78dae0f4c224472787f6132c2648bfd07f6132c2648c9902561c9c2318bd48e4f132c2648c370bc630e425c81c6880f0fec26784cb0992305c20384330e4e06a436f83e08e4f0fec203951f086e1c8c24d844b1932132c2638183031a13240d680891bd62f542328463150230dc2f18c39097249345688b830e4e049414a87a185361e8c5aa472789961324393872f24e62ec23c8ccbd018e31c2203c3fb080e0fec64c84cb09920ecc20c8cc918f6031c50443fb8f220e6c64c809b070a1c8c1fd87a10906106426491f31992488c63d47919932026c1c2872307f61e443d0c48909060cbc26784c709920ec4259838d127e308420c85e31c5e38cc6238c1f0f6a19f43218dad1aee096c2ef850287f712242418723065e0e1404d8c99099e131c26483fb07560ec4259838d1baa31146ed893f184219f43da85e31b52307c12d86430bbe35dc281479d803a00bc0794709803253a21fdc7910136120c9478723065e13241cd8bbf06a60e1404d8c99099e132c2668dd51b8a36e42e28c6b00a20d343d0879d0e321c241fd80d11afa075c3da8449232a010c71d8cb68f6b14ec30885028f57031c40d47238e460e4c1cc87908f330a745d24791899e13245f64723880e133c26584c9071e305a230c4191c5d101e26584c917f90e2e26784c918390e1664c83850b7a142426784c907da1eb43d987f30fda47fa1c2cc990a120e2c39184611bb6107c7268421083239747198407086637ec6978797070a1e3470d8335007e1f9a203c0d9099a1324203848309660f0c5e78c332a9211a42f18c3088c3087c2304385899e132c1c244618e461e443cc8c990f6a118464c47918f221c8c1c58c9907621fe46e784171b8a036465b84cf099a1324aed83ef0f561e5c6978db90866101c1c689f88ff314242108cd3007e0cd43c787ad193d1e46391838b1932087c3c883b10ff2372c2108e408ff3107c20e8dce8f2314243c8841f0f3332dc6df8ce70f4a1eb43fc8c6a8f23372c66784b11c151c8e1c5879119260eec1d68723199e382c67387a50f5a1fe4640472381361c8c3d5879723661e646738c508f33133463b936f18ae379a391c09b0e461e943cc8c510ff2011c3d4836b1a5e31c2628c4cd18a24dbc0238e3d1979327e66987f9190d1c8e39187f919ce31da3fcc4cf09921fe2649c7911c9a0e2c04d8c9319c201141d787a91c360dac6fd8d2f0f361e9c64f4c9381361e447268c93099e132406383ef0f561e5c6978dfb18af0dac9ae47918716326426784c918ae107472e83b90756338470d8ce70f4a1eb43c84c9f869635c262bc3bb076e0eb464c84cf099210746698e0f19ce1e943d683ef018e321a391c7231985313663183db07c2021405f803297eb1ebc3cd47f9818e0fba1c5c38b0f9f026c947438b9932142426584cd07161f3c3fc803f083e12c420c83351c9a386c719878d08421e5c72e8d2f090637ec2198bf48ff30e2c3e78c990832338462684c71c66107c72684211cba010c0ba9549025604a4a7c80b08fcf0dfc7198e5d1ce6120c27d92588f9f1f3c020803f2bad1f3e64c8509083e106419a878d0f2a1e5c3a28d2f043e1f3c6678cc90fce32f23e7c7cf1bca38c43f3c4330f8d1f3e6928d048f8f13342648bf68f6b087c28484b10f6a200462847b58f1a46cc391c34b042a32a2258c03f19ce472419a4461843e330c284803f066a1e543a28d251a15))))) (q (q (q (ReplayFast.packedGroup 6 0x18c292851d06960e146df8dd50b7a1ec21c2c3851c06385468585bd2b650e168d9878d0f4a1eb473093991a450d2e031851d0a4214942828e1b1bb6399c694939909621e343ca8ce123661d14109834b277e3ae21a6c6d718ae1f3a19ec6d109920cf40cd892f071a10fc1ee433d8dae13248b8892081371b2436395aa80c70cf40318385193213342648435069a13e42308c6b0c620d4c04d83df0aca30c42f18c3317ee12cc2d38c1881370d3405e84cd099210d431883531296026c198835701b200cc64c806309f20e1423080ef14f21c9c2b28a868e4f0d3421a863106a60e1422e87268c63018c27c83750869026e64c8063067a13e4635834d179e3264031833d09f231ac1a68799093610d404d84cd09920cb41a9835512960cfc1ea942b159e294426684c91296060c3c883df17021b5c63186310ef513e64fc8c990136018c19e834d09f210d45fa832b099a132402380d9236231c43f9835306ae252c019833f261131c606c8047099a132425984b52a1e311c9258c330baa178c54382b70c9a192c1b686c907b5311e1a992fd0dae0f6a4fccc990136018c19e834d17ea10d41c284cd09921e648e189f918e2104c7178c4718f531c61a6843500c60e1426684c91c8e3204623c36d018e1f3c5014bf5871a4a3a4fcccc90826333a27cc32b069a10d419e80630136133426484f509f20d542d98bf507b60ff61c68bf6869b10d4646855d13f210d4646836d099e132404d838500c60cf42668c11127e25046388c9909960cfc64983fd0a0615a46238ded19020d347054c4781360cf464c843513f2323420e8c9f188e321a64fc4cf0992026c1c28063067a10d42668c11127e25044fc8c711932107419f8c9307fa140c2b48c8d06da132c64f8e0f1be20d36028834d0f361e9c1c14c9f81360cf464c843513f23234623c4c9099e4a3c2598c4718413236267809b070a018c4fc8c711932391c6468e15083a39648e1946f19b6399c0638037237d324e24c819b08860db472384131c5d31de0a5803298e327e426784c9128224fc2668c11086a0cf403183850136326463b8e4706f6104c1ad835918e238ba63bc09b13f2133c2648941127e13346088435067a31dc1fe855d0a0631c41c98d5298ef026c19e843513f20db426784c9128224fc2668c1100c611043da8393251d31c61ff83fd0a060e7c023803293f30cf40318c9913f231ae635841f083a104c6e784831b8931ae6e584190842389c2418e4093f3133c2648941086a018c1ba837d0a7a24fc04d84cd18220cf44fc83fd0a0632646238c210fee2fb2623c4cf0992311a4fcc4cf0992326404d8063067a10d41be83750a7a1334608893f12820cfc2488499033611143068c1f0bc627e4610446188c2391a623c5e30aca307a4fcc33d099e132439147f7872612cc2ce83be886b133c2648bcb067a018c1c2809b0d82060c35a84c9086a0cc44fc83fd1242318c5fa835d067e140c1cc83df15f2067424b89e517ba2efc3fb8e1d17225564a9895930b1a1e042c5875525892fd663183db07c20e640d195bd0a0510d619e8c47086a0e343e34435988e0cf40318c9917ea10d424c819d07be1b5c36485e3150e0ad43254435867a13342648c47129625341c2809b19321b4419f83db0a7a10d2623c33d00c61f3c62386d718af1b441e993510889311e623833d034631461ef838d189b13245df4c4780c61f3c1ae832d067a026c26484450d9e18441ea83df07321fe6490850287ab06741ea8498867b018c26784cb099a132419e8c29182e1fe43e7c4430882068c36b83e086374b8418d462f8f0638d2230c41f1ba90cf626484cb17aa1324265806301362ff426484cb099e305c19e84cd185225641988d8d08c2465419c837488c356f48b886d70c220f6c1c7850280c70e1426584cd0992112c0318c29186a2f542328463150218bc61b44359c5e1064230440787b60f7436b83fb83461122031c063070a326421a84070f9e0fec5e7c3db07ba1b440ce84988f9f10d40318c4707b6018c21a8c470fe60cc404d84c90f9e12cc5e783fd125e318a623c407070a32641b7836b1baa323428a84212a5639625e7c4cd09921cac3f947cf8662101c21a809b1932133426487cf129630cc63185e3150e1594a5a47cf86620ff42318c6312ce178c4b54407886a018c04d84cd0992101c6238331189a2f3c619896b0f9d2f3e21a8063080e311c6268331013613245e787f309661f1c49087ce979f311c26684c908662f3a626c4cd09920f7c1ed819d086630cc70e8bf6988f10d403184070f3213245f084b3177d2fd63cc84cd09922946619872b89662fda203c4cd09922f3c0318a51013610d42648407065a2fd4490872a97eb018c21a8a51080e10e419687910136060c26486d12856248455b8b6d18c6177c11a94c494a3026c031843509920cc44fc843307fa0f6c4908c6293f313342648bce8fe70f6c1ee86d125f11e6624884930da24c0221ac4cf099213346088c99086a30842f187f28f2305449594435899e132403183850136326421a872389662fb221ac4c9099e504433284cd1822112c35f8183252a124424b819f086a11942338723183e2e94ab98d4b14a22d3c14a932103de159a21ac4cd0992133c608844b14e210d42318c1f0f321e4221ac4cd0992133c60883fd086a) (ReplayFast.packedGroup 6 0x376a1a6c0630a4a1474282834d0b7a348c9d58dd4869b026c1c5433da9be29c2091c09b099e13245e5409b869a0cf41cc809b09922efc1a6833d0732026c09186c90d8a018c2649305071a381c34c83df033a2f84264834d067a0e6404d8ab70d8a018c2f086bb0312060c35a825f04ce533416d87328733048c19e86c90d8a018c3e3838d25be0f521a6c12307fa0cf436486c5069a0e341ed936507a90d36031833d0c7a112c09186c90d8e17840c184cd09922fdc4988c050e5610cc1ed8399069a2e745df8465164a2ecc5a3434d867a1b2426684c917ee1cac219812307b60e64031893107fa13a41a6472b8992018c19e86c70d9218f42668bf70c624bf45df463188e611bc1a98384887f1e8ca8f91c082471324265833d024610fc5ea84cb0992133461482950d921b1c1a992fd070a2a04a8f87a0887f048c19e80630bc21afc26581830d6a13342648c2917aa026c225862b10221e2418f8bb08247048c19e86c900c6132c2648c370c7a56b45ea4435886a0a7414c8a36886b10fc52643fd89920ff4265833d0d8e1b2403185d1099a30a421a838487fb0cf403186c50d9217441ea838d099a13241fe8bf687ab0f6c1ea83de87fb0cf403185d10d921b14363838506a60f54628438587f60f821b9c3530f9d0cf61b9861d067a018c26584cd099230a41fe83850c622b3c34485f90a4a14845fb838d077d1a262e785d11aa118c626684c9186612bc26684c9099630a435d8189030630bc5fb8c330bc20e3494b87991702174417385f90c6214946da4385867a133426483fd1866132c61483730c3a018c0c186b509360e142c693c90ba21cac56784c5071a1e445c082e70d111cae2e784cb099213346148e0727950e1619e84cd09920ff461984cb1852018c2f086bb0312060c1c28525185e2fdc24d838d096a0f0c56780930c620b841738b81090b05443c88409090918c697f9234870b126c1b9861d00c60ff419e84cd099230cc2658c290bc21aec2fc85d117ee0e3425a8791159e2e041738c2f070a48d21fec4cb0992133419e8c2900c61cac26584c9099a30a433283fd28d617443cc44c782a2121633882da86e7133419e84c906e62b3c54380630be630cc24282e91759121619e8a87099213341b98acf00c617cc61984af0bc21aec35a868710421e24501959317590e1641087891c6a2eb21b9c4c9067a1334543894b129a132c61480630bc21aec0c186b50be630cc2fa85ed18c62eb41b9838508c320843c4831c870b252c4a686870d0a126c2c68bf7071a381c1ed83bf078a0cfc02283550f510dce26684c9129625342658c2905c246bca23820b0c1224d219ec33d03460dcc1c284cb099230dc5ea83d78c1a118c8b8438586e6018c26584c917aa0d4c1c2844b07ad0e1626484cb00c60dcc5ea8353070a11941ebd35b0f9d0e1603185e10996060c264838516aa2c945d84385a672547c15387a286e70f5c19e838506e611841ed8399065e18540d484c700c6501431844618d9e10f41ea43738352068c26386e106e6112424683da870b0cf40d484c700c60f5ca0281a3033a13241c68e1d07b60cb41a9835d08c20e14233860d0dc2111433684850f5a1e921c2c0630bf2018c290852509922f741c28ddb275a34a21c2c0630a3a14942de83851ba911861eb838d07b60d4c19e819d1c3a06a42638063280a118497985f908e61494290851d1b960e14726446187ae0e341ed835d06a60cb419e819d1c3a06a42638063280a068c35d818903061ad4264860d126a1b8433687ad08c2111424287a5877e14843fc446186a60e342f084330f3212d423043d7867a068c03184c90dae16cc2d883d9088e112419885d107ae118c49085f50a050f5e36b833d03460f6422483ff00c6174419883d70fe602fc05e819d27921e9470e87ed0bf200cc29280ad07851e9636b833d03460f6422480630ba20cc42d885b30c63018c264834d977e24bc3d2433d80c617840c186b509920cf42258631069a2474232846306a60f74197838d073224bc5338c0512b217443d2c7a50a05256699c8a9d168d24761a684c912b224741ef4959867a0d344ac835f0866018c26489f9177e11cc36883d30932052c0a78799065a12cc3f680ef006527e61a686d1067a256421983d30f221e64a15832d00c613244fc84b309921ad40c181890d76018c2f0846197c22adc2308b6c93f324bcae184c492b313241ee891d871a2efa3f6c4f10a0217e23d8c5210b51118625782e726a50d361a6846107b91eb629287a9003a140a1a6c34d00c6132c264832f0fda0d4c4ac83e118c61e96292851d06ed1c9e28e85f88c6316cc1ae83e089f305ac07944b18a3a159a1a6c33d00c6178435f84cb03061ad426485d1069a1fb221fc29b165d0d36225846508c60d4c5408c37267230d45aa829b0c5620443c4954117610cf603184cb09920cf4258834d0ba21f3c21ac35317a90d3636b94b10b62018ca43835307a60d3429287a9003a4d021a6c063099610fc63185210a3a10d41c2834d17ad12c619e83e108c30d4c3f6443f8996247221acddb1c9a104492c8e32869750142e8834a867b0cf41ef838d07c20dce1a98c4c869717340d28444867b018c264833d0a4a14741a5838d07a60dcc5df434d8b7a375219ec063069a174436b94b10b6216cc19e85028697)) (q (ReplayFast.packedGroup 6 0x1bc407c91b72b5d003601e81d90e7646b46f782250ae2144c39f91d70ec21d1c3a281cd02fa47740d986e7001a07ac00780530b921ce2006c4e30a6a08fc3f280cb031d001618983070dfe311467e80051b4e084410d821d05fe0c046ac8cb51bb24f542b8928d0e7e475c0f48ddf002600346c981f908a6374a006c571251a1cec8d682070e7e475c3a087730e861c843b0921b044a089c289803d0019004e0028da704b635ea006c57105860b142e3826d047e004c00680cb0e1e01d410181b503620a7a101c099037e2a520f4c00504ce369a03ac18f0f0e1f9403a8b3724de164a03ac6eb0dca0a82002ccfd0dfe0c440028d591a7e08541098dbd1bb232d42b78513251a4f5401e929d0e8619d433e87211bbe02840aa82e704ca097c54987231b25001600282bd1af64e9c17081fd000a0af46bd91ab0126088c67e803d06260c449c48dc30dfe145c3e885c50e761d043a387fd0ee6095c9ec8d9309ea1e646e4807503d218743108dd30c160dbc6348db70a6e4c620f4cdf9054101d667e8005057a35ec8d5831306224e246e1803d0fa21bfc39d8747235a171428b832927aa073403a87df03ce081203ac6ff09c208040f4804f18d100160028d7b04ae0c4c18880051af64e246e1832919fa46ac01e93d50dfe073462283071b26076439d87430e8246b4390877d0406081c113822509c215d426e81e504e609c400a8075019209542e98ddf0e5605640c787e5062a19e4176472b85de02641758679037e46a226eccfd235600f437f81d90e761d1c98c8c68800b001467e93dd03b233f2002ccfd0dfe1cec3b0800509ba364a002c26d09be001411d44dd8e761cac26e87ac8e571d848d682070022099439582408f5b1cec3b091ad0dfe138427285730aea15c4120823d002203ec0668279040608941328ddf1bb2087c65a873d234a1d043be8cfd188a1bfc188830703f20acc15a8dd318d215443d682eb05da2da451e81590cf24af23d6c6f50fca063c0dd8b4c8f4b46b439d928c8b9317248d447a18a264ccc946479986220c4c9c4825f1b86104c6ef472b8b8e377a391c26d1af51aee0dd81bf130d049e22f878510161f0c394829d07d61bbca3480f92b5e0d44093850900a21f6a216cd1f085a20a428686bb0e4616f410f8e5e885b4eb46e886b51be610b464446b589a613541b6809a885b4eb46e886bb1cde384426984d5079a10b46089453182510b635d93ad1ba239bc70883cd09aa10b460e8bcd06e21134721442d8d764eb46e88e6f1c220f343cc8e5f18961b4c36584d109aa16fc2dc87a10d6a2f2c60b8371043602bc72186ab159610b43e58c208d6b1cac1f58d730d691e869d68dd10d7639bc70883cd09aa48245f64799a75a37449c786ba8e574eb46e886bb0a264e3c72f47238c8215443f78745277e322235dc6bb19111afe31f95548d77335435d8e630a2e1afc70894751ace1c7e063817c8e0b4bd440046bf8d76398c28b8cd500f200f48f746bb8d76134c26a804f00a2353235dccd50d7e3844a3a8d6700ee515c71683290d751afe66a832700f2515c71686bb8d76034412f8d888d7700f40e587050e3e479a35ac1f71a91133e291938687fb0ebc3e243998a1a4efc966941887174ebc0ee434d8946204a19ec4a525f5063630684408307534c0924123815e0f2204dc53d06c1018e26784c90136048c1cc80630d7606240c186b5159617842f98c21299a0ba45d2412387fa133426484cf01363044091835b128224fc2658c1700c60cf4282818d01de29c20c6c4cf0992307c2668c110bc21afc0c1818d0d6a1e8414a872b169e097c3d1433d899e132404d8c1f069a132c60b8941127e133460883fd02460d6419f83991596018c2f086bf0306063435a8723092a0e2c2598c210bf2173419e8465087629c43d094df052a52ac5a7433da38248cc19e8b4e8e47133c264809b069a132c60b8941127e133460883fd02460d6419f80630ba2140c391849707262fb2391c063069a17442fc84c9099e026c2658723182d167625993088a0b053c63b43fd8136278c264809b099e133460880630bc21afc0c1818d0d6a0ff42e885cd267253d42208b4f14e2118c3d243fd8992026c2678399069a250449f84cd1822132c60b80630a0a0ff43cc810929ea01c436385f90f5a49d436791b10a0612cc2ce83010d551eb626484cf06722fb23ccc4cf099213346088d87169e178435f8183031a1ad453887990f4b1cac60f87a188ba525a3ccc4c9099e13346088071021a011c079472b852e2e921fec4cd0992133c60885e10d7e060c0c686b50896118c2328c1f07fa29c2282c4c90136133c2668c1100c6178435f8183031a1ad41ba844b08c6119460f8a71292e0a5414d8b4f264207dc1bb4399899e132404d84cb182e0e6425a8bec8733018c04d84cf0996132460b84cd18220d341cc838b0d7e060c0c686b513c624fc4a086891c92140c30a833906b21414133959e8a0b24fc34489411c92140c93a8a710bc2112c2318c1f07fb57745d243998136133c2648bed0732018c04d84cf0996132460b83c907fa2df4338814704ce097c16d43fd8992133c04d858d174a0ff42d38c2087fb018c2f086bb03061ad417283d588c21a121ccc0af0717133c264809b17d90d3603185050a4a14841a68ddb1a524e643ca87452806) (q (ReplayFast.packedGroup 6 0x32061de8f29018e215263fcaa3119221f401384f7124f07cc0fd487d852a0ad4159892710a621f40dd86f101ee569a63dd3bd1be931de1958fe506563bc4196911100a22a8c386892507d6248a1c0c38128f931c6195832f0662447420c914898d7483c0364c698d9e1b143254c578df254ca02ac53700a930ce36786a69223236c99c8956921b12cc6194853922224341f58852986f02bc1e044a7894e30dc4594b5988da50a4224491f8aca2d62442c8850f2221e2470c32f066223843c8891e98a30cb419880f701f2313646993391299212e425933910bd312e3b6933e989331244b486f312dd312637686ef12c930de61b896c988b0f9c1f58942986f12844b04c33865e0cc4a1d44a79866129c256895a986722b424f88a8986312bc25488ac985b04242214c298c1a52c260fc24504d130661968331021211942214c13a2b244b420c916297eb02bc1e34bcf828e4c325e6c77923992f2e2578ac0975b0b949874b8b8c7a1bea246c6e1091a137a5c4c69d0d2a1b825c0c3b107bd2d9e2fa864c96cb15e42bd86e0965f53e4a51499d87d62672577c5a50b42140a56ec483097d2b3e2fa8526954b2d9c5678aa505d22e2a567c2e315b918de2598636821b043451b4a939a7e0bcc5b24a878ba2102a540c0870112162a53cc6d70d92193a47fc0bd11fd29ceaae95571fd6141c7f44a51a006188480340a381464592526d0a9082642ca51ec03f066928de306844493f33f2c30f8fce92b30294384491da00e099c7ec4207857a4ff410348ff873a0f7a440c3b1270d1fe61f38a728fb70424306846708891f4630c94928e9f363c6fa472b841619bc16f4575823e4f1a2b9c04f274514c62a481f50f4607ca272cd3f04220b6a26fd5bb08150ed6241840a8563183c158432385c64a4211ec5990e9e48ba110c0af02f500361108d85271638940068e3f04be105c728400d84423614006825b1b5d00361108d85001a001411e91c527b108f60068005199a08f4a378e4a847b08f472882211b0a0034002867d0a1e011c9ec8d1509da0d1caa68e08847b08846c2800d000a0c4418993910a4a174c66682551a2a006c8d383471c9607a470442219a2a088411e83231b5e359415e800d000a0cac37f86d506221b34a378e4b0446470c8e285130ae24e4427484f10a3e54847288e450b8e19f429788ff18590c8e191803918fd0c8e71f81970d9a08846d7823d1aca0af437f81a50daa0c440d4819f09be36741328e510d521f4433f874117121df425582ee847b08f401e8213199908f61888d3f1c120854725856f04790c1e03c91fa847b08846d7851327da077471f873f23ae08f490e8e50847b144c006800527220c8c6664221843a392c1088d651a2a086c666928d0e861c8490f8c7e82b315943d4400d801a392c10e81591a2a14c46c280410a3200347258daf047a08843ed81dd0e761d848d68077057a081c663922f09ca389470482410ba2120c064840a847b34542988d851b5e0034725815900821bfc0d281a9032e067c66682191aca0af426f82651b39088671f8d1502b2010428c86d5033e077420a87431c4a1c849ad9249092e355c6b241599a2a14c46c280410a3200347258c490dfe0c1c72885c704420ed46d787d10e761d048d687610ffa1df439586750bd21f6c2e382bd047a48ec91e824105de0bb413b82790ae615d411280cd02b2509a395c00d1c961cac3edc2151ac91cae02087d10e86108471f87410efa1c8439d8761235a14c46c285c7001a392c62486ff060e01dc15e823d247648f4917824104ee09e42b98575044a3824066872b07621f6ca0f43b5801a087472542219a2a00347258ccd076a08846d743b5801a392c10c8d650a62361402087d1057a1cec8d6922f1c121f6c1da4531a716389412f84191ca100360068e510a62097c6c245319a2a14c48d6873b0a22500a298cd150a623594288804103ba1cfc8eb800d1ca24f6c1338daf057a1a04663922f1c7e3894a0a8e088f4b1e949bb45318a62010468a4531842236bc1888d3f1c12003472885110426333468a832380f215bc946929d0e761d0c8d987210712028423a82e726b6331c712400d862234543fc8daf001a359469f82171c1207a4666400d8ff236bc68a8041084238fc20c8e25271636142e3851106461bfc0e68c49060e15c40ee873b0e861cfc3b087df0e42475c2988881069239b406682c5123a33349bd800d0b3124760d281972a92098409848818dfe06940d48197033e09b41308d9c8ff3345402084191c4a4e2c6c285c70bc214442c683230dfe073436a83110d9a0b8433e81e10d4e1cec39f876123ae485c7048d571aca15c415e823d0fbe079c57747db8832108471284831c7d1f3e26992d48f974b4c12a47c789da16a2164c13705911f165998a888f5b066c16d479989b2109c3dd87d48ed31bac09c84a725c51ce61719291026e4c92391c66b297908f62e382bd047907a628981e88e1f547c99c4679910221fc01945c983764ba22c9c0d12b9513f628681da89c71da43f744dd9f2618847cb44538afa0e9a18ac55b0ac2140a14fccb31939091ea2181ac847f07541114205878256741e44203aa3e4d6c13441eb8a16559a04cc03d03ba4dd404c41e9807a4ec2065c4fd09e216a203ac4f309d6159a029c60f051d004e123828a801f) (ReplayFast.packedGroup 6 0x11dc19684ff09de17e41988479228a38dc3bc915b02aa20d425d849b0fd20cac19781751f060f0c03c803f0b1a0f4408b8f09018e01440344479906a12ec3f484ff09de17e4437887509360cac196832f079a37fc0ba83c30b1a0f3c4ad83e710c50f3e1e7806308f20fd440b891f12da255c37791db1251205e03186e5244e205c3f085ff18520f9c425483582fe0cbc19888e088ef05fc197833108ee20d4470886f112621ce2f1896d10e60fac4b9489389fe13bc2fc832b066244ac197832d223221d644983f510de21d4441c945119a24ec4a08937123230644414875865a0cbc198840710be21d44a64893865a0cbc198893d080e256c431887587d655e241ac4770fd213fc27785f906560cbc1988bcf10d644dc41a912a90d721bc195832f0bc622fa23bc7e909fe13bc2fc886f06560cb41978331105621d444984770bc622cca7184a5224a444c1fa83cd10d6255a23bc32b066244dc8958477115212bca71489389fe13bc2fc817f10de0cac48088f10bc6128c89b487589fe13bc2fc817f10de0cac196832f06621e443f9890111d2178c88c482b82fe0cbc19884bf0f2223d442783eb11f11fa627f84ef0bf205fc437832b065e0cc43f4911b2242178c20b8901118a1e444b083f512ae12fc19683312672236c3bc80ed12da224c49481bd12220a6c94347e989fe13bc2fc817f065e0cc441587e9229a1054462887511c312d43c888e490eb13fc27785f9065e1fa44158331229a105446281751ef60cb48a08e1f0ef2454419584bb078616341e881171e02031c02888250a323fda1e8c06310de0cb4197833108de4ce420388e10dca21d4614895b07a2250243ac86f0dca250c43a88cf037a489c9068818928721bc372806302fe17fc49b8883110a0f461e89213244d24de2ff893691c31de44b6889311b61bbc0de8a9c8fd320ac27f84ef0bf221bc3bc832d065e0cc42f185e5084231c420c88c5227e250c076896d147a224c237878d08524ce4494879711b61f5c3f48c4a905713fc27785f91056254421088e092a320ac27f84ef0bf20cbc198914d082a238625f88c4905705fc43780310656007c196832f066211d43c889011132178c25788f511c206dc0798c1906ee23b42a685fd1055250e197833108323132462c32b065e0cc488f914b0832454a315c5ff053218aa460c77912b62f2414a829929de233a40fc32d066223b499c88c48fc7438420c90f88b5f1b3c354417f8b5e207c437817f0fc622b22d7c8c1179e16ba460c8c110de05fc3f18930926f0a6c6aa48c1896a16be437817f0b5e1f8e429865703862eb22d7c17f10de16bc46086570616256c46984cb12ca30a4372877919121f8c491880b183252ec14d888891830cb419893390b5f03b43bc846f070105fe2d7881f116605fc5e784b5127105fe2d7817f12d922fe61b893882ff16bc4b084cb103e22cc45f886f123e0c2c377849d02fe255c49488c10fa524a640c81bd1126306449448bf865e0cc4329865f2856258240fc85310de16bc40f896d036e1de437788bf24fa1362460c7e1118216b44b948bf895625b240fc4af0cae21bc37282e70bc61a1c40f873124e6214a435c407128916be2d783311c0a2434435889e8e031c04036486b8b5e24343bc8c931261216e195832f0b4e2fd2409c6f1053a208a3f2c6d7089116be437832d065e0cc462487e512ca25740bf8951102622fc2d784071285204e196833102fe254499c88d70bfe197c264849d06161f843e98819038221aa3f2c9370fca256c1f588628fcb3124185886f0996197c42d8c2919121f943bf881312820fa44334c9987ea5242409c32b065a0cbc19885a7080e0efc4a6849b1025216e1f5886f065a0cbc198817f10be0f94203885a926f24c449b83eb10b1324e93d885292df0a648e749699ed23df420c8f9090df25a44b783eb10dd31360ba8f76924b219c52684cb191a1dac3858c4d050204fc11a82fd11e9215642a83eb124931364568c8d10ce04e4526870a923f0cb419885fd123d30a619683310bfa17fc6264a4d816a22ea442c32f066222123e0c2e70f8123361968331119a4ce449d484b865a0cc442549538f222402488c32d066203e407b8910923f17fc488491b8806214a3b4c2e90ed1223e526841f082243123a8c5cb0ea11de6649844b1236113448f877908b6223a48fc45912a5246e649844b1852247c226891a9927112c649894d18521de44b4845d1111324e2278969123e248a646c30f117532262d688ba923f112c48f488f88b2223a643d0fb0822439a640c85f07d6254263fd3a52b2525264768791129131de0da813902c130b632a86eb0d0d1de6196833118590b2e3bc82ca9547183c146475181a20af41208751245d245e0a282d69193072c01e8079258d21f60e585130ade380241ac477186e24b2400c0390f2b144c6af438198ee4eb463b838104d60fe41538aa306560cb41988fef1f8e214c48b87951002144492b9005190240023cac05100761e343ca878f0e8e1c648d2806d053a4d9c80181f700aa3e7a3d6c245051a0a2c36787ac870331dc1c083f9a75a3a721c0caa318ee232443e883509fe00c4196832f066200ec63f81f7207e245c9d68ff31ff23fbc7cf8fc70a6e09b47db82550576238423b900119024014288856f10021e343cb838107f1)))) (q (q (ReplayFast.packedGroup 6 0x1e1c18780b5037e203413ec27d031d19e626684cb128d13fe0e982f90fda07ec2b288de82cb04840b282f901da23f443b932b11e5059609081d704d217840b2897110e223f445886f52b260b7c3c3895f0e620fd62528c7682cb0b043c387830e62201433c84af03aa0fd427f81648cf3225c45782df2662229a160c6eb2b2638d4421412183ae09a421481d303aa19e448a897110e216b437a81bf0582564c3c38731024222c409b815d0126088c2c695310a9a07ea090c4290cf221c44b889150dea075c13482c12b261e043aa922903fe16b405a82310f0a1ca40df883d03a603b444887ed1546236407b829720e63ef409082370e690b0648a81bf085202d415d830f03ae074c6fe80ed11221fb455188d901ee0a5c98e9541057a0b043c38d79031d19e633c868790a2243c342c3eb121519e60eb82690bc21bac17287570cf220843c49593063a210c0dd80ed107d19e60eb82690bc21d5c17286eb0cae075434386850b1a088c33c80ed015e21fc995892e8eaf0b94375865703aa06d471a81370f0e1e0c398880502ba13fc3424735807234e22f2c8d901da1792358c1d703a60abc551468d8f4e4dc2345ca39121606f443d4679895222aa32dc5cb20b2331a2f2c8c705d222522afc1d703a6075416c82d70d9e51ea27fc58d09ef024c1114277858a09dc13c91a889df1164a4644d991560b8c47944a790a22134171884288f306fcaa0442f85ca564a17cc1d703aa0be448b4429885222f211fc5a7015e08fa214c84707d622da212c30104450b7e0a882de8847075c0ea82f724d90fd634686b10d150f4607b872902490e0628c8d72867b18d431e86e08663021495643198a5e14342a940eb8dd603ac18c432f883e104c892432d883a106c207912a8657129425784ab18710c860db81b50366276216fc1d703aa19c416f4233836a06cc42842198932124c33284c481fb146c2d4401f803e03f20c5c1bb0abe332a0c1c6071931007e196832b003e15941bb417f8df254da07ec855124501a63b8873c80631b44354402d8c1e0a42013c6e909b1007e43780270306009c08b8031003e03cc07e806905fa08d43338331065e1e44013802d037a21bc3bc817f298e062c4678787093a1f6440c418b805a009c48d886e82ff06f407b94d881fb009c01681bd10de01a40bf877911ca03f448688f1093a20643eb8729024a009c4378183853a214a07ec02702fe03dc07c881e805b214c4338a4d004e06e40348931121a256c0bf88f50cce31444378c8d0ef21bc414e802d115a531c4698925263500b62658182804f01a4013847900d2009c486802d01fa127425588a881fb22b4252895a805b01a4013890d070221bc3bc802d01fa3234614888910ce22b44ad8a4d031604e40d984cb07ea08644698c9902021cd210cc2a900d205fc47a82f700d205fc47a957103fa0cb4034817f11ea52140ce832f29de1b5c1f189410ef208cc2f088bb1856109407fc7bb0ead03f63bc86ef103249840e08844805b03fc214802d01fa01a4013890d02fe21bc27f84f707ea221410c85e110a60acc119861b118108664378069004e24344ad86ef0bfa108a07fc38102fe086460c80ff07a108661c084ef031503fe1c08c1910be229409c8381031607043ea872f004e01a4195832f02be024c2d383c281fb01a4013890d070205fc478887907ea3064476402d8faa1cbc3e987c90fae1f0c0348027121a0e0433a817f10de1de41908331005a23d444c88f1109e21e40db8139067a306423e86b70cb623b421780fd01fe129c2f2821902be025c41688c90b4e3ff2253c7bd0ef21092016c381005a062c25384ef90820fac44644a7870200b40c58c19190108ce17b8c1e8317222460c894c805b1f4c3e487550fae1f0c0348027121a21bc3bc85fd085e062c080802d111222b44ad88d3067a1ae403482f705522fe4ab881e303fa08cc45d44238fae202c1c0877906560cb49a48626805b00b43eb87790f8621bc2fe842f0432179407f8101275a108a23bc03b18d5108e1988423104a3a6a211c069065a0cbc1f58c4507ba235c0ce948484331de43de8422805b1de43eb87bd0849009e1c0817f10de1de40188027005a0c84195801f065e0cc447288371262086433c8791093a306449584770bfa21640e088190fae1f0c3de84a7085e227c25e80b101fa03fc8928f7d007e025437e878d066a145421244a782fe23940a2806910de17f410c87790f863264a4288ca88f312e442d43818ef211e4235838088f30cb41978331080e278a23bd18104310f46197833112910f3e2548bc8843305fc197833111ca1e444964069843201a4415421988ee1fa427f84ef0bf205fc437832b065a0cbc1e783cd07a2178c4808939128a0f041df83dd07b608640ce86d12a4d0f4603484ff09de17e423c833107a2457223cc17f065e0cc42538c3112a50f4623b84ff09de17e420a93ad20190f3e1968331079e108420c9142879f0cb41989145082a451a034c06908f20f445e787e909fe13bc2fc886f06560cb41978331106a24c4646895b077e128cac8858d22ba25341e78407102d20d6034847907a22f3c3f484ff09de17e40bf886f065a0cbc19884a9228e45741e6881707ba101cabc819507d62164920884e902f220c1fa893c88f30cac19788be87a321ac034c86f10e6) (ReplayFast.packedGroup 6 0x527a0f5c51903d5079e0e186ba821702141fe40138216004a0f2c3ad099d01be0a5806e83930bdcab841898b6223fa0c2c6e925d505960d889c682c70a749a5413f8c26540209ec6eb294d001e289800681eb184c12840b9817e5462033d24b1c0900be0178857017224cc017c067047e00ba05dc1d703a61f444a580f501f20a2c15488868173019c0ea802f07d624bc05785a7044502de15a826880cf019c05c890a80cf02e4487806703ae0754017926d016d02e603381d703aa00bc93684d9017202dc45740b983ae0754017926d00ce0b8c26c88f7016f0fac2534067827a04fc03388d507d62122033c13f00ce075c0ea802f24da23dc0eb81d5005e49b41f5884c80cf04fc0b284c9016e10a418781d703a6019c80c82c3017216b4114890f24ca1e1c0c780f704de407c159888a8173075c0e98067203202dc16282c30852080409f816509920c3c05c80bb0462058c3ae875b031e09ec36140bb805e02ec2d389048177074c21480b701763e6c01786750056075411190330a2616643f887fb23661d149b8940b20520ff481240b983ae074c0339019046e08e405b82c5058610a40ff8201027e132418786f724ca06143c38781016a02e439887e10c0a079481981d31f36144c09f8165005e19d40e487f51066062441c41e583a63e6c01781c90b4e087c799803d1072516a0c2d2650303481c1184067816e10a40ff8201027e0594264802f0cea0c3c0eb81c9044e08940f382431f6a061437b92650f02019c0c08137058e169c41987e120fa180c28987f480cf49943c381d71f6a10a40f28165099200bc18781c9031e03dc07d827120e6019c2d3821f1e7e07e401e907b1d7a4efc39d88390df9019e0eb8fb520fa144c75e806707d62002121c429044a089c264830f0586058c13b4165838606dc44d41638dee1bcc487413f83ae0754017926d11e622ac09f813712160c844b183230f0e1cc40ae413f805e075404982230b4e24ba09ec13f121622ac49781d703a61f444a584cd036a0754017926d11e604dc21485a70446024c43280b5027a1e1cac983170de20a545518966827b00bc214830f03ae074c398818f02c603d409e413f83ae0754017926d02ca04cc0c08243112e210c09f83e7114e387445042438266075c0ea802f24da04dc09c884d11de0f9c70e88e68303075c0ea802f24da238c09b889c82cb10a40b280b510a210a40b280b51086059493287870e6206040c48429016a215a0c4c02f03aa169c111809302b9059601781650b4e24cc1f5885682cb1ac426481d703a61f440178429061e0754111809302ca126c96d86ad05260a348e585e101ea0a54345870b0f022024932890706a2244a0b2c18902ca13240eb81d30fa210a418781b702c61c2c39780f50f060a2c93282ad120e03e443d41898e5a1e044cd9265113504f6149849b25b502de09e80b7121622ac214886512c648a49038322816f04f405b818590a20fac48740b7816e059642183eb115d02de017842903ae074c0ea82e3026e405482292650f021d543bb82cd0d72197c32e8659045e02d405c80b7106221840b2904710ae09b42d384b310924b6c146413d83ae0754017926d027905960ea8fa703ae41140e99015039207e482b8eb10a5e143401c873709ce00548ce8237263100be017897110e201ee1f5896a805f00bc343807b037e06ec159883e80f7075c0ea807b0ca6195c16c813d91ee2134090c3eb11e501ee01782b30d0e1bac0178295063e1e04214807b024204f40c285ad052a059418f4185854e23520b2c429016a1e043c3830f03ae074c03183eb0fc2063c2fd80f50526234209ec42903ae074c43488490b5a1f442af86b110ba2134a65886c82431a1c375802f052a0c7c03d87850f0e048409e883f056a21b41e8845f10c904f618f878108520c3c03187570fc104ee031818e824310a418786c10b5a21a444580b501ee063a03dc7850eda1a1c01782950852075c0ea818502660b5c03d86bd0b5a23dc41d82e5027604f415388d50506089c7d387351d6101ee0eb81d502660b5c0c481870f021d5434386eb005e07e4214830f046208bc3f0853500f6048430385fd0c0209e412182df05863af498c940f02c90b7e46186b111f5090e0eb8e931f6a4c643a4824284f30b9415388c284870b0c066824282cb00e40ec41218f021d540c38429045e075c0ea813305ae21744758165129d01ee3c08755030e10a4117807b0462075c0ea813305ae0484418884d05ca04ec1618fb50e6a3af2090c1d703a61f443c08755030e10a4118830f0dd606243f0853503aa04cc16b812111aa23dc2ff827905ca3ed475e907b046700e46a741218f021d540c38429045e0fa41f5812082cb0b941618ebd20f6031c2de8f3f043e41f2090c1d703a61f440ea813305ae248449f88f311a20d4c17282c30bfe41e47da8ebd073241ea017c429061e075c01781d5003a09a40908165122a214448788dd016a16b437382df05b20b5c2af82f912124d6c3298133118e226c2658233260e241c07987db0fd9059609081d704d210a40b284ff0ee216b437a81d703aa37f416b813305b2194c13482df26b6157c214830f005e007407987ed0bca1f6c33c8779036a0ba44388955016a4c1a3bcc429061e210c45180b5037e4c1a3b8c8af05d225c23abc7810eaa)) (q (ReplayFast.packedGroup 6 0x134453e84bb097a3954110842d289248ac71484191b9905662158159068a05dc9d68dcc82ef10ac04e8159068a17140bb87490c9e1344110842d0b8a05dc25e84d30c7e157a2e2c221085a134c26889fb0d3e18fc25f855f81da11ba0bbc42b013a05641a28221085a13440bb84d502ea12fc33a86591052157c2e246598072134c04d863f08de045c9d68ddd1b8236ec2b783cd00a251c49e34177885605641a28221085a05dc12f83c328ea4eb46ae8dab1bba32e43d28d7e8c9f157c38a8cb8868b0884216803928de011ca3393910b960d1441486b90c8231746a745cb9c9e38340f48cd082b310ac04e811f0d72147401c93ad02b255ac2b98575178d056604e8295034e06642258131044210b426886d909a629f462b84bf01e20562215c09d052a069c36584d303321b6462c85cb0262346408f872d14fa193c2088d010d6a341c2158a6c8c8f027414a81a7033204c436584d30db219622e5c6470e5a172c414863f251634c420c8d008c8f3164110842d09a2172c414809b1a0e014439692552516045c68084191a62191c2888d2b0d3e51e2323c03b044210b426881a1194205d4a3f84bf1a5619d432f882c8b97316404e86410a9a088421687151942303c680874f0abe1884698409d8b9602743b88ca08343031c412409d8ef200e404e81a10c8e20a4320812d0eae49523c6d475243e35723bcc5cb18a61dc604e81a10e2a191e09686468eaf18746a74749844210b42688c668b971354110842d181e172c6e093ad1a191356110842d09a21354a4045cb844210b46078749105219043ab8c591a0200ec2e5850b066a1e343c791b3234a35bc9b8821319e11d5e9c985c58a1a1904110842d09aa31b42e293bf0e7a4694a4185511bba0fac1f483bd17d9191e32392548b8b31b468085c510351d260fc81a08b97142c2e292a6813b1d242e58dcd1906346401c8221085a134426a875719a2031c3b88e0d191e0eac1d18e4f00e651dc04e4771818e088421684d503d2393c1db928913da39541e685171ae635123abc5cb1b9a0884607842c8b974eb468c42418b9609023a4c1a1056a134c1598a7c8e6f388c67481e91ce91cb6a248d128e0f2ffc6f18519169906aeaa9844d08b629620d0ccf918ca00e40d581a709a606640d087071b3a1cb423781170e92365439b8da50d72026c6cb93c70e061cf4a0546b99052002435c93be8e930884216928b181e1c546584737a89210646cd472da892366c30e872d0c7e4a2c6d284191b291cb601c88290c82353a383d4491b3633e40d386cb09a6066436c844b026229f4325870708223652383c221085a519ca3793911b32368c0f48cb08dfb1b2c26986d90d7a192a369c55d04ed1b0664d8c7d083231b235ec56508d91aee26984d5195a0dac2748cc48d731c1c357c0391b151a9633e882c8d17192c0d384d3033204c453e468784da0152342c26d0b2519e629e83688cb70af432d4663818e1c1204dc4d309aa0dbc04d465f8ade15c4686947519e109f613e8abc8cbb14949ae455f905231ec00442218cba088436986cb09364f3c2af85a70441197636586d30936088432e86a484430884268832b0cbe12742518ada8cbf13441958ad509522b4232ec5a70abd19663258a7c8c131b2c26986d90e2a192453e925519a1088617f855f093606640d082208c0b12a4505460397da0fa4601455f8c06157c07686048c0f1534a98460389a218043018bfc8c0b126c36986cb09a60c0c35586a9289251b42f98a6524aa373420a8e288c07128c603460189521274600455f89a2157c2f2c4ab093a2afa2e2c04f00a22b222d8c5c50b8e371ca318d7e8abf385c560455788b24982218c40b0ba2198435444298c0e4c2c0c084310b9652dca0042c18dae1b242d985b10242192a13eca9f1551063ea228a1b05ca28720c0c607292104862fa85ed04ed02ee22c845b145901ee01780bb00f60c04438407b817600bc180807b12e102ee01782e10176214417f82f310860b0442681b50f0e04dc3988161095a219205dc02f05c20bfc17980bb121e22bc47b81bf0dd60c7409b87870e62258c2568a7a817700bc1798121005e0bfc170855701761e1c9378684817700bc17f8557085216b405a82e10d0a49bc0c0802f05fe155c32b86e7085216b405a82e1061e49bc3c483eb115604dc031818f04fa02ec468427d84fa209a2acc665272d155e0e081b311550e5625a80a7072a0f022aac05d1a6914e60a8867105e64f1229ac0bf00650bde17b84cd0416505c13b45318156029413c450580c200ca281c6650d4d13fe3af881089cf1b5c364864889b7155c26d855489b31504acd401f803e2a4a267c01f15dd133600f90cc862b007c18a44cb803e548219fc01f067d132600f87b4894f007c2824141803e0502217c01f0ab10ff600f860886a3007c95a434b803e5222197c01f25a10c5e00f8bb285f3007ca8142df803e5422166c01f29e10b1e00f8c62858b007c6a142c3803e4d0a072c01f01c90aa600f86ae8527007c90c4283803e20ba13dc01f0cc5041600f81048207007c0814279803e4652019c01f006509de00f8502846f08dc37e425183ae074c1549266836f12541024185836e0612121c6eb085d08fe20e832e8473017c298422989a60d2a112c51d0a7104fe280813e81eb140407a42018cca) (q (ReplayFast.packedGroup 6 0x2db4464c6f102f1140e35685030979231ea83802129e5094e105825305b5231627d85870c3606b2461cd3f0e46496a460c4d30f6922fe13c8444917b0b8c5b9478b91661e2a45dc4a9174522de5b08aab05ce2e8a459c4a909562b1a3e7c7cf035906161738184811b02341d148b18da21aaa457c0e901e200ca456ce9311574eb476e48738d9e21ca43eceef0b263afa18dc6ff06350c9e193887c9153142440b484d86b20d6c42648a7894e124a3abc19f0ead22960cd80910209228e2c98f7e848f050412348a1844203ca44fc2452afd17962f28bfd094a2b0244ec6f12a7d0da601083688c2b18542a548638c2a218a102c4bf0409226e24e8ad4891713a427a85f887530ea424583c89133023425383a8912f3e7c7f788931fe5225681190b9217e224e2bb807d079a4fdc6b6479f80a2013c81343f1879a50843cf83f08fa31f441b28d868c3714ec30d4891831e288a445c88b14be28c414c8a44911b176c134488ba7d60a5c14e8b408db34b3c36c8a33148d1b6636c8d829113213c1474887909e4ac23b7c0f70ede4cfa442c0472b29220e28a85192a2a404a43fc0ef059921ee14c8ae290f304e45b1464b8dae1b2432548778cd619bc18a48758a7a56f2439c58b099121be367886e90e31b6c0d2953d001914fe29f86490c1e07ca437c58b109d21b63389354908f0084423486b87220f7a434cf870c423e2a433c2ab024219223e7c7cf0c2a09da432c9c10532276241bc8371779218e1ac854a90c3128c5d84845966221145da485f964e2e5499e8a448c0b1274302485d837a25ea42dc66f04ed028e86a80a290b30cfca6b485788da1be4adf40dd81ba492a42acf4f0c3e3d4236cc6d905362ca2429c4c515ba0f0a428cadf09522b62427c6170c2609da426c33f094e125a2c2c5850359212e37686ef17b921260d387cf0229211e01481148c7318e432281ac908b0a6c527483d907a2114886862321fd211631086252205210e5748297145921069c087ea87fb0ff4324483f825204ac0d3483da14e428c30f909e907726844e78a0d030a28520bfc8310d9e05fa41cc325064e43a241bcb370536295241ac1e30dfe0d1414385cb04ed20ce10c84bc906317cc417c6f90d4d20ae36786c50c9120a6234861a904b0a5c5c7425384a609da410cfd5079a3f4a40fc50b24d520661ef89e2902f013c2978e189013534416247f5868a09da3f4c31b03e51f5606b80328fa71f4c79785071e591f4e28685131f251cb619f872c8f9726f44f4829913a51f2613c84488f8b129c24a47bb812200ca3dac33f09211e3e9ce81d88f1b2ccc51d87c48ef32ea414b8b508ee300b4148853b0acd1d5e36a84968e9f2e4414c8b3c8e9b09e422140cf807a033a3a4c6db0d9a192a39bc60d29650b3e16782d304451cb62c283a88e2b1a042cb423d8ae208f2383c33f092d1bf601e91f6829b0534370c14900651b6614b829d16951b2e1898107034d1b06a23951e8d77031c77546b989921aca2bfd25b0afe0f0a0ccc4af03311ad602d8057034d1a2e1f289868cc700ec331465f8a12465a32cd3210811193e30684670c95191e69982af0f45190604581a685bf0a9c16f43a5874a0e8c2c284948c13562c2fc45558a26076a004c0090aa9136600484d8867b002419e45e980122cba2e5c00916c91236004848c89bf002426f45c580122e22123c009048d166e004859a8b6300243e5455f801256e229bc0092b31135600494f889a70024add44d180125012216c00922f110ae00495c0870f00246bb434580124b4a06ec00901b90c6e004925085530024154429380120a4a18cc00923790886004874c835b002437041a7801206b20ccc6e5294905e60da82e3063649ca0bbc4e1070d05662de91dc813b14dc3ef409b9ada0f34929879a8013026c215809d18a6056404d842b044210b40049289076e32540f483ab18f1002604d80090c8e320a04ec09b044210b404e8c0f18d905669d68c6c8013026c0048c6d013b4eb421540098012026c110842d09a6303c2358c5306e21c52004c42b0c3a027431f8829001214349da8318813b056404e82950d961b6432483712892026c3604159813651240ac863f25161b020acc61d013610ac04e82950d961b6441486490c8219746a7804118d9026e110842d09a205e425d84bd245605dc0ac809d085600e414a809b28161d0c38b8199034e045c9e38706834f1b2c36c81a683330274215817702b20a5436586d90832066408b81a7a4aa1bf43244199a8161d0c38b851900722d349e38ca4813713440bc8221085a12ec33a817702b20274215803909a6378c2d8851703ba1d0c3a087170ffa17a430e862108de20a408b809b278e36ea0bcc42b275a06640ac8de30a2e069c110842d018e05e41de8cb8834f206c6b98051178d05e621593ad033200e40ac8de30a2e077439f91d70e861c84110842d09a237740d384d51b8215bc90e8dab02f20c0425f41a799721e341e1419982ee0564215809d044210b460783b707561aec0d381990e6d069e110842d181e0a54269811708da0dc43044199885600e428b81dd0e861c5c9a78b4d278e4ea460d81e91bd105de2158221085a05dc0cc93ad1b9a303c1db83ab0b95066636c809d052a1b2c0ac868a82ef1b6404e82950d96056432581a7033204c4110842d09a6) (ReplayFast.packedGroup 6 0xcb68af8b28847f0cb411f4b31ab6e3fb2597d3ad08292ca68938417227522f613e84af117a2e5a58fd00d2b6a3f9a3f1c7e322112a8e7ed93ad21c123ceab68eef082e3be2196c32d11e6108455148f3865a23cc899441b963e106c20e90e6963f440c21090de96331b1c3e74b03a38229f2577ce9f018e3caa218d27908610bb67c290672002458c5e4908b080a0af43a0877d05d92b8ea23951f15c508fe609823f226e10448ae4ae9a1fa442420f90e095c70b6416b85d928492b7e1bb8add86a617c2533ca67158216544114adb94ce517c5a34ad98946282460b83e918692b560a3849295a30b942518b8290c321845db4acd8e66511c1958acb95b6128c5684ac9818e3d5a3e7c6cf0dae1f3a563c17b02860392562cf0f200e44cc95b9166957f16841ac9435068a133a20ac421082a3ffa3a5cff91f5a3fcc3a88fb680ab1d2c02a4abd9ec63cd47b088931e752ace80393ad22652aae474899f07d22b2a553c6cf0dae1b6c3e74aa3882e448a360c6c127112a860dc88da953f0fac226845b1305081640482050cd206b254ac08f05aa083a549c245113e1b3c16c4595973a2c7c5604335866a165253dc33f093129b601d804f18d51d3e3a78bde94d72a5c14c8aba94d30ba493b4a638c4618947ca4a5f91662f2c6034a598ae215bc8284a5584f61a9a526c009034e021c0194a4b82060182523c84f255523265c78bc3156a23245b54a3394663242521c4ab17911906043864094774eb43b24a3985362c621b4c18906d128ce3ca8c5e94633cc49d68f6e945b0f7c4a680bf06cd288ea1890d70cfe43421eac6eb07a9287626384ba9433044450c4a1b8382009a446c88d12e51e562b88794928b25144ec4a19817e546a506d3371721282e50c8a95143a0a6c5594a0387861b6219ad1d9066922960d188a494032e74aa28c0493f700ec0208e9093e73f047d28f9911263f0a4f6d52d08b6116453549cf833a01824e3c0ab014a0d424d0c4d50161223e44790c0933726444fb496792ce280c2278a0e9303440c86f841921ed25fe105952692e74f5c134497181d20aa24b6ca8f15d60b8c579496b87ce11642268c1492cf11642268a0692cb0844461450581220d2c2824955a1324eb47de422181820882448c733031e117c494418f831e224452a82e3148524a65538928854b008c4aa4069854a01a40ee496394d225fc1f48a6286c30d941b0496186b601824afcfcb275a42ba4aecfc7275a42aa2a2c38704ed0d8e427829086c34c841b083630a8a0a424add35d0785255e2228a7c92ab00840a986b4896f005c25b4953909e0a322c3c5830b0e0c624a8c65927112136426925890ab21547aa494f9daa19ec76c494d858e0f6a4a5d541063e25265ad8c3c91370cac254889a925324a45b482e71779251e5df8bc9171d21b64368211098d201e24e84a917b51e2e3c5880714cd251650882e51399250e5ce8b7505ca301a46ac9d507d22e6207ec5cb01f9225e46a93ad112d25063998aa507d62642467c8cf128228441f48c2092830f941f58a00927f24fc227845114a524fe5d7845d149524f628b916e92771e5ca3e493992724eb486c90db204a224c82749399fa63e9c7cd88931fa924ce4998fec92574eb449549379262439a499cfe508263f8a498c41f08264372497d07f224644743a8905a925b41dc2c990dc9257413cabd8f5692532a9c55949258df6172a23ec13908f9248e1aa838f04ed1fe634583eb0ff1248601781730f3921be36b886e923f16f438a470f8e1e11ba467ca15187e0f9c61240db81b6233a48dc6812019246687290e70cf6438248ac86304f5244e92d83be8dbb1b6c3668648876b37ac27d83b48c071be43244585a9a213422c0c5810b0917c6301920913e60f9c5f742938be20a4a345c9890d1626020cac3dd07b606540d186dc92230fa4581490f92fe29a41f58a66921b0c4c30785ca921713a49f143fd8b460ff2484c6f90d51241e0a087ba85a70b4c482d3e904a92406180817e91ff183c161457f89e613ac27d857e91fb12ac2548abc8c07180c4f848f591ea34fa47dd437098e34fa47cc67d23f123de36b86d10bbe0b1a47ac4c728e523ce20a915a91e314340b340e383aa038c9c482090065200e0f3880291df44b49d6900091db0fac1f48b7c9077268441d82e7139d23ae6eb925f099d23a656689a107ce2b5a473c2c707c1239636786d10a95238e42783508c270a3430985f891c330345d082e915891f1e27d87c682b3141c0ac48df832a484246dc6e511b51cb60dd872c919b144c9ed462b8de218aa007c29d001d0c5e30c83168ddf19ac4664557808a4eca241c6ef0aad01be334806e874f120c1d584eb074e00a4276840a91bb01ec019431b83c60c6a0d9c1b318fd06c60d894cc8e0b00ec38248db85365372409c1cf2b991cb622795a888af1174409400f88ae003a161d1d5058506de1d8872d036d236653e800c91af2e842f18ba284a7052412948d5a0b6447481c88932221234e9c4820b295d225e44b8fac87530ea41e148899112074c1454845a49e12621a8d1d506a110d621a8c3a87ef0fdc42240ff81fe109a468cb3d14b60a5c5c84831860220c2129c02f04a60b72467c0df034d22de45b8732919b093416c48b7954222da125c24b05ad201e60388071581232e55b8bdf1722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2dfc1bd88eb268224bc2ef44d98df61b4412b82d905662c7c26c445584ae05e45b1833916ca2dcc0f28215043a087c03d8523052a19cc07680e92316461448b83df16fe27fc4759269125e2b5422a8ee321fa3d6c3a5c0c70c09115693488cf08aa178c78780c71f1519ce12b817916c60ce42d08b6516e61bec10a821d0e960acc079894109b3148c03d827703ca03cca8780d301aa17142498a7d0ce600340fc84d906f51d2e12b86fb02f2079410a821d043e01ec29186ef11820acc37d807b052a03cca8780d30b8a29f43a588d71dc63d6c598905291af235c552873307d618125c1d50f01e6034c3e7455f825a13d458f918507ba16d20bdcaa702f609dc0fa854a82f7396c079918b0abe067c0cb817a96ff050c04848c189ea1d5c4604b7d88b2113c5fb4b7382f22dae2d3946c96cb51bc0bc4b5ba65e5352533c6f314cd1aee35d8f5e94cf2e7498f8b5b14cd2d8ea36817896ab0f7c1ee85b306cd28261f48c08940b02f44a2c2c707bd24961ed83dd00ae53ca345c9250b51115622a868a925f51540a3892e88ab233c302894508aa2812302c60514112d4606c874c969701ec3e39387129a17c2472c8e504ed07ae5a581eb1fda14247f44899833a0f8444c47cf8df611bc3e78448965f02f41f04b25894e29ea58fc6d10dae095ca2c49db8e12543c45f486b806602f443543e587ca276a526c08b14992b8657081da95d317bc2664adb87a60f02562cc4307d2309a55ac2b301e527be0008de107dd13262649310801f27544fa800f13dd2ace2278982955313049e5823e954346148c5806094a7116422e88b68c3734fc0ca43e587ca276207ec7c70c3603f23c5c02f0aba0dbc529878a951b1a3c34b853694e33c3c20c8f0294af0f7c2f84a4b949600ca508c3eb07ce2dfa504ca1109462822428c851095612bc6204a53899a17442e6955a848f03c412349319262321a518c257098d1d2e3a58fd89443328ca5c4185830a2e5a4f5c1e30dfe13d4a27855e93af1d4425b49c3856650ca4b8c0a5015600ca34ac68f0d2e17bc34a494783c61bfc4b8494181aa0b5a49bd2a3238234ca0c2cb91030a2aa2497d24f28aa13d4383492b97262f941748ab8922b3f747ec861f1fc10f961f283eb13ad23c6aac8aa51282545a46bcaa50e660fac5e4952e91930fa45d248b78d1629c41f48a848de72f24374c9c313a914d6a5686e90de6310a05ec0bd0a69225e02b83e080631b2401845af8d8e16ba3ddd5770e964eb44974615a2f62f020bcc26502f10d761ae86148d2b0c6c26645c5954e11121eccff90832401a037c5cb043a00bc10a821f0b46169c2e28695097a0f641e982c706ae01bc25387ba8ea305c40b581a68d2b1a542e284d90b691cd603b87348d0705ac07882ed034d130e7ad8f5908223d5a218cf1d018e3a321cace99018e3c9a0bcc2b502f106160c28b5e85db024413c417985da08740178215043e0a541ca875103ea07e415382b304ae22dc0bc817102d603a4078868307624bcc00688970012278c94c803281d70b94075417989860ec40bc427d94a62a341748a2082f3126c2188ae325e62accabb8929154a09f42f186ed16e605e45cb48b78936169c97989468ea30e5415984728d07295c5e18bc513c22a8459c44c38936130ca2388c8872b0e544304431886224cc3419193169624dc45b88d722564484842875120c1235e2099127103b187ca9a44318862107c20893ad1ffd1a0e4979576886355dc9d6874a872b0bb41ca843103f20acc12b80e901e211bc225849b043a00bc10f858d26760ddc21c835b06b20d4c01980730be2133c2ef89ff119e194c5ad85e30d0628c440e87bd084e07ac33193ad1d4910c60fc82b308610e56176821d005e07e4159825708620e541bb48cb818e3152218c2ed0d2a0874017825706ee10c423748b7a036409481b8fab202d10c621c843306b2177c266439588de131445b84be85db0e540fc821d052a0ad415382b305da03a41be92f3047e106c56288ef086219fc45ec9eb17c20fac5f24431843a169c2188b8f0dc6079c18f87850e5227846768ada85db0acc15a8395052a235c12b821d042a08fc571841b043e4bcc4658941117a0bb2465c5a7171e2ad41718b6a85db0bb446548d7872a21860fc837c8837106c574478b805e168c13d86a8872b04b415a84730f16087410f80f101d20a9c15a812d03f207d448a88f108de112c017841523262d2c0ec87430f260ddc1ad8353028200cc0bd81af11ae233c4ff8adf0952128c2f1839510c22c945aa4915843a095c15a812d03f207d4237933b0b4600bc48a86a90d8e1b242ef8863099923c699d846e8f170ad415984730f1607e40fa8215043a087c58f8415232607643a187931696235c479832d165e2d44063892b02b623c25a8cf6f082e3d925a5c1eb0a2e143489d4b1fa67651523c5c21d042a2c7c15982b503f20a5412b878b08e52c9e5228aa9172a537c593478ba88e1e2a4efc9df07d22eaa46bcf0512d2031c51e8d7320751e2e017846f0f160ddc45bc5a508720d6442c84ce8f17112c45b8b3d0f16235a59ecfe1275a439a59bc35306ed2cc6063957a963f168c15982b503f207d410e802f08de11cc48a86a90d92218c26686a90d8e095c99d85de922b1b4448a4415963e10545984b33818e3c8a594c4d3249d) (ReplayFast.packedGroup 6 0x1ec1d884c3097e511c094826915aa25cc07786c1125e13d453d88eb964a0dbc0fb89ce898703b408a4363842a169449781fb036e4ca4033424f929a0f7412780bc836f16841b1813f03de133a08ac4c3036e00c446c811491d3294c4ff48d9875a0ce41dd852300f6168410a832f02f61c3c8c2918b01d22dfc01985c511af0db40fb80608b8b07ec699837a822b06dc430821f042a00c42d285a10b4e09a406b84c3036e01ec37d85c5034a462c25b83750f222afc08a45c580f62b5446b86c10b8a29f2427c51b0da5157e1ab886a865f213c19744c382f609a410a8031036e157c0bd8269006216942d085a7077a0edc0db807b06fa1e442ae88d7099e52bc3778891167a130c4568955018e468a2afc17b042a12d4078951f077a0edc1d8807b06fa1e442ae84cf0bae235c2af8a7c91af0fdc4ae4849815e52e2421c29d1655200e4218af686af0d5c597479192820924267478f88de080c224474b964223b44dc470f8672558a176c19b03460bb20dbc21f036d1bce0fc83768d1723a455583eb1331176e56984ab093a26720dbc68b08de176c225803100f6169c2d085a502f6085437d831704d2558c38486c109122a9c19c8449125e0f040cd855d036e133c1c6824d07ee235c4aa468b88de176c01883b100f6169c2d085a502f6085437d84bf062e09a43608aa709121e44a4e80d7089206942d846839d4a40343a58f308133031c04c4661807a1e3a318ce9f1d4a108474a43f787ee26ec1f5878c8bb700c403d817b0b4216942378317015e169c13486fb0bb62a9c8c5848911d61122244c36b06de12222edc4b504060ec413485a10b4a11bc18b85a70df618c42d085a508de169c37d8aa703f615741b784cf0892101c2ed81a502221fa2318c3b703ee12222d4c0d30891168e8c190b2899b1e8c237448982f224bc1bb8313157e1e8a229c8a5051d0a2605e83de80df107cab4403182f601bc076803080cf07dca28403184d20a24037821525ba087ca3680f100f6019c22982490be2504410180e901e202f45bf803306ae0f8c36f803102e21a0c24444538b46167c26689730c2e0cbe452832e80cf01bc1448269042a4b7410f85a30b3e51b4074807b00ce09242eb85dd1c0a512c229918b2a5212262378a7d0db24302229c26900f601bc07482890b3e168c10a92dd00ce09242ee8e0508a60084a2585d70cc2163424d81710d3a13d40f9807b03f6153424486df034a18c42e288d8891301ec07880e9017a461c42482470b56235422586d90de62e744018c0280cf25cc12a831700ce512a144c06f043e0a248c282150f8e03a4078807b091216a49c3857b16fe4cbc01989730a9713042f8448980de087c1449185042a51b407480f100f6146c2448b7f006607ec0f6892e891313ac10f806f0512461410a87c701e201ec8c38489288e25cc98b839b87360b7a244c2690f8e51b4101944b091225cc2a5823e89130914a9386cf0da20f84318835314fa1b643284289843e08543e393e100de01ec0b584bb288e25cc14487c712164e1c345833f0c322112144c7c70976511c4b993e104d21bec07480f100f60a24365875085130a24142848902090aa60f186ff05511b2e05e85f08b5f1b1c553454b88de0d4c38744c183da043c05c4255909e09dc163855d03de0d542a5414f8382528207ec1f706f901be0bd80fd04aa1f1c037946d029e11bc99081f709824d941bb44c195ba4ce20a7c17b04d209143e393e1098a242ca3680d700f603bc094812b08ca268420484c103f607b443f94f7017a1b2c0a785e50fc63c144b480c7118103f60bd825500de1f1c9f0890b01fa12dc0f981fb0983158c1b78b4a81fb1beca36846501fa24ba12ac06f00f6167c2d18255109e0c5c197810708dd095610a85a302f601bca36826901ae1b0412a846f13a213042d78031125e0dbc1c285f0898309a4941844b09362d6c533425584d251b406b807b01de1304364825503f60dbc59785f091e710548c981d90e861c5c03686a991e63c12260c12904d21b0406b928328da1aa425e8b5b12e613d412a81fb06de130401080b900c250e40ce8218898303bc03d887f164a0e6e1cd85f084ab07dc497406fa8da01bc0bd84c104a9122614888a509120e6ca7e81ac89831f1c9f086fb121601ec262837d0ac607dc162938726422ca43da8aa884ab01bc10a817b0f8e09a406b8255288e1304134888f8d8208fa037d46d042a01bc0bd8269134a1b044e8888e80df168c2cf807b01de01bc58fc10715ab213c197406f82f6064410a924326be09a44b986c10bae08fc34e806f06e92b2659993ad15910e667b88f8d1e560e647414809a1a6431c30f90ce8feb07dc99047e98fd207ec2ae88090fe9274636c89a582f601eca8884cd128315740f781fa925f0ddc48bcd3303f523ae10a86c091ab50d422048c1aa5e26444e882e3134922fe17489d28f9f1aec20b8ee1018e3d62339cc0b07d22fca2efc8d5173d157e45f955f088905ee0bc852326ba0ad40bd44d9a1da43cc82a8893205d11561aa85b307b505ee0bc8b63067216845b28b730df6079410e821f00f6148c22a928b025a0dac237817b0da21b7c2af8b8323164a9492c87ce82f701ec0bd445584ae05e45b183390b422d945b981e5042a087410f807b0a46115436b86d103f21364074918b230a)) (q (ReplayFast.packedGroup 6 0x1de62de90e48ecf4c84158846a8e6b16bc224469fa33e1a7a366c6cd25e11cce92380008e5721bcabf470f8c4a539a386c4f509da159c49346e1a54607ea284c509201e143c80845098a1a142428390128cb715c432d469f8dde09da34ec1dd198224f206dc1a701b6022a34bc02f05b61cac472449383ce124a34ac1e70d2a06e44ec469583ce124c5274689818e27ba1f2c3e5174e0fac4644683856a11ba302c8bb1739124e0e0885c874b0e94249460181da13122cfc01700460d5a2a9ca35149114b62f188ce8123064446f80908a0b087401844c3863607ca21ac36b07b90d2e0148253041d0cbe4768b8685af122c9c68a7a85a74e240f794ae85070b5c9be86e084531e8c443846e836f25648f9417b8cf20dd2018c031022b09940bd409985da110a018c21f042a01ec04c81150a4600c42d385a1076e0eb419c832f036e08a42fc9231067201ec2e2836d03ee0a0c16988df0322039c28242d387ee27cc07980c905a63b2441c901f208e1cd47a442d3912223047a780c71da50a0e8c5918500c20a0a114c11500620ce41d6807b0b42148c10a821f065e0edc04c88d911be0644073834b0b8a024446b8032836f15942e24031822a02640db9289006106de9448394822b026410f8215022a06dc16985a70b4208a4290807b0bf231849c6848b0b9a48c421a852d07ee25744aa84c3112114b69af86fb07820dd490084d08987462c4ab443581fa254a114c07b022a148416985a7036e31842d08099076208549c687bb0bf2173424584350df629f446a8228886b169c0c880ed08690b4e08a807b0986167c16985ef109e07ea261c1b727960452248cfd108223f5a1a2c50d276a154a0dbc56501320df208ac099043e01ec1ca811500624d7c2d085a50322169c0db81fb04d203b42ae884f295e0dd421a83c10df648041a2443587620ff653d84be872b159432641b781fa026610f821500f60e5404c8521036e0dac1b881fb03c61bfc16981e504aa168419c832f124a0ff42fc86fb0b090ff60fd892503c61bfc03d8469024207c414181c704410cae19584c284431c2411080f285074614074890684ab4f2c3d8863d0c6a172a102caa511820fac39941cf894a12bc21a41b780f60e5404c81b7039e087c10a828303f61574574836f0a4201ec2fc93cb0b9a173c91883c104aa1bec1fe88ad0f3e2b24386860519f60e34984820487fb2a9446083eb1599095612a88c1115a3f6c8708381205d0a0e03d8395013206dc29081f705a60ddc4978c610bf208e4a4c846e84ab09549d68aee84ab3bcc0638f68836f148410f856508c618f40db81fb06ee24bc03381a506aa243412a828315b613421cdc8cf09522b621ccc3e9169d073e04c821f072a462c290807b036e073c2fc80ed0b9a52ac344892f06de1e3a0e7c21f0a42462c0db825f230a167c34b8889125e07dc1b7878b00c2071456341b78aca118c31e863503f60ddc497806706aa0a3c48682830ba6133a04cc395043e12442b284691056242404c81b706d6073a1b1c0472ac5073e291870f169506de04c8395043e12442b2882b1212118c10a807b125e183c0db826908121e444598acd0f9e27c20dbc92f043e01ec13494ed08121e4435487e312d2031c4cd4099872a087c24885651056242427384630c3a085403d815523164614997826901e210246a8809906d60794291946d07c22dfc0db89730b86073c30288cf0952128c3e78ad11761073e1cc83630cc21a0c7fd8ff11f5e3fd48048509065214b4a0c81cf0aee4bda1b1c07700f2418a04cc21f09220e54231856503d620ac13484091aa2087c0788215265e462c0aa890900f624bc1b1860f05be01cc04c86050c02250c3e74099882a1aa404c8968872b01ec1ca846307360ff41db85a10d3e14844408565024211543b343fd8d3e148444084bb121650b43e3884487370e542b2807b07360edc497879104d10e6e03d83950aca0ff44158463042a2d6c25d84c5285a0e6c24c8489881209a21cdc07b0aca0ff43e3897301e2183c1cd43fd8b3e1a741fe4395843e085403d84910bc21a7c29093c918c24f2c2458881271a17342e79231076e12241ca80ef256204a425f892f11d612621cac44b086207dc1b789391182063c552892903720fa43768a9d072a4eb48c981d9157a1cec063876110f910c60fd8377047211ba1cac39508621d4c15e8f1f018e3a3a244c21f042a03b4078846f0df61224176844888471ac421144f990861de2169c1d30d29035606a84f88117022c1694873855623fa396c29d0e5902fe05f92e68b67029c994435d8b660d72433c58915291f56337897e8853075c3ea4101820210a21e8c29b07a1211619f884490bf222c42f401f83aa007a41ac6d710e51fa62c188c48847183c43342f788460bda265c02f0995028e14a80a28ef7087c24844c391362b2a248c0310fd20eb419c807b022a08541a585a10b4e0dc41b583b70a4611940bd81fb098620d4134832f046a1024248868b13fe233c190832b0ef6178c836914727e6454a248d295111a124241acd8d036e24923f4c11508ca045c018807b0b4e16842d2821502f21bec4cc83c1106a07dc4278a470dde09a444686c1082a23cc9d68049000a21fc1c887e8906b24bc0fd8377110e250403383d31069266608a8179042a00c42d285a10b4e) (q (ReplayFast.packedGroup 6 0x25f41f58a5c9097212c5ef86f7172924ee5c883eb1725248649086f50dd6302a490cb9f0dce2e8a454c3c30c291c162858704912b00e40ee8d730e760fa449d407980f200dc063817725dd21669df87358e7a469439a4705a54e002c3824757a5b247723a4c51f23851cd628685bd22ee1e821fdd49d28560f8c36783fa8b97031c4544521877a10e609891f3008605d44a1895886cf184442c434f8a42017c2a48367087234dc0e9863d0b9609dc2e9864682ef46cc3cb8051079a05dc1a746dd84f21cd20e8c1d127bd110e019800904f234ec22146d5912a4132087c10f0515168e36a85a321a51b5636a90c3083242b236ad183082e42a20cfc51108ed065e9d68004826327bc0988197033e04b449086ff03c606940d486db008611cc237836b00c2112406c86d52a1d067e09882b3033e00340cb81a50db6010c4908a7d088a276c22380d906b61b560528032833f00340cb86d5033e1b6c02187a925e60d045e984ed075e0ee4a304197856a04c63ab81310e924a2c36e41318dfe078c0fd81a5032e1b6c945800d02624da48ba8a7c92af4fc473247578eae19744f747b1909218523abc6ff03c627bc9c8852522e61d5c9ad826513f207ec0d286db0aca1ec44ab800c93f31bfc0f1936c93df00140498a3a93b3288c85390a10cf642924e8cd91041d273e0f78a469397148454649a5807a38e24d0c5bd1f9526767d28fcd280e3f020a6c14d2485266e12d828c9333211c320442f8a0a10ba2cac59513320b8c4e58b7707d62dd2217c5f3085e05fa4cccb7712ff25fc5604997852205fa4bfc3eb132d140e37c85028b2b16545bb83eb13a9180e2f982b50c050e2694687430e421cec8d9803d0ade01e41c4929f014211d45414969963211024a1c12b0252268249ec525241524e611c92a2924b14749f347119f76249480e8711212a3b1c02789391e8e031ca5f49399f761c4484a8925203a14bc763821f277e425c39e91a529051c463888939210d0e0606383808e23249480e8ec7009e3eec01c893d210a147c4a1806b0e221c0c3cb873d1ada4224ae99173212e4a347a34943927a4214945908f0a3e3b1c7dd8039124a40740638f4703f241d42b987110f2e35b48b99088927b4eb47dd49399f7624e49d690849273147c1b6935c8d5f55ac357438b80160e2a499c0512b8924960fa90751d8e249458e8f46924b031c7dd81f7212a4efc3a187930e2e50748438925211e047c00049259f7607dc84a850d04724a8c1b5892480a70aac0294927818e487ca2e95c4902f031c40b43358a220cd2492ca3d210924361d791ba9213141c2a892bb23b9240628e863f0a8a1c9a2a5c2130b1510fe225843f14f90bf607282fd128e07ea17ec0311212478c12f82fd060a4b6c0728901051219d48c58223051e34fc1e389ed0db2152c239819508dd242625c80e50062240414488ff08e62b7c23748ff86fa185237ec5a70d9b141430a428996d60a241829289015e12e412f82fd078a34fc111454ba1963f1c85e86fd1e9d0a261829583251e13ac0238289044603942a58087231e0bf4214805704ae07ea2a5c30507b21ab4ac182890a96088a355c987149e28a498e8a848a9731cc52b4289860a05d435640e5860a00c407286ad02ea0c1401880e50d5a0f64ac1802f044631cc07480f1051217c2148c02f0df2156c2b08a5481cb039428e8305005e1aac2ae8565006217bc111827703f207dc106925b052212e434c86cd002603c42a580328d9b088c105820d0d9a06543f446cd805e069407480f111fe00ca148c0e5006207e4182802f01da1aac2ae851d0bde088c92d8277041a07dc2b292db230a462c14880e901e200cc030836d06de0d6c1e38a7d0db22572072c1f901c906562f8835303290396182802f00621aac0ba92db0d9a03940fb890925be02bc94489c70aca11bc1fb88b0921302bc0b4816d015614c40d380e90d95241e3748b9c81cb0c1435580a5015602bc017810303ee039447fc0b90be10c7e4ee8bb907d62ed20f3c1e7063d21c661e8bb5141e4c7458846ab90e21be401883050a3a00bc2ad827b0d5612e430a48718a3a0c144798871006203c412f87a904460bf469f83c70c2921c628e85670a7a541403a802f0a8a03b4ab7887091e702bc30a40318b4e0c14018861491db169c95448eb8d8e30ca217c02f085d151634c869109a21512472c0af015646c2314c6f10c5123669798b7a91af03740d344df807a4e7c8f04007800e2332221c44708861b1c367849709bd23564fc86250c464042464d24b047d0a4e0f186ff03a60a4a201c8770845049e0938402867f0e341e0930308aa0cdc19f48c597ba2f245c9417b82f60df2460c2c107c120be8ea828d0ba609da217c42f105d0b2e1658e349177145c57047c98c1a1f22304c51d0c1122c68c690ad2186104486346c98d9222c2459d3610dc1226e01c934c8cb31964360489784c228c2443cd33112e07ca21dc78f08762932441ca1f05d22912440c3bb07721ab22a0c5412401205e2de881681bb10dc06e487d87fe48b242ec20d04451a9e17e8a1c87b31b2436886a680df01bc1ec8932909f400c2de900480df01bc499484588263bba421c3ff043120e65f38b9705322d0a3e7c88324291ec61b895a28f234274853841921311e3e0e9805f00651e2ea5a91d1058d) (ReplayFast.packedGroup 6 0x5fa347c3c50c29183647e8be1095e2ada2c3c51d075a09da162c36b2585032e06586a10b0e00bc16240cb8196242c2bd45878b0e1a3c18c457b858a1474305857b04ed1126306863d091a11220c6c551031a4fea381c507234115ee2bd83188dff161434a412586d6049236fc6572a491b6e282820b04451ad6885909320dd1a9602d81ed01b51a76765866ba75a3a42333c1f906f5190618a9236838b0714901463988d20ae41ca837b122e097c94045f58602526454982f7113d0026004943c8bd3144c94d81dc83bf077c34e45cb8b4e55f22e4c56d0e71110e2f086ac800b001422145b1800a22822cdc0051331161e00289ca8b0b00144a14581800a19022a2c0050a89154e00289008aa300144b4443b800a10ea06ec00501b9036e00280da84ab001412a4221800a0882123c005048d14de00289d68a5f00143a842a5800a0a92291c0050b0d145600285808a2300142c2450b800a1fa227cc005107d13de002863889ab001435a4009800a002219ec0050679134e00285e8891b001424644d1800a166a249c0050b6111de0028536885b001426a43ad800a13421d3c00508590e1e00283868633001418c41ad800a06b20d3c005034d0d0e00288d6868300140b488af02da0022193c37b24150c4e84c909f08224272188c05108ed0a7e9258283800a534426942818cce20c211bc5ef0bee09da119d51310fd083e15a82f302f907fe491894483cb225440041b9805e09dc107866b069506a628891892815069628f91b0831723b40f2417d805e183c3d68c1f29da07bc2fa85ed10b504c614e8b2280d723545288fc680ab00bc10980ad050500361368054800b1bfc0f181a503f60034002806b0cb9003614f800d192e05f40988e7082fb0c4c0358005042a0d0c6ba871f19c904c60d28e6b277e1cf48d295650dfd003614f8313035206940068c8b007204c4732895703ba0c4c035800506821cfc8eb87430e42069400285990cf6395c1dc83ab19b24e547094131834a01ac0028215068604c46b4817d19b104c60d2806b000a0d0c0638cd8801b0a7c0d48131001a313c035800503165654648418b807a0c442c685bd03d228cc69f8c74824b57449ae40f78b92332a006c29f001a112c01c86ff009e0c4c14a81dd103654d45a6873b0e7a1d1c8d2941b284637dc07b81b900d61bfc0e68311031604945af89030e4a1d543b59229050207fc11b400d8dfe14bc006861f04650a7e0988c9d1a5a069469086ff035231541938d27006e0a7a193c06b2b2a0012189c1a50a1a351a14fc5bd0b9506a60238004834b001428f806b26b9065e27c855314e901ae098850500d6065c37f8cdf034a336429794830fde1d149df8c9c834b01ac0cb80050dfe0dc400681f9195e047c64e81a18a262d32035c1970dfe013c01b8505034207e4063806b0e321c0c3f7873d034a39949468d20834b1bfc027852f297e520c69341a1800a069436d8d6106da0dc42b28447001a4d7c53e4197800a1bfc188819706da322c29785051922141c2de855112121fac62f91d71a7e47f463a4197989e0c440cb8d3f042a1bfc6378c75013632420cbcc6f18be06a436f83e1000a1bfc4498c75032e0dc464581a1280e32420d0c0050a460eb47109438832f069436d800d088e0dec0fc856514fa4dac002417987560e9a002c00504c20a7a002c0050342065c1898179043e33dc6d08caf0082077c3a1879303a10c4e14a829f834235820e8c50b1479065e0d086ff03c607ec1328197034246ac00286ff0eca4f4c0988cd91956337c67282230a5e171c0fe83272811065e0d08005062213dc69f81971cca349c95b8c90832f001401f81971a1233ec696856f0d4906860d086ff053e315402781f919ee124c0028313119653ec3e585051a4d06860d08565053e31540fc8cf703a233ec0028515062218fc2f9800d023e28fc52282e514c1145669693c1016d068637f829f18aa013c0fc8493000a045c9af863f1a5a14540d044938eca0a7e0e889ef09260a7c8d581f904d1124e002851928161d0c3c98a3d0009074600293ad000a27bc64e88cb0422315467781d100ee145433141d1807e1bfc62a8cef1a5a013c03b8e3903f2097c38d871d19ee33cc38181d1092624cc687800d1a06287e2e8936494230f8434549eb8d221a6418d49db817a0f72186c30d0bfe29ba4a5d0e50772441a453d10522da19f48b5432f94220cba369c67d0a1e15c49ed87f1040f46b43b08206847b0af411e42078b8e081a04ec325013908c62d6823085570aac01646b1856a193203cc05100f10ed630f8c08874f0e9c8d8801900360ed232dc5130cb51a5638480b08ae717cc45343298d621b4a0a6c02f0299074619481d08a03160caba4493807615ca1abc251163d0096012835686cf14041b340278952009a125c29505f905260a4824a81bf124c34a408b81be022a0a7c1c3029d04060809344848f03b4123483b8cea20ea3cec2c71459093e8e7894a83af075c1274453a3aa114a3b7c79d13b50d5e00b835685370a6c3b74671aa9e29c232acd3313d50d9e27a836688f7195424f847a80ab0154a3e415182a219c4a9349979e424eb47a548a7856a0c044cb46d38c1e0b7a013c1bd08b6009a2dac5630da507560ea93471a7e229a2bcc5790b6928765b387a8941f16f440049f994b6)))) (q (q (ReplayFast.packedGroup 6 0x9942388173005e23cc37983410ce11bce07689588ce30dd4002837a88e303b44ac80ed01d211c4424814688e30ad433880ed02e600bc1a086f308e119c633880ed286519c6057814701d205cc017897106b61bca12ac67104a91fe60148b508fdb01ec59789e28fcb565c30a47c7a51e0db46c6477587220f0a051d0d50146033a395c0c722d11a7e15c839485ef0bdc44f41cd8222258204ec1cd0139191637a86448c9314f440d40dd83460372012c02300490d9e2768366855b0ab442d443b8a2209da0cac1950c29088625b822083a7074c21d46178296210a128c2510e550b5e3f682d68a8b14742a2460580760cd2217c301085d1616017869e89a3010c2c240dd832603721f6c3ed111a134219ec33d0bf1180e4d08fcc8beb17d410d821f221517d67ae821d1f250bde30b85f483cf1bdc93087dd0f12079a0b2ce3505d24b840b241c986025444a7781c90c2e0bda1f1c5e307c516c602385b08b23243c98f829d0dd2280219dd0b70c3e42ea044c6150aca0224944864c811318542c881fb2512139c94784e9067617c41f083db110e022419445df937e2d1c1f58b48852711a43e642559de2211477c403587d229da007c9630bbe0a740078a091001007612a8035052a011c00e8019002e03bc4f68a01115e0a4c29c9495097a179423788ee85271fa42ca92770525148e18e926f0c8910ae18e926f12910a4e5d0927116c1095600b8035003a006443f86d8806b011c14a803504aa24bc30a42558aca18520e8c6fd0ae500d62918295006a07dc2b29321056211b201ac60f0a460a5400b80350c920744215860f00860064107860304ce541c12a822283a30a54291860f006a19240fd81ef0da20a4c12a80430032083c13392cb044500d602385230c7a07ac37c86e304d618740218035003a006400b887f115e083c06f84c50f8e181415087750ee61e4c3a081dd20123cac0e88fe68f8f112c2ca831d0f0e1fa43989277180e2dd425787c08a47148c3e347cd8aca0df2291c04711fe17b41338043003a159406583150a46088a3e3c295072a18523e2c13703651ebe24589728dd7354425b87c488c301ec4ed403f807e464c74a80371e49102e1e083c30b4e12fa141c28308150a4623980ce82ff17cc148817e87c71bac2308c2c84f309e401980bd06be1f941f147a787b6276c06b88f688a721bc229479b87d230ba39ac38f12991c9e04992ae89f31894a2644df82aa137a1d0c43328aa121c9b284f507424d8c02c84f90a6d1c1e31f8371124a14f429d95548dff27ac24546cb8326068c8c585b08ca325f44e98297137917ae699837687074c9c5f1438188e64bcc06741e5829e0c84557418b87061e6a067c0cf1da5032e06591ed0bd61f1a067c0cf0ca243240c595a312b9062e4ae818b2196033c109904b0ae219448648fc70a260db40fb90b503ca40820c5c21f019f1b2c28286cb0ca243247e38f4f03ee40840678381031642aa365cfc71e9e002c86540cf9e9e3f1c063804f019e42f2328c6ff21961534383837d0ca23f1c42c93bf1e9e1cfc8eb91fd0d951c1e37f90cb0ca23f1c01c8859277e3d3c3a1873f0f26475c91291fd2156243485e46ffa3ca031c10a8fc729d6412a378c0370a0e205a365d173217919ce3fc88b687471594180872687430dbc98941a7871a311a046c7cd011a0e8c1d08a81034d198e91683868c8b1bc43758c428b3f26747e544f180a2249a1cdcc1d1b3e2c3a1a1c6450df5051e10d8343008a16440a3938309d647c401780e913b617c21a1c0450126042c058821f00fe4ae48cd8435028e0d0cabe839a8687051c25e8147051212ea0a3c14702ea0d0a253cc0b07d6301a1d2c4350be10d0e0a391c309e2471402292b9277602c40858ca3094e01fc1d2834304310e9610c924b08ca071a0a3c0450dfe4a3c27884ed257201140a3816d014a0e9406c86cb06850e960a38d51074a1b442cf88ae8b230dacac045198e6a4a32081c83f1061001628f9383000a01ecad1837106da011447280a9056607dc073810287371fa42ef8beb0ed219cc4fb40a78e464b242da4005ab46159410d807b06e2011428f839b0b22470c9c19173008a29f40b680e902d2029c002439b8436147c9c18881238645ccad185650aba14641b88045073616460fc9562873701ec0b489ff0e0e14b41cd9162820700cc07980618206237c030428d90de0a3228cc21b0a3e568c1b681f9008a09a48b981d687db21dc26840cfab8a5174067407780ee146433143838ade1ebc3d391d707da0e0c24f859090531194414485b80f613a427989ce8d1b316c1e6868d0f3515de2bb8a0e808318cc28a8586807f00fc01d80411ced206e1b789248017031c28991e110361d0c00593f8907f28bc14e8a38906329045b448278d221a640d6410f83da043a401c803144a289a400cbf10e5a2fa23f7c4af18191fae43b92368fd325fc56144f796fa2fec2268c0489871414111442b885613dc26181fa8fc306ac477476b87c2068c2234765973a2d1c14c8c048d4b015c3524553808607b408987a3085a10a2154c04301ae0aa4a9d42258c7e089403a91ed0aa51d461cb83c48e73112c581430d86ea1852031c06306191c9603191a88e3b018c9ac470b80c61c2a361c0630d851c6e03188268e33018c3f046a18bde17dc163417f856a) (ReplayFast.packedGroup 6 0xa400c80e5006614740868a7d01ba06345438551072e083404c418d8cca1672086c0e1003200348cd830c81c307e4072860b0a7a032c086851d01c2159c1a98033001a16240c4c0a90ee90436072851d0a7a038401981f9005606240fb82770ba6254c065860b021a1dd436c410d81ca00cc05486d881c303940108679030200cc0fc800d0bc215340cb80cf13fe19cc1f280df08be03842ff8b57169e0fa44e040e58ab601ec090863b0c6614542f685650cba032c019800d0a3a01ec30a89e312b60efc3ce9549021a2122020c2ff044500ce01980e50c7601ec0fc800d0ab606341fe8319008219049ad87db2b0d0ff601980e513c601ec0fc800d05810636072803303f2003403d88df1182278a072c0330a3a07e4006856723da14f446f807b11ce278a019c07b03f2003428e80ed0aca00cc1b69289008e064446f825f01ca084c065855d03ee499c24a92df031a039c525808f07fa0f12248c0390d5d063628e827b0922063224ac00d03f2237c03d851d09921fe41068a4a831b4b7c31b818c892313941ee418d8a0251cc1e286990a161512072c03306da4a240fc800d03ee237c023807b01ca02a40738a4a81cb032c058c267044500ce07780e701ca17bc12f82670aca03b403d81f9001a14740c881f711be49340c68213016213042488033039a1254abb4491815217c2208c49108224eb476e81a121c910468169025082240aa248c4911fb1130600681f911be01ec2da851d01da02c40fc9267001a237c076807b0be202a401981cd0fee4b7c26095d91162125447783e513fe176c14c8a9a89831eec24ac65f13fd063612f80e503f200340c8924d00f617bc2da826701da063406582230afe16520c6c07b01ca00340fc88df0bde16d40fb80cb01de039c13385652aee088c1068033039a15fc27b40e584ce07e428e8565001a064407680e5093617e49c685cf092a0caa072c56501ca07dc0658117031a07e400685650322157407683998a3a4e342fc807b0df6131425f83ad14f60e34aec850109850636772902f220e06847ed40e583f200340c880ed0a3a17e43918204816301ec16383df010a07fc05840e18c52346c54c40dda71a0632006c1f9098201ec32480e101ca3634006812910fe07dc05c400d84ce1474260807b0c92038407281b50bde36342ae80dd0e0e032c31f854d073200344aa84d3008647aa269c5ef0b9e13ec03d844b0bc21b7409f80f304a6063c4948aa5197e1bb459194e1153a2cb21cccd8d01e2177a006c2670a3a130403d864901c203940da85cd0ba6173c1e5855d01ba1c1c065863f096e0e640fe861b04261c8ca7683c9026607cc24d800d197e26ec505878d1006031c0af937924510e66260864901c2039428e807b036a17bc1338d8d0c7e130c02185de844b0b9c1718836801b08949d68e8b1d2e003474742259d523bb40068ebe836b1cd42da40e581ca03842ae863f089614742f0854d03f207dc11280ed13fe0f9434581b516460a6412f82670b0a499c3a5927b10ca0e645ab42258c7e112c2f0854d026304c44ff4217838e0882098c3e501be04c433940e58c7e147407285f90df61442072c0e501c2157406e870700f6130428e86990876084c2bf40e581c2037438380cb098214742fe83c9077e174c10b88f481c3249429d80dd0c921afa06ec07b098218fc28e85d1271a4a2c92c80dd0fee0e342da89e281bb147431f938d01ca174406e8649019601ec260894d07860efc11284b32b1a119454381c70046038426945fd8aba244a2efd38d08de4fec36e44c18982185227fcc610c25130631f844b0bc21534260931f0c5a20443c489072b1e473c4f844c18aba0dbc31f851d0a9a130427f93fb06ae177a27fc921271a0a5422585e1121e1b6499c85f927f61734a55882f0346078c35c829d173627545cf8af10bfa02d431384ff04611ae64878c09181a27d45d08b0107d202d4400823107c21d543c082432a3a2de2260c63f0b2201ec2ae863f0be2177c2608237031221fa04dc09b0d39162653280ce81374a2404d865d0d39026e04d836d0d39026e282866b1d960dc419c809b04ce3b5476c8e910a2616241d788451d9d162676a802f019e14741e282230b12023c35c92df081e3b4204dc66b1d963b342828ed907564e447678e7b013607dc7534845843608f61098ec91d5e1a0411e825f1d75210e0f48e90907f232406c823e9063030c0ae469f88d21a7a40dc56116cd205e15c864e8feb11b4067466d896a0b2e1a9838d0fe505fe37e817e84df38d43c081b506120b2c09b826f0e15197e227866c8c3f187c32f460b8a3e0db4ac445878be6560c30a44f386a613cc1bd44b18b0e18ec25845a78a0a02a41e24383870627a22bdc4b3121d032e28280cb0b4e15ec2ad848a8af7182c2f6857a8b4f087401740cb8b4e032a3cdc3af07b502ae05580a510e50e76010839d02f51d965ca82e915751ba6939920524fd177e3b286e9263e0a642ef419793761e341f481968cdb259c4b5879b182119a649889808c8319a433686408df3144cab046f394fa033a337c53d0c15100e232840885eb0bd43d68245298e07bc8bf866f080503ae32b80ea83ff07fc473418183f21fd2080d30b03020344080464f8df217cc32744819c6a474c24044f3828e0dda1b4c4f306d119c630f88ba88e3)) (q (ReplayFast.packedGroup 6 0x84c7ee85131dce00e40ee873f23ae1d0c38b873b089e110482b91b31dce07d4851847521ea01f49b891df02ee0fa41e690ef00020dac08f90fe88eb07d48518ee7075e042c0a380ed21fe047c487444f9fba002c7ae4441a1c64eb47ee43cd87960f341b290ee882311d4ae34335866a0c8e270881e85032dbc37e8280855b195c0cc410d84be17dc086423384de104414a82ad048a043c11942ad88220e0c137884b052a0ab422089c913ce03b44ca83230f0e1f64241444187d62dbc227959305c61102227c7870fb20fac241844181da2ae2156d499055a01ec42589e516da2f7457c85ad08821e043aa880d03c6472c0fd85fb0d8e1b3c36b807509621c745f083010995110619180ed156d10464fc829d07050b560f6823380f608ca137c7cb082211043a7413d882220e42278a6b095e20e420895430822113c53587cb08ee02d409e82d51c6a1e043aa83e9245207f43a9815109022cec14c8bd8827b38d43c1880504de04f45a0447790f62bea227c0ed111511061f5954284e302d438d87250ebe09c4406441197261f2c1f5874e880b502c0ec84fd007a3daa1fec14910f90fe6772910521e643b43469054877f27fc03d865f08ba132433943a98a0a22121d1c23925090e6623786f2872f0a5c9a24387822a07ea1bac65d04d10d6e08a93e486970ae41ad856506b611a41a592810b890d6e02395a106964a043d492c309d2139c4f1888703f50d2e1a5825f0d3d0d2e02382b701ae01ec9ae936916ce52a423389e30dc22cba19ec5170df10c4e15c833d0aca0c4a19ec31308d2193453c8525008e097c1a3837b11be0f7c0fd864725090c4e1898319a6d219743264313a516119c4f1935d2b02197427483ab09ce5612186c70905850b6609b813a85ab2d7c5b8829916350b465e9846b019d0b1e9908409262a492a147cbdd08b6231213ec55b0c99090606c829e846f4fbc12c87d0845f04a409585810d4a0b32112c36b040f03cca8785a908dd080606c884d2495073e3ed86cb146d03460688240836b0ee40ba84c4835b307c49441a584d634ca0cbc05f06f506362b8820682634b2c0d6411ba45a0cf2086c28f1112014c96d93fa82070b54168826881cb047c15140e18376517a030c21f1e963efc10a904901c21d0c390806081c3101469290b3005642ba030c9a5018e3b2a00bc07b002e008403040b1a5be1222041c1ad0a82125a019cab3131500ae07080b1019604341df802b071e0394019854d11d2040a015c02b0aba020c056c07b046d00ae05880cb01c204341e4800d00f600ac28e80e503ee00cc0fc807525e6033c44580ad11c50436072860b0162020c00680e1019601ec01580330a9a046c32e83390206043453e84fb0d660e8c96d411b8cba0394305808301c201ec28e85ef036902c604180e100f6147407280330a9a1a44259869908ee02c430583ab0672046c08186a107b5046e072860b0a3a020c348869908ee00ac019800d021a29f427d92590e99040e2f081308163039401985e10a9a02c40818a7d0262020c28e800d01ca01ec348869908ee0e1c07080cb0bde08dc1ba84b90966248c163854b081502c6072807b006607e400680cf14fa02c4474410380f603940fb803303f24c84058819681c300340fc80e10206033a086c0e50066003428e85b50ba2154453e410381ca00cc4f640e181ca00cc2c840dd82761d74118408384ce020a058c0e5001a1474058837500ea53042d7876a816314f41a98566810702c4041802f0056039401981f9001a14743048c61271a17e49fd80cb03ee173c4a9821306ea0b641a080dd019e224418940dd8206282c11288ad2aee047c20840b1810600bc072803303f21474305938d2722122c630821322e64e3c0fb828d0b0a1ed447280b10206282c11281cf09b102c6072851d0106239424581f9042631842c281f7271e45cc3058033001a033c04d86d513e6224452c92630a26407c44a909a8107020c9448083005e00ac072803303f2003428e890f01620374067895501c2044443a856706b60dd2070c8af08ba238206ec08301ca00cc0fc800d0b1202c6019808301ca07e428e86d903ee13fa041c0e50a3a3184017802b01ca003428e860909164e342fc93fb019617340418375079202c41ad94c9115e0ea41cc40b181ca020c28e81f9005e07dc9fd895301ca00cc06e878d01960f2424d83c3001a14742fc93fb091600ac2f080b125ae07f44b289bb10064a84099830f0b5a02d41178a0b197e1d643ae87550f7a1cc409d878102c2057c06380e107f2109a070c93f023638d413e844f14fd0376072803303f20034379409988a2117450340838a3a03942fc85cf0c12032c9fd848b005600cc19c822325ae0d2c95080f28057039404180330a3a07e401580dd18c207dc9fd895301c20064006809906ea06946c6819681bb0264065802b01ba1a6c3498387046e13ec1d140dd81ba0064070800d01320dd40d280a90b4e023c11140dd81c20064006809906ea06946c6802b0a3a0edc9c886910d321a8c1c38223041a10ea04cc0e501961474a608075010600cc01580192b4218242a293c3077e02141e4408383f200cc00680cf01ca026453e80850102020c01980e1005600a400c80e5001a147406e92f306ea4e3c0d2883504022a1c2204099801a07e406780e10056) (q (ReplayFast.packedGroup 6 0x87410a81490a0a1b3425189e2829f1dec23541338642053a03bc32f139901a6034821f0a0a01dc3668885078101de3f386cc80d301a436683b1043a1212034c6cd076212cc08a80770a0a08742d085a506ae0b5c03483cd0bda4a8c23e89e280d3045436684b3076201dc282821d0b4a16841ab82d7022e12d41de83b709360d6c4468973081212640998191089601a40b08185029f053c27981e482c32a9456b925d156101a62e1861d007e04541908185154a157c14081610f221aec599872f1176179c3178068830b13d42c689e311e256142d594b50c0e061216bd4cf05ae02c4446849880ef1b3425a83bd076e12cc10a8505043a11b40d585d111e2414c7ec8f5b00ee437a2e8c505043a174423681ab1dc5174628288f082df04ac0b781c68b9f07bc21145cd822a222c06745b587c2278a2d7c85514c621a22d4c8090e1e45b431191608b3b27fc14e86728b1311fc25f4587837a163406f95310acf24ec4e9455f8b1a20ec50a4551805e3f422a7c7230faa09da0d8c6e5036113ce0df899e860b185427985f080f701ec182422980f608a2117c07b045d152e03d85de85eb01ec17a454580f61fe221dc07b08750fb603d83ec8a6301ec525451d80f61baa229c07b08a5145e03d87a684f301ec13c450b80f61cd2281c07b0f15140603d87ea851b01ec14640a780f6029a0ffc07b03fd13fe03d88ae868301ec1a044f780f616d2272c07b0db9136e03d887e89a701ec2a8433f80f60cfa267c07b11ed132e03d87c885db01ec17644c980f6157a260c07b12a512e603d8ad4896301ec44c44ab80f62cba251c07b10d5127603d8a04892f01ec59240bd80f602f2123c07b048d125603d85ae891701ec491448980f6291a23fc07b14f511f603d894c88f701ec473447780f621ba23ac07b1149113e03d87b4824301ec09042c180f60b02220c07b0a61108e03d84ce862b01ec18a414180f6050216fc07b05bd0b3603d82cc84f701ec13d410580f6041213bc07b04ed103e65d88cc8363178c0d843ff800216f4aa343d186fe11ea18ec0432ac50c2e362842285b306ac3fa409986160b62019c09900650c163c58b2e85030a0474942b78bba504a140c8ab060a0a0400082b711560ea477482130a3239f215bc8ab056e0c161d48ee8856f000475885710b7a498a148c86711f50a3e01c871285033a4c023828f05023b92147d28b1dc610740158eea8503147c3a483471cfa07a476f424b8c4a506211bc0ed05f9071625a811a8383201c5ea84a317c106f611b8bdd0382092c5c981bd17ca161c55c8a43089a205c5e841bd83822f745c991cf0f0e1dfc3ec824b13c618544f381bd0952286c225844d17a207141488ab8849707045ee8a5d08b608dc5c9828f148612a41e88ab883832f7411b81c114ba116c1258ab917264ee493d820f16dd092e1258be50952297422d8237037a01ec5c993b924ba0b9417a8b6e838303b45ee8ab90956279c0e08b930dee18544f1828124ba0c74225844d0f0e2f443bf829180f606f411b87db11be0fcc32782c117ca464423f8bd685032e4c55c823705c60a04495423797c60a4455c8b93046e2f7422c8a4324ee49ec137892b05ee2dba148c0ed046f54340de8a5d29160a420dec295037a2f745c991cf03861e1c3ec823715720adc5f184ef060a2f9215bc23715720a545ee8b93239e1e1c3ec81bd056e0c0c52e802717c90f462c38be4846f0a545ee8b93239e1e1c3ec84ab09060a3c5f182b914b906f62208be50566297408a8295037a17cc20741bd856629745ee81bd08b611045f28115052a2f8c2398b93051e473c521872d093612743c28ab90c2a2f443568bd707a2381495f8b3f07fe08da220c2b314ba0a545ee845b09522312207c6ad09360a3a1f8c3f308f90f3601581fa87773a4476c93ad0b7a07a47658ed71d9e0eac9d04313904e0f12100c85708e506d62de84db0a0e21020c5c5bd0a9d05de9db921c80fb26541f58ab8805f05dc017865d005e01f49b4800080fb01f47ec844f005e56042de818b005e01f474983b907563c8c5998fd50de20fc47cd89371fa5062e017807d1fb23a4c0c580472b024d7406c865d2b4213b49258915087a113c69e876f06260ee459989e883173f4c0da800103163f6c03e8fd9005e19741e641b5805e4da20c5ce9302f23f540c583b91e462ccc2de83f083175604017c02f03160004283807d1fb23a4c59985bd036a3ef408f87332b9106d60c58001005e3c8c74986f1077500be0c5807d06f601142c68fd9005e06d47ed844108ea45cc2078fd70ba2080223ac07d1fb2113e1e68fda888301f47ec8525079b10747f041b580fa4e441dc891502ea06d4281931e877707d47cd418b86da062c7ed874900fa3f647498f23077605e47eb802b08263f821ddcfd300f23f520c5c07d1fb210740158fe080fb01f4791814707723f6c1dd8fdf075e0114749928b0002062c09282c51fae105c7f0418b8b7a141c7ea8fd31042062c62d407d80fa05de1d48fde80fb4a2c7498093166601f47e9836b02ed01f6049928b00023a4c2de8507166601f20bbc0010b7a279a03ec03722d10006000910b07521102000cee7089e00040fd844100fa11c4085407d9fba144c0008ee70072077439f91d721ea477c39d91b3206235cc1f493710426415a000cee7089e) (ReplayFast.packedGroup 6 0x2a410983af077201143cd84550fe6118423e80bf0da20cac12980f503e60b6610284d885af0a7448742d38a0654e2166c52d13fd0b062ce83e4855f1d54ad842ad854e4c8204cc731026e20c404c429b93be2eea149ca8b18860a6c5ae427b8d1612bc467403b80760c8c30241b5921e1fa448385950002115c0da954680fb01f455b42798b7a06f213ac5191de909ce7f59083198e44a211ecea10b7a3a8a116c7990d1104f6230807108aa04f210bc27b0b1609da10ac1050515004e00980f281b3118406c851683cf515492c861129e907162a88fed0cfa3faa0a9c13710f1037e1d9858880b71d5c90f405786f206f2011c9e3005609940f3826501be00ac4f1825f02a60ddc0238217001217c406f8265005607ec133802313c6097c0a983770a4a13fc057828926fa01045c59539011e083428883c5038a10ea011c26704be008c02b805b0a6e12dc42483c511ea0102029c25f00a613320f4c9e30be215fc26140df84ca278c01580df03cf0dec12f8153874607ea06fc02b025a07ec4f1846525be04a4095844b01be079c292825f008e0ccc4ff80ed0bc217c4073826703d2130c9c883af085a0b340f884d50b0a113c0a941e981da1a2c2f880090426160416688f5078a126c21387b90f7a1efc3aa87d7101e120c0fe81e307361bb40878b530c4e16ec11689111361079e01589e3291e0df41bb81fb08ca4a1206fc1d713c5026e09980ed01bd000e04d82110005026e04d8e7b0436000a04dce910cd63b2c1d48ed91d5e15c40f381e901363b6c4a7929e83d33a443358ecb07523b6475785711dae16f43d04003842a3b6c3358ecb07523b640f48ecf0ade079c76a82810d023a4490e841723ee1fc476880032366104410142158cd63b2c1d481e703d2085476c809b1dae141c767823d1da908561e2928883d30a040f38ed50cd63b2c1d48ed903d20ebc73d82151dae141c2de87150ff61d148f08e90842b079c76a866b1d964a2c04d80cf083a3b6a0f4c1e71daa19ac76583a91db20a0434092890d5a046a0f3c66b1d96079c2928047068e3b3c9c88e7b0752210c76c41e78cd63b2c1d48ed91db6079c1dc8147270a02240678ed70b7a0ed20f3ce911cf600f43358ecb07523b6476d850f03d207741dd8ecf0e7e0eac8eb80890b2e178c604410d821a55f20f2c34b0f9900a600c80292336132496141d786960a4a0a1c1170285073e5628a1683730bcc2a741ab85ce0ab2097c12f038d066e15782f483270454111409b83f2026a00dc01b0a8901c62758070830b03b426840318062478a0bec00923d502362be808c82c30024429414388b6079a09ec0290371046e25389f68223154c99040558436015206ec2af02f901c627d850a80d3155c49e86ac80c30c3c139827501b9002637e8061042a0024282821d0d9a1684088866f062a1bbc034811503ee4c8401583ed0b56119c2a6807111e2161a088c5050012018428d81150dfa00ac10e935d00d21b342d0849503ee4c8410a807113c628646c684db02c22d641c2840703361b441c6952705ad018628283a90222087c36685a50b421bf40348115062e04f4030899712be1a74063870482230e1c4f180690d9a16942d083171a66002424a821d042a1bf428183db070a221c1c68ae302c213d408d400980e201a436681150286066c0c981a30212044c2828215043a16842d2811100560d8c0b084d3001219bc1608b81047d044628280690286044c08881a3070e07cc2a485430b69050e28280690d9a050cade84470c22108a0a1c1430d9a06142a4805f022a108ca55870c830b050c3378386828701a408a8a370286193428d81f70ee208540b0c21d0d820d6a0a1c02b0bda0e1c366805f0a92173c0f9407180d21b3408a8215043e08742d080f102c206141c381cf0286193403885490241050e3668069042a087c10e850501e2073c0c2838702c203b40a181ab069e2d620e7c2ed0762462a0d5c505043a087c0c283870d9a16840b081430242150c31e831b069e17b407882150dfa01a421b83fd1a7a1124acb4143830a0e1c0b086cd0b4a168410a811506b620acad282d30d9a0854282821d01e206141c3811501d206ac0b0882b2b4a03b403484cb26722d640a18973032613d41d341ab8f1e16cc1b2418582c21b3410e821f0a0a03c408a80ed00d216842d28495042a00ac0fb835b264219640c281ab0762462c5ac854107d906ae3668069042a087c10e85a10b4a125428280f102c20454015835b03ee19640c280e9264203b41768b590a7a0fb42bc85b304f106160e7844507620bb20b0c50501da1b3423992f30b4a168403483170b99053e1e984c880d31bf403486cd022a14142d0816103ee053c07880ed08da06ac0c28423062a14ec37d85cd0cc6544c1a841858a0a053c076846d0d9a16940b0802b26ba01a41ad840d047e05840158505022a053c076846d23da192c27a86cd0b4a03c41ad83b12b0e075c4f1414f8d9a169410e8161005614149ae80690dfa0d6c20685a1042a12fc195814f062a1bbc47887e2829f1bf403484bf029e08fa0b0c3a90a0a04540fd92a3043a1bf4034818502c20b5c07681e508da0b642b38a7904650b5e0e084bf11e22a8a0f2c50501d21fb20b0c11503f6087410a86cd0dde108c2a181f102c106160e080f101de12fc23687e082c3))))) (q (q (q (ReplayFast.packedGroup 6 0x43c20b5c20d09a6023c13480d7008e0924423928f01e614bc2d3415181ae011c46e82f90263022c0dc8904800b00ac002412f892a111a01ac035151504b65568ab107d2264a089ce350f0e1cc417484af18ed01764e983eb172100b62b281f7030200b402e88b2814f12dc04981fb08e6029c0f986ff06c624ba053c09308de1c2410994950226014c0968d3f06c61bec09780a70af504be20584bc814f045c237809303f612dc384849b089604bc37184730df61a64259956306c600744979495014d04be09681f329e627442a38934825b525430c813081ab024c06a81fb00b2130c0b5817109aa13fc10680870b0204bc10480ed05fa04b4a9c846f0df6044c32a87af03e504be0b5817109aa118c1238941050a0484134412d82e2016406a84c302d6024c0fd84d509fe1604043808f041a03b417e850501e203a421a8189097604b4058846f048e50ac4a0830a825b074c21b83fa81ab024c0fd89e302d605c426a84ff01e203a402c80d52532185206ac0bd011e11840e98b548127270c04982b504ae04b402c846f01aa1a9c08a822311f6065206ac0d5056a04b4237809303ea045402c8321096a088ca3983c281d752b432285351769035606a8337012612d40fa82b5025a11bc19080f105120d0c1b5816b01d2045414a80590936112c1118283069e0b341f288cf01d62f2403b40d581260dac12b811500b21a9c111861b0be1024e15a8265025a045404988eb13860354023822481ab01640968093138607d415a846f022a035419083c3096651cc0c940d58126270c0fa82b5025a11bc08a826507b2218c384825700b212f444b836701aa04bc27592d6825f496c0c940d5893604b40498265097a225c12b82b508de0d9c4e181f5022a0f6443186750c2e2ad4023852704ee15a40da40a78b2a1fa44878823120d024e262812d01260eac05388bd056a0a9c08a8cbf037a2c9c1ff82e911061d9446d8a96814f099408a80930756149c09682b504ae0ddc23784bf06b20d9c1c98276812704b402c81150786011ca8780d5025e0ccc65f8709056a0a9c12b8265052a126c225836512b606f445e84eb25ae0b6c3298b272a821e143de80930eca178c2134093800216f49604059808605d421c8059025a04bc11081f903ea0dfc4e14059887202a40218387005609a4214821303ee196406b81752ac6576429080930936112c02c853108c206740a880a708d2158c2ae868b01be0f944ff889d11d601dc1978cf517920a644dc415180860e1202cc4390152010c1c3802b04d210a4aec836f00b220641c3836f02ea00ac21c82130896536c1cd8151097d0e6e1348235093623c4099856724ba22f403e94c516d90e1e0ba806903f60e1ca5c831d01a60e6c029892e873705d4a5c80d3008654ecaa4893916b10e1e0fd843901525764021806901ce1e3c1bb838588c2278a1bfc3210d050dce004822308de10bc25f870904be18f431a84c70263541c09843658786011c1b583370a2e08820b3c33d02cd0d7e82f93ad1f610c467f383111fe10d76117822286b751cc1e2435180120f2205dd32d26e64c7405d434f84121f5427243238f563db2190c3531b1a01c450c835d06ee0cdc19c827709ca100446e43178c2a05f44f142f5875a17b437d42d98122136a138c33708a509667978f75281a51320c1c7e70c29052e130899a828b243c4c3818312f609640a58985028a25d44c4867313f20bd44c6817f05c2499492e878708962a7c3bf827105b20dca17ac0090cea12043b484bf0e4d060e4c5897b029626140a2897505ea26344c3848308b21f5c3e1927b062e25e44c1818312ee0a9c0e44317930e05144ba845909061f743c4927b12f225bca4d897685eb05144ba897b05d2052c4c2898b197e0f8c12cc14b130a05144ba84a1130d052e0a5898d028a25d44c4897b197e0ba471a87870fb2261c33989f9095a4974487838d09de2a7c138898a8297243c4be84b3001219cc982814a828b243c0a2898d2b06099417e4145931205144bd89870952499492e867313f21e1c4878459153e19b43bf898b04b226120a2c673062e25ec1728979028a0b8497692a1121e25f44c3800903fe0cdc27b8527159e262c17a845901fa218406787ad13750c5e07480f1017a19ca0b9c47102e609a217ac46f001a2cda176c49b08850b9e91b802b18d10b661bf83f082970e3470e8559096650ec0a582cb27dd0a4680293ad226109c61eb81a32525096623183d706e60d4c0d183f307a20f72129cba913ba0fa45dc40618b5a02d4187806104e107861e38595083505763bc8000803f0a4400f414791f20782025c231101a012a07ac6810cfe3c6a05fc8a7000219fc340916e80d34a2c0a380bf075e278c10d80af271e01a430680a90426011407a88f102921bbc46e8461017a12741af83df08da52a423540bfa71e01140a383b9075e086c109833711ca02fc1b5837102ba1e6c22a87f308c21b4436481f50656094c16c415d82660a540a3844b01261a2c1f28a4305ce22040bf8259049e49b43c380770e6204dc171815c85cf1a2c467827b05d203d61d783b9271e0ccc07a40bf828e086c1b58371017d03d60178281000241548798577129502fe1dc938f017e2204364879b004502fe19b88e504260ebc1dc80bf0d16233c13d83e505d20fe205fc33711ca) (ReplayFast.packedGroup 6 0x1e7c44d4101830203ee35e846e8187097c061800901f6045c29381fb050a07b4135825b183e12e426d820d044602a42ca81eb03b61d043b9883d0546255207dc1c70012149c061864d03f60a140f6825b09720384214804304460df42bf93c3070103e649b861506c2080c2438e1c818709240fd828504b607ec0f681ef0012149c13b85690186136c09580e1885a2172061c009183e030c10281d1021a0804053831d0985030e1408039000200240f581db0e861e4c18e82231a7e551c6fa85e91eae436c1c48918815f16f477a40979cfe09d477b40958d2a256427f40798d160f944ff867329ca233a032d1310c4a44e2019c2d7120d009e23b8cf4803711dc16f401986f629f41a988e8802f0ae4280819110360b6c0dc825f04f9001e00b800713560fac57a401795e6001e00b8079004e049c57e801700f2009c093801b01c200cc057800712da0bdc57289b1053211e43c387310f020acc180800300322a3c0df88b51172019418484db0092025458584c70966097c2e54095827212940af8095012e030c38080fb0e15001e00b8079004e049c0578a8f136206fc21587870e62001c1fa8b0a800f005c03c8027024e006c0578a8f15fa038401983010566002407c81510966001c14c8ae5020e0432003cfbd214a1554289873f23ae001c2e4859881f3005c03c8027024e26c40df842b0f0a1db4070803306020acc004806505ee131c5728281046a0a6413f8fbd03424292070c01700f2009c09380af151e0acc71a82e90f0620140708113095e06ac58581510a720bcc57282992141038600b8079004e049c4d880af151e38d43c38731037e0ba4159849b0f82054417987850eda19d403284bf0a72131c5728235053209fc00184911f7902be076802780ca005c0138a288133178c3c287831016201431386b70331019600b8117004e26c400d80792a161e043bb87850e5202640198301053a002422e872d01c22c1c57282a729360bf43d1800302a225b4547823500ca42947de82c90a26103a04cc017022e009c03c809929ca2a3a04cc017022e009c57e89b1003601e4a8587850e520a7400480af0082117439680e1160e2b9404c949b161634fc25a83c481330a9ca4d87a302a208d41728bcd048501e603c8b108067064c58940278286064a00bc017004e006c1f589ac804f2be400bc01b002e0fac01381e5145200cc0bf8b130aca009c35885e1056a006c00b81bf0c3a1bd41848099160e1144067829715ca03740a8865705ca090c1ea8001123a1e042db83450a561c6204cc0270aca1ac415a81fb04be191c1bd4027802e00cc0bf801b004e0fac5894027856a118c234801b002e06fc01985650a0a009c5148b0701f207ec0f1810115ca183c06e8cf502a20b9412182810f0e1dfc1a68b0b15fa02640588a8f015612d407881d50445040614b839726ae11e2013c01707d6006a00bc03302fe26dc4d8801705760534225846908c605144d780270fae1f0c3b6820f134e0a5c080414d806605fc4d88017029a03b40a2845b056a083c0678297134d05364d8803302fe26dc4c782e926560532019c03313620bfc01981d10312006c37a82e12b261e1c39881bf151e12bc3e082f302a10626589803380360fac0c48033136d062633a82f3002d05360da81448037006c58b8b0f006700241808573029a049c0a1401b83362a440c48a2b0cea2c3c00b80330952006a0cdc18914560ba49958b0e831306f40eb867503262c3a00dc45b17920a5c0cd8ae6802f005c0c489b6802f064c0d381c313662bd4548801b002e2bfa0e1c3eb135626444c784ad036a284c0a241b583ae26b20d3c151034e26ac172932b01da05120d3c15107d62bd417280ed265628aa0a8caed13520fac575414d82fe01e200cc019004208240a6407980f205420a1c15107d62c545158aff15ea0a7499181431521049e0d3819302a20fac57a845901da2a4400483012afa126c3748aed05ee049c57341a7832603b42f08459034e2a4457a84830fae202c3158ae705ee49ec57641a787d605420c9c151006606261f58b1682d713041c9828c82a326d401989b708b226ac0a8898f0602049c4d382a7039249ec4d44151860626ac22c8127134e0a9c11b4127838600242ff8299166a0bb45e44033806626d44d58127028a0a7422f83ce824f00cc09380ed131d049e01989b513560ba422c9276806700cc03cc3eb162900ce01983eb14562bd414e812708be2f24584801b037a126c24f8aff05962c32019c0ed00660fac548403387d62bfc57a801b002f005c0de401b87d60f9c58240179c6a1e1c3ec84ad05d249740138113089a28ac58681a71611004e30792b106190016002936903f20dc4009804706da147c2b281f7002e03b410d82110056141418082d909b60d1c8d887c70ea227fc13d852d077e458a009c1f900564da41b68371000a159410d81f705fe011c00983f7019e000c079950f003600cc0638f4d08263d52009c047002500169b4856503f24da41b885050a3e001401581f70aba088c134804701ae01e40ce88df010e02f40dc826901ae24149908a7d0582033a03cc51f26d20db400281f70aba0dc4282822303f200ac1348151011e083427b94af02d60824244928f0b4e126c076861b2aea0efc1f289ff1422033c14c874b05c6227414090eb00f2)) (q (ReplayFast.packedGroup 6 0x1b41548327022e13a4642889a80db005c00281fb009a030c12f833d01ae011c03f800304b6088c06f820911ba01240368117113501b600286b1019e00640a8404d8186005c002825f008e01fc0fd825b048a07b41438285058601344a380a90102021403686ad10660c14058406d840a297c26290a0809b01cc00286b1067a000c01c81d90e861c5c0fd81e3000e0c3c11181fd041a026c25c80db022e50fc03680b5009a08ac3ae875502761e04127831f107a16bc0ab866081b7033c002801911b1030e00b807f000600e40ec87410efa00140fd81e304b6112c0348223008e035c12f822f06c6055414480d5230a462c4ec80c30202036c0d782930df6038c15d82ef22f9030e00b800504be07ec023822f06c6035403480d705a620ac0618d3301f6118c03d80b10207022428e835a8187097c00b8005105618744ec8155067a011c001803903b21d043fe81fb048a07b414382c31a7e01cc95282030cc23d54aa58f4c810f14346c0407f802e030c081807f000a1714137407f802e001412d80c30206097c0fd8245050e0a14023800503f607b4161826b067a076c3a08773010e251c03f842d015202140e38117054620f410283d914ad021e023800503f607b416182231a7e021c10685810972049c076852f02720cdc2c84139808e1f92093c047000a07ec0f682c3044634fc039826b067a076c3a087730e861c840e38117054620f405185af040a1ab41c491e90a323bf2081c0c3002e00140fd825b00d2088c023822f07ee040600b800500d2097c0fd8223008e08bcab1824500ae34fc239846f066e0652061c017000a030c12f864c8187096c00b800503f601a411182d3008e035c12f834b2ac6030c60f8209059e34cc27f81f1037203ec19b80250be103ee02387ec8187005c002806904be035c11181fb1a7e030c06fc973120a13d467540c3802e0014034825f0696011cab180d5230a07ec0f6828705861a3c2d383a4809716b402540a58fde1fa203ac5ad046220340c38a1702ca268a010c1bd16da0fac4e4401784ae01d4010801704be096c05281750426223a052c02100ea0294004801701da0bf406b825b0446030c37d80df02a215742b1813881bf0fdc1cc40c38012096c111808b04be005c06b881b04fa192c1ca813111a6230c04380c307be1cda061c0ed0b3605c411f40a5802e03b417e825f04b607ec326810080eb092412d825f183e008400b80ed01e2035c0aa8009005a02940fb8181058e29f403a8175047d01d63e7812700ea13dc14893ad0ad205dc899407580ea4b5c0398661275a3d9a052c0f104be096c06f81fa805b1ac43258329005a0c5425580a503d1008601080170186040c07682fd04be035c12d800901f61bec239855d0ac604e411186c102ea0fdc2d14139811604c446181b9010e083494995750925040e00b80ed05fa096c0fd81018552097c06b80090df6149c111808b01c6040c18d81b881c7231c24940c381da040409c402184b6005c0108565028603b407d80c30426256422086c106822d62061c00904b615842ad85650446022c46188a88043005c0a180f101da097c06b825b03f6035415486cb04b600242938223018600840f88130818734cc07180c2828703c412483290c1e029409c81f70c860c541558515041a11d209cc0f104be096c0fd800901bf149c02bc28700ad030e2f58b5880af0a1416f84b9014a217200bc0c3028604e412f825b0322005c10986c100ae0934a2382dd05f61b3c25f9233107d015e12f80090f9e096c0c880570662086441985e50d5a08145514057822e02a426d80491136095200bc0090186015c0a18139002e097c12d819103ee035c11180df049a4bb410484f709b6278c50c826f05a1037e8c980090f9e076c3a187170322045c12d89732712241469f84f509da175c919802108fe078425e93ad0eea19e412a93c7169a40d200bc0ef04be096c0c88565103605fc2ad801712e64e2427d814d0c2a037c11f414d80124b5c1118021011e125c25f81e08273097c12d831d001204e402b80c304b6088c0a6824d041613dc0a8c3f70701050e00481430252030c12f825b0256045c02b87cf03b61d0c38b81510426016421686c109b60124354803900d9054609480ef04b604ac06b82230b02036c48280bd049a082c27b89e28287002412f825b063a050a031c0631389050e061825b00ae088c045813908e615742b1896503720f0c9d6859507ee426209cc00904b6097c18e80570ac2156c06180d704b6088c04581b90285015e0fd80c304be07ac0ed87430e2e34cc0f18007027219341bc805704de16b400180cf0072012c3ac87550eda1e040a88117287e4f1c23c833b172905461378cbf2a82217a09cc0090186097c0f5825b0272084c02c831d022e04ac09486c1085a136c024889b0d5104e60fd825b044604e4077822e829b035c0a1c709120904e6061825b0446022c12f81fb038e0e9c27a852912e6040c18d8139014e1ab437d41398c3a464c9d68d4f1dea44e4089c00b1ed5030e061825b0492044c0158c1f03ee002409c91cb11d60b1c10286688273044c015818103ee0c7400487cf03b61cfc8eb8c1f024e081433a81d114fa1c2496b85690b320a42093c2c70cd1044e0158c1f030207dc00487cf0202045c8e582b111d611ac102836f0502) (q (ReplayFast.packedGroup 6 0x1c8438b873b0f2e011c005804b058a329c7c98f750fa63602025c03d000a002c00b8269067a084400a836b0096037c38f906e8097005c01e826905c217d47a984dd04b1005600b803d04d20c04002833d000e00e40fd81d90e7a46943a187170e761e5c0f1800b127222f40de86e70b5a012c3aa87ff0b82037c6c08f74801700540058061007a005c13483cd03ee0df401e93ad002e09a41e6803919821d0c38b893904f242bc8978575222901860058061042600549d68063002e00f4134800d0072330439e91a50e761d841bb892f143e09ac03f9127125a417432d908080c700f400b800b04d201841098059001a005401c81bd275a144c13c815d20ba018c89a4061802e00f40058269001a005401c8cc10e7a46949d6807f0225002e10d82670102005400593ad0072330439e91a50e7e475c3a087730a2600f44cb809f1ece07dc531818b00c10206133821b04220054040800b03ee4eb401c8cc10e7a469403f8f6a81034eb401c800b007a07ec660873b0ec2144c00b8f6f1e823cec0428f350b8e15c404e8080813f005c7b78f351e963d047b3809b8c46047c9ff40858a263dbc79d8f690cf6103a040cf351e963d047b0868507423d9200ac017007a0054042809b04d24a242928375000a07ec023837b032e171411c826b016202041d78213015211dc1614081807233043a187210e761d84289800b1146020204dc03d000a07ec01c8cc104ce086c00580618e821dcc3a187171ea23e1c2d78575023e3dcc028c1a50545005600b803d010a01841ba836b000a0004034822303fa001c187803d03f6078c01c8cc10e821df43a187170e761d8400b81cb0016026c7a18f73064a01449e39551023a0464062822b0eba04ec06682bf002a08ec09a829705d501860348005007233043a187170016026c04f836b1ee60c9402893c72aa2045c08e8005002e3d0c1338f95008e330439d87610a260bfc10880f3000e3cf406485710f2a103c40983490b7e19dc030409f800a099c034800b1f2a06f42dc85bf037a005c7a185c719ae00f40fd81e3007233043a187170e76144c0e58301117a001c49c858f0cee012c7b9875b064a1b0c29987de813700e40ec873d234a00f4005807f1ea1024e1b5893880e707e4049403da75a045401e80731dee07e401c8a73002e420c159809b0436084caa3905f057a09cc132804302e6543a04dc03d022a01cc77b81f9007229cc0ee87430e2e07d481e804f1c763db2039c073279a1552039c26101360a042aa873b04ca00f400b8ebf1df206347598213007a01cc04dc1a903f2026c01e803919821cf48d2826504c2144c08a809f2bb2024c1be81bd00fe0ffc109913b0f6e05da04fc265002e026c0b98043007a00e4660873d234a0acc03f91352a1e0cb204dc1f9007a00e4660873d234a1d0c390851300fe0a3c7b5407383f23bd428c8e7e807b00141598115002e098401e809f00e60a04132821302e60cf408581db0e761cfc8d691d7017e026c05a40bf802e3b1477f8cdd1d71026e085828123fa005c7808ec1031a3ad2039c0170566098401e809f000a045401c809b000209941098173067a077c085873b0e7e46b48eb80b520de1ad403940b5802e02d4848916d031a41aa05ac681119a46d4832409f877206da04dc085277e1cf48d2873b235a00f4034826103ea045400b8265042605cc06d810b0136027c30f841d2081027e388907119ba455a04dd08d20d233748a740638d02103a01ec26103ea00141598115052a018c140809b1d563c5c742851304ca011c78c803d01263c2c2098f0702f2543c26f8efc807b3c6433e85550e7e475c3a0877d0e861c8401e8513002e3b0c3d28f1102b6205405f809f01420bc4270931d0715026e08a826100c607d4002801709fa1d0c3a087210efa026ca068ead1d0e3b141328f1b016a024c40e8f0c816b0a04789815b060e03d477f82ef05760af469f8eb88137146404d826100c60a0400b8e811cf2099405a8e888137146404d40bf828e1c5478a409b84c20014049826100c613f439f91d70502247c741406383ea001408a809b00c63e4c821804f04ca0cf43d5406381360014130800100c602fc005803903b21cfc8eb80051f0e09947ca921d082615bc7bf81791ef102fe002809b00c6002c7c38f8d083a09947ca4063800a0984049844b000a098404d81f50186099408a86ad0072076439f91d7054e0ad414a80bf0b2e4a7c2b5856d018e16fc0318a168187144c01c81d90e7e475c0028001002e3e347a18f370e2a1a048da88cd1ef23cf469f82bb198e22547bf81251ee502d633e85c70ce1026e9df873d234a1d0c39081f5022a021404d8265018602d206fd3bf0e861c84061c50d051d026e04d8261000a024a04dc08503ea026c06140dba066443c30f910081874efc39e91a50e861c84286811504ca0a3c05acf891f2e187c79c409b810a4efc39e91a50e861c5c39d879703ea0454132809b018602d482040c3822a07d413093bf0e861c5c0618265000a056c0638166818740cc05ac04f1c75026e28680391f2e3e3c6c084171eea04947c04085a77e1cf48d2807e8103005c1478f4280ff16f4a4184e124c501ce9179154802f095c00b406d837a241c98e89e0809b11bc1908078802f005c1d48017000a07ec03f80030186097c19e804d1a66) (ReplayFast.packedGroup 6 0x84412d803b10a217143d18a7d200213141be83ab008e09c201dc1fb01de039c1bd878f074602440a7931e8063002c74f8f2b2012358c7f840298016213a011c00b037a00ec7ef4021801615447ef819f0501005e2de805a802b0ad4159802904ca00f400a807300160ad400b815503ea00540108ea31f46404c805804f08423fac0348e691e5d008600582b5002e00c415982a7002a112c14a802106ee11c41e4890f120e248420a80f708662d12010c00b056a005c018803d03ea0054034836b005e2a84010825701e205041118023023500f615a82ff002d00ee2de8000802f005c159802988e60052010c00b0cfa246a00bc2b3007a005c132800b002a01a4014401f8b7a00ea00bc1f5003e29cc01f8021002e012c0058f2d1d4227f47d040218016008200fc257002a0dac01e82b3038e07d403980470b6211bc25b8207033a088c3678023003e0b6c0ca403d84c60acc0fa803d0029012e2de8334807b002c180804d098a297c08d931f0bc64032014c0730086543c20a402386d60cdc1e28d3f0e461a5a010cf2f1d463e8c4fe8fea802f002c74a8f9d1fd21bc47924015801609941308257002a40147db8fd9200e005c10986d31f59005e00590051d3a400c79481f50de23e7a00ac26504c2005400b82b5022e0994130802108e2010c0118029112223ac3b78a7c805311c412b84b700a9008e2388a2080430ad41308295044607f422e845b10e1005e0058551083e3f8200ac015056627e200ac261002e11c402182b3002a1a5200bc261052a088c0fe82b50566051405d86aa802b002c10982b50cce0df4017833702160ee400a86ad0d9217bc10b83550ce500560c781490dde127403c4011828a2a241f48a74801b002c0a28035018e178c752400b8016087c008400b8016003400b803d00460f3400a80fc802f00f401183cd002e24e40058023005600340258015807a002c01183cd002a0042006c02309ae0042005c011007a002c00b802100524eb477b800d00a20df2006c513275a002c01181db001a1cf477a91a50b7a45dc9314029804200f400b802900be07ec49c804a80bf004401e801700a1012e01e800b000629cc0ed93ad0e7a3bd47788eed234a092a014c0230042003400593ad037a02bc77b4021802200f400b8005008a0ebc0fd802100be152449c833700fd008e01e804b0021008601e8005002201a400b837b04360dd2008c0210022005c01e8060802300840029193007a002c001801703ee00ac3e781dd0e761d0c3a087470ec21c843b98029275a3aa475f8e7f1df2008c13685c706de0d247788011019a188c05093ff1176059415040298c2a008400283c30792005c01e802b04d20c0417f8183097d009607780e7017a14c2011c03d0016000c00b8ea91d7e1a1c77640218012008c01e80292512005c1348021004a002c17f83010c9a000c2c8931f0c02297c2d44029808e0084012803d03f6152402f801703e624e411c83a3066e01941e28453042209a4058849700e200a401e843f00ed00a653c802910e501de0058f0d1d020e2477d407191be52640ff406589160e4409f40638a4a152402f8301042207cc49c83a30672114c245854105e9009601e81fb002e024a010c021004a464c20287430f264e6401e800b00063bc477684f91de90096010803d0016011c001837b143a08cc2b340218042008e00593ad012d008601092890042197413384c3008e149400b802300e2363430d813d098e0eac0128063065603b4074807b0a95018e0058062804b1b249268025096100860108017007a09a417f83010016131452f80639e223a0c28c8f128043005c01e826906020bcc17f833d03b61d0c3d98021066e011c170844b00c60f1406c849b0d16233c1f28e3524ee1e1ca61807680c700f400b826902de084418082f305fe07ec19e81db0e861ecc01083370e7e475c023800b0756018ca878221099e0cfc1958eb71e260564788406387560d2c01c82cd04f63c5201ccd8d071a00e2010c03d002e09a4170844b05fe0bcc18081bd117a1b9c4f1856700fa008430683cb24f604dc0d983ee80730a9426d400b807a005c005803900c3032c9f240398016087c01e81fb0016005c282893900160ea401c81d90e7a46943a187210e2e1cec3cb93ad0072329c7b580871ec100560218185128e1a52005c03d002e0054005805180562c72005c01500c2002c01c803d03f629cc0ee87410ee6018c04093ad052242c4032811f00a1020601e8a73002e086c1349547143e084c9d6835f21060af41394063807200540308a7303ba1cf48d287430e2e1cec3cb800b275a44e46c0911680c3010c01e800503f6018c02f854900c24a2429283af00ff084c00dc1f30152006a031c069000a1d8c030c03d0097005c58e4015801600e401e8017002a018402581f700561f3c0ee87430e821e4c3b993992162420c81e9131013644f2030c0150016018400681f70f9e4eb481e804f0645018600a804b801600e453981dd275a1d0c7b687170e42329a00ac0150cba099c0258039007a00140fd81d90e861c8438b873b0ec2002c00b837b047234cc058826b194e3d142c98f80802b002c01e804b000a028c01c81fb03b21d043b987430e421c5c00a8d3304d6329c7c480e51ea5005600a804b000a0dea025c039000a076439e91a50e86)))) (q (q (ReplayFast.packedGroup 6 0x140088268806b006400985650016007c0158505000a00942b1855d04d2088c0458965140500c60fb8012804b01d4006c9fb0019007e00980190016039c07685650a0a00ac134855d0ac607dc00f836f025604a4201803506ae307c8e580e111d6009410282cd006100d600985630aba006413480050a0a00ce040805904461604098401f801600641348013000a06440dc801d92a201ba008c6c100dd0036032805f009609a433e8421105a01cc2b7803908320adc030400b802600ac10d82110026001428287cf05c200642b2854d05fe0bcc180825b001632fc2b181f7000e0074225836f003e0fdc3d184c102960a2c27d85fb034611ec927803d02d601fc0068011025a0a6c0a986df0362094a008c30f0c8a148c0b18789007e073c1138b850e3500360a28011001a00d42f18054803b1414009800500321594108821b001607dc2b1825b00660fdc08787a309820a3401b8215003a0e3c0bd40378f460e72019c7cf003f000c03a807113fa0142005c30105fe086c00980050a0a0b842b2854d01ce007c225836f08ca04cc37d80eb00160204300817d07ca148c4ff868b0132233a005c11702c2079c005829f091e1fca00fc0e70032045c18082ff0436084400980050a0a159446f81910ac607dc03786fb0016073426d82d9003e10f42a0848c803f0424097839f03cd002e3e7924f28aa09042ec85d502fa131452f80850106002a00cc1f90025005e13082670c99004e282801503f6004c0478017008e118c058801901e2251c06a82230d960b4c00f808100a617aa00fc0d5230a03c423180b106d60f84081882b04be4a2447a83c48033141400a80170026011c23180b103f6078c003817f011e187425b806900ce097c00f82050576037443681f3065612fc29480770066006401b923f09c6034200fc505003d019e0478505002a004c00b817f000e07ec0f1804708c601a4058831d010213140be806680d3071c058844b0a0a0ccc03483630b6200bc11185e106e602cc10281fd268e08ac19580fe808f141400a81fb0026005c326804701d203c44a3822301220de42a4878f041a0482048c0f101d20054326825f14f207ec94484c907460dea023c0170a0a0054047837d0e12011c19485c4811f18e400bc505002d002e00583108113002c0e2402f801600ba043c00b0c0501ae005806a80df002c0374085801618c2040c00b082901fe0058fa880f7002c8cc407980163e7a03bc00b1f7101d60058fbe80e7002c7e4407180163c82032c00b1f79018e0058fe480c3002c7e2405f80163f3202dc00b1d3901560058f3080a3002c7cc404d80164032025c00b1f9d00ee005900a8073002c7e1403780163fea019c00b1fcd00c60058fe08037002c7ec40198016402200bc007002e004c00a81fb03c600dc00c8039046e0354078894701d2130c00d837702461e3c483890f006608240dd8c0d16f20b94018401b807207ec4a384c306d60fdc0f684ff0412006a01cc00b0072012c10980a7079200cc60489f5047a031c01d404b8072130c02181c7171a088200fc00b00020a042a8801f1fbd00e61b1804701e6034c02983f68037186c1604019802a005c00d80390016084c0fd80f101d20dec3c7808f0032400c8028e9d1fe651947944039802a006c00b801306fa002c10981fb06f617142a48047007219d40e481c72a1e34fc11087390796400c8028ff30e063ca201cc00b008e00bc01c804b0db6544c292813f04ed012e005806b0359006e00d837c808b002c140811f1fb1006e00984c3002a07ec4a380130986011400a81fb002e042c1bd81970a920c7426b8525003500e65528891005100de0058013002a000c025804d04263c8401c800b006e3f2c7e6850706d63f04301872a809b130c03480388097005400b8019019d005e00a801703f6004c094812b01de039c0258051085a0132028c0e701de04ac09481fb09861604026c78f06ed012e077812b025203b408b8069098608bc2c0826909b6149494481f103da012c2f780ad24b620a42c183128097002c29285e1005e01a4199813308962e2c07585f927f6081421d92e5079612fc1958f2b045a3a7a00bc37d002a03b407380170426042c025825f0a4a09442e2404b8016011c0fd806b06f61e3c054931e802f005400981fb002e002c26180ed01ce011c46f81fb005e09a4035837b0b8a1e3c122808f041a24a41ab83d9066e295a00bc25f0a4a4a241bd85c500e20e8a009c301002e012c2318469002a07ec17f821b0422071c12d82670e1212dc273853f002624bc01c8067065205f400e4013801611a425b870906d616c4023819d0182004c1d383db09d20d1c947930506563a7c7d78f2b09e23fc2025c0170f9a005410d839504ba07ec1bd8063011100ee0058e771e5a3cbc00f8f248063241c019852313ea30241578780802f099c17f803b002a086c108825b002e00c4218403d920e1fa40198921014a27d43e28b788073002c0018fcb1f9a007c7df4031802e096c1b5803d099a0fda00bc25b03f6119407780e7002e149c497837704520da43c74017801604ac08b82f30a120dac018833700720b34752901320223cc400b8fb2807303bc01c80d8807f148c3c087551b3e01d4611403d8016167a018c00b098a297c80690091f921884018403b85fe002c00a806b0436) (ReplayFast.packedGroup 5 0x34009817f01ba092447880f10059001e005800f000200340088013002a001c479817f117a006400e845b1105001e00a800f001a19340058011000e0b9c0008009044607f400b825f2a4634fc00f8b39121e2094036401f80120f0a00bc1bd02fe006400e83eb19c50056007800d0c9a07ec00580010022004c0bf80090c1e33d406e81ef11e20484055804101e20834439401380ca01144fc401184360034004800b0ae60bfc00b8005062d00360048001001e002c2b981bd117a004400a801f000a00ac04480130019007e005800f0002112c00485730022005400e81fb1a6603a44a380d50446185416980fb0791007645e81bd00320fac4ca8a6913a50066468955900c90056000800b001e004423680090ae622f422580dd03020ab43d1825f055220ac1118d3f003203c406a8057254a149c0e0802f009a19f401d4011801600242b9844b05c20bcc17f8010802723441f586508007002c2394001800207441a580e701da003c001802b03ee156c2b082b10012004c225812b0252119c00a80b7016200ca00ac00b05c20bcc008401380020d2c001802b0012002c07681d10ac2156c07780e7022e003c3258191037223c44f180130c2a128c10d80490041004e004861506a212fc0c1895a8007002c00081d1117a06f40768003002655641f588bf1329004e00480228007074400582e105e6005400b4001800207dc005802b000a000c0078009002623ac8e5801b84de0092009c00b001e000c000802b03ee002400280ed117a0224006826f055a1eb43b38bd30069000600180ef001e002c0fd80010256002423580130f4604441ae4001801e06440fd800301ce03b400580090002006c0098107290a07b408684db003e53fc25c820d003a109200fc00926ba03e49fa80fa80270024009401b83f603b4005801305aa23c2000c00100ca006c31283828007045c007800b05c20874133825b003e00140fb87cf24ce09bc001805114da01ea00fc30105e60b84076800b002a099c007800b00d60e0a00ec0a90b2900661028010802b112c008c1bd00220172009c1bd04de021a008c133037a22f4306807d24de49743c38b6d0e621f02007c11503f20052005c031002600ac00f800b003209a406b8011049213dc00782130086004c2b1855d0032141418e884912b206dc04a816902da271c082931701720234013400f8032004c2b2800b003e00ac0188505000a00941348011049213dc1568c1f0ac615341118d3f003a0dbc2bf847d001d007660f801d04d100d6102801a80230064009800b005600c40028269006a084c00880590cb20202008c03504260064009800b0056)) (q (ReplayFast.packedGroup 2 0xfac95340138016000400181bd000e4bcc008c00900510036003800b001e0e0c00680050006099c035400d85fe002c180821b062d000e0008003000f002c007800d0632003c006881b001600040088009000e156c015826901ae004c00a87b104450056469806e8027003c0088007005609a406b800b0002) (q (ReplayFast.packedGroup 1 0x2c0008007000611cc00280110379000e006800700120004007800b0006004c01581f70f9e005491c8181003500560de80cf00b6018c03c8a0d009e) (ReplayFast.packedGroup 0 0x1c005800125e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34411 : (runProg 6 (evenMask 217) (s34411,get4 s34411 0) p34411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h42 h68 h74 h84 h86 h88 h90 h104 h106 h112
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u90 (R u86 (R u84 Z901 84) 86) 90)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34411 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R Z7283 u82 82),(R u1 Z3 1)⟩,⟨Z1038,(R Z4882 u72 72),Z1038,Z1038⟩,⟨Z2125,(R Z5810 u38 38),Z2125,Z2125⟩,⟨(R u63 Z3030 63),Z6598,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4088 u38 38),Z7594,(R u65 Z225 65)⟩,⟨Z1364,(R Z5047 u112 112),Z1364,Z1364⟩,⟨Z2319,(R Z6011 u68 68),Z2319,Z2319⟩,⟨Z3197,(R Z6726 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),Z4512,Z7725,(R u15 Z531 15)⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5479 u38 38) u87 87),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2538 113),(R Z6196 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3319,(R Z6862 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z728 15),(R Z4743 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1886,(R Z5694 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2738 113),Z6414,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,Z7025,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,Z7338,(R u65 Z24 65)⟩,⟨(R u86 Z1122 86),Z4919,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u42 Z2153 42),(R Z5834 u112 112),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3086,Z6627,Z3086,Z3086⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4158,Z7639,(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5129 u38 38),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2352,(R Z6036 u82 82),Z2352,Z2352⟩,⟨Z3221,(R (R Z6761 u68 68) u82 82),Z3221,Z3221⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4574 u36 36) u112 112),Z7747,(R Z586 u10 10)⟩,⟨Z1659,(R Z5595 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R Z6222 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3378,(R Z6905 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4765 u72 72) u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1918,(R (R Z5723 u38 38) u96 96),Z1918,Z1918⟩,⟨(R u86 Z2789 86),Z6482,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3651,(R Z7185 u82 82),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3976 u72 72),Z7393,(R u1 Z45 1)⟩,⟨(R Z1260 u26 26),Z5000,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2236,(R Z5871 u112 112),Z2236,Z2236⟩,⟨Z3113,Z6675,Z3113,Z3113⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4368 u87 87),Z7673,(R (R Z349 u72 72) u87 87)⟩,⟨Z1455,(R (R Z5161 u38 38) u112 112),Z1455,Z1455⟩,⟨(R Z2398 u112 112),Z6070,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3244 63),(R Z6810 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4636 u112 112),Z7775,(R u79 Z645 79)⟩,⟨(R Z1760 u106 106),(R Z5615 u36 36),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2632 113),Z6264,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,Z6961,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4834 u72 72) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1972 u104 104),(R (R (R Z5758 u36 36) u38 38) u120 120),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2881 u24 24),Z6540,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3718,(R Z7229 u82 82),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4030 u72 72),Z7452,(R Z139 u68 68)⟩,⟨(R u90 (R u74 Z1326 74) 90),(R Z5020 u36 36),(R u90 (R u74 Z1326 74) 90),(R u90 (R u74 Z1326 74) 90)⟩,⟨(R Z2267 u36 36),(R Z5978 u68 68),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3151 127),Z6699,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4476 u36 36),Z7693,(R u65 Z450 65)⟩,⟨Z1500,(R (R Z5432 u87 87) u96 96),Z1500,Z1500⟩,⟨(R u49 Z2514 49),Z6095,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),(R Z6833 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4708,Z7843,(R Z694 u10 10)⟩,⟨Z1812,(R (R Z5654 u38 38) u96 96),Z1812,Z1812⟩,⟨(R u84 Z2688 84),Z6318,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3553,Z6992,Z3553,Z3553⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4859 u36 36) u38 38) u72 72),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2028 u104 104),(R (R Z5785 u36 36) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z6567,Z2965,Z2965⟩,⟨Z3767,(R Z7247 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R Z7287 u82 82),(R u1 Z7 1)⟩,⟨(R u86 Z1057 86),(R (R Z4894 u72 72) u112 112),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2133 u106 106),(R (R Z5814 u38 38) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),Z6610,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4108 u112 112),Z7611,(R u65 Z233 65)⟩,⟨Z1383,(R Z5054 u120 120),Z1383,Z1383⟩,⟨Z2329,(R Z6016 u68 68),Z2329,Z2329⟩,⟨Z3201,(R Z6730 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z545 79),(R Z4534 u96 96),Z7729,(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5496 u87 87) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6202 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z6873 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4748 u72 72) u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1896 u38 38),(R Z5704 u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2745 113),Z6436,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,Z7029,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,Z7345,(R u65 Z28 65)⟩,⟨Z1145,(R (R Z4962 u87 87) u112 112),Z1145,Z1145⟩,⟨Z2189,(R Z5853 u112 112),Z2189,Z2189⟩,⟨Z3093,Z6656,Z3093,Z3093⟩⟩,⟨⟨(R u86 Z283 86),Z4172,Z7646,(R u86 Z283 86)⟩,⟨(R u90 Z1423 90),(R (R Z5138 u36 36) u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u42 Z2360 42),Z6043,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3226,(R Z6769 u68 68),Z3226,Z3226⟩⟩,⟨⟨(R u74 Z595 74),(R Z4588 u36 36),Z7757,(R u74 Z595 74)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5599 u38 38) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6227 u82 82),Z2594,Z2594⟩,⟨Z3434,(R Z6912 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4801 u72 72) u87 87),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1923,(R Z5730 u96 96),Z1923,Z1923⟩,⟨(R Z2800 u120 120),Z6495,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3668,(R Z7192 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z88,(R Z3998 u72 72),Z7424,Z88⟩,⟨(R u90 Z1265 90),(R Z5004 u96 96),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,Z5935,Z2241,Z2241⟩,⟨Z3119,Z6680,Z3119,Z3119⟩⟩,⟨⟨Z406,(R Z4432 u36 36),Z7679,Z406⟩,⟨Z1468,Z5167,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6079,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6818 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4676,Z7803,(R u79 Z656 79)⟩,⟨Z1765,(R (R Z5622 u38 38) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6280,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3500,Z6971,Z3500,Z3500⟩⟩,⟨⟨Z811,(R (R Z4839 u36 36) u72 72),Z811,Z811⟩,⟨(R Z1976 u104 104),(R Z5763 u36 36),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2927 49),Z6550,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3733,(R Z7234 u82 82),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4038 u72 72) u120 120),Z7481,(R Z163 u36 36)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R (R Z5026 u38 38) u120 120),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2288,(R Z5990 u68 68),Z2288,Z2288⟩,⟨(R u127 Z3162 127),Z6704,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 (R u74 Z491 74) 90),Z4484,Z7697,(R u90 (R u74 Z491 74) 90)⟩,⟨Z1516,(R Z5441 u87 87),Z1516,Z1516⟩,⟨(R u113 Z2525 113),Z6100,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),(R Z6837 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4716 u112 112),Z7848,(R u74 Z702 74)⟩,⟨Z1817,(R Z5661 u96 96),Z1817,Z1817⟩,⟨Z2700,Z6338,Z2700,Z2700⟩,⟨Z3561,Z6997,Z3561,Z3561⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4866 u36 36) u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2040 40),(R Z5790 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2987 u26 26),Z6572,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3794,(R Z7254 u82 82),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3864,(R Z7291 u82 82),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4900 u72 72) u112 112),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2138 42),(R Z5824 u112 112),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3056 127),Z6616,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z244,Z4118,Z7627,Z244⟩,⟨Z1392,(R (R Z5099 u87 87) u120 120),Z1392,Z1392⟩,⟨Z2342,(R Z6022 u68 68),Z2342,Z2342⟩,⟨Z3209,(R (R Z6752 u68 68) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4544 u96 96) u120 120),Z7736,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5504 u87 87) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6211 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R Z6878 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z742 79),(R Z4756 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1901,(R (R (R Z5713 u36 36) u96 96) u112 112),Z1901,Z1901⟩,⟨(R Z2774 u38 38),Z6446,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3635,Z7033,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3895 u72 72),Z7350,(R u65 Z32 65)⟩,⟨(R Z1154 u24 24),(R Z4981 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2214,(R Z5858 u112 112),Z2214,Z2214⟩,⟨Z3097,Z6664,Z3097,Z3097⟩⟩,⟨⟨(R Z295 u72 72),Z4186,Z7650,(R Z295 u72 72)⟩,⟨Z1430,(R (R Z5145 u96 96) u120 120),Z1430,Z1430⟩,⟨(R Z2372 u38 38),Z6056,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3232 63),(R Z6782 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z616 u68 68),(R (R Z4608 u38 38) u112 112),Z7761,(R Z616 u68 68)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5604 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2607 49),(R Z6232 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3456,(R Z6916 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z4809 u72 72) u87 87) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1958,(R (R Z5743 u96 96) u112 112),Z1958,Z1958⟩,⟨(R u127 Z2846 127),Z6519,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3692,(R Z7200 u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4006 u72 72) u96 96),Z7436,(R u1 Z92 1)⟩,⟨Z1277,(R (R Z5009 u96 96) u120 120),Z1277,Z1277⟩,⟨(R u42 Z2246 42),(R Z5955 u68 68),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3123,Z6686,Z3123,Z3123⟩⟩,⟨⟨(R u1 Z426 1),(R Z4454 u112 112),Z7683,(R u1 Z426 1)⟩,⟨Z1482,(R Z5183 u112 112),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6084,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z6823 u68 68),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4684 u120 120),Z7811,(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),Z5630,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6288,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3521,Z6979,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4848 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1983 40),(R (R Z5776 u36 36) u120 120),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2946 113),Z6556,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3756,(R Z7238 u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4046 u72 72),Z7488,(R (R Z167 u20 20) u36 36)⟩,⟨Z1349,(R Z5032 u112 112),Z1349,Z1349⟩,⟨(R Z2292 u106 106),(R Z5995 u68 68),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3166 127),Z6710,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 (R u74 Z502 74) 90),Z4496,Z7707,(R u90 (R u74 Z502 74) 90)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R (R Z5455 u38 38) u87 87) u96 96),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2529 113),(R Z6176 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R Z6843 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4726 u120 120),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1858,(R Z5670 u36 36),Z1858,Z1858⟩,⟨(R u49 Z2707 49),Z6343,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,Z7005,Z3582,Z3582⟩⟩,⟨⟨(R u84 Z953 84),(R (R (R Z4872 u38 38) u72 72) u112 112),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5794 u38 38),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3002,Z6587,Z3002,Z3002⟩,⟨Z3810,(R Z7261 u82 82),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3874,Z7321,(R u65 Z20 65)⟩,⟨(R u86 Z1112 86),Z4908,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2144 42),(R Z5829 u120 120),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3063 127),Z6622,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4144,Z7633,(R Z268 u22 22)⟩,⟨Z1401,(R Z5118 u38 38),Z1401,Z1401⟩,⟨Z2347,(R Z6027 u68 68),Z2347,Z2347⟩,⟨Z3215,(R (R Z6756 u68 68) u82 82),Z3215,Z3215⟩⟩,⟨⟨Z573,(R Z4560 u36 36),Z7740,Z573⟩,⟨(R Z1628 u24 24),(R Z5587 u96 96),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2551 49),(R Z6216 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z6882 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z746 79),(R Z4760 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,(R (R Z5717 u38 38) u96 96),Z1911,Z1911⟩,⟨(R (R Z2778 u22 22) u38 38),Z6464,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3644,(R Z7176 u82 82),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3939 u38 38),Z7357,(R u1 Z38 1)⟩,⟨Z1248,(R Z4987 u112 112),Z1248,Z1248⟩,⟨Z2223,(R Z5865 u112 112),Z2223,Z2223⟩,⟨Z3107,Z6670,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4355 u87 87) u112 112),Z7658,(R u15 Z317 15)⟩,⟨(R u84 Z1440 84),(R (R Z5154 u36 36) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2394,Z6064,Z2394,Z2394⟩,⟨(R u63 Z3238 63),(R Z6791 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4620 u38 38),Z7766,(R u15 Z622 15)⟩,⟨Z1751,(R (R Z5608 u36 36) u38 38),Z1751,Z1751⟩,⟨(R u113 Z2621 113),Z6254,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,Z6930,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z763 15),(R Z4826 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1968,(R (R Z5750 u96 96) u120 120),Z1968,Z1968⟩,⟨(R u40 Z2862 40),Z6535,(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3707,(R Z7223 u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4016 u38 38) u72 72),Z7445,(R u65 Z127 65)⟩,⟨(R u90 Z1318 90),(R Z5015 u36 36),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u42 Z2254 42),(R (R Z5964 u68 68) u82 82),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3137 63),Z6691,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4466,Z7688,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1495,(R Z5188 u112 112),Z1495,Z1495⟩,⟨Z2477,Z6090,Z2477,Z2477⟩,⟨(R u127 Z3258 127),(R Z6827 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z685,(R Z4694 u112 112),Z7833,Z685⟩,⟨Z1799,(R Z5648 u112 112),Z1799,Z1799⟩,⟨Z2681,Z6310,Z2681,Z2681⟩,⟨Z3539,Z6986,Z3539,Z3539⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z4855 u72 72) u96 96) u112 112),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2022,(R Z5781 u36 36),Z2022,Z2022⟩,⟨(R u113 Z2955 113),Z6562,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3762,(R Z7243 u82 82),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4076,Z7579,(R u1 Z201 1)⟩,⟨Z1356,(R Z5043 u112 112),Z1356,Z1356⟩,⟨Z2312,(R Z6000 u68 68),Z2312,Z2312⟩,⟨Z3190,(R Z6718 u68 68),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z519 15),(R Z4504 u120 120),Z7719,(R u15 Z519 15)⟩,⟨(R u86 Z1534 86),(R (R (R Z5469 u36 36) u87 87) u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2533 113),(R Z6188 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z6847 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z717,(R Z4739 u72 72),Z717,Z717⟩,⟨(R Z1868 u68 68),(R Z5678 u38 38),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2727 113),Z6403,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,Z7013,Z3591,Z3591⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z4877 u72 72),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2102,(R (R Z5804 u38 38) u120 120),Z2102,Z2102⟩,⟨(R Z3012 u106 106),Z6594,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3816,(R Z7278 u82 82),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3832,(R Z7284 u82 82),(R u1 Z4 1)⟩,⟨(R Z1044 u22 22),(R (R Z4890 u72 72) u112 112),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2128,(R (R (R Z5811 u38 38) u112 112) u120 120),Z2128,Z2128⟩,⟨(R u63 Z3031 63),Z6599,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4092,Z7595,(R u65 Z226 65)⟩,⟨Z1366,(R Z5048 u120 120),Z1366,Z1366⟩,⟨Z2326,(R Z6012 u68 68),Z2326,Z2326⟩,⟨Z3198,(R Z6727 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4515 u36 36) u96 96),Z7726,(R u79 Z539 79)⟩,⟨(R u90 Z1545 90),(R (R Z5484 u87 87) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2540 113),(R Z6198 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R Z6869 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z4745 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1892 u38 38),(R Z5698 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2739 113),Z6426,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,Z7026,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,Z7341,(R u65 Z25 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z4920,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 (R Z2158 u10 10) 42),(R Z5835 u120 120),(R u42 (R Z2158 u10 10) 42),(R u42 (R Z2158 u10 10) 42)⟩,⟨Z3087,Z6628,Z3087,Z3087⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4166,Z7640,(R (R Z273 u22 22) u38 38)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5134 u112 112),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u42 Z2354 42),Z6038,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3222,(R (R Z6762 u68 68) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R Z587 u10 10),(R (R Z4576 u36 36) u112 112),Z7754,(R Z587 u10 10)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5596,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6223 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3380,(R Z6906 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),(R Z4766 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1919,(R (R Z5724 u38 38) u96 96),Z1919,Z1919⟩,⟨(R u86 Z2797 86),Z6488,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3661,(R Z7186 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3978 u72 72),Z7395,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1261,Z5001,Z1261,Z1261⟩,⟨Z2237,(R Z5872 u120 120),Z2237,Z2237⟩,⟨Z3114,Z6676,Z3114,Z3114⟩⟩,⟨⟨Z354,Z4422,Z7674,Z354⟩,⟨Z1464,(R (R Z5162 u38 38) u120 120),Z1464,Z1464⟩,⟨(R Z2399 u106 106),Z6071,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3247 63),(R Z6815 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4640 u120 120),Z7783,(R u79 Z646 79)⟩,⟨Z1761,(R Z5616 u36 36),Z1761,Z1761⟩,⟨(R u113 Z2633 113),Z6272,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z6968,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z768 15),(R Z4836 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1973 u104 104),(R (R Z5759 u36 36) u38 38),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2912,Z6546,Z2912,Z2912⟩,⟨Z3719,(R Z7230 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z146,(R Z4032 u72 72),Z7464,Z146⟩,⟨(R u90 Z1327 90),(R Z5021 u38 38),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2276,(R Z5980 u68 68),Z2276,Z2276⟩,⟨(R u127 Z3152 127),Z6700,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4478 u38 38),Z7694,(R u65 Z452 65)⟩,⟨Z1503,(R (R Z5433 u36 36) u87 87),Z1503,Z1503⟩,⟨(R u49 Z2515 49),Z6096,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,(R Z6834 u68 68),Z3264,Z3264⟩⟩,⟨⟨Z695,(R (R Z4710 u112 112) u120 120),Z7845,Z695⟩,⟨Z1813,(R Z5658 u96 96),Z1813,Z1813⟩,⟨(R u84 Z2689 84),Z6328,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3555,Z6993,Z3555,Z3555⟩⟩,⟨⟨Z917,(R (R Z4860 u36 36) u72 72),Z917,Z917⟩,⟨Z2029,(R (R Z5786 u36 36) u120 120),Z2029,Z2029⟩,⟨(R u42 Z2977 42),Z6568,(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3773,(R Z7251 u82 82),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3860,(R Z7288 u82 82),(R u1 Z8 1)⟩,⟨(R u86 Z1058 86),(R Z4897 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2134 u106 106),(R (R Z5815 u38 38) u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),Z6611,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4110 u120 120),Z7623,(R u65 Z237 65)⟩,⟨Z1388,(R Z5055 u120 120),Z1388,Z1388⟩,⟨Z2330,(R Z6018 u68 68),Z2330,Z2330⟩,⟨Z3202,(R (R Z6748 u68 68) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4538 u96 96) u112 112),Z7730,(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5499 u87 87) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6203 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z6875 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z735 15),(R Z4749 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1897,(R Z5706 u120 120),Z1897,Z1897⟩,⟨Z2750,Z6438,Z2750,Z2750⟩,⟨Z3620,Z7030,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,Z7347,(R u65 Z29 65)⟩,⟨(R Z1150 u24 24),(R (R Z4963 u87 87) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2191,(R Z5854 u120 120),Z2191,Z2191⟩,⟨Z3094,Z6659,Z3094,Z3094⟩⟩,⟨⟨(R u86 Z290 86),(R Z4174 u112 112),Z7647,(R u86 Z290 86)⟩,⟨(R u90 Z1424 90),(R (R Z5139 u38 38) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u42 Z2361 42),Z6050,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3227,(R Z6776 u68 68),Z3227,Z3227⟩⟩,⟨⟨(R u74 Z604 74),(R Z4600 u38 38),Z7758,(R u74 Z604 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5600 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2596 49),(R Z6228 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,(R Z6913 u82 82),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1955,(R Z5731 u96 96),Z1955,Z1955⟩,⟨Z2806,Z6496,Z2806,Z2806⟩,⟨Z3689,(R Z7196 u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4000 u72 72),Z7429,(R u1 Z89 1)⟩,⟨(R u90 Z1267 90),(R Z5006 u96 96),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2242,Z5938,Z2242,Z2242⟩,⟨Z3120,Z6682,Z3120,Z3120⟩⟩,⟨⟨(R u1 Z420 1),(R Z4436 u38 38),Z7680,(R u1 Z420 1)⟩,⟨Z1470,(R Z5168 u112 112),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6080,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6819 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4678 u112 112),Z7804,(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),(R Z5623 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2645,Z6282,Z2645,Z2645⟩,⟨Z3505,Z6972,Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4840 u38 38) u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1977,(R (R Z5764 u36 36) u112 112),Z1977,Z1977⟩,⟨(R u49 Z2932 49),Z6551,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3735,(R Z7235 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4040 u72 72) u120 120),Z7483,(R (R Z164 u20 20) u36 36)⟩,⟨Z1341,(R Z5027 u38 38),Z1341,Z1341⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5991 u68 68),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3163 127),Z6706,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u74 Z496 74),Z4490,Z7700,(R u74 Z496 74)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5450 u87 87) u112 112),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),(R Z6170 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3268 63),(R Z6838 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4718 u112 112),Z7849,(R u74 Z704 74)⟩,⟨Z1846,(R (R Z5663 u36 36) u38 38),Z1846,Z1846⟩,⟨(R u49 Z2701 49),Z6339,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3572,Z6998,Z3572,Z3572⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4867 u36 36) u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z2050 40),(R Z5791 u38 38),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2992,Z6580,Z2992,Z2992⟩,⟨Z3795,(R Z7255 u82 82),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R Z7292 u82 82),(R u1 Z16 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4901 u72 72) u120 120),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2139 42),(R Z5825 u120 120),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3057 127),Z6618,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z247,Z4120,Z7630,Z247⟩,⟨Z1393,Z5115,Z1393,Z1393⟩,⟨Z2343,(R Z6023 u68 68),Z2343,Z2343⟩,⟨Z3210,(R (R Z6753 u68 68) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),(R Z4546 u96 96),Z7737,(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5505 u87 87) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6212 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3352,(R Z6879 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4757 u72 72) u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1905,(R (R (R Z5714 u36 36) u96 96) u120 120),Z1905,Z1905⟩,⟨(R Z2775 u22 22),Z6454,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3639,Z7034,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3903,Z7351,(R u65 Z34 65)⟩,⟨Z1155,(R Z4982 u38 38),Z1155,Z1155⟩,⟨Z2217,(R Z5859 u112 112),Z2217,Z2217⟩,⟨Z3099,Z6667,Z3099,Z3099⟩⟩,⟨⟨Z300,Z4188,Z7651,Z300⟩,⟨(R u90 (R u84 Z1434 84) 90),(R Z5146 u96 96),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨Z2382,Z6058,Z2382,Z2382⟩,⟨(R u63 Z3233 63),(R Z6783 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R (R Z4610 u38 38) u120 120),Z7762,Z618⟩,⟨Z1712,(R (R Z5605 u96 96) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2608 49),Z6234,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3458,Z6921,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1959,(R (R (R Z5747 u96 96) u112 112) u120 120),Z1959,Z1959⟩,⟨(R u127 Z2849 127),Z6523,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3694,(R Z7201 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4008 u72 72) u96 96),Z7439,(R u1 Z102 1)⟩,⟨Z1280,(R Z5010 u96 96),Z1280,Z1280⟩,⟨Z2248,(R Z5956 u68 68),Z2248,Z2248⟩,⟨Z3124,Z6687,Z3124,Z3124⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4456 u112 112),Z7684,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1490,(R Z5184 u120 120),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6087,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6824 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z669,Z4688,Z7814,Z669⟩,⟨Z1796,(R Z5639 u112 112),Z1796,Z1796⟩,⟨(R (R Z2671 u20 20) u36 36),Z6290,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3524,Z6980,Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,(R Z5777 u36 36),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6558,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3758,(R Z7239 u82 82),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z194,(R Z4048 u72 72),Z7567,Z194⟩,⟨Z1350,(R Z5033 u120 120),Z1350,Z1350⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z5996 u68 68),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3175,Z6711,Z3175,Z3175⟩⟩,⟨⟨(R (R u74 Z507 74) u106 106),(R Z4498 u112 112),Z7708,(R (R u74 Z507 74) u106 106)⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R (R Z5460 u87 87) u96 96) u112 112),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u113 Z2530 113),(R Z6182 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R Z6844 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u74 Z714 74),(R Z4728 u120 120),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R Z1865 u104 104),(R Z5671 u36 36),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2713 49),Z6344,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3585,Z7006,Z3585,Z3585⟩⟩,⟨⟨(R Z969 u87 87),(R (R (R Z4873 u38 38) u72 72) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2083,(R Z5795 u38 38),Z2083,Z2083⟩,⟨(R u90 Z3004 90),Z6588,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3811,(R Z7267 u82 82),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3875,Z7322,(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4909,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2147 42),Z5831,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3068,Z6623,Z3068,Z3068⟩⟩,⟨⟨(R Z269 u38 38),(R Z4146 u96 96),Z7634,(R Z269 u38 38)⟩,⟨Z1404,(R Z5123 u112 112),Z1404,Z1404⟩,⟨Z2348,(R Z6028 u68 68),Z2348,Z2348⟩,⟨Z3216,(R (R Z6758 u68 68) u82 82),Z3216,Z3216⟩⟩,⟨⟨Z575,(R Z4568 u36 36),Z7742,Z575⟩,⟨Z1629,(R Z5588 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2568 113),(R Z6218 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3372,(R Z6883 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z747 79),(R Z4762 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,(R (R Z5719 u38 38) u96 96),Z1912,Z1912⟩,⟨(R (R Z2779 u22 22) u38 38),Z6472,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3645,(R Z7177 u82 82),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3963 u120 120),Z7358,(R u1 Z39 1)⟩,⟨(R Z1256 u26 26),(R Z4988 u120 120),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2224,Z5868,Z2224,Z2224⟩,⟨Z3108,Z6671,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4356 u87 87) u112 112),Z7659,(R u15 Z320 15)⟩,⟨Z1447,(R Z5155 u36 36),Z1447,Z1447⟩,⟨(R (R Z2395 u106 106) u112 112),Z6066,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3239 63),(R Z6806 u68 68),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4628,Z7767,(R u15 Z630 15)⟩,⟨Z1754,(R Z5612 u36 36),Z1754,Z1754⟩,⟨(R u113 Z2622 113),Z6256,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z6936,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4827 u72 72) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1969,(R (R Z5751 u96 96) u120 120),Z1969,Z1969⟩,⟨(R u40 Z2865 40),Z6536,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3708,(R Z7226 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4020 u72 72),Z7448,(R u65 Z128 65)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R (R Z5017 u36 36) u112 112),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u42 Z2255 42),(R Z5966 u68 68),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u63 Z3138 63),Z6692,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4468,Z7689,(R u65 Z446 65)⟩,⟨Z1496,(R Z5189 u112 112),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6091,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R Z6828 u68 68),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,(R Z4696 u112 112),Z7836,Z691⟩,⟨Z1800,(R Z5650 u120 120),Z1800,Z1800⟩,⟨(R u84 Z2682 84),Z6311,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3540,Z6987,Z3540,Z3540⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z4856 u72 72) u96 96) u120 120),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z2024 u104 104),(R Z5782 u36 36),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z6563,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3763,(R Z7244 u82 82),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4078 u96 96),Z7585,(R u1 Z211 1)⟩,⟨Z1357,(R Z5044 u120 120),Z1357,Z1357⟩,⟨Z2316,(R Z6007 u68 68),Z2316,Z2316⟩,⟨Z3194,(R Z6719 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z524 15),Z4506,Z7722,(R u15 Z524 15)⟩,⟨(R u86 Z1535 86),(R (R Z5471 u36 36) u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2534 113),(R Z6190 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z6858 u68 68),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z721,(R (R Z4740 u72 72) u96 96),Z721,Z721⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5679 u38 38),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2731 113),Z6410,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,Z7015,Z3595,Z3595⟩⟩,⟨⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R Z4878 u72 72),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨Z2109,(R Z5805 u38 38),Z2109,Z2109⟩,⟨Z3018,Z6595,Z3018,Z3018⟩,⟨Z3817,(R Z7279 u82 82),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3847,(R Z7285 u82 82),(R u1 Z5 1)⟩,⟨(R Z1046 u22 22),(R (R Z4891 u72 72) u120 120),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z5812 u38 38) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3036 63),Z6600,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4104,Z7596,(R u65 Z227 65)⟩,⟨Z1381,(R (R Z5051 u112 112) u120 120),Z1381,Z1381⟩,⟨Z2327,(R Z6014 u68 68),Z2327,Z2327⟩,⟨Z3199,(R Z6728 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4518 u38 38) u96 96),Z7727,(R u79 Z543 79)⟩,⟨(R u86 Z1546 86),(R (R Z5485 u87 87) u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2541,(R Z6199 u82 82),Z2541,Z2541⟩,⟨Z3321,(R Z6870 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),(R Z4746 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1893 u38 38),Z5700,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2743 113),Z6430,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,Z7027,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,Z7343,(R u65 Z26 65)⟩,⟨Z1141,(R Z4953 u87 87),Z1141,Z1141⟩,⟨(R u42 (R Z2159 u10 10) 42),(R Z5836 u120 120),(R u42 (R Z2159 u10 10) 42),(R u42 (R Z2159 u10 10) 42)⟩,⟨Z3091,Z6654,Z3091,Z3091⟩⟩,⟨⟨(R u86 Z281 86),Z4168,Z7641,(R u86 Z281 86)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5135 u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u42 Z2355 42),Z6040,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3224,(R (R Z6763 u68 68) u82 82),Z3224,Z3224⟩⟩,⟨⟨(R Z588 u10 10),(R (R Z4580 u36 36) u120 120),Z7755,(R Z588 u10 10)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5597,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6224 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z6907 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z752 79),(R Z4767 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1920,(R (R Z5728 u96 96) u112 112),Z1920,Z1920⟩,⟨(R u86 Z2798 86),Z6492,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3663,(R Z7190 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3980 u72 72),Z7412,(R u65 Z68 65)⟩,⟨(R u90 Z1262 90),(R (R Z5002 u36 36) u96 96),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2238,Z5915,Z2238,Z2238⟩,⟨Z3116,Z6678,Z3116,Z3116⟩⟩,⟨⟨(R u40 Z360 40),Z4424,Z7677,(R u40 Z360 40)⟩,⟨Z1465,(R Z5163 u38 38),Z1465,Z1465⟩,⟨(R (R Z2400 u106 106) u112 112),Z6072,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3248 127),(R Z6816 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4648,Z7786,(R u79 Z647 79)⟩,⟨(R Z1762 u106 106),(R Z5619 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2634 113),Z6276,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z6969,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z785 79),(R Z4837 u72 72),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z1974 u104 104),(R (R Z5760 u36 36) u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3729,(R Z7232 u82 82),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4034 u72 72) u112 112),Z7465,Z152⟩,⟨(R u90 (R u74 Z1330 74) 90),(R Z5023 u38 38),(R u90 (R u74 Z1330 74) 90),(R u90 (R u74 Z1330 74) 90)⟩,⟨Z2277,(R Z5984 u68 68),Z2277,Z2277⟩,⟨(R u127 Z3153 127),Z6702,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u74 Z486 74),(R Z4480 u38 38),Z7695,(R u74 Z486 74)⟩,⟨Z1504,(R (R Z5439 u87 87) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z6098,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z6835 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z696 u10 10),(R (R Z4712 u112 112) u120 120),Z7846,(R Z696 u10 10)⟩,⟨Z1814,(R (R Z5659 u96 96) u112 112),Z1814,Z1814⟩,⟨(R u84 Z2693 84),Z6330,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3557,Z6995,Z3557,Z3557⟩⟩,⟨⟨Z934,(R (R (R Z4864 u36 36) u72 72) u112 112),Z934,Z934⟩,⟨(R u40 Z2038 40),(R (R Z5787 u36 36) u120 120),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u42 Z2979 42),Z6570,(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3774,(R Z7252 u82 82),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,(R Z7289 u82 82),(R u1 Z9 1)⟩,⟨(R u86 Z1059 86),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2135,(R Z5816 u38 38),Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6612,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4112 u120 120),Z7625,(R u65 Z238 65)⟩,⟨Z1389,Z5056,Z1389,Z1389⟩,⟨Z2338,(R Z6019 u68 68),Z2338,Z2338⟩,⟨Z3203,(R (R Z6749 u68 68) u82 82),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4540 u96 96) u112 112),Z7731,(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5500 u87 87) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6204 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z6876 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z737 15),(R Z4750 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1899,Z5707,Z1899,Z1899⟩,⟨Z2753,Z6442,Z2753,Z2753⟩,⟨Z3632,Z7031,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,Z7348,(R u65 Z30 65)⟩,⟨(R Z1151 u24 24),(R Z4964 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2197,Z5855,Z2197,Z2197⟩,⟨Z3095,Z6660,Z3095,Z3095⟩⟩,⟨⟨(R u86 Z292 86),(R Z4176 u112 112),Z7648,(R u86 Z292 86)⟩,⟨(R u84 Z1428 84),(R Z5140 u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2364,Z6052,Z2364,Z2364⟩,⟨Z3228,(R Z6777 u68 68),Z3228,Z3228⟩⟩,⟨⟨(R u74 Z607 74),(R Z4604 u38 38),Z7759,(R u74 Z607 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5602 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6230 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3451,(R Z6914 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1956,(R (R Z5739 u96 96) u112 112),Z1956,Z1956⟩,⟨(R u63 Z2815 63),Z6511,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3690,(R Z7197 u82 82),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4002 u72 72),Z7432,(R u1 Z90 1)⟩,⟨(R u90 Z1268 90),(R Z5007 u96 96),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u42 Z2243 42),Z5947,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3121,Z6683,Z3121,Z3121⟩⟩,⟨⟨(R u1 Z423 1),Z4440,Z7681,(R u1 Z423 1)⟩,⟨Z1471,(R Z5169 u120 120),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6082,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6820 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4680 u112 112),Z7807,(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),Z5627,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z6284,Z2647,Z2647⟩,⟨Z3506,Z6976,Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4845 u72 72) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1978 40),(R (R Z5765 u36 36) u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2940 113),Z6552,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3739,(R Z7236 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4042 u72 72),Z7485,(R (R Z165 u20 20) u36 36)⟩,⟨Z1343,Z5030,Z1343,Z1343⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z5992 u68 68),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u127 Z3164 127),Z6707,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u90 (R u74 Z497 74) 90),Z4492,Z7701,(R u90 (R u74 Z497 74) 90)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5451 u87 87) u120 120),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2527 113),(R Z6172 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),(R Z6839 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4720 u112 112),Z7850,(R u74 Z708 74)⟩,⟨Z1847,(R (R Z5668 u36 36) u112 112),Z1847,Z1847⟩,⟨(R u49 Z2705 49),Z6340,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,Z6999,Z3575,Z3575⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z4868 u38 38) u72 72),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5792 u38 38) u112 112),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u90 Z2995 90),Z6583,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3799,(R Z7256 u82 82),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z7296,(R u1 Z18 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4902 u72 72) u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2141 42),Z5826,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3061 127),Z6619,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z249,Z4138,Z7631,Z249⟩,⟨Z1394,(R Z5116 u96 96),Z1394,Z1394⟩,⟨Z2344,(R Z6024 u68 68),Z2344,Z2344⟩,⟨Z3211,(R (R Z6754 u68 68) u82 82),Z3211,Z3211⟩⟩,⟨⟨Z562,(R Z4550 u96 96),Z7738,Z562⟩,⟨Z1619,(R (R Z5506 u87 87) u120 120),Z1619,Z1619⟩,⟨(R u49 Z2549 49),(R Z6214 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3353,(R Z6880 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4758 u36 36) u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1906,(R (R Z5715 u36 36) u96 96),Z1906,Z1906⟩,⟨(R (R Z2776 u22 22) u38 38),Z6456,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3641,Z7035,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z35,(R Z3934 u36 36),Z7353,Z35⟩,⟨Z1235,Z4983,Z1235,Z1235⟩,⟨Z2218,(R (R Z5863 u112 112) u120 120),Z2218,Z2218⟩,⟨Z3100,Z6668,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4353 u87 87) u112 112),Z7655,(R u15 Z308 15)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R Z5148 u36 36) u38 38),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨Z2383,Z6062,Z2383,Z2383⟩,⟨(R u63 Z3235 63),(R Z6785 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4611 u38 38) u120 120),Z7763,(R u15 Z620 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5606 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2609 49),Z6248,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3460,Z6922,Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4811 u72 72) u87 87),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1960,(R (R Z5748 u96 96) u112 112),Z1960,Z1960⟩,⟨(R (R Z2855 u87 87) u120 120),Z6524,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3696,(R Z7216 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4012 u36 36) u72 72),Z7440,(R u1 Z104 1)⟩,⟨Z1287,(R Z5011 u96 96),Z1287,Z1287⟩,⟨Z2249,(R (R Z5962 u68 68) u82 82),Z2249,Z2249⟩,⟨(R u63 Z3127 63),Z6688,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4458 u120 120),Z7685,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1491,Z5186,Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6088,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6825 u68 68),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z671,Z4690,Z7815,Z671⟩,⟨Z1797,(R Z5643 u112 112),Z1797,Z1797⟩,⟨(R (R Z2672 u20 20) u36 36),Z6292,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3536,Z6981,Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4850 u38 38) u72 72) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,(R (R Z5779 u36 36) u112 112),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6559,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3759,(R Z7240 u82 82),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4072,Z7577,(R u1 Z199 1)⟩,⟨Z1351,Z5034,Z1351,Z1351⟩,⟨Z2295,(R Z5998 u68 68),Z2295,Z2295⟩,⟨Z3177,Z6712,Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4500 u112 112),Z7709,Z512⟩,⟨(R u90 Z1532 90),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2531 113),(R Z6184 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R Z6845 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u74 Z715 74),(R Z4733 u72 72),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5676 u38 38) u112 112),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u49 Z2718 49),Z6346,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3586,Z7007,Z3586,Z3586⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R (R Z4874 u38 38) u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u42 Z2084 42),(R Z5802 u38 38),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u90 Z3006 90),Z6590,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3813,(R Z7268 u82 82),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3876,Z7331,(R u65 Z22 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4910 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2148 42),(R (R Z5832 u112 112) u120 120),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3071,Z6624,Z3071,Z3071⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4154 u38 38),Z7637,(R (R Z270 u22 22) u38 38)⟩,⟨Z1413,Z5125,Z1413,Z1413⟩,⟨(R u42 Z2349 42),(R Z6034 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3217,(R (R Z6759 u68 68) u82 82),Z3217,Z3217⟩⟩,⟨⟨Z582,(R Z4570 u36 36),Z7743,Z582⟩,⟨(R Z1630 u24 24),(R Z5589 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2569 113),(R Z6219 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3373,(R Z6902 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z748 79),(R Z4763 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1913,(R (R (R Z5721 u38 38) u96 96) u112 112),Z1913,Z1913⟩,⟨Z2787,Z6474,Z2787,Z2787⟩,⟨Z3647,(R Z7178 u82 82),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3971,Z7360,(R u1 Z41 1)⟩,⟨(R Z1257 u26 26),(R Z4991 u96 96),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2229,(R (R Z5869 u112 112) u120 120),Z2229,Z2229⟩,⟨Z3109,Z6672,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4358 u87 87) u120 120),Z7662,(R u79 Z341 79)⟩,⟨Z1452,(R Z5156 u36 36),Z1452,Z1452⟩,⟨(R (R Z2396 u106 106) u112 112),Z6067,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R Z6807 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4632,Z7768,(R u15 Z632 15)⟩,⟨Z1757,(R (R Z5613 u36 36) u112 112),Z1757,Z1757⟩,⟨(R u113 Z2623 113),Z6260,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,Z6943,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4828 u36 36) u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1970,(R Z5752 u96 96),Z1970,Z1970⟩,⟨(R u40 Z2871 40),Z6538,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3710,(R Z7227 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4026 u72 72),Z7450,(R u65 Z129 65)⟩,⟨(R u90 Z1321 90),(R (R Z5018 u36 36) u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u42 Z2258 42),(R Z5968 u68 68),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3139 63),Z6695,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4470 u96 96),Z7691,(R u65 Z447 65)⟩,⟨Z1497,(R Z5191 u120 120),Z1497,Z1497⟩,⟨(R u49 Z2510 49),Z6092,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z6829 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4700 u120 120),Z7839,(R Z692 u10 10)⟩,⟨Z1808,(R Z5651 u120 120),Z1808,Z1808⟩,⟨(R u84 Z2683 84),Z6312,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3542,Z6989,Z3542,Z3542⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z4857 u72 72) u96 96),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2025 u104 104),(R (R (R Z5783 u36 36) u112 112) u120 120),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),Z6564,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3764,(R Z7245 u82 82),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4084 u36 36),Z7586,(R u1 Z213 1)⟩,⟨Z1361,Z5045,Z1361,Z1361⟩,⟨Z2317,(R Z6008 u68 68),Z2317,Z2317⟩,⟨Z3195,(R Z6720 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z525 15),Z4510,Z7723,(R u15 Z525 15)⟩,⟨Z1536,(R (R (R Z5477 u38 38) u87 87) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R Z6194 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R Z6860 u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4741 u36 36) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5683 u112 112),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R u113 Z2732 113),Z6411,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3602,Z7023,Z3602,Z3602⟩⟩,⟨⟨Z1023,(R (R Z4879 u72 72) u112 112),Z1023,Z1023⟩,⟨Z2121,(R (R Z5807 u38 38) u112 112),Z2121,Z2121⟩,⟨(R u63 Z3024 63),Z6596,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3823,(R Z7281 u82 82),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7286 u82 82),(R u1 Z6 1)⟩,⟨(R Z1048 u22 22),(R Z4892 u72 72),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2131 u106 106),(R (R Z5813 u38 38) u112 112),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),Z6608,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4106 u112 112),Z7604,(R u65 Z232 65)⟩,⟨Z1382,(R Z5052 u112 112),Z1382,Z1382⟩,⟨Z2328,(R Z6015 u68 68),Z2328,Z2328⟩,⟨Z3200,(R Z6729 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z544 79),(R Z4530 u96 96),Z7728,(R u79 Z544 79)⟩,⟨Z1553,(R (R Z5495 u87 87) u112 112),Z1553,Z1553⟩,⟨(R u49 Z2542 49),(R Z6200 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,(R Z6871 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4747 u72 72) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1894 u38 38),(R (R Z5702 u112 112) u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2744 113),Z6432,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,Z7028,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,Z7344,(R u65 Z27 65)⟩,⟨Z1142,(R (R Z4955 u87 87) u96 96),Z1142,Z1142⟩,⟨(R u42 (R Z2162 u10 10) 42),Z5837,(R u42 (R Z2162 u10 10) 42),(R u42 (R Z2162 u10 10) 42)⟩,⟨Z3092,Z6655,Z3092,Z3092⟩⟩,⟨⟨Z282,Z4170,Z7642,Z282⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5136,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2358,Z6042,Z2358,Z2358⟩,⟨Z3225,(R Z6767 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z590,(R Z4584 u36 36),Z7756,Z590⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5598 u36 36) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),(R Z6226 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3433,(R Z6909 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4800 u72 72) u87 87),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1922,(R (R Z5729 u96 96) u120 120),Z1922,Z1922⟩,⟨(R u86 Z2799 86),Z6494,(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3665,(R Z7191 u82 82),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z3990 u72 72) u87 87),Z7423,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u90 Z1264 90),(R (R Z5003 u38 38) u96 96),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2240,Z5931,Z2240,Z2240⟩,⟨Z3117,Z6679,Z3117,Z3117⟩⟩,⟨⟨(R u40 Z366 40),(R Z4426 u96 96),Z7678,(R u40 Z366 40)⟩,⟨Z1467,(R Z5164 u38 38),Z1467,Z1467⟩,⟨Z2401,Z6078,Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z6817 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4674,Z7793,(R u79 Z648 79)⟩,⟨(R Z1763 u106 106),(R (R Z5621 u38 38) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2635 113),Z6278,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z6970,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R Z4838 u72 72) u96 96),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨Z1975,(R Z5762 u36 36),Z1975,Z1975⟩,⟨(R u49 Z2921 49),Z6548,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3732,(R Z7233 u82 82),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4036 u72 72) u112 112),Z7479,(R Z162 u20 20)⟩,⟨(R u90 (R u74 Z1333 74) 90),(R (R Z5025 u38 38) u112 112),(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨Z2278,(R Z5986 u68 68),Z2278,Z2278⟩,⟨(R u127 Z3154 127),Z6703,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u90 (R u74 Z488 74) 90),Z4482,Z7696,(R u90 (R u74 Z488 74) 90)⟩,⟨Z1510,(R (R Z5440 u87 87) u120 120),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z6099,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),(R Z6836 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4714 u112 112),Z7847,(R Z697 u10 10)⟩,⟨Z1815,(R (R Z5660 u96 96) u120 120),Z1815,Z1815⟩,⟨(R Z2694 u120 120),Z6336,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3559,Z6996,Z3559,Z3559⟩⟩,⟨⟨Z935,(R (R (R Z4865 u36 36) u72 72) u120 120),Z935,Z935⟩,⟨(R u40 Z2039 40),(R Z5788 u36 36),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u42 Z2982 42),Z6571,(R u42 Z2982 42),(R u42 Z2982 42)⟩,⟨Z3793,(R Z7253 u82 82),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3863,(R Z7290 u82 82),(R u1 Z11 1)⟩,⟨(R Z1075 u87 87),(R (R Z4899 u72 72) u112 112),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u42 Z2137 42),Z5823,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3051 127),Z6615,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4116,Z7626,(R u65 Z239 65)⟩,⟨Z1390,(R (R Z5098 u87 87) u112 112),Z1390,Z1390⟩,⟨Z2339,(R Z6020 u68 68),Z2339,Z2339⟩,⟨Z3208,(R (R Z6751 u68 68) u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4542 u96 96) u120 120),Z7732,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5503 u87 87) u112 112) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6210 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R Z6877 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4753 u72 72) u87 87),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1900,(R (R (R Z5708 u36 36) u38 38) u96 96),Z1900,Z1900⟩,⟨Z2755,Z6444,Z2755,Z2755⟩,⟨Z3633,Z7032,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,Z7349,(R u65 Z31 65)⟩,⟨(R Z1153 u24 24),Z4979,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2212,(R (R Z5857 u112 112) u120 120),Z2212,Z2212⟩,⟨Z3096,Z6663,Z3096,Z3096⟩⟩,⟨⟨(R u86 Z293 86),(R Z4178 u120 120),Z7649,(R u86 Z293 86)⟩,⟨(R u84 Z1429 84),(R (R Z5144 u96 96) u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2367 42),Z6054,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3229,(R Z6781 u68 68),Z3229,Z3229⟩⟩,⟨⟨Z610,(R (R Z4606 u38 38) u112 112),Z7760,Z610⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5603 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2598 49),(R Z6231 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3452,(R Z6915 u82 82),Z3452,Z3452⟩⟩,⟨⟨Z758,(R (R Z4807 u72 72) u87 87),Z758,Z758⟩,⟨Z1957,(R Z5741 u96 96),Z1957,Z1957⟩,⟨(R u63 Z2826 63),Z6514,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3691,(R Z7198 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4004 u72 72),Z7434,(R u1 Z91 1)⟩,⟨(R u90 Z1271 90),(R (R Z5008 u96 96) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u42 Z2245 42),(R Z5954 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3122,Z6684,Z3122,Z3122⟩⟩,⟨⟨(R u1 Z424 1),Z4452,Z7682,(R u1 Z424 1)⟩,⟨Z1479,(R Z5179 u112 112),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6083,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6821 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4682 u120 120),Z7810,(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),(R Z5628 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2669 u20 20),Z6286,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3517,Z6977,Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4846 u72 72) u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1980 40),(R (R Z5775 u36 36) u112 112),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2943 113),Z6555,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3746,(R Z7237 u82 82),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4044 u72 72),Z7486,(R (R Z166 u20 20) u36 36)⟩,⟨Z1344,Z5031,Z1344,Z1344⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5994 u68 68),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u127 Z3165 127),Z6708,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 (R u74 Z499 74) 90),Z4494,Z7702,(R u90 (R u74 Z499 74) 90)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5453 u87 87),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2528 113),(R Z6174 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),(R Z6842 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4724 u120 120),Z7852,(R u74 Z709 74)⟩,⟨Z1852,(R (R Z5669 u36 36) u120 120),Z1852,Z1852⟩,⟨(R u49 Z2706 49),Z6342,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,Z7000,Z3578,Z3578⟩⟩,⟨⟨(R u84 Z952 84),(R (R Z4870 u38 38) u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R (R Z5793 u38 38) u120 120),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u90 Z2998 90),Z6584,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3800,(R Z7260 u82 82),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,Z7297,(R u65 Z19 65)⟩,⟨(R u86 Z1110 86),(R Z4903 u72 72),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u42 Z2142 42),(R Z5828 u112 112),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3062 127),Z6620,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z258,Z4142,Z7632,Z258⟩,⟨Z1400,(R Z5117 u36 36),Z1400,Z1400⟩,⟨Z2345,(R Z6026 u68 68),Z2345,Z2345⟩,⟨Z3214,(R (R Z6755 u68 68) u82 82),Z3214,Z3214⟩⟩,⟨⟨Z565,(R (R Z4556 u36 36) u38 38),Z7739,Z565⟩,⟨(R Z1627 u24 24),(R (R Z5507 u87 87) u120 120),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2550 49),(R Z6215 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,(R Z6881 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4759 u38 38) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1907,(R (R Z5716 u36 36) u96 96),Z1907,Z1907⟩,⟨(R (R Z2777 u22 22) u38 38),Z6460,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3642,Z7036,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3938 u38 38),Z7356,(R u1 Z36 1)⟩,⟨Z1247,Z4986,Z1247,Z1247⟩,⟨Z2219,(R Z5864 u112 112),Z2219,Z2219⟩,⟨Z3105,Z6669,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4354 u87 87) u112 112),Z7657,(R u15 Z314 15)⟩,⟨(R u90 Z1436 90),(R (R Z5153 u36 36) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2384,Z6063,Z2384,Z2384⟩,⟨(R u63 Z3237 63),(R Z6789 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4612 u38 38) u120 120),Z7765,(R u15 Z621 15)⟩,⟨Z1750,(R Z5607 u96 96),Z1750,Z1750⟩,⟨(R u49 Z2610 49),Z6250,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3463,Z6929,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4812 u72 72) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1967,(R (R Z5749 u96 96) u112 112),Z1967,Z1967⟩,⟨Z2860,Z6534,Z2860,Z2860⟩,⟨Z3703,(R Z7222 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4014 u38 38) u72 72),Z7441,(R u65 Z126 65)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R (R Z5012 u36 36) u38 38),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨Z2252,(R (R Z5963 u68 68) u82 82),Z2252,Z2252⟩,⟨(R u63 Z3128 63),Z6690,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4460 u120 120),Z7687,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1494,(R (R Z5187 u112 112) u120 120),Z1494,Z1494⟩,⟨(R u40 Z2465 40),Z6089,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3257 127),(R Z6826 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z679,Z4692,Z7817,Z679⟩,⟨Z1798,(R (R Z5647 u112 112) u120 120),Z1798,Z1798⟩,⟨(R (R Z2673 u20 20) u36 36),Z6298,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3538,Z6982,Z3538,Z3538⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4851 u72 72) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2019,(R (R Z5780 u36 36) u120 120),Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z6560,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3760,(R Z7242 u82 82),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4074,Z7578,(R u1 Z200 1)⟩,⟨Z1355,Z5035,Z1355,Z1355⟩,⟨Z2300,(R Z5999 u68 68),Z2300,Z2300⟩,⟨Z3182,(R (R Z6714 u68 68) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z518 15),(R Z4502 u120 120),Z7718,(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),(R (R Z5462 u87 87) u96 96),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2532 113),(R Z6186 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R Z6846 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u74 Z716 74),(R Z4738 u72 72),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5677 u38 38) u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u49 Z2719 49),Z6348,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7010,Z3589,Z3589⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4875 u38 38) u72 72),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u42 Z2086 42),(R (R Z5803 u38 38) u112 112),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u90 Z3009 90),Z6592,(R u90 Z3009 90),(R u90 Z3009 90)⟩,⟨Z3814,(R Z7271 u82 82),Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,Z7332,(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4911 u36 36),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2150 42),(R Z5833 u112 112),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3085,Z6625,Z3085,Z3085⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4156 u38 38),Z7638,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5128 u36 36),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2351,(R Z6035 u82 82),Z2351,Z2351⟩,⟨Z3220,(R (R Z6760 u68 68) u82 82),Z3220,Z3220⟩⟩,⟨⟨Z585,(R Z4572 u36 36),Z7744,Z585⟩,⟨(R Z1631 u24 24),(R Z5594 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6220 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R Z6904 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4764 u72 72) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1917,(R (R (R Z5722 u38 38) u96 96) u120 120),Z1917,Z1917⟩,⟨(R u86 Z2788 86),Z6476,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3649,(R Z7183 u82 82),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u72 72),Z7365,(R u1 Z42 1)⟩,⟨(R Z1259 u26 26),(R Z4992 u36 36),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2230,(R (R Z5870 u112 112) u120 120),Z2230,Z2230⟩,⟨Z3111,Z6674,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4360 u87 87) u120 120),Z7665,(R u79 Z344 79)⟩,⟨Z1453,(R Z5160 u38 38),Z1453,Z1453⟩,⟨(R (R Z2397 u106 106) u112 112),Z6068,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3242 63),(R Z6808 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4634 u112 112),Z7770,(R u15 Z634 15)⟩,⟨(R Z1759 u106 106),(R (R Z5614 u36 36) u120 120),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2624 113),Z6262,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3491,Z6960,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4829 u38 38) u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1971 u104 104),(R (R (R Z5757 u36 36) u38 38) u112 112),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u40 Z2873 40),Z6539,(R u40 Z2873 40),(R u40 Z2873 40)⟩,⟨Z3713,(R Z7228 u82 82),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4028 u72 72),Z7451,(R u65 Z130 65)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R Z5019 u36 36),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨Z2261,(R Z5970 u68 68),Z2261,Z2261⟩,⟨(R u63 Z3140 63),Z6696,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4474 u36 36),Z7692,(R u65 Z449 65)⟩,⟨Z1499,Z5192,Z1499,Z1499⟩,⟨(R u49 Z2511 49),Z6094,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z6831 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4706,Z7841,(R Z693 u10 10)⟩,⟨Z1809,(R (R Z5653 u36 36) u96 96),Z1809,Z1809⟩,⟨Z2687,Z6314,Z2687,Z2687⟩,⟨Z3543,Z6991,Z3543,Z3543⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4858 u72 72) u96 96),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z2027 u104 104),(R (R Z5784 u36 36) u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,Z6566,Z2961,Z2961⟩,⟨Z3765,(R Z7246 u82 82),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4086 u38 38),Z7592,(R u65 Z221 65)⟩,⟨Z1363,Z5046,Z1363,Z1363⟩,⟨Z2318,(R Z6010 u68 68),Z2318,Z2318⟩,⟨Z3196,(R Z6721 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z530 15),Z4511,Z7724,(R u15 Z530 15)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R (R (R Z5478 u38 38) u87 87) u120 120),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2537 113),(R Z6195 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z6861 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4742 u38 38) u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z5684 u120 120),Z1871,Z1871⟩,⟨(R u113 Z2733 113),Z6412,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,Z7024,Z3613,Z3613⟩⟩,⟨⟨Z1037,(R Z4881 u72 72),Z1037,Z1037⟩,⟨Z2122,(R (R Z5808 u38 38) u120 120),Z2122,Z2122⟩,⟨(R u63 Z3025 63),Z6597,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3826,(R Z7282 u82 82),Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34411 ok34411)
