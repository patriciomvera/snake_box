import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s19430 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857237147676) (lf 155655) (lf 155655)) (node (lf 9224227824150620029098) (lf 990899676537126980) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66527500755017) (lf 108856349081636) (lf 66527500755017) (lf 66527500755017)) (lf 3178845)) (node (node (lf 5301739535) (lf 113263120072776) (lf 5301739535) (lf 5301739535)) (node (lf 57729259987013) (lf 666609712007053320) (lf 57729259987013) (lf 57729259987013)) (node (lf 1675407239156768868) (lf 882803388063301670) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 89620666875920)) (node (node (lf 6107389979) (lf 122610311200776) (lf 6107389979) (lf 6107389979)) (node (lf 1089990970954113218) (lf 972886377069330440) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056431) (lf 891816087292264508) (lf 2056431) (lf 2056431)) (lf 1135017068199903304)) (node (node (lf 1466531) (lf 111063492804644) (lf 1466531) (lf 1466531)) (node (lf 123709890977949) (lf 8707745985290935238668) (lf 123709890977949) (lf 123709890977949)) (lf 3309861) (lf 900805692213133336))) (node (node (node (lf 13221666949) (lf 15033172014) (lf 13221666949) (lf 13221666949)) (node (lf 1548445) (lf 122608835002438) (lf 1548445) (lf 1548445)) (node (lf 16040960235) (lf 891810587452260388) (lf 16040960235) (lf 16040960235)) (lf 3260771)) (node (node (lf 3422724115) (lf 119861129461846) (lf 3422724115) (lf 3422724115)) (node (lf 58829979639883) (lf 882786895388639240) (lf 58829979639883) (lf 58829979639883)) (node (lf 13872528070710259417176) (lf 1062958370958917670) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 286744)) (node (node (lf 51129505521677) (lf 891817738975625228) (lf 51129505521677) (lf 51129505521677)) (node (lf 135804250415303) (lf 1062970465587003400) (lf 135804250415303) (lf 135804250415303)) (node (lf 8657838145) (lf 7453376426261984362564) (lf 8657838145) (lf 8657838145)) (lf 123156241973344)) (node (node (lf 12550758539) (lf 12818743332) (lf 12550758539) (lf 12550758539)) (node (lf 12987084341976450695256) (lf 1062926485121990668) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3309875) (lf 1135009369000722456))) (node (node (node (lf 40133852274697) (lf 138546787516470) (lf 40133852274697) (lf 40133852274697)) (node (lf 614467) (lf 972892981051457618) (lf 614467) (lf 614467)) (node (lf 2072813) (lf 891820483057057828) (lf 2072813) (lf 2072813)) (lf 3506545)) (node (node (lf 1220629) (lf 1008923972329013334) (lf 1220629) (lf 1220629)) (node (lf 15906463885) (lf 115454224138248) (lf 15906463885) (lf 15906463885)) (node (lf 16846315707) (lf 882798992432857130) (lf 16846315707) (lf 16846315707)) (lf 89620667564060)) (node (node (lf 86441664369572614215221262) (lf 122605478903828) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 53332287234073) (lf 846753699786424332) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293449) (lf 990899677946413124) (lf 3293449) (lf 3293449)) (lf 10469212176)) (node (node (lf 11142328850567594852366) (lf 129757338239014) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1892581) (lf 972858889278373908) (lf 1892581) (lf 1892581)) (lf 3440961) (lf 15033171992))) (node (node (node (lf 11476885643) (lf 13422362688) (lf 11476885643) (lf 11476885643)) (node (lf 56630687948871) (lf 122610042962008) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852679251) (lf 1062960569982205988) (lf 7852679251) (lf 7852679251)) (lf 3391869)) (node (node (lf 14429642899) (lf 14966128703) (lf 14429642899) (lf 14429642899)) (node (lf 16040714439) (lf 882808885621522440) (lf 16040714439) (lf 16040714439)) (node (lf 114852675792889672121417788) (lf 8707836078174203740210) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 927843788759089210)) (node (node (lf 4362346525) (lf 105013293416468) (lf 4362346525) (lf 4362346525)) (node (lf 120410684874907) (lf 7453286323483111211020) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326229) (lf 990902976481296458) (lf 3326229) (lf 3326229)) (lf 138546787123216)) (node (node (lf 12617924756) (lf 990896933328093234) (lf 12617924756) (lf 12617924756)) (node (lf 7852564549) (lf 882786897804951572) (lf 7852564549) (lf 7852564549)) (lf 3195211) (lf 102265050841116)))) (node (node (node (node (lf 9518817198302440800262) (lf 138548935098396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 1548349) (lf 1062957277017636932) (lf 1548349) (lf 1548349)) (node (lf 13282160193960349040712) (lf 6979633188) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342685)) (node (node (lf 5301723143) (lf 13422690376) (lf 5301723143) (lf 5301723143)) (node (lf 57729259986953) (lf 891789696731021320) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147447) (lf 891816085010481190) (lf 8121147447) (lf 8121147447)) (lf 119859854393360)) (node (node (lf 14698127515) (lf 129749620613128) (lf 14698127515) (lf 14698127515)) (node (lf 8929206034056095482002) (lf 972888576092618760) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023615) (lf 909830486607085628) (lf 2023615) (lf 2023615)) (lf 1135020366734786638)) (node (node (lf 160535408844834) (lf 122609640030244) (lf 160535408844834) (lf 160535408844834)) (node (lf 16980353181) (lf 8707754992490189996044) (lf 16980353181) (lf 16980353181)) (lf 3309863) (lf 85769423388696))) (node (node (node (lf 1543577607) (lf 102258876825654) (lf 1543577607) (lf 1543577607)) (node (lf 532543) (lf 1004421477716131914) (lf 532543) (lf 532543)) (node (lf 15772246187) (lf 97863514603556) (lf 15772246187) (lf 15772246187)) (lf 3309929)) (node (node (lf 3422773267) (lf 138552827412566) (lf 3422773267) (lf 3422773267)) (node (lf 12175328513094792527882) (lf 972858889278226440) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8389615707) (lf 118754235842598) (lf 8389615707) (lf 8389615707)) (lf 123151745310744)) (node (node (lf 51131384569869) (lf 972882532268441612) (lf 51131384569869) (lf 51131384569869)) (node (lf 9076798002144061571270) (lf 129750157590536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 7969903274725300846660) (lf 3195139) (lf 3195139)) (lf 1135030264486920288)) (node (node (lf 1400973) (lf 105015306240038) (lf 1400973) (lf 1400973)) (node (lf 12987084341976450662432) (lf 765693303332306964) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3506487) (lf 119852807749656))) (node (node (node (lf 1138699) (lf 1008908577555349562) (lf 1138699) (lf 1138699)) (node (lf 1663171) (lf 122609640210514) (lf 1663171) (lf 1663171)) (node (lf 7449960527) (lf 990899676335603748) (lf 7449960527) (lf 7449960527)) (lf 3277173)) (node (node (lf 151734215417874) (lf 122605479125012) (lf 151734215417874) (lf 151734215417874)) (node (lf 1941725) (lf 129749620129800) (lf 1941725) (lf 1941725)) (node (lf 2072701) (lf 909820591002435626) (lf 2072701) (lf 2072701)) (lf 1597486)) (node (node (lf 1564833) (lf 860285395295158292) (lf 1564833) (lf 1564833)) (node (lf 123159866687688) (lf 990868890009763852) (lf 123159866687688) (lf 123159866687688)) (node (lf 3244301) (lf 8117477228414757322822) (lf 3244301) (lf 3244301)) (lf 376848)) (node (node (lf 63225878470707) (lf 882798991828877354) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990887) (lf 7453250299084138692628) (lf 1990887) (lf 1990887)) (lf 3547567) (lf 1008926169741606936))) (node (node (node (lf 1155085) (lf 1135017065582231616) (lf 1155085) (lf 1155085)) (node (lf 98531217821732469624815622) (lf 1062970465587028060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7718199347) (lf 115456506216484) (lf 7718199347) (lf 7718199347)) (lf 3359103)) (node (node (lf 48929945329673) (lf 12818087944) (lf 48929945329673) (lf 48929945329673)) (node (lf 1843407) (lf 972880879511109640) (lf 1843407) (lf 1843407)) (node (lf 1139548160517701820) (lf 1062947375842918450) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 113260637044800)) (node (node (lf 6509830169) (lf 122605479559188) (lf 6509830169) (lf 6509830169)) (node (lf 9224371956933029675162) (lf 801717707270930444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522841) (lf 8707854110164899299410) (lf 3522841) (lf 3522841)) (lf 1008919572671741968)) (node (node (lf 11437512784544503578646) (lf 1062954527366152242) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15839568068) (lf 7969903248337021779988) (lf 15839568068) (lf 15839568068)) (lf 3342667) (lf 900805692213428252)))) (node (node (node (node (lf 1335429) (lf 4295409710) (lf 1335429) (lf 1335429)) (node (lf 68723839311901) (lf 107759924928580) (lf 68723839311901) (lf 68723839311901)) (node (lf 8255283307) (lf 882798990016725028) (lf 8255283307) (lf 8255283307)) (lf 3440993)) (node (node (lf 113259295359110) (lf 1008916275747618888) (lf 113259295359110) (lf 113259295359110)) (node (lf 57730333745161) (lf 76972793364488) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577880279) (lf 891820483057057830) (lf 16577880279) (lf 16577880279)) (lf 10939187224)) (node (node (lf 14698373275) (lf 860268902083624972) (lf 14698373275) (lf 14698373275)) (node (lf 48934106488855) (lf 990907372917112840) (lf 48934106488855) (lf 48934106488855)) (node (lf 8658067569) (lf 972880880585080892) (lf 8658067569) (lf 8658067569)) (lf 15033983072)) (node (node (lf 10847144907794593103878) (lf 120952655151140) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 778331) (lf 8707809035685718540300) (lf 778331) (lf 778331)) (lf 3309867) (lf 376856))) (node (node (node (lf 2617434119) (lf 7516717110) (lf 2617434119) (lf 2617434119)) (node (lf 1564859) (lf 111063493050442) (lf 1564859) (lf 1564859)) (node (lf 68727060930661) (lf 891816085010481188) (lf 68727060930661) (lf 68727060930661)) (lf 3260781)) (node (node (lf 10403094675) (lf 15033303136) (lf 10403094675) (lf 10403094675)) (node (lf 8634058124478159274122) (lf 81371645247496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266907) (lf 120954064437286) (lf 8255266907) (lf 8255266907)) (lf 138549404860440)) (node (node (lf 6936696433977169445004) (lf 105012756545548) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9076798001593970114710) (lf 7231790286609372577804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 909834884653596740) (lf 3293443) (lf 3293443)) (lf 138551552344184)) (node (node (lf 1941693) (lf 111063492804646) (lf 1941693) (lf 1941693)) (node (lf 9445746397716005191840) (lf 891794094777729044) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3506491) (lf 138546787123224))) (node (node (node (lf 5033271307) (lf 109963645616186) (lf 5033271307) (lf 5033271307)) (node (lf 178125716103234) (lf 122609640308818) (lf 178125716103234) (lf 178125716103234)) (node (lf 131407344877774) (lf 909835981346619428) (lf 131407344877774) (lf 131407344877774)) (lf 3375481)) (node (node (lf 85771907383428) (lf 105015306608690) (lf 85771907383428) (lf 85771907383428)) (node (lf 14832672909) (lf 882798990016725000) (lf 14832672909) (lf 14832672909)) (node (lf 70926889558125) (lf 7969876243231931924530) (lf 70926889558125) (lf 70926889558125)) (lf 4295409699)) (node (node (lf 1564827) (lf 1004411578487455764) (lf 1564827) (lf 1564827)) (node (lf 123159866687688) (lf 846753699786440716) (lf 123159866687688) (lf 123159866687688)) (node (lf 3375377) (lf 990900777458040902) (lf 3375377) (lf 3375377)) (lf 102258876825616)) (node (node (lf 11289920815357025861650) (lf 990896932791222314) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8929278100447367282850) (lf 8707664924895688933396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260741) (lf 1135030259721961496))) (node (node (node (lf 147336437276682) (lf 917568) (lf 147336437276682) (lf 147336437276682)) (node (lf 127008023044231) (lf 122610311397468) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846315699) (lf 118755041148964) (lf 16846315699) (lf 16846315699)) (lf 3473791)) (node (node (lf 10330573015638421438472) (lf 107764957872136) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 50033618214931) (lf 103361878130696) (lf 50033618214931) (lf 50033618214931)) (node (lf 909407) (lf 7748515319844572790844) (lf 909407) (lf 909407)) (lf 123156241842240)) (node (node (lf 15100813469) (lf 93464864047140) (lf 15100813469) (lf 15100813469)) (node (lf 68725987057755) (lf 7969840193544191967244) (lf 68725987057755) (lf 68725987057755)) (node (lf 3440927) (lf 1062968266563846232) (lf 3440927) (lf 3440927)) (lf 983056)) (node (node (lf 67624059232307) (lf 105015977771068) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047274567) (lf 909808496374530068) (lf 7047274567) (lf 7047274567)) (lf 3539279) (lf 85769960554524)))) (node (node (node (node (lf 1335443) (lf 8053588014) (lf 1335443) (lf 1335443)) (node (lf 1423205656265465884) (lf 122608834904134) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 7449960491) (lf 1062942977795899428) (lf 7449960491) (lf 7449960491)) (lf 3539297)) (node (node (lf 1224996691971784712) (lf 13825409102) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 14564270279) (lf 81366410756104) (lf 14564270279) (lf 14564270279)) (node (lf 70926621122665) (lf 1062957271447273510) (lf 70926621122665) (lf 70926621122665)) (lf 4496818200)) (node (node (lf 33537051025429) (lf 860280996711710732) (lf 33537051025429) (lf 33537051025429)) (node (lf 103367511432038939215151126) (lf 118754235842568) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658034785) (lf 990895279899902012) (lf 8658034785) (lf 8658034785)) (lf 1597560)) (node (node (lf 58827831894059) (lf 129749620351012) (lf 58827831894059) (lf 58827831894059)) (node (lf 1827035) (lf 972854493111320588) (lf 1827035) (lf 1827035)) (lf 3506479) (lf 102258876825624))) (node (node (node (lf 13355835527) (lf 15033172022) (lf 13355835527) (lf 13355835527)) (node (lf 1441222253865320480) (lf 1062972121162809418) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1639378441399517284) (lf 990895278289027108) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3285391)) (node (node (lf 14161207443) (lf 16912449648) (lf 14161207443) (lf 14161207443)) (node (lf 1663117) (lf 103358119837704) (lf 1663117) (lf 1663117)) (node (lf 16980599019) (lf 7231970447087142141994) (lf 16980599019) (lf 16980599019)) (lf 900809546141335580)) (node (node (lf 8117414157133615890572) (lf 76973599088652) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 53332287348761) (lf 8707529812508821061644) (lf 53332287348761) (lf 53332287348761)) (node (lf 3408135) (lf 8707836088069808390212) (lf 3408135) (lf 3408135)) (lf 123151744958480)) (node (node (lf 25841409253391) (lf 120959097602086) (lf 25841409253391) (lf 25841409253391)) (node (lf 942183) (lf 1062930883167944724) (lf 942183) (lf 942183)) (lf 3326269) (lf 113257214492696))) (node (node (node (lf 5033385995) (lf 138550948364346) (lf 5033385995) (lf 5033385995)) (node (lf 15369576645) (lf 1062968272133914712) (lf 15369576645) (lf 15369576645)) (node (lf 1657395039200723048) (lf 1062958370958917668) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3539321)) (node (node (lf 3691175955) (lf 111063492976714) (lf 3691175955) (lf 3691175955)) (node (lf 43435743043599) (lf 882803388063301640) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727329366109) (lf 882803391284674610) (lf 68727329366109) (lf 68727329366109)) (lf 117658683621430)) (node (node (lf 8191210140627507527822) (lf 1004418175557320724) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51133398278171) (lf 76973598883852) (lf 51133398278171) (lf 51133398278171)) (node (lf 3522833) (lf 8707836091368343273546) (lf 3522833) (lf 3522833)) (lf 109955995140112)) (node (node (lf 1548467) (lf 1004410480989077554) (lf 1548467) (lf 1548467)) (node (lf 7047258149) (lf 8707709960891962720276) (lf 7047258149) (lf 7047258149)) (lf 3211591) (lf 10469359644))) (node (node (node (lf 10537246853) (lf 123153356161088) (lf 10537246853) (lf 10537246853)) (node (lf 8486466154191170060422) (lf 12818743400) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13724936103172250681444) (lf 129749620686884) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 113260637044803)) (node (node (lf 3959660571) (lf 115461539381256) (lf 3959660571) (lf 3959660571)) (node (lf 12470512451469747699730) (lf 990899676335603720) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105583) (lf 8707746011679214305340) (lf 2105583) (lf 2105583)) (lf 138549404860480)) (node (node (lf 319523) (lf 103360468844580) (lf 319523) (lf 319523)) (node (lf 1567320846489067610) (lf 7305793435686459179020) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3178789) (lf 120954064535644) (lf 3178789) (lf 3178789)) (lf 138546787581968)) (node (node (lf 94905178124558541550600218) (lf 945863686705791044) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16040911047) (lf 1062930883168501780) (lf 16040911047) (lf 16040911047)) (lf 3490135) (lf 9298059818845317169180))))) (node (node (node (node (node (lf 548871) (lf 123155772080156) (lf 548871) (lf 548871)) (node (lf 9224227824150620029082) (lf 1004423676336767044) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642341) (lf 111055640772644) (lf 66528037642341) (lf 66528037642341)) (lf 3244381)) (node (node (lf 3154239499) (lf 8043708267617806041160) (lf 3154239499) (lf 3154239499)) (node (lf 40136939708425) (lf 76968229961736) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 990889780730806310) (lf 2023543) (lf 2023543)) (lf 10939269136)) (node (node (lf 10537361555) (lf 12818645000) (lf 10537361555) (lf 10537361555)) (node (lf 981902380672499858) (lf 108858631045128) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056415) (lf 8707755018878469062716) (lf 2056415) (lf 2056415)) (lf 13826023502)) (node (node (lf 19596091426) (lf 111057050353700) (lf 19596091426) (lf 19596091426)) (node (lf 16980353243) (lf 882782500563746828) (lf 16980353243) (lf 16980353243)) (lf 3326245) (lf 10469212184))) (node (node (node (lf 107762072780933) (lf 917550) (lf 107762072780933) (lf 107762072780933)) (node (lf 2072765) (lf 945866985240674378) (lf 2072765) (lf 2072765)) (node (lf 16846266603) (lf 945853783786012708) (lf 16846266603) (lf 16846266603)) (lf 3309923)) (node (node (lf 5570207763) (lf 123159664394326) (lf 5570207763) (lf 5570207763)) (node (lf 50033081278475) (lf 891794094777597960) (lf 50033081278475) (lf 50033081278475)) (node (lf 2056315) (lf 108859436351526) (lf 2056315) (lf 2056315)) (lf 1597464)) (node (node (lf 33537050976269) (lf 909832137485139980) (lf 33537050976269) (lf 33537050976269)) (node (lf 119311441649815) (lf 120954064437256) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249042656) (lf 7969885260326791331908) (lf 17249042656) (lf 17249042656)) (lf 123158389456992)) (node (node (lf 15772115115) (lf 7785406500) (lf 15772115115) (lf 15772115115)) (node (lf 12986944728738600517664) (lf 76973599424524) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3359031) (lf 109955995140120))) (node (node (node (lf 1188963496839159814) (lf 138546787582006) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 680003) (lf 1004421478253002834) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 909834881834975268) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 15944596496403) (lf 1008926171352268890) (lf 15944596496403) (lf 15944596496403)) (node (lf 1810629) (lf 118753161674760) (lf 1810629) (lf 1810629)) (node (lf 16846250203) (lf 8707746001783609655338) (lf 16846250203) (lf 16846250203)) (lf 107212853674012)) (node (node (lf 1319067) (lf 105013292875796) (lf 1319067) (lf 1319067)) (node (lf 66526963769369) (lf 882782497342259212) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326217) (lf 1062957271447568452) (lf 3326217) (lf 3326217)) (lf 85769423388688)) (node (node (lf 11142328850567594819598) (lf 12818743334) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1925349) (lf 990873288056291348) (lf 1925349) (lf 1925349)) (lf 3473729) (lf 917528))) (node (node (node (lf 13624369291) (lf 981894675969933376) (lf 13624369291) (lf 13624369291)) (node (lf 56630687883271) (lf 120959097700444) (lf 56630687883271) (lf 56630687883271)) (node (lf 7852679219) (lf 111058459639844) (lf 7852679219) (lf 7852679219)) (lf 3416479)) (node (node (lf 14429642887) (lf 14966227007) (lf 14429642887) (lf 14429642887)) (node (lf 13893165199) (lf 891816085010481160) (lf 13893165199) (lf 13893165199)) (node (lf 1153060609606910172) (lf 990889781536456754) (lf 1153060609606910172) (lf 1153060609606910172)) (lf 13087752250)) (node (node (lf 6509830173) (lf 122605479460884) (lf 6509830173) (lf 6509830173)) (node (lf 138003407855771) (lf 8117369110137863028748) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375385) (lf 1062960569982451786) (lf 3375385) (lf 3375385)) (lf 927851479636181008)) (node (node (lf 30239992635415) (lf 1004423675128807474) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564517) (lf 8707745989688981749780) (lf 7852564517) (lf 7852564517)) (lf 3244363) (lf 8264979100320919928860)))) (node (node (node (node (lf 1106053) (lf 9298167905236374257692) (lf 1106053) (lf 1106053)) (node (lf 35738222026781) (lf 1062957271447494724) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196222757368004680) (lf 129749620146212) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3318163)) (node (node (lf 5301985295) (lf 13422755912) (lf 5301985295) (lf 5301985295)) (node (lf 57730333745221) (lf 945832893064773640) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986896983) (lf 909830483788398630) (lf 7986896983) (lf 7986896983)) (lf 123156241842192)) (node (node (lf 12550627475) (lf 129757338238984) (lf 12550627475) (lf 12550627475)) (node (lf 1761367) (lf 990902974870536200) (lf 1761367) (lf 1761367)) (node (lf 9445859000902036996286) (lf 945859282820808764) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 14362001475)) (node (node (lf 30239724199943) (lf 118760074313764) (lf 30239724199943) (lf 30239724199943)) (node (lf 1135030266232520860) (lf 7969903243938975268876) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3326247) (lf 85769960259608))) (node (node (node (lf 2617319431) (lf 109955995140150) (lf 2617319431) (lf 2617319431)) (node (lf 516155) (lf 990902981514461258) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 1062947375842476068) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178861)) (node (node (lf 5570256915) (lf 123159932829786) (lf 5570256915) (lf 5570256915)) (node (lf 12175328519691862294538) (lf 990873288056143880) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8389615675) (lf 1062968266563715110) (lf 8389615675) (lf 8389615675)) (lf 123158389325848)) (node (node (lf 85837127663781805736280084) (lf 990896930777956364) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8191327264458147414166) (lf 666609713080860684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3219847) (lf 8117477227315245695044) (lf 3219847) (lf 3219847)) (lf 13087211632)) (node (node (lf 1941675) (lf 105015977410598) (lf 1941675) (lf 1941675)) (node (lf 15101305049) (lf 801722100888141844) (lf 15101305049) (lf 15101305049)) (lf 3359035) (lf 123151745286168))) (node (node (node (lf 1006739467) (lf 102262098100282) (lf 1006739467) (lf 1006739467)) (node (lf 1728707) (lf 1062964973599031378) (lf 1728707) (lf 1728707)) (node (lf 7449960495) (lf 107759119400996) (lf 7449960495) (lf 7449960495)) (lf 3309941)) (node (node (lf 151734483853330) (lf 14965792804) (lf 151734483853330) (lf 151734483853330)) (node (lf 1810573) (lf 7784923144) (lf 1810573) (lf 1810573)) (node (lf 68727732084845) (lf 846774593460338738) (lf 68727732084845) (lf 68727732084845)) (lf 119859854393390)) (node (node (lf 1826977) (lf 1004400583371014164) (lf 1826977) (lf 1826977)) (node (lf 123159866687688) (lf 76972793561100) (lf 123159866687688) (lf 123159866687688)) (node (lf 3260685) (lf 8707773038774536716358) (lf 3260685) (lf 3260685)) (lf 4295409680)) (node (node (lf 63225878437907) (lf 1004410480452206634) (lf 63225878437907) (lf 63225878437907)) (node (lf 1990891) (lf 8707628896098669903892) (lf 1990891) (lf 1990891)) (lf 3178821) (lf 1135026961187029016))) (node (node (node (lf 15944059559947) (lf 13825065024) (lf 15944059559947) (lf 15944059559947)) (node (lf 127008023060679) (lf 1062972122370768988) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577880275) (lf 990910671452045348) (lf 16577880275) (lf 16577880275)) (lf 3383707)) (node (node (lf 10330573015638421454868) (lf 14965571592) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1843401) (lf 990895278289027080) (lf 1843401) (lf 1843401)) (node (lf 1153060608667254972) (lf 1062947376379822130) (lf 1153060608667254972) (lf 1153060608667254972)) (lf 1335360)) (node (node (lf 4362346513) (lf 12818104356) (lf 4362346513) (lf 4362346513)) (node (lf 9224371956933029609626) (lf 7231970430594467725324) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 990910672257384536) (lf 3490077) (lf 3490077)) (lf 14630469648)) (node (node (lf 11437512784544503480342) (lf 1062972119552196658) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1892455) (lf 8117477200926966628372) (lf 1892455) (lf 1892455)) (lf 3359055) (lf 10469507100)))) (node (node (node (node (lf 1138823) (lf 123151745204270) (lf 1138823) (lf 1138823)) (node (lf 1423172670715281436) (lf 122608700784708) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7315742795) (lf 909820588183601188) (lf 7315742795) (lf 7315742795)) (lf 3473761)) (node (node (lf 9346855575561) (lf 1135017065582624840) (lf 9346855575561) (lf 9346855575561)) (node (lf 12101532535098123534404) (lf 1062926485121237000) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16577781975) (lf 972885277557686310) (lf 16577781975) (lf 16577781975)) (lf 102265520603160)) (node (node (lf 8043618171440365453450) (lf 105012755988492) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 65426781003847) (lf 1062964968028782600) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658067553) (lf 8707836083671761879100) (lf 8658067553) (lf 8658067553)) (lf 1335408)) (node (node (lf 10847144912192639614982) (lf 122610311200804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 778327) (lf 8117540246923703418892) (lf 778327) (lf 778327)) (lf 3359023) (lf 123151745138712))) (node (node (node (lf 4764917767) (lf 13422362678) (lf 4764917767) (lf 4764917767)) (node (lf 1441187619047702560) (lf 122609103339594) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 13429788193594314408036) (lf 909830483788398628) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309933)) (node (node (lf 12013707411) (lf 15033368672) (lf 12013707411) (lf 12013707411)) (node (lf 1663173) (lf 2550431752) (lf 1663173) (lf 1663173)) (node (lf 8255266875) (lf 129750157590566) (lf 8255266875) (lf 8255266875)) (lf 138551552344088)) (node (node (lf 8117288054694580748428) (lf 122604942589964) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1777753) (lf 7453151215494289850380) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 8117513256112264724548) (lf 3318163) (lf 3318163)) (lf 85763786211344)) (node (node (lf 1941645) (lf 122609103093798) (lf 1941645) (lf 1941645)) (node (lf 876645) (lf 972858889278357524) (lf 876645) (lf 876645)) (lf 3522875) (lf 13422362648))) (node (node (node (lf 2885804043) (lf 9298059835337991585850) (lf 2885804043) (lf 2885804043)) (node (lf 1459221259681833026) (lf 990910678095855704) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 62129856946281) (lf 972886377069330468) (lf 62129856946281) (lf 62129856946281)) (lf 3424633)) (node (node (lf 1237015) (lf 122608700391487) (lf 1237015) (lf 1237015)) (node (lf 1062970471896088716) (lf 990885382684229640) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 70926889558109) (lf 8117450195821876772914) (lf 70926889558109) (lf 70926889558109)) (lf 10939269174)) (node (node (lf 1826971) (lf 909832138022010900) (lf 1826971) (lf 1826971)) (node (lf 15034163400) (lf 882782497342275596) (lf 15034163400) (lf 15034163400)) (node (lf 3440913) (lf 108859436630086) (lf 3440913) (lf 3440913)) (lf 12482723856)) (node (node (lf 12550824083) (lf 105014769811498) (lf 12550824083) (lf 12550824083)) (node (lf 7315726437) (lf 7231970434992514236436) (lf 7315726437) (lf 7315726437)) (lf 3293509) (lf 8053981208))) (node (node (node (lf 147336437301261) (lf 983104) (lf 147336437301261) (lf 147336437301261)) (node (lf 8486466157489772093634) (lf 129755190755432) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16309182643) (lf 120953259130916) (lf 16309182643) (lf 16309182643)) (lf 3506559)) (node (node (lf 1269787) (lf 122608700391432) (lf 1269787) (lf 1269787)) (node (lf 63227757748243) (lf 891820483057057800) (lf 63227757748243) (lf 63227757748243)) (node (lf 115457138689183988937637950) (lf 7969876248729490063420) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 10939662400)) (node (node (lf 15033704604) (lf 122606955348004) (lf 15033704604) (lf 15033704604)) (node (lf 53332555816989) (lf 8117414146134136815628) (lf 53332555816989) (lf 53332555816989)) (node (lf 3473695) (lf 118755041280088) (lf 3473695) (lf 3473695)) (lf 16912449552)) (node (node (lf 32439015923739) (lf 909834889686761540) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 8707836061681529323540) (lf 7047274535) (lf 7047274535)) (lf 3162451) (lf 1134992876326354972)))) (node (node (node (node (lf 7158066364012550996100) (lf 138546787123246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1548475) (lf 1062958376529264710) (lf 1548475) (lf 1548475)) (node (lf 8255266891) (lf 93466273333284) (lf 8255266891) (lf 8255266891)) (lf 3162467)) (node (node (lf 1204243) (lf 138552290541646) (lf 1204243) (lf 1204243)) (node (lf 14564270277) (lf 765693303332175880) (lf 14564270277) (lf 14564270277)) (node (lf 66528306077785) (lf 107759924707366) (lf 66528306077785) (lf 66528306077785)) (lf 109955994902552)) (node (node (lf 51129237069837) (lf 860285394758287372) (lf 51129237069837) (lf 51129237069837)) (node (lf 103367511432038939215052822) (lf 1062968266563715080) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658034753) (lf 1062952873401057340) (lf 8658034753) (lf 8658034753)) (lf 16913031292)) (node (node (lf 10994520702000933650442) (lf 129755190755364) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1827031) (lf 990868890815528972) (lf 1827031) (lf 1827031)) (lf 3522863) (lf 12482723864))) (node (node (node (lf 13355901063) (lf 917558) (lf 13355901063) (lf 13355901063)) (node (lf 1597507) (lf 111063493148746) (lf 1597507) (lf 1597507)) (node (lf 1639378441600868452) (lf 103361072824356) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3375473)) (node (node (lf 12013756563) (lf 16912449656) (lf 12013756563) (lf 12013756563)) (node (lf 14832722117) (lf 107756703219720) (lf 14832722117) (lf 14832722117)) (node (lf 16980599003) (lf 7453367404769078444074) (lf 16980599003) (lf 16980599003)) (lf 927831143905607708)) (node (node (lf 270359) (lf 105012756643852) (lf 270359) (lf 270359)) (node (lf 48934106505241) (lf 666609718449569804) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178761) (lf 972885279436898372) (lf 3178761) (lf 3178761)) (lf 837755296490422288)) (node (node (lf 61026049810471) (lf 122610311200806) (lf 61026049810471) (lf 61026049810471)) (node (lf 942187) (lf 81371645378580) (lf 942187) (lf 942187)) (lf 3350935) (lf 113257751363608))) (node (node (node (lf 5033517067) (lf 9298167921729048674362) (lf 5033517067) (lf 5033517067)) (node (lf 13490495621) (lf 1062968266563772504) (lf 13490495621) (lf 13490495621)) (node (lf 1990771) (lf 108859436351524) (lf 1990771) (lf 1990771)) (lf 3187075)) (node (node (lf 5838659603) (lf 122609640030271) (lf 5838659603) (lf 5838659603)) (node (lf 12322920488879339945998) (lf 990889780730806280) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727329366077) (lf 8117477217419641045042) (lf 68727329366077) (lf 68727329366077)) (lf 119859854393398)) (node (node (lf 1318945) (lf 1004421474092253204) (lf 1318945) (lf 1318945)) (node (lf 67626206978123) (lf 7231889365801174908940) (lf 67626206978123) (lf 67626206978123)) (node (lf 3178773) (lf 972888577971781706) (lf 3178773) (lf 3178773)) (lf 524304)) (node (node (lf 1466517) (lf 945860937054306354) (lf 1466517) (lf 1466517)) (node (lf 7852630117) (lf 7305793440084505690132) (lf 7852630117) (lf 7852630117)) (lf 3293511) (lf 900805692213346332))) (node (node (node (lf 1155205) (lf 1135030259721961536) (lf 1155205) (lf 1155205)) (node (lf 8486466157489704943750) (lf 14966227048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13724936103172250681444) (lf 7785480228) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 119859854393379)) (node (node (lf 6107144219) (lf 122609640030216) (lf 6107144219) (lf 6107144219)) (node (lf 12470512453668770955282) (lf 107759119400968) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2105567) (lf 882808888842813500) (lf 2105567) (lf 2105567)) (lf 13423370312)) (node (node (lf 352291) (lf 107764957872164) (lf 352291) (lf 352291)) (node (lf 1567320846287716380) (lf 7969876222341210996748) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3195173) (lf 1062970466124005468) (lf 3195173) (lf 3195173)) (lf 85764994203672)) (node (node (lf 102816351084699) (lf 1004418178778546244) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 1062930883705405460) (lf 16577781959) (lf 16577781959)) (lf 3359067) (lf 113260167282716))))) (node (node (node (node (node (lf 155659) (lf 10469900316) (lf 155659) (lf 155659)) (node (lf 9224227824150619963546) (lf 107764958167108) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 66528037642313) (lf 118753161691172) (lf 66528037642313) (lf 66528037642313)) (lf 3277149)) (node (node (lf 5301723147) (lf 119860189937736) (lf 5301723147) (lf 5301723147)) (node (lf 57730333745223) (lf 846753699786227720) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121147507) (lf 1062947375842476070) (lf 8121147507) (lf 8121147507)) (lf 1335312)) (node (node (lf 10537361547) (lf 14966128648) (lf 10537361547) (lf 10537361547)) (node (lf 1089988771729391762) (lf 108859436351496) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2056383) (lf 7969903270327254335548) (lf 2056383) (lf 2056383)) (lf 1008919577168183374)) (node (node (lf 160535408844834) (lf 122609103093796) (lf 160535408844834) (lf 160535408844834)) (node (lf 16980386013) (lf 7453376395475658784780) (lf 16980386013) (lf 16980386013)) (lf 3162407) (lf 981870486713761816))) (node (node (node (lf 1105927) (lf 983086) (lf 1105927) (lf 1105927)) (node (lf 16980091037) (lf 1004418179181199434) (lf 16980091037) (lf 16980091037)) (node (lf 15906726091) (lf 972875381952888868) (lf 15906726091) (lf 15906726091)) (lf 3342691)) (node (node (lf 3422740499) (lf 14362214486) (lf 3422740499) (lf 3422740499)) (node (lf 12175328519692063694914) (lf 909808493555515400) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8389615731) (lf 990902974870536230) (lf 8389615731) (lf 8389615731)) (lf 119859854393368)) (node (node (lf 51129237020685) (lf 909804096918732812) (lf 51129237020685) (lf 51129237020685)) (node (lf 135804116164807) (lf 129749620686856) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162371) (lf 891820485338775620) (lf 3162371) (lf 3162371)) (lf 123158389522528)) (node (node (lf 1053944578863022218) (lf 14966226980) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 106390194929471084095537184) (lf 1062926485658894348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3424567) (lf 113254932676632))) (node (node (node (lf 1188989885118226438) (lf 900822184887844922) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1614019) (lf 990907379560972370) (lf 1614019) (lf 1614019)) (node (lf 7584211023) (lf 945863679390810148) (lf 7584211023) (lf 7584211023)) (lf 3178869)) (node (node (lf 1243008891927830546) (lf 123153356292192) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1941701) (lf 120952453365768) (lf 1941701) (lf 1941701)) (node (lf 16846250171) (lf 882798993238163498) (lf 16846250171) (lf 16846250171)) (lf 1134996726765027356)) (node (node (lf 1319063) (lf 122605478920212) (lf 1319063) (lf 1319063)) (node (lf 66526426767385) (lf 891789696731217932) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178765) (lf 107759925002308) (lf 3178765) (lf 3178765)) (lf 85769960259600)) (node (node (lf 1466419) (lf 14966226982) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 1062930883167961108) (lf 1990885) (lf 1990885)) (lf 3506497) (lf 983064))) (node (node (node (lf 13624500363) (lf 1008916274136809536) (lf 13624500363) (lf 13624500363)) (node (lf 98530627489893313900199942) (lf 122610311299164) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986896947) (lf 990907372917112868) (lf 7986896947) (lf 7986896947)) (lf 3506557)) (node (node (lf 13745439023113) (lf 105012755791880) (lf 13745439023113) (lf 13745439023113)) (node (lf 8781650092016033906830) (lf 909830483788398600) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153060609606910140) (lf 8707854092572713254962) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1135009371618508858)) (node (node (lf 2214797329) (lf 1062954525352886292) (lf 2214797329) (lf 2214797329)) (node (lf 9224371956933029675210) (lf 801717706465624076) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 111058459885642) (lf 3424537) (lf 3424537)) (lf 13422362640)) (node (node (lf 65424633258023) (lf 105015306682418) (lf 65424633258023) (lf 65424633258023)) (node (lf 6778560549) (lf 882786898610257940) (lf 6778560549) (lf 6778560549)) (lf 3260747) (lf 837755300114546716)))) (node (node (node (node (lf 1138821) (lf 1134992876326748188) (lf 1138821) (lf 1138821)) (node (lf 68723839311931) (lf 1062972120760156228) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 7784939556) (lf 1925227) (lf 1925227)) (lf 3375457)) (node (node (lf 13892706443) (lf 138551887888456) (lf 13892706443) (lf 13892706443)) (node (lf 48933166948361) (lf 972854491231649800) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986896951) (lf 990895278289027110) (lf 7986896951) (lf 7986896951)) (lf 138549404860432)) (node (node (lf 14698111123) (lf 12818743304) (lf 14698111123) (lf 14698111123)) (node (lf 48934106587207) (lf 1062960569982205960) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105473) (lf 8707809062073997606972) (lf 2105473) (lf 2105473)) (lf 14362894422)) (node (node (lf 56628540203047) (lf 122610042732580) (lf 56628540203047) (lf 56628540203047)) (node (lf 1826911) (lf 8117477196528920117260) (lf 1826911) (lf 1826911)) (lf 3162411) (lf 1134992876326060056))) (node (node (node (lf 4764803079) (lf 524342) (lf 4764803079) (lf 4764803079)) (node (lf 516151) (lf 990902975072010314) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 97864319909924) (lf 1941613) (lf 1941613)) (lf 3195245)) (node (node (lf 5570453523) (lf 14630715482) (lf 5570453523) (lf 5570453523)) (node (lf 99740291233317385788735498) (lf 81370839941128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255332443) (lf 120953259130918) (lf 8255332443) (lf 8255332443)) (lf 13087146008)) (node (node (lf 85837127663781805736280076) (lf 990868890211549196) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9076798002144061571222) (lf 666609713215078412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 909834883848290372) (lf 3227907) (lf 3227907)) (lf 138549404860528)) (node (node (lf 15906201741) (lf 107764957872166) (lf 15906201741) (lf 15906201741)) (node (lf 17248821465) (lf 846758097832935444) (lf 17248821465) (lf 17248821465)) (lf 3391803) (lf 7516717080))) (node (node (node (lf 1812045835) (lf 102262634971194) (lf 1812045835) (lf 1812045835)) (node (lf 1613893) (lf 1062964968028889170) (lf 1613893) (lf 1613893)) (node (lf 7449731119) (lf 1062957271447273508) (lf 7449731119) (lf 7449731119)) (lf 3342709)) (node (node (lf 10537312403) (lf 12818571302) (lf 10537312403) (lf 10537312403)) (node (lf 1941645) (lf 107756703236104) (lf 1941645) (lf 1941645)) (node (lf 68727732019293) (lf 846774594265645106) (lf 68727732019293) (lf 68727732019293)) (lf 123158389325870)) (node (node (lf 1269911) (lf 882810540257738772) (lf 1269911) (lf 1269911)) (node (lf 15034163414) (lf 1062926485121433612) (lf 15034163414) (lf 15034163414)) (node (lf 3293453) (lf 972886378143219782) (lf 3293453) (lf 3293453)) (lf 109955995058192)) (node (node (lf 11289920815357227327522) (lf 909832139498405930) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1990851) (lf 7969795161945964691476) (lf 1990851) (lf 1990851)) (lf 3195205) (lf 123152819290136))) (node (node (node (lf 1206980094371930122) (lf 14630469696) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 118210990497927) (lf 120959097798748) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577880243) (lf 118754235842596) (lf 16577880243) (lf 16577880243)) (lf 3408255)) (node (node (lf 10330573011789929414664) (lf 105014769303560) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 15034073288) (lf 103361072824328) (lf 15034073288) (lf 15034073288)) (node (lf 974959) (lf 7305793462074738245692) (lf 974959) (lf 974959)) (lf 1597504)) (node (node (lf 6509830161) (lf 14965588004) (lf 6509830161) (lf 6509830161)) (node (lf 9224371956382669815962) (lf 7305757406889440149516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522845) (lf 8707854113463434182744) (lf 3522845) (lf 3522845)) (lf 15033171984)) (node (node (lf 1531963) (lf 882810542942093372) (lf 1531963) (lf 1531963)) (node (lf 7449944167) (lf 909808495569223700) (lf 7449944167) (lf 7449944167)) (lf 3457359) (lf 1008892084880932892)))) (node (node (node (node (lf 1204359) (lf 524334) (lf 1204359) (lf 1204359)) (node (lf 1423205656265465914) (lf 1004413780866187334) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315742763) (lf 972870983906312228) (lf 7315742763) (lf 7315742763)) (lf 3490145)) (node (node (lf 18143082815497) (lf 117661569302606) (lf 18143082815497) (lf 18143082815497)) (node (lf 13490512069) (lf 76973598670856) (lf 13490512069) (lf 13490512069)) (node (lf 66528440393833) (lf 990899676335603750) (lf 66528440393833) (lf 66528440393833)) (lf 4295254040)) (node (node (lf 1286173) (lf 76972189581324) (lf 1286173) (lf 1286173)) (node (lf 47834326425623) (lf 115456506216456) (lf 47834326425623) (lf 47834326425623)) (node (lf 8658067521) (lf 990895279094595644) (lf 8658067521) (lf 8658067521)) (lf 1597552)) (node (node (lf 1400875) (lf 12818645028) (lf 1400875) (lf 1400875)) (node (lf 778319) (lf 972854492306014220) (lf 778319) (lf 778319)) (lf 3440943) (lf 4295409688))) (node (node (node (lf 4765048839) (lf 113257751363638) (lf 4765048839) (lf 4765048839)) (node (lf 1441222253865320508) (lf 1062960575552520266) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 1639371844329750628) (lf 945859281344233508) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342701)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (node (lf 1810635) (lf 93461307228168) (lf 1810635) (lf 1810635)) (node (lf 8255135803) (lf 8707664936990316838954) (lf 8255135803) (lf 8255135803)) (lf 89620667170844)) (node (node (lf 8117414157133615939724) (lf 1062954524816015372) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 53332287348809) (lf 7969660049559096819724) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 8707809066472044118084) (lf 3326211) (lf 3326211)) (lf 4295163920)) (node (node (lf 15906349197) (lf 115461539381286) (lf 15906349197) (lf 15906349197)) (node (lf 942181) (lf 990873288056274964) (lf 942181) (lf 942181)) (lf 3277117) (lf 981894675969933336))) (node (node (node (lf 5033287691) (lf 123157785346106) (lf 5033287691) (lf 5033287691)) (node (lf 1459221259681833026) (lf 1004423677678944344) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 70926084186217) (lf 990900775847247908) (lf 70926084186217) (lf 70926084186217)) (lf 3449251)) (node (node (lf 3691192343) (lf 107764958093380) (lf 3691192343) (lf 3691192343)) (node (lf 1695823) (lf 1062942977795899400) (lf 1695823) (lf 1695823)) (node (lf 70926889558077) (lf 882803390479368242) (lf 70926889558077) (lf 70926889558077)) (lf 113260637044790)) (node (node (lf 1237135) (lf 1004413777510744084) (lf 1237135) (lf 1237135)) (node (lf 1794139) (lf 990868890009780236) (lf 1794139) (lf 1794139)) (node (lf 3457297) (lf 8707809069770579001418) (lf 3457297) (lf 3457297)) (lf 102262098051088)) (node (node (lf 16308986035) (lf 1062972119015325738) (lf 16308986035) (lf 16308986035)) (node (lf 7852597349) (lf 7453331363877431509012) (lf 7852597349) (lf 7852597349)) (lf 3342661) (lf 138546787516440))) (node (node (node (lf 1155211) (lf 16912449600) (lf 1155211) (lf 1155211)) (node (lf 7896134315035445444742) (lf 129749620686943) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1126035163082014898) (lf 1062970465587003428) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 3539327)) (node (node (lf 1946378259) (lf 111063492804616) (lf 1946378259) (lf 1946378259)) (node (lf 63228026183699) (lf 909834881834975240) (lf 63228026183699) (lf 63228026183699)) (node (lf 2105595) (lf 8117450201319434911804) (lf 2105595) (lf 2105595)) (lf 7516741696)) (node (node (lf 1335331) (lf 105015306240036) (lf 1335331) (lf 1335331)) (node (lf 68725718605853) (lf 846753702739410956) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490079) (lf 1062968267100749912) (lf 3490079) (lf 3490079)) (lf 123153356161040)) (node (node (lf 67623924949035) (lf 909834883244310596) (lf 67623924949035) (lf 67623924949035)) (node (lf 7986798631) (lf 990873288862040084) (lf 7986798631) (lf 7986798631)) (lf 3195219) (lf 109961632350236)))) (node (node (node (node (lf 10000375941) (lf 13422362670) (lf 10000375941) (lf 10000375941)) (node (lf 12685107357) (lf 1062958370959122502) (lf 12685107357) (lf 12685107357)) (node (lf 8255266859) (lf 846774590507466788) (lf 8255266859) (lf 8255266859)) (lf 3195235)) (node (node (lf 1543675923) (lf 8265105228598277226574) (lf 1543675923) (lf 1543675923)) (node (lf 118760746303684) (lf 801722100888010760) (lf 118760746303684) (lf 118760746303684)) (node (lf 70926621024345) (lf 972886377069330470) (lf 70926621024345) (lf 70926621024345)) (lf 109955995164696)) (node (node (lf 18143888187405) (lf 882810539720867852) (lf 18143888187405) (lf 18143888187405)) (node (lf 119311441748167) (lf 118755041148936) (lf 119311441748167) (lf 119311441748167)) (node (lf 8657969249) (lf 103361878491196) (lf 8657969249) (lf 8657969249)) (lf 1008926176385433690)) (node (node (lf 10994736874783047434250) (lf 129749620613156) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1827023) (lf 8707854071681992327180) (lf 1827023) (lf 1827023)) (lf 3162419) (lf 102262098051096))) (node (node (node (lf 108861718642823) (lf 983094) (lf 108861718642823) (lf 108861718642823)) (node (lf 565315) (lf 111058459811914) (lf 565315) (lf 565315)) (node (lf 1941739) (lf 1062952873400696868) (lf 1941739) (lf 1941739)) (lf 3457393)) (node (node (lf 14161240211) (lf 8265123247394833252438) (lf 14161240211) (lf 14161240211)) (node (lf 15906463941) (lf 108856349065224) (lf 15906463941) (lf 15906463941)) (node (lf 16980598971) (lf 7969876238833885413418) (lf 16980598971) (lf 16980598971)) (lf 13087506460)) (node (node (lf 188431) (lf 76973599350796) (lf 188431) (lf 188431)) (node (lf 66526426882073) (lf 76968364376076) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211529) (lf 990899677141106756) (lf 3211529) (lf 3211529)) (lf 85766202163216)) (node (node (lf 61026049777679) (lf 12818645030) (lf 61026049777679) (lf 61026049777679)) (node (lf 876579) (lf 801722100888158228) (lf 876579) (lf 876579)) (lf 3375425) (lf 14362001432))) (node (node (node (lf 11476770955) (lf 1135009369001164858) (lf 11476770955) (lf 11476770955)) (node (lf 1026930679425286276) (lf 1062972122102333528) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986913395) (lf 972888576092618788) (lf 7986913395) (lf 7986913395)) (lf 3219847)) (node (node (lf 5838659591) (lf 115461539487826) (lf 5838659591) (lf 5838659591)) (node (lf 12322920488879339913230) (lf 97863514603528) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727329235005) (lf 909824989048946738) (lf 68727329235005) (lf 68727329235005)) (lf 138549404860470)) (node (node (lf 2214830105) (lf 990896931314827284) (lf 2214830105) (lf 2214830105)) (node (lf 51133398212635) (lf 8707628891700623392780) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277077) (lf 990902975675990090) (lf 3277077) (lf 3277077)) (lf 123151745286160)) (node (node (lf 12685041813) (lf 972882534818578482) (lf 12685041813) (lf 12685041813)) (node (lf 7315693637) (lf 7969876226739257507860) (lf 7315693637) (lf 7315693637)) (lf 3490121) (lf 1134992876326273052))) (node (node (node (lf 1286285) (lf 138546787516480) (lf 1286285) (lf 1286285)) (node (lf 1646665) (lf 129755190820972) (lf 1646665) (lf 1646665)) (node (lf 1675405039932162148) (lf 129750157590564) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 123156241842243)) (node (node (lf 3959644179) (lf 122610042732552) (lf 3959644179) (lf 3959644179)) (node (lf 133605361377491) (lf 1062957271447273480) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105535) (lf 7453376421863937851452) (lf 2105535) (lf 2105535)) (lf 1008916278633300040)) (node (node (lf 417827) (lf 107758515421220) (lf 417827) (lf 417827)) (node (lf 1567320846489067548) (lf 8117450174931155845132) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3227941) (lf 129750157590632) (lf 3227941) (lf 3227941)) (lf 837755296490422296)) (node (node (lf 138001260109995) (lf 1004421477313478724) (lf 138001260109995) (lf 138001260109995)) (node (lf 135255904018630) (lf 103358119854116) (lf 135255904018630) (lf 135255904018630)) (lf 3440987) (lf 7896134290838605381660))))) (node (node (node (node (node (lf 286739) (lf 10469965852) (lf 286739) (lf 286739)) (node (lf 9224227823600260169882) (lf 122608700686404) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044900) (lf 120952453382180) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293533)) (node (node (lf 3154239495) (lf 123158724870216) (lf 3154239495) (lf 3154239495)) (node (lf 48933166964745) (lf 882782497342062600) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121147479) (lf 882808885621522470) (lf 8121147479) (lf 8121147479)) (lf 1597456)) (node (node (lf 12550643867) (lf 129755190755336) (lf 12550643867) (lf 12550643867)) (node (lf 1089990970752647314) (lf 945866977925742600) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023663) (lf 909830485801779260) (lf 2023663) (lf 2023663)) (lf 1008919579315667022)) (node (node (lf 160535408844834) (lf 115461539381284) (lf 160535408844834) (lf 160535408844834)) (node (lf 15101304989) (lf 891789699013197836) (lf 15101304989) (lf 15101304989)) (lf 3227943) (lf 1008892084880637976))) (node (node (node (lf 1006706695) (lf 123153356161070) (lf 1006706695) (lf 1006706695)) (node (lf 1564735) (lf 972888583004946506) (lf 1564735) (lf 1564735)) (node (lf 15906726059) (lf 990889780730806308) (lf 15906726059) (lf 15906726059)) (lf 3211625)) (node (node (lf 5570224147) (lf 14362280022) (lf 5570224147) (lf 5570224147)) (node (lf 12175256455500754599946) (lf 945837291111350280) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8389615723) (lf 990910671452045350) (lf 8389615723) (lf 8389615723)) (lf 123156241842200)) (node (node (lf 51131384569877) (lf 945860934504169484) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211661586583) (lf 7785480200) (lf 118211661586583) (lf 118211661586583)) (node (lf 3187075) (lf 891820486144081988) (lf 3187075) (lf 3187075)) (lf 1135030262339436640)) (node (node (lf 1548459) (lf 105014769303590) (lf 1548459) (lf 1548459)) (node (lf 12987084341976450695200) (lf 81366410887188) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3473719) (lf 524312))) (node (node (node (lf 1188989885655097350) (lf 12482773050) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1630403) (lf 1004423677276291154) (lf 1630403) (lf 1630403)) (node (lf 7584210991) (lf 972885277557686308) (lf 7584210991) (lf 7584210991)) (lf 3228021)) (node (node (lf 1243008891927830546) (lf 138546787582064) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1613965) (lf 6979616776) (lf 1613965) (lf 1613965)) (node (lf 16846119099) (lf 8117477213021594533930) (lf 16846119099) (lf 16846119099)) (lf 1335342)) (node (node (lf 1319055) (lf 860280997248581652) (lf 1319055) (lf 1319055)) (node (lf 123709622509769) (lf 972854491231846412) (lf 123709622509769) (lf 123709622509769)) (node (lf 3195149) (lf 1062957271984472132) (lf 3195149) (lf 3195149)) (lf 1134992876326060048)) (node (node (lf 32439284424723) (lf 882810541734133802) (lf 32439284424723) (lf 32439284424723)) (node (lf 1925351) (lf 7231889370199221420052) (lf 1925351) (lf 1925351)) (lf 3522881) (lf 16912449560))) (node (node (node (lf 7453250302387237781643) (lf 109959216431168) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 98531217785703672605851654) (lf 1062970471157170268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255332403) (lf 1062964968028782628) (lf 8255332403) (lf 8255332403)) (lf 3539325)) (node (node (lf 18143619751945) (lf 122605478772744) (lf 18143619751945) (lf 18143619751945)) (node (lf 1695945) (lf 945859281344233480) (lf 1695945) (lf 1695945)) (node (lf 1153060609606779068) (lf 990889782341763122) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 109955995164736)) (node (node (lf 4362346521) (lf 1062972117538930708) (lf 4362346521) (lf 4362346521)) (node (lf 8191345281055680184474) (lf 8707664920497642422284) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3490073) (lf 1062960570519355466) (lf 3490073) (lf 3490073)) (lf 109959216431120)) (node (node (lf 65424633159703) (lf 122607492726834) (lf 65424633159703) (lf 65424633159703)) (node (lf 15906676933) (lf 891794097059708948) (lf 15906676933) (lf 15906676933)) (lf 3293515) (lf 837755300651417628)))) (node (node (node (node (lf 1204357) (lf 1134992876326813724) (lf 1204357) (lf 1204357)) (node (lf 68723570860061) (lf 107764958265412) (lf 68723570860061) (lf 68723570860061)) (node (lf 7449976939) (lf 801734195516096548) (lf 7449976939) (lf 7449976939)) (lf 3408225)) (node (node (lf 13892706439) (lf 8265105225299742343240) (lf 13892706439) (lf 13892706439)) (node (lf 57729259970569) (lf 990868890009567240) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986667575) (lf 1062952873400696870) (lf 7986667575) (lf 7986667575)) (lf 107212852920344)) (node (node (lf 12550627467) (lf 14966226952) (lf 12550627467) (lf 12550627467)) (node (lf 65426915254343) (lf 111058459639816) (lf 65426915254343) (lf 65426915254343)) (node (lf 8658067577) (lf 8117540273311982485564) (lf 8658067577) (lf 8658067577)) (lf 14631329882)) (node (node (lf 56628003266567) (lf 120959097602084) (lf 56628003266567) (lf 56628003266567)) (node (lf 794719) (lf 909804098328018956) (lf 794719) (lf 794719)) (lf 3244331) (lf 4295344152))) (node (node (node (lf 2617368583) (lf 123151745286198) (lf 2617368583) (lf 2617368583)) (node (lf 516143) (lf 1004423676739420234) (lf 516143) (lf 516143)) (node (lf 68727060930667) (lf 882808885621522468) (lf 68727060930667) (lf 68727060930667)) (lf 3244397)) (node (node (lf 10134659219) (lf 138553095848026) (lf 10134659219) (lf 10134659219)) (node (lf 14698537163) (lf 1062930883167813640) (lf 14698537163) (lf 14698537163)) (node (lf 8255332411) (lf 1062970465587003430) (lf 8255332411) (lf 8255332411)) (lf 13087211544)) (node (node (lf 121506572181645) (lf 1004423672578670604) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076798002144061472918) (lf 6936642381429482881036) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3285391) (lf 8707773037675025088580) (lf 3285391) (lf 3285391)) (lf 138549404860536)) (node (node (lf 1548429) (lf 122608700391462) (lf 1548429) (lf 1548429)) (node (lf 15101272225) (lf 882786895388770324) (lf 15101272225) (lf 15101272225)) (lf 3440955) (lf 8053587992))) (node (node (node (lf 2885787659) (lf 1135009369000771642) (lf 2885787659) (lf 2885787659)) (node (lf 1459221259681833026) (lf 1062972121699680338) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 110620845065368920025317422) (lf 107759924707364) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3252619)) (node (node (lf 10537312389) (lf 105014769737770) (lf 10537312389) (lf 10537312389)) (node (lf 15906611397) (lf 120952453382152) (lf 15906611397) (lf 15906611397)) (node (lf 68727732019261) (lf 7453367409167124955186) (lf 68727732019261) (lf 68727732019261)) (lf 13087211566)) (node (node (lf 1269903) (lf 1004410478975811604) (lf 1269903) (lf 1269903)) (node (lf 14564376776) (lf 76973598867468) (lf 14564376776) (lf 14564376776)) (node (lf 3326221) (lf 8707854103567829532742) (lf 3326221) (lf 3326221)) (lf 123151745204240)) (node (node (lf 11289920813158002606098) (lf 972882534281707562) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990819) (lf 8117369114535909539860) (lf 1990819) (lf 1990819)) (lf 3227973) (lf 123153356161048))) (node (node (node (lf 147335631970314) (lf 15033172032) (lf 147335631970314) (lf 147335631970314)) (node (lf 118211393151111) (lf 120954064461916) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315731) (lf 1062968266563715108) (lf 16846315731) (lf 16846315731)) (lf 3441023)) (node (node (lf 10330573015638421454856) (lf 105015977410568) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 63228026216531) (lf 1062952873400696840) (lf 63228026216531) (lf 63228026216531)) (node (lf 974943) (lf 7453367414664683094076) (lf 974943) (lf 974943)) (lf 119857706909760)) (node (node (lf 6510092321) (lf 105014769303588) (lf 6510092321) (lf 6510092321)) (node (lf 1810525) (lf 7453331359479384997900) (lf 1810525) (lf 1810525)) (node (lf 3359007) (lf 990910673062690904) (lf 3359007) (lf 3359007)) (lf 917520)) (node (node (lf 33539064487979) (lf 972882535489667132) (lf 33539064487979) (lf 33539064487979)) (node (lf 7986815079) (lf 8707773011286746021908) (lf 7986815079) (lf 7986815079)) (lf 3490127) (lf 85769423683612)))) (node (node (node (node (lf 1204363) (lf 123151745286190) (lf 1204363) (lf 1204363)) (node (lf 1423205656064114716) (lf 1004418178912763974) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449960523) (lf 990885382684229668) (lf 7449960523) (lf 7449960523)) (lf 3514795)) (node (node (lf 1224996691971784716) (lf 123159127523406) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 119310502125765) (lf 81366276538376) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528440295513) (lf 107759119400998) (lf 66528440295513) (lf 66528440295513)) (lf 10939269144)) (node (node (lf 15944730714125) (lf 105012756004876) (lf 15944730714125) (lf 15944730714125)) (node (lf 103367511432038939215151174) (lf 990910671452045320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8658034801) (lf 8707854098070271393852) (lf 8658034801) (lf 8658034801)) (lf 983075)) (node (node (lf 32438747488267) (lf 14966128676) (lf 32438747488267) (lf 32438747488267)) (node (lf 1843423) (lf 8707836057283482812428) (lf 1843423) (lf 1843423)) (lf 3457327) (lf 8053506072))) (node (node (node (lf 79187223900077411688054791) (lf 14630469686) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 11806492703664705601568) (lf 1062960569982378058) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1639378441600868458) (lf 972880879511109668) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3211631)) (node (node (lf 12013723795) (lf 983152) (lf 12013723795) (lf 12013723795)) (node (lf 1941707) (lf 97859890610184) (lf 1941707) (lf 1941707)) (node (lf 16980599027) (lf 801734199945347114) (lf 16980599027) (lf 16980599027)) (lf 900805692213190684)) (node (node (lf 8117414155484147122316) (lf 1062926485121916940) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 66526963769431) (lf 8117234002149041668108) (lf 66526963769431) (lf 66526963769431)) (node (lf 3350935) (lf 972885278631592004) (lf 3350935) (lf 3350935)) (lf 196624)) (node (node (lf 129754989936780) (lf 122609640030246) (lf 129754989936780) (lf 129754989936780)) (node (lf 876647) (lf 81370840072212) (lf 876647) (lf 876647)) (lf 3309885) (lf 1135017065582231576))) (node (node (node (lf 2885902347) (lf 12483231802) (lf 2885902347) (lf 2885902347)) (node (lf 178127595151426) (lf 122610042863704) (lf 178127595151426) (lf 178127595151426)) (node (lf 1657395039200723052) (lf 108858631045156) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3506553)) (node (node (lf 5838675991) (lf 122609103093823) (lf 5838675991) (lf 5838675991)) (node (lf 61028197556295) (lf 93466273333256) (lf 61028197556295) (lf 61028197556295)) (node (lf 70926889492573) (lf 8707746006181656166450) (lf 70926889492573) (lf 70926889492573)) (lf 1597494)) (node (node (lf 1564823) (lf 945860935041040404) (lf 1564823) (lf 1564823)) (node (lf 51133398278219) (lf 1062926485121449996) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490065) (lf 8117540281008563880010) (lf 3490065) (lf 3490065)) (lf 1135009369000722448)) (node (node (lf 1089973376418857106) (lf 882810542271004722) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 7047258181) (lf 8117414150532183326740) (lf 7047258181) (lf 7047258181)) (lf 3162439) (lf 138546787581976))) (node (node (node (lf 10537246853) (lf 123152819290176) (lf 10537246853) (lf 10537246853)) (node (lf 8486430125394151096454) (lf 129757338239080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68727597867123) (lf 120954064437284) (lf 68727597867123) (lf 68727597867123)) (lf 10939293760)) (node (node (lf 1946378251) (lf 122609103093768) (lf 1946378251) (lf 1946378251)) (node (lf 12470512453668972421186) (lf 972885277557686280) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2105591) (lf 882808888037507132) (lf 2105591) (lf 2105591)) (lf 10939727936)) (node (node (lf 303139) (lf 105015977410596) (lf 303139) (lf 303139)) (node (lf 68725987057693) (lf 846753703544717324) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522847) (lf 1062970465587101788) (lf 3522847) (lf 3522847)) (lf 138546787516432)) (node (node (lf 94905178124558541550665754) (lf 1004413780731969604) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6912794663) (lf 990873289667346452) (lf 6912794663) (lf 6912794663)) (lf 3277139) (lf 900805695434719260)))) (node (node (node (node (lf 13221601413) (lf 13825065006) (lf 13221601413) (lf 13221601413)) (node (lf 139100906021021) (lf 1062972120894373958) (lf 139100906021021) (lf 139100906021021)) (node (lf 7181262891) (lf 882803388063301668) (lf 7181262891) (lf 7181262891)) (lf 3228003)) (node (node (lf 1812111379) (lf 8265123242996786741326) (lf 1812111379) (lf 1812111379)) (node (lf 1663051) (lf 846758097832804360) (lf 1663051) (lf 1663051)) (node (lf 13872528070710259515480) (lf 990900775847247910) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 113262784528408)) (node (node (lf 33537319477261) (lf 882782499154460684) (lf 33537319477261) (lf 33537319477261)) (node (lf 119311441748119) (lf 120953259130888) (lf 119311441748119) (lf 119311441748119)) (node (lf 8657969217) (lf 1062952873937961020) (lf 8657969217) (lf 8657969217)) (lf 119859854639194)) (node (node (lf 10994736881380117200906) (lf 129757338239012) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843297) (lf 990868891620835340) (lf 1843297) (lf 1843297)) (lf 3227955) (lf 102262634922008))) (node (node (node (lf 13745036271623) (lf 123152819290166) (lf 13745036271623) (lf 13745036271623)) (node (lf 581699) (lf 122609103437898) (lf 581699) (lf 581699)) (node (lf 1941733) (lf 103361878130724) (lf 1941733) (lf 1941733)) (lf 3482023)) (node (node (lf 14161436819) (lf 981902374564741206) (lf 14161436819) (lf 14161436819)) (node (lf 14832722061) (lf 111055640756232) (lf 14832722061) (lf 14832722061)) (node (lf 16846315739) (lf 8117450191423830261802) (lf 16846315739) (lf 16846315739)) (lf 1008895937198424092)) (node (node (lf 778255) (lf 105013292859412) (lf 778255) (lf 778255)) (node (lf 66526963769417) (lf 801717702841630732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227913) (lf 8707854102468317904964) (lf 3227913) (lf 3227913)) (lf 900805692213133328)) (node (node (lf 11142328850567594852390) (lf 129755190755366) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 106994141370981130044981282) (lf 882786895388786708) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408193) (lf 14630469656))) (node (node (node (lf 11476787339) (lf 1135009369001230394) (lf 11476787339) (lf 11476787339)) (node (lf 1630279) (lf 118760074543192) (lf 1630279) (lf 1630279)) (node (lf 8255348851) (lf 990902974870536228) (lf 8255348851) (lf 8255348851)) (lf 3375485)) (node (node (lf 5838921751) (lf 118760074371160) (lf 5838921751) (lf 5838921751)) (node (lf 13893198023) (lf 1062947375842476040) (lf 13893198023) (lf 13893198023)) (node (lf 68726792364093) (lf 8117540267814424346674) (lf 68726792364093) (lf 68726792364093)) (lf 102265520652346)) (node (node (lf 2214830097) (lf 1004423673115541524) (lf 2214830097) (lf 2214830097)) (node (lf 104576584825608357357961242) (lf 7231925394598193938444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293461) (lf 8707854105766852788298) (lf 3293461) (lf 3293461)) (lf 7516717072)) (node (node (lf 1548437) (lf 990889780730912818) (lf 1548437) (lf 1548437)) (node (lf 7315693605) (lf 8117450179329202356244) (lf 7315693605) (lf 7315693605)) (lf 3162443) (lf 7379535384781250838556))) (node (node (node (lf 3154255887) (lf 138546787582016) (lf 3154255887) (lf 3154255887)) (node (lf 48933166964805) (lf 129750157590623) (lf 48933166964805) (lf 48933166964805)) (node (lf 1675407238955417700) (lf 882798990016725030) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 138549404860483)) (node (node (lf 3959644171) (lf 120959097602056) (lf 3959644171) (lf 3959644171)) (node (lf 133605092909203) (lf 107759924707336) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056439) (lf 8117459208518689669180) (lf 2056439) (lf 2056439)) (lf 109959216431171)) (node (node (lf 1400995) (lf 122608700391460) (lf 1400995) (lf 1400995)) (node (lf 15101305051) (lf 882782499758440460) (lf 15101305051) (lf 15101305051)) (lf 3260709) (lf 85766202163224)) (node (node (lf 7010609527555859234970) (lf 990899682979577924) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66528037642343) (lf 107756703236132) (lf 66528037642343) (lf 66528037642343)) (lf 3539291) (lf 117658213859356))))))
set_option maxRecDepth 524288 in
private def p19430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x375230bc22f1bf5182e11e82568bdf0f8c0c2418782ee061a0c1c177030508e61148238838308bc0e0419f82f6067a0cec17b03390ab612082ac8b9305ac6c143a7871e0e9a134c23f04d107ae11681ea832705e40c9419182f206420e1c22f03850aa612082a8837f08bc0df419b82f6066a0e8c17d03a107360be81cc846b08a411a4233845208ca17cc24305f1099611f826484cf08fc13342f784860bda16dc39505b514e62e485388b8f17242e345b38b9216ca2cdc5c90b3515a62e485688ab317242ac41418c2e05022b5c6170ad5177630b85ee8aaf185c2ab45bb8c2e17722b3c6170acd00262dd80088b7316ec2dc45838b76160a2a7c5bb0a9d150e2dd85428a63182c29846078c16181a2a6c60b0a9918f631f863c8bdb18fc2f645978c7e165a324c6630cc116b633185ac8c3f19ac30f45fb8cd617ea2f5c66b0bd516ae33585aa8b4719ac2d146398c721922302c6390c0916d631c85b48c07193c30145e38c9e178a2a4c64f0a91113e32e844e8aef196c2bb45258cb614922f9c65b0be513ce33884f28c6f19d427946258cda13ca311c67309e5188633784f28c3f19a4279444f8c6e113a1dfc621077d187630f83be8c3718741df45778c360efa2bac625077d15ce31183be828315d40a045718ae6050229cc577028114d62b88140806f14e401b40098a6a0022298c531001114b629680088a5314a400445258a4a00220c4c17707b606220fbc22b03ed07e611581f886bf0e441af431787260c5a18cc39306310c6e1c9831a85bb0e5416e42a784820a9a155c24105550a9612082a485f7090c17d43a5871e0e921d0c38f07410e8e1c783a29c1705bc7054e05849638126f4c16d1bd104e629081389bdb107c6f64ddd88e637726d5c23d1b55386e1ef8184820308ac0804dcf847e373a172c39d05c90d961cc836485630924158430184960c02103c231040d0806118820083ff08c40ff430984960c22181c24b060509e6123827886630e6c198432f87360cba196c39b0659075e0c081d6834b05fc0d2427b848e09ea13bc24704ed09ce123827284eb091c13a430784960c1a194c39b06510cae1cd832a87630e5c1d8436d87320db21b4c39906d10d9e1cc836686d70e641b54e01849638026f2c0a1039e3794065465581d618442b2c6550ac93866065856f049d17e630b85f88b4b19542d244eb89d6073a70bce1108f9385623e8e13849e38462e9864a9c1f028412a4e0d8abe192a705c38f0a420e92182c24b0609382607c812a8adb17242b643a9871e0ea21a4c39b072e0d2254fc6110ca719543294a8f953e2a06547812702522a02547caab02462a3a54fca9f150a04945754255847a03242b78254860b11cc1824e078736124c135832e860b02fc18242038462080a702c0b5060d380e1cd8397069938061cc839b0601073e0be81ce9bff092c05a83049bfb092c1824d9b87e200b42058629808e18a42a0c60b0a81164e6cd85929bf701fc0e14df987ea11940f283bf032614dc3124205846208126fbc107026937d61eb840a9be705ec027819e9a4737cc69b82891a4537ce14782831a99223e1a2888e9be30cf419c833b112137be14783d704a937b60bd805b033d095e1ee82568ba7182c2e9458f9b4603222afc60b0abd161e11e81251b5637442b7c5d50ac316ec2b0455582da14741c78447045e01fc0f6860d0c2619ac31f856f0b2619a42aa863d1bd6070c04b809908ae11640ca83f30056013c20a83d3033e16442c7860b0c9e14c430f858700120efc0c980d9091a050427980f3094608126f5c447045e01fc0e04de9871e14741d34dc587b637126f3c3df082a05ec0278185033a16342bc4de58b3a156a6f1c247073a0e6c13d4de181d203222cec65b0b39377e62683db189d377605f830883d308b40f44ddb8a7a173209cc229027137662de8dd78cd6164a25cc4591b3617aa25bc4b9096e0f426eac38f02de04e41d38dd38b8a185630b8614827305bc11c4101896a04040fb4137826e050c09c4dc3877e370c21c4dd18142032a0c3c3d9030d373e1fb803504d137360c280451b9715ec29ec65d0a793726317857c9b8f136421c4dc589b610e26e1c62b0cb6186a6e0c4d908fd36fe20984349b7b08f412b4dbb882a10d26dcc4db086d094e1298db7887236d62e7862f8c9e18ba6d9c4db08fd14ce2e985331b6316040c2452f8a5e192423f4daf8af206122efc5df0cb6172a6d6c5df0cb615e2127c23d049d36ae1f082569b53028c0654da787c606226d2c24308c2028c17d4da38afe157631c855c9b4301c42ef865b0a89367e09280728caf128421dc5670c2e195a21bc43b076610da2c5c413087102c605880af02b113ae2ce865b0c8913a627484f509d514de29b858a8bb7182c2ed4d9d89e611643348d9b8cd618ea2ebc65b0bbd149e29385d6982710542098c128b1b196c2c64d998bb217826cac4151b29365e20a8413197517de29785f68c4f102c295c52b0c4d176629585d884bb091412e4d958c5610e22f3c5330bcd364e28b849e9b232ebc0ef8c2e8b0b196c2c24d8f8b3e3636327858e9b170fcc2054d898c26361e31f85549b0b0384071801a9b0701fc04c465f8b5619ac32f4237845208da6c0c145029a04d26bfc147029e04d2580c281051e0a2c580418582ee0612128c23d04a1) (ReplayFast.packedGroup 6 0x10ee06b8e91087603aa2c9ceaf0b26185a760c02d008d017602e81a49d1b013c0374e6f835a15d272cc2311b9310a403281a4938717e431149bf88c6186e30d840a937b395c20449b9882a15da4dac0a10b5238346f048bd868622f22d4c3d50b5126c61ec8e59030d230e19c88c2935b0e5404581409357176429445a988c616a24b5c3e314f1245e29885808acf0f7c0c28dc90b1504ae4d589ad025626e44b589b5122e159c2bc85810afa175c2a6862f058a0acc4df89b107be3b042c580511d1a01c24dac9ab058e26b24d5c96b13530f94299c5331b7906d631a81ad8b060612095c36f036a06b44b582c305920b2c15a89ad137e245c4d883e51d82386c02885790b0215f42eb854d0c5e0aac038843901f605841088e331cde04aa4d3c3e5051a3aa24a1c0510b021534038430d861a229a466c05b083e0aaa427c05100e106d676985670af216042bf859d0abe18e406580c9036a270c0d681611d9a11fc23e82110a2a26ac11b85c103b216944d481eb039d206e105821110b106d64b581b513720f941ef89ad059e26fa0dac96b13860f8c0c289c31d9a3b4c2c0857f0abe18e4065865d0369159e0c1896a837f174c6de41b5836a26fa0d6c1ad037e3b520d6c96b137a0f640d681850b02157c76980cb122e06b409289b90ace0b0c4d645a9893611f22b3c96b137a0f640c285810ba608f42b38257137d159e0df81b1135506fe4e1820912d626f41ec81ad030a15fc31c85810abe030476681e11da226d46d481230cb6245c0d989be835b25ac4de83d91286077c0ed89ab138626a40c2857f0b6a06b424d856703de06fc4d34567846220a43cc821303d603540ae85a903e3159c07541bf9286270c4de81ad093212544b583d9030a15f431781db1352077c4d588cd0a0a13f41138195035626fc272884f1d82136c40d81f1037e10ca0d6c96b137a0f640c2857f0c7216042a6894313863b340ed89a903be26ac118884d08f607bc10784db134e26fc21381ad034a245c02480709db315fc76bc63908f506d6092812703693b560d789aa836b26ac0da89169d9b118c76689a89da7028c05089b513523b461188ecf817e11cc0eb4ecd8462116c23081d7017e26d2765c3ab06a53b26297857e9d83105476089a6909f26fc4d58505046213f44e184e509b6213a763c62f08653aee0c18ebb00dd3b1670d857d0c5e0f7c21a41bf888e06fc2cd86369d87013c0384ec18462103420981a500ca26c275fc1ef1d7b10546f94ebb8a9215f275cc12501953ade14483f1005a09a275ac0c91b47368c0c24dff863a37fa759c6390afd3ac6231847c9d5f111c22b4487867a121a756c22b0956187a71bc51f02d638da755c5c70c6d3aa6299824e88e30bfc198446d88e211b2270c4ab09c139760458e5c9d4f011c752cdcb0309094601580471bb60942751c16901d6159430883a89d43044426383689c47388c11c4e9f81f212ac0fb4e9d8a260dc41d34e6d82da39b274dc16d0751121e06b848706313a662d285ae9d2f07140f0412d841e04b26f8c375116907ae06a848903d5230619e88a2911f37c444788c09d1f3a3c3e24e95888a187a749c3710f19183e254860e9d23121c24f40b9817a02e40ac43418682222a747c33f0f653a361ba82aa9cd3010473445bf8b5a16fa73bce77049d38860b78e209ccb05ac6f5851f1bae16f411c4d898c3e3992247cd89012d037e06f848f028216a40f445718ae2025a745c02b03253a2602080ee9c9f058c727456d8ada04aa2f6c5ed0c25087603e821d1bed183e289860e9d0f092c12483669ccf11142a885570bd619047334e858a7217c2086c10d02b115b62b585b0825b03e4255856d02593a0e2b285349d0300ac1f986728c3714ac30d4e5385ba0b6c1f88e53055539fe07e81f69cfb01bc2a785d49cf714c42c84e798bc614b273bc40b1ceb14ac2e64e738aca170411c438182120e0409a4e71846e04b4737c56b0b8939b604080969c9703e47254e6b8b26115a081c103020a006a725c20f1c9539a606a80ee9ccf0b7414284588ae3361c2b84e658c76115a731c54f0c6939860d281b69cbf12442854e5d889a0b6a236c46d0a15396e22681c09cb3102c72bc52b0af539562e286150751394e2f385729b5f14946d7466f80fe111c3374e33842238ca728c07f012d393e1bb8513074d38f61088e3c9c9b03e4725c4ab03f139262ee86228a8f01c4205852b0a8d391e0b78e1c9bf337e422b4e35888e147c71a4e458b061752721cd89075139066eb85509c7f022c16e4e3d82c20ddc70e4e3b898e0db270ac4451c2938e604082dd0512116271bc2371c46025a71ace270ccf190c22b456d89c215b4333460f8c1e0e9a719c515046d38c622282da9c5f0f7c716ce1b1b9210e2715c64108b138a608884c706d5389e0b08e258a3e08da711c5570b89388629082369c3f18542cc4e1d8a4208dc6e983a69c2b020416d4dfb8c7a1162321c5c70c8537e66e083a89bab159c2e24dc7874e370630a86408cdb19b404c4d9b889a070a324c5f70ba1183e27086490c1d360e6f48d89013119d630f860c8ce714c42b946718282188a337c09708ae19b62ac86428cd70f8470a4669810202622aac2310aa9094e11e82528cc705e46fc46618512366a32ec3db1b81196e1f18db28c9f0f6c6e3463f8452)) (q (ReplayFast.packedGroup 6 0x265a177c399073a0b6603284290561098615b8a7704c2090c12b82d79e1e1752130c2b3140d0326264838a818b0c5418982d905ae19c204dc8a314ae0e5c1cd834b018a28cc04d82991431031615a80c881371c2c04d8a49018a281c4548933072e0e6c4518a57069609f40648261059229da130c05104860f74209824f0b96174c2eb864d0556098417786a10ae5031616180c88137026c454893281370e6470083cb073a0e6c1818017056228cc12083c9002a378c50c8abf12c60c144f3817d01360e5c06487c909920e2c08a8051018a156c292802d120922a616580c891470ccc45148a5957e29223e4c0c90f9229dc15a82c31466281c1ee8dbd0b9e18bc2c54085810a022429248a38e160e5c52b87c5066e1f023e4c2c90193032453283990f920dc43df40c981921f1a44ac39b07322a921e3c39b07320e741398275078e004c15840c98a0613ec27384c903b2077c4f38a7b12c6265c050846307c603243e5ce0d08fd1f261cb87c081bb037444a87c906ee1f2a44ac37306ea1f423ffc08b1cb51c2e3ff870b140e0b0c3ffc399073622841cb88a30a0613ec0a5815314ca37ec1b988a90ffe2254519835714922afc09982cd09c52256532839b073222841cb88a306e61ffc6fd88a90296054c15c822502691c2e38582b514651c2e1b78399073622841cb88a3073a225438582a3114a111416482cb14ee24cc12b85d50a9e36cc28e806d02c636c41d34dfb87360e641b888a091530e6c4544df38a9214fa6e0cda7047136ce28e8de91b63370422c4da79bf6170a447c39707360d0c4474ad7816a0c2255fc39b07322aae05a83028c8f118c050824f0b9617542e8859d0ac2191a552c24b1bb91e16404846786e2200217cc4c702220812131c211041e1e620c7c3dd1b65040623384ab03a103763c28e930f0d021e73a8408806f15dc027817b0b1a37cc0ce82430be6149417d82f901ba021c0c78263020216b401b455d83a2363c75e42bd8aba2b2c55280a315560af45874aab8aba2a945558125157d2aae028855d15560eec03885450bae0aac1ab8abf85862c8a555c55d15562c3c0288aa501460b0c591812506ae01c417d85f30a892aae2ae8acb154a028c15ec2bd05762ca459183df1e222bc45558ab18a9a36c2555c1251d86069c56b455d858a2a9412d8aab15920f8c2ae857f0309157623080a30c7215742fb847d01920be419e830b069e2c6a555caa508c2028c12d83db1556369c70d8e710af215fc2f9863905f2197423e833d05862c5a555c3db154a096c56382b305862afc5628051082613641ab82ab08c2028c2f286390bee11e417c849b06160d3c5614aa580422ac41628aaf00422a5c23083e302ee002c12182b305862a9455580510826136432783571b8618ac1f582430bae17cc2bb82ad05ee0b54130830b04f62a8a789c1231b5112ee25d83649e23048c2cf4f0f8b06386a786c05100dd3c2e1f9802b03211936028864c9e130fc4144802d04cd193620982a88c971934091864b0abe36a2783c3f31d153c161f882890815369e23080a302ee369c2bc85f31e030be4185834e9ce3163c70d4da38ac2032242cc4ff09ee1392087c1a1021e07fa324c6491b79211e1f28dbc8c8f18e40e88dd1041e11fa322c9a900b916de0b08e708b43160c213459f9b46032a160c0ad0581109e1f28184858311a417d418d825605e4118818d031615d4292840d0092069215fc0e9008d04be00281d080bb02cc4bd89131e0e25dc4ba82bf127e26841f08463025e25bc213805d13361034323412f93420f8400e89770a0a08c427e81ef0582026c2cf80d1025e139c42c459f846213744c7812f0fc2084442342c183de118c0e8859f0b3a3634322847f09b6266c6f682c113010afe15f8974876b176c2db42bf81420afc1dd83b51e023c144bb42bf92ee0284784896f03de07442d0859f0abe36340658ded024e260415f898e9e13109c02e899b081a0f747824f07835e244a017c17900a600bc0044efd8aba17446de45378a6e1752059c0b31dfa2682782c2311b7a17542e785610c5e032c21c82111dff083c4234efd8166244c78080b31da2261c77f89131dfa25ea781c5250ab5191e26d847f0c8e18bc6e24efd88c23bf4325847f09b606bc4bb4f018366266a77fc0b31dfe0f844bd4eff934202ce05983e507c6283a059c53301653bf62e98daa9b6736f46da8434816702cc48e894d036628246d981af13d936ce76889f9030a15e42c0857d0b1a157c3178da9024e27fc15f89f31b6606a44e34db3882a10e41078dec8c9b11846d940b38166116c0ee8533123a06142bf863913da283c0d9865b141106b60d6864c80bb08c402e4efb8056011a77cc187037f06fc2c044278462109c02e4e59882601440c285790b0215f42eb854d0c5e396277bc4150c9d3bd6028835705553bce0928ec29de30a247604e59855601c41ba858a9c8b39140c349d3882a104c4e98e5914613bbe48c8e5912453bb614d825c9dd70fc42044ee980e2398c2c545918b223b9e2a68ec29dcb0bac1a64dcb9b96060a771c4d90b153b8626c85669dbf0f2c0d24edd8142028c4ba8ed1130d376e6ed824e9db7013c02889c71cb227ca76ac24f1bb60112769c5db0ae53b3676683d907ae25ea766ca0507ca2652748c5a50a6902ce11880b303ad) (ReplayFast.packedGroup 6 0x239c01585fd12b205e4028824101b60f4c20980ab0af222f2055c52505ea15da044c03312aa0b244b3841300662554053894502f200bc06d83d71b7a174c1208573095a022414788e6811325140bc80db07ae36f42e982410ae6172c2eb8051055217342958409128a036c464838d08a611542e6852b0b96161420584850c46177416e808901160642053c2c3129e00bc473894501b623241c6896907aa00ac028828f049e172c2e685850bae14ac0c9819105560a9c20584090912022c223841b0932392416e403380d200bc0a58153071a029c4af8955119204cc4b4824100a20f54055894f1b7a172c2ea85cd0b0a175c2a1854f0a56031419980db00660aac1de841708362514473802b051e04842928df5008e064c06c8495093215a4075403381b60f546de85d10c72172c293824111920e6c1c6839906ae0d6c4ac824b1bba252c0be84631d62125424c8577082e0a8431185f905b60c5c18c82810066099a16dc39707360e7444e83730ff9036e1f98944818b25a44af802f072e0312055c969005e0e5c05580c592b6126c45f88b306e6201a055c3d501562564230829b01b625441f880c481b70e6c1ce827307d6031600382c50826259a055c39b0732380418183c5001e3bb2053c2f1014e02ac28184fb072e0e6445688b306e222ec16284e281570bc405380ab157e0d241cb839b073203144508a60818b00bc28184fb0732126c5218357058a138c4998a5c815700bc51f80ab0936380c51440ab805e02ac1a48a2881572afc51280ab11160a4447b40ab87360a541868a14814f0bc40178717157e036c11e83d7014e02ac5128a3f08c236f42e580c50aee05dc4c240c587e626ca055c02f07ae08f455f838d00a20b6c46d8a51018a0a3c6f780ab0b9617542e685850bae153c29582ab024226dc1f9802b1e0e0644128840b0812122422380d50932223a16dcef504d3177c6de40c5957e23ea053c2f10e2e036c0178abf076e029c5128a51082e106c47d83d71b7a173429585d50a86172c2938abf11b60e5c1c6839d051e0bb414c8a17005a09a42058047092a12644e1848681570a3c1eb80270be9029e1dd82f10e2e036c01783d7071a36f42e585d50a4e17cc2a780c511ae28fc47b828f06b20bec0028001014e02ac258844902420b6c2fac0931da90b6e74282da8243048404a806c89630e641ce8f090bea220a1acc28f11ae0f5c6de85cd0a56172c2c283b7071a12c41ac89b300563c1c0c8825108163b542048489088e035424c8093012a19c22fac2991429179e2ee82da8ad315a431b40c585e21c5c06d802f07ae36f40628e4513490316178871701b600bc06283d71df10d467218098818b0bc438b80db005e0d5c1cc80c511d60a3c44240c585e21c5c06d802f07ae36f42e585f30b9a14ac1db827d08160ccc0178499092a0eec46580c511d5036e55f8333005e0e5c1cd89f7142627ec1ea846111820d4418d80db000f0d5c1208ef50bca179c2fb8573000e0bea18dc3f3135d036e1c688d3082e00bc24a8499083613cc31e8413076e09f423083d511e603142fa852b08ae1022062c417071a106c31185f90c2a09f41ab8051072e0e641ce82f705f6000406d80ab063617fc1d480c5113d17fe09080950bfe01b238bc2f1005e1c5c4fb8a1313fa126c460c8bf06ae2afc4fd48bf873222b2447c35d06b619c238bc2f1005e0f5c6de85d50b06223c38b849b030e2632447c02f111e0fcc4e2488f805e298414583d71b7a172c2eb8a3f117e173429585d50a8608f438b849d092e230c46083c911c2097c14e888f1d82243a470c8e30b0a00bc1c689c5144205e42bb841f082e106c31b859b1bc600944878409008a37ac0c848c394c20e5c1cd8399114329441ab88ab066e228238bc717147e2afc1cc8a5106ae22b2460c39b07322b5a45fc39b07320eec22d8ef515ae294238bc3d7072e0e646de85d10c7222b4459837109010bc65388abf148e118401788c307aa28bc028824100d20e6c1cc88c105a629ac209834914aa126c45388ad0e2e0bc42ba88bf0011230646082c5140523061ea88c091870fcc4dd48c19b7a39144c948bf937600ac48048bd830a2502160c357058122960f78dec8e17194c31045ff9be60112130c03507ee099a04dc4610f9636a2017c02f04c228ca017c905005e281c2ff8a650692026c52b88bd01d20d5c45245ff805e0b0c50345fd87360e641818e01002a0f246f145b3953e1282017c09b072e0e6c0178e0314ae10a61a188c0805f29ec017846107c2385c6de402f8e1629ec1f08dbd0ba218e42e5859d0baa026c470839b071a0e64524824b1bba279c21484630ac20f8411e8dd1014211fc23e815d01f604040e881cf06ea0d7c10780d50bfa17fc2d285b30a7207ac0178e4c917b026c1cb839b0732295c45e88c3117d22f61cb839b07320cf445e470b87360e641cb88a1069a1c2a53bc0d702d20ce42898655074928662ef860a932f368415549638baa153c03848a5914a258a499c4d9115d0d2614d83489153008477648a38a5e1742400c35710011f261c5811500e11c2e1cb83991156295c19b88ac88532afc4b1430987960c22130c39b07320984524839d08520ac400b83028d43368c2ea442984c229241e58e00862b0e5c1cc8809115e0dcc45a43138c66174c12b426184c2))) (q (q (ReplayFast.packedGroup 6 0xb86170844890170cdc40588b293ab33cc4ad8c3689030614759848081df03bc6ea82328a0314042838331029a0da2301c6030b9d272e1f08e130901271628e8dc708ad190e321895e92830eec23d445187f20b842284933928224ca4e1c6431c4927065448281152126e64dc8ac4937b0a3c1418d528c87190c3f149b995962aec5418a970b0e2ada4dbc04f02f63c0a4d9c3e118f526be015802d180126b61ec8d7c934b0f741eb8c78933f0f641ef83e51a852626231847e930b118423f4973805625ca4bfc3df07a631b24b9c3df1b9911ce016802b194102fe23980be92db013c75d496995de346c61e8cf91217391417a47878f0e242a4b3c51f1b4e389a485c9451215258e46d84051b61221620284588f8322141a087c092bf147c11c495b87ca3aa2453ce550271217e1418b8690b714746fc420790e6081c3d347c982de14843e483a89017229c19c87c48fcf0fcc4d844298c86389219bc429066e1f023f1c51f08ad1e1e4a2816702c21e1a3b0c761041a08443f1476190b6082c40547518ea2083410887e68ea3203c105885e8e7b13bc3b0473b806a064a277c73b0e7a083c3a841e989de07a223ac4751c95256670383d09093146c424473b841a084439d495582ce057439e42058436081205fc0bf060d221e2098dc2868322141a08345110d21ee1408eea9093143c43d47ed8fda2124107887a92a302d406847df841a1f7a4a7c5190a3621da4a2c16f1289252e0508524928b058c0b4877e92832504145829115c1250667b828d15d924ce6888cf3051e2ba23f7c87d0fde083c425490f87e63272485c7ab02ba1fb2482c3dd1da91ef6005800d01210cde19b87bc86830d0445948fb851e2a32377c01701a1081e1a1886e830305fc0c086ef040e1b7a32fc0d5105911d632f84e085fb0bf423a48f787920f2c22848bf917e14d22b6c4b1041e03e42b648f383aa080a475c01d01a10ca612582470651239e62b82831895238e0a68330874705a406a83a283d316940f448e18146167a32ac017002a02421d1c65507451ff61bb82110ff914f606a84868a5314f429448db8a3a0ea244fcd23113d235e14782891881234e752804291973a0c07548c98996187a461c11102160c1a2ddc5bb0c8123065d08a9305122e2227ccec70af904ee5588e8c80e72ac403940f18a0213e427240ed81e204ec07648bf8b4a121a45ec0a11bc122b60208408915731e4564828f189916ce28c85b29143228445b42078222081a32bc4890cae17e2450c7c3068622c244fcb1916022bda447cb05164e0a0457f488586823a3a441c48901aa19c22fac51902d20d0c1d445db8a6e17d22c4c5890bb6373a3fece0b0f93374c71045b3867e16cc1d4478589121282385c70b09411cce23180a103a1021e043824e8e2f11dc2bb465181960014038464b81420c6a31fc651093d10ee19e843a81bf0e4c06f425387ba094a1e6c4910799183e02782ee8bff0f6c32545fd86e2183a2c9c4470b2517e60b28e68873b05b41ce45f587ae02aa2f6c3dd0b15177e11789ac8ad30dcc6f8434186860d02299c16b1ca113ae0b68e1c88e3124423844b1841e3a7a247c1611c650e060b8838085eb0f5c17a419d809e10540ce43cd879e0f346c2801b04da0cba243c48903d10b761d385ed05b911261fc8276883700e40ac441782ce03aa1e3c16102d6059c39943bd888a02042e285c30aae177431e8e3901310e7603f848f1bd10e36290863e86b3020422282dc821b0e640864349888a36ca18dc463039d0c663c28802862f028423184eb0b5109564de818483d7093c2e5859d0142073c0f58254861b00ac753430387e2370a06dc17b07a626e2019c033056e036a177c12900e1036e18180db00660bbc4b982b513260c34159897e861b0c344d243139cea37d2186c23d06263bda181c0db133d0646230847c81b700cc01780db03220f6418181850b02174c12782b314190c0e13e83c7143e0a244854257805637320c8c033032200bc1ec8397073a0ad41598257060616042e982ed04fa093c5018ef714250bc61ba82a986ee22aa12bc3d90369064601980db05de00bc15989d507b2272c0df830281b70adc019408992c636f2019c0330112036c0c8802f07a6095c028841305e20c34161897f055223aa178c397073216042be854d05e10c36017819106070f4c0c24257805e06441e98985030a2afc51285810ba6095c16189f684af090c12b42f5851e093a178c62f00e210e416dc11501910aa601780330112036c0c8841300a20f4c1cb8399051e093c12985d50992153c3e44191947201441208abf149e00bc0ed899f13d605dc0c380ad0af21494485802b138104861f9840881b700cc0448121005e0b3c55f81ab01b5048655f802f07b214cc01783d902ee048416789f713f60c6c4ec824108d2061c2bc8577083e06ac4e54121859e00bc44a81ab01b605dc1ec81870af216042e98dbd13ee284c4fd831b13960904230841f0aed036e4bf89a5131226144b9823d07ae11846de817b083e172c2bb83f312d903160b785210472374c70540ab8502093a044c03312aa0224161894f005e0f5c140824f0592259c02885cf0c5e0e5c1cc80ab022a0e2c264858a8157253c01783d70502029e4b1824e81132554019802f12a2029c044894f01560b3c4b340ab928a) (ReplayFast.packedGroup 6 0x1c4419a86fb06660912361c3870d851f9622287148d1f1f941c3868e8b7f16fc25847ed8e321f961a287bd85d61bea324c1530a150b061f286490581074605681ef03a2363c6f64107820e07fa3cec17700a236ba3aac17707be104c73741bf87ca06fc70d46cf888e1b3a39dcddb008d09161238245053916de1fb873a82b70e0c0ad44e782da025a25dc3950d3d0cde19b87250a3a1caa19bc5170a321c8a0adc249049612ea084c33f12c503ce35e80f30d46059434340f38d0e056c07981070dc608ac084870f072201f40a787150eaa16dc21684e70f3a0cdc351479d828219043f186ec8eab091c1248443088a0b9438145b7848a092416945919cda39043ff44e780fe1b220adc07d02b512f61a18718866f035436b415b9d0e1c3c6c08137026a03040ad81710d461bb434387110b221b8c19b871b06e2091c1258a770e1a0cac19980c4866f1c44123824b097a139c27b83310e2a1c6419b8a7a8b2304d40b8871102b63a1c3878245049216444fd871b05a610b42fe45918dda08344fd871a88eb083c23a453985c61ef2211c0630561108621084230a15128621f843d07a111b6110813688cb201443888b10ffa22e220ec7ef083a1f94108885c883b082c3f642ff933e25546ef40e1848e09ac070832d05fe0f4220cc3dd049d046608c809f019504be0f7812f033d0ece5a58125176d058e0b18373074d0c4e147831305e90bce2c88ebc85a300b412185270a4a0bcc75b42cf88d60c1a0eec0d51d2214f20d6c07d0269000e00189dd1da229040ee8a53059e27bc4c58a5f14c20f8c0d642cf800607644ee41dd83ba0b0c01b40039316000c1d9841903ba00dc16782d1036d1066529800313de297c23185ef07c6137476443b38462372451381ab14b2104c1d942ef80a20bba1d9c00313de0f7c0c2857d0c5e371452f4003836206bc494898b11be04ac1138a591c3615e42c681a7139e013c6f38ebd0376000a18dca031d7d07764d4898a839f0e6c72f41cd88da075a0cec5170b82170c329863d144a12820cdc22d01aa14e20c9c51501f60dd42db418b898223ca09dc3d7051e3b5208fc4470a3a36c451440ed81da02a60b38e72814b0f5c4d94031917621cc10688568007060c2c0854d0af216340ce81f303ea06e400181e503c601c420a83df030615f431785810a9a38bc037815f1b7605042888622800710541ef81830b0215340388e2d030615e42c6819d037210541ef857d0c5e16742c2858302f204ec6dd815f0a2202940c98003006211942ba40a587720fd40e78623014a050201bc12b02f225ec05489ed034e06bc0d889c7123a282476d8e1b1bce15e42c0857d0b3a18bc5078ef713fe00dc0ef894d01420c6c0c5853104820ad44f94037941e25ec05489ed035e24740d88a091c3615e41ef81a7138e105476d812b02f208c44eb8ecf03ba27e41218461134a00da054c97b046202a44e38dc9035627cc504841307be38b426d8a0e8153283c05481ef13ae02cc4bd82311d9e27e42f785810abe3c4c0ed894c815308c405489d71d9e02cc4fc81db023e25342c0855f1e2502a6054811f830625ea054c579023e0ecc054411f8b3a16340cf800513760742054c5790b3a163409583b70776106420e841503a2073400280a903ca066c0dc8a0f141206cc48e857b0a5615fc2da88d50462089c50288f10eaa291c1098215109a1e6408f84d511051d563aa88ad0f39291e28f8d88945f3af4501c58d0af2386a0eec2311d9e07744fc80a312991196232867093c7048c03849bb88c6283a4c9c16702d61ce2497c415087124060bd804f0a4900ce4c9890114060b1c0194901948e2402019c90114e20f8c0198a2f030a16042e982b31406278c12748959cfa093a019ca7107c624bc0288241137605dc0c285790a4a225401949bb805626ea523c3e51d52278e147802e930b0f8c0d68984912b028c05089e3112a291a17dc46105f52a261ec81871cae3c1253dca291ba6257a535c07f0ae129960d482f88b1f060c050858e8407044426382028987044471d44bf897e130c1e84a6187c613744c2401980420972008c01100320342377c00d0ddd1096211842506c90ab61ca839100b6107c1564a49949e292452a4a57802a0342153c39507220a9a17bc3910726118417b4a5587220e3c1bc4a51802a37f21bcc4d906f1293e1ca839108260a92153c051054d29262eb860092b3091412c89589487149c75b40fd8b1a015c0cf80fd0a4927ee1c489fa91cf104c15548bf813e027405088be8caf0d1432b409b824a026a46bca4311ae239a521cac715760a0455e446b88de11ac2854a398116366a453c52102de229a09ec239027a17042b28a388bf305ac73985f8947f05ac7118098947305947444a339baa257a514c51d1d352896276845880f3033c03c81369443109415843fb87f6142a1f3c3e704b9270e0b589c2943f0f0412e4a1782d608da50ac16b0a3e0ef411b48858a2e2212509ce23012d28366788d0b051e2b9a503c445138527ee112844109d1258e28b896293ef088c27449eb8a3605bc09c833f1ca9279e3ff8e5d13b317742cc46678a3e199c11a49a582ee00ac48bc91703051fb6106880c8ec31d843f645138a3a144c43e495587ca2692424c5191091253e0b2895488e3145c4a7444d889a38fa224c0e108e1)) (q (ReplayFast.packedGroup 6 0x3e40fb40358d8e111c03f851d0dd20fd471586c700fe111c0b683f50b32070c6f5842f086214741c780350be2156404c8097005619dc24b40358d8e01fc22383f50b32070c6f5842f086214741c7822f02ea38541ac824100b600d42a38289092e39b41ce855106e2133430f8e53091a122c1fd45478d8e16646f58e1500b609041ac807f088e070c1f9842f086205b428e838f045e05d4079866d050a0dc426688cd1ca6188c2f084850c4d125e2d8817f04121b1c117817505e63b0c25585450c4603f40fb43f5885e05b430a85570bba3a7404b8e1500a2265a0e3c431088e05b403f851d071e08bc2e285bd0c2a155c6eb8a29074e026404b8deb03861334148804f07e6071c30f42258d8e1c4c22380d700fe14741c7817f041208bc71e89c31c6e391c3e48e210aca10c426685c50b7a170c30f85571bae18f41fa85c91bd61a3c148804f038f125c2a340d78d8e1c4c223817f041208bc0ba81c70ce601fc11286170e0a19f43788727072a147c4e18e3702d6285c50a842f0b8a16f42ab85dd1bae172470a83591bd6070c2c4802b00a2035c038867f0281185e3398713038e05fc10486170cf21aea33fc0fd0a8908960e3817f0d2219fc11286ba8d2305fc11286be8cff19cc38981c702fe082435586798d6a285417586b88ce7071c3408617844205fa0e3c68502fe088c38986af022a071c36f86f90dd212a428884ab02be1a5c1ca86c700fe111c36986870ded071e0bf871304121b1c03f844702ea259c28f89c31c6e285c1e9806b0b8a16f42ab8dd70b5617246f581c3005610541f9867f0c2e19e437086d50962071c0e486728c2f1b1c03f84470a3e05fc1048a170b7a375c0e185c50aae17240158deb0bba38dc03589c302be05d41ca8a151c2a0d64120861701f203d473d8ebc8c2f1b1c03f817f0412285c2de8dd703861714117814101ae1a4c30b869081af035406b83fa8cff057c363807f02ea1b94384867f1b861cbc36e86b101f20e5425786868d5f086c0bf46ad82fe086c36f46178c2e3ab219cce5d089a1ffc51c8287119a17a42f085430bb23b0419c8dce8d5708940bf46a586ee391c379441b8142193a01dc03b0835023e047801a8cdb05b46c142679da6099a327c177122d162604c8097005a01440238df300e112860b280410cda22121fdc5890b6d0fe61fc83fa8117022c25044bf811612fa081c08b020512de04584b68c6b022c6c2401b8116006a1e8c08b07a1152e6cf84d90a96153c31c863508fe0eec32746a3838e1492077c16701dd19260a886488d3f05ac11c468f888e1a3a0b7c16f14f502961f280a48d1305bc4c945138a42144a343c22d1105037e11680de82ff1a14375871302d605fc363467b8686229a2fac3430bea0e84308436d888e0db20bfc44702fe257a2b2ce211bb2070a254c6df01f21ad2251c4470a3a39ac6f5417f8b8618f42e285570d8e05fc3f185650a65060625184a90956060230bc5bd1bae1714117807f02d6185c0f381408a53145450b848f0d0107de0fb852903f1195e21681b68acb10b40ad45298332198a0fac1f503c60794338433582d6147c19a44c382d6257a25ec16b140d0ef629e8e9909610e8606a85650b4a03ac29e80c11d2d08ce1e3823286db147c6e0435186a22b841448cf686a30a0c1408aec866b0ef44af424b82ce28cc20b424987c2093a11dc51f0bf1087e0ca815b80d206da079c08106a1022e04586bd066a022c11d821f071203ca045c15b0dc6092c12484c30dda0db4045870f06e603121b6c4bd0e210cd60ad86e28477056c38c824904960cd4371871b0986143c38783910952195c1b687030a5208ea1b6c71b049609240ad86e309861c3c25487190a1e0e8432b824b0492056c37184c30e1e0e4419a871905d61c541b686fa8ceb101469643a18cae1c6c125824902b61b8c261870f09520e4438c850f066a022c3888371074218343f2861e8caf08bc36443a18a320e8224fc489093d056e0ad84bd8d4612f43de415b8e32056c28784ab04560cd4388838f0a53022c36486870e2a28a4223867488070eac169423b85d21c420adc71b02b608ea19dc529008d08ee115871904761c3c1c884b506760bac19a86fb08061c5225ec7190d0e1c5436b84698a2e101432b44038a2e0db622284051b390cee38182e904750cde0b3895e866b0cec38c43298a0e0cc211dc715066e13241158719011608ec19a867b0e3a0ca41c786cb0d12111c0b68a29023e183442d83ff0806187c25784b31b850cd63888337066a1a1a19dc4890dad0cd625a822b011628a430683910e321b5c244861f088e1b22194c4890db5091e1078e08848b01f4236408b86da0ccc123824b048a0cac0a2808b065213dc1d883350d550916386833b0489064e108819283a311a40e8436d897a1a8a045c08b06da0912347c51f08b112ee28e84450d3d0db6045833b85d61a8c19d86fa81171c3404587ef0d1e1b0a045c24706660ca4283824904960cac0aa82e5029a13fc1b686d7045a120c42b87ed09760cdc04587250e3e1cc439586cf071e12a434fc6230c2a058a045c15d048e0924172822d06861c7438387230e520e4407d84450952220c04586cc89771aac35786a50d3e12ec35985190952058c3568e950c191fb63f686a290af0e143f7c6a3066b1c641a18710848b) (q (ReplayFast.packedGroup 6 0x1e0c40285470fb107ee0fd85b79dbe075a2cdc59b1b910dce09183728b37080c16c459387b201ca2c8c211108916263f08809041a1faa2b8c0a10ab115be0a281308a8f059c2a344c187be24ba24fc51b093d075626081d48acb00d400d455984821e7225dc3910975077611681dc8a8f111c32140fd82f603f2294c22d117d10ce6da84328a1702ec0a941d583aa0802281c1d303fd13ee45a8855041a21ba27cc635065913ae1058852899b01840d242cf8c6a0c7401e41cf81720b3a0acc1cf02b112c661b89a919e512b60b0823889530334067801a846b146c11a42fb89f2061213cc2fb04f1128e120875486e305441b840ef81aa03ba24bc0b101a11086210887287fb124c1fe448d82c61e32224c5610231064e3db87a30f02064c3da43cd902a1ffc43542e385c60242070c3cd01c21122245c11b1041120e16b8dfc84f300bc13c446788ce2704147885e88d72c6c69c828f1ae1119e5bc8b7f05122a1a0e7c1cf09260f4222cc7410eb61db43fe877287fb09ac1fe4327864e054a215c1690e69108640388b30ffa22ea17ec4bf05f9102e45988bb06ee201a1fdc77106861db2140c28117c22ab41418be685030fec147828115450fee550828917b50fe65618c6d051e311a1fac05f01210f9601b88ef051e27c21cbc7cb01950d461a8839719d90efe5ca88fb16f50e7611f824119f90e6e283842a87330fcc64443979a020a3c571408787ae021a1bdcc3b051e2ae21b2c4bf06c90dce2af854d0ca10dc6282836a86c70f7c1f18bfa86bf3a846e4435d95623c321adc3630c910d2626f8436800b0f6c209824106ae118430e83bf0bc617dc00243398216006a18ac2f9017d0b860ac802f05c102ae1ea80aa862304946d4430f87aa362a184cdd10ade092201dc06102a500be017803a85f700bc1fc42f1805e1082167c02f059d073601781cc85af00bc23540b9805e02e2058c02f01610566017850a82a700bc0ac414b813e045c06540338f4e1f1c106879a805f380c0a9802f131a052c01982f107ca0b2412782d714b90bc60a582f100650bce2bd852b1dd500be47e814b006600bc14782f1858627f216ec3e11c1d0b4623080da8563090444342a38bb616da150c4db04a5098e18482b0800b239c00282fa844b0f8c4c441f788c6035a0f3c1850afe15f431c862f038f11fc1dd8dc482eb05d43fc41ad8d4236aa0a9c3970736202a0a5c4fb0a060dbc0a581ad09c5052e0a58153062906b60a5815308820c520a9c14b072e0e640a984671005054e1cb839905e1052e110836f0296054c0d641818a820afa0bac7df0fd1058e131877d041a1dfa08dc7910686209206bc3e109b20266451860a806b05fc04c803504461a3201ac099006a05fc110822302361b14396817f0412389c363844702fe0824174872709d61f244e182e701ad046e0bf82230df103ce2e1863d0a22111c71e8eaf038e116204cc03505ce00d40bf820905d2026434586831c8e0ddc1108680813302640b580f281330264390817f0412088435286c081331b1c03f8511023618542ab809902c6393c1d383a90d8e111c264817f0412088435a852901ae270a0b1c6fd00821a9a08dc17f0412171471286f102fe08242e28e250d8e01fc2238599038637ac2d88511071e1b1c03f822f02fe088410d86b50dbe12a425881f50da503ce0b2869681af1b1c2e1863d0d1e17142ab85c905221c041bb81c6806b05fc10486c7045e1c4c22380d7071e147401a867300fe05b408d80f3138638dc3e48e210aca17142de85c30aae375c31e85c91bd61a3c015841507a60fcc14884390c5618cc316858d0b0a15042a6852b1d7a3c1c0238ec3081603e40fa81dc823705b403f851d071e111c2f885eb0b361564306863b1bd6070c04c809714523abc22c802b082a0f4c14884390c5618cc2c685850a82153475e8f07008e3b0c07c819a81e71c4c01a86730dd2035c0b686c70a3a0e3c2238e1506b2046c07989c510b60d6c1ae822481e71b1c0b182a10546090403f817501e637a433683490c1a00b41e983f10bf610e46e1862b095a03f4168835e81e71b1c0b1816d06e60d6c1ae80f31cda06046c3861311b503ce120816d0d8e01fc28e838f088e05fc104822f03ce047c46d80f307a618340168dd70b56187c17981f70385079e12f851d071e1b1c223822f06660b7422c8d9d0c8218ec241830f0bbe375c06981e703850b761e9858b1dce18ca0b1c2a30a3a111c6f585910b32375c30a863b02c63abc22c83d31dd10896199825f0d8e111c117859308ae36243208483061e177c06981e783ce0cbc36c418182da1b1c03f851d071e111c1178e6d0ae2154473383111bae187c0e181e707f5046e3398713006a1ba470a80d70d8e1474223811b0b3219046f58eaf08b20f4c0c0411b8d8e1ba40b6807f0aae025c04c851d0c2a0e9c514838f045e38541ac8051050e0894188814102360dec30085d711ce2334251422580fe111c112863b1bae37ac0e188cd1b32373a112c4471d5e11644738d991d6d060646685d71b2900d6342871301ae1474363844702fe082403f816d044a00d422b885b0bfa190431d85570bba375c04c86c706721ba201ac6e90d8e01fc01a83770cda111c727860d1bae070c01585ab02da147430a8431071e05fc104822f05ba08fc0c086230d5a) (ReplayFast.packedGroup 6 0xe3c1c9839511390bc60ff810f06710b8e033832a859f1504000804681631bbc05880d083f7116c18041e789b6079a030c06103f50b06262867883eb08ac0fa40e1878a0382133c23f04cd079e1ed81e6829b01f44754135928a0ea2033c14d02aa019a081c103026902be057833084d70e1c09b423b80f6008a119c4f70d19083603f81dc84170b1400a42018e7a13bc3ab820b0e8d07563ea878904221eb2048c091020907461d68522839f263c092893e839b33d44d48c3882eb0f5c73b41698dde254427c40a588c60292048c163068a184a01ecd7f1b0200f201cc039012105660b485f4829f076c101414782e2050e09a8df7099904c61c38244824f126c23d410d8a6e3c1a083c14f028e04c2082c17509d616440f6820f02e9023e61d8c37093630fa046c08d011d03ce0918bb6802b0b2400a40ed8eb61dcc108874080cf019c31a40b587c6029676c818481171ebc3eb82110f1500ce24d87e680630ed410b4015802a06ac0d881b3011604dc0ed8107014a06c40d98137018210b42f88933088200cc0768345006102960d881ab020e06cc09b80c105d606c42168441014a12c410388a10d12190c223848a814b13ec019851302d2197c10388a10686046c11c877101e622ea045c08b002a06ac0d881b3085a02940ed85df0be208cc4998129077d029621680a5028617c449984410b11029621687c108820564258408b802a06ac0d881b3085a09f404581db062a177c05285fb12b618a409381291655022e17581b103c206ac216808b0882177c05a810505f208040ff84ff029a0cb440581590219041613e842d0b120b9c4ea869304d6081c45083771c6a208205ac29d02e609f423780b512a2162429c89d50d260ec4082840b093627c2082c1050a0e0c94241410585e2114424181cf064d022e2208522802b06c40d98015026e03046bf8d81066605fc0d5842d019e076c083808b06a60d3c0b88381026a0414081803d04de0b3c51084410be20734076826b141a0b0417e8873116e1dc450a889881db00cc076887110e61d6c234882c81db00cc11d851501da08340208752839b1a9c0e88627051e1a92045c015036206ac0d98137019e03346bf8d8102fe022c0b884b70269022e0e6834d1b0205fc14c83310926124404541cd826e07341a38381155507366bf8d8102fe0d3418e803d0206006c15b8066802b0ccc0d881b3085a110400a81cd03aa17c42ef8a8f04661a14341823b00820dd43df4233951e1a9c2b7828f17ea048c5cd41d5835606c40ed834f066610b42f8823303aa1a1434185db04760dd428a87bf0bf220da11dc8b911761f1c11d819d066d07560bf86a70b120754313808b056e08ec1f581d10d4a0bf4189423388de0c7434541cd802a110419981b1085a0732052c0a50d41073608682eb02b102960528bb5180e2b145a48c17189231940518f13005608f44db40a592b602945ef856f11c234ca0acc78708b2119434b885b02de111c40a410d84fa1a8434283c7114e08cc2e082eb084203741d08838814b02941f183d91a89005622081ab03620be40ac81e1038a0c542c48425063e0d4c1a78015111a20cc42887b311160ef43fa401586a20f941918451075e0eb40e68017002a0b8c086431f836205fc77282990a020ff421f82b706c905660d881ab05f211040ed81590b120d3c1a98333085a17c41a886a7063a283417482b704d60b0417e8873107a1f143b885150bf10bf6202850f0f8621c441d85f90edd08ee17e887f0fae231c421823b0ef10bf6202884110fa1f54340877682b30be4175815884d721d445c889b097a1dca0acc6730dde0ccc0bf842d02e60d342918787087e10f413582e7056e02441b881590b1211941b3831f02a6073c221866710b621ba135c43f064209ac17e808a86cf238c1b343b1987e256c67d4143840207fc27a814307610b066838ccb19ee0b0461d46a795d633d41478d1483a32c4456d8aeb15a6074458546a599a632fc69981d11a5513ae27588688d4330e44ad8cf48d2f21bc401821111691a4e6878aeb1872269c67a446f85f202fc10081ff08de230a32fcea3114e197a0acc4ff0a0e0562348c22f14d51a3627f85070a12056218ac3151d9d18a661c8bad024a2d0221ac62908691a2e2c4835089cb223c4de8d270512351225bc103053200f2204c02b07e6102202fc4b709c900ee02f803a877f0efc3458a9105162a1a345c28d05222dfa342c7eb10da0dd443a46838e821dac1ba87728d03146c2fc439987e20e6233fc8ef121a136c48346319dae18c233ec4151d89063e20a818e8c5336d412744098c52102233cc1a3040910ce1ee8433049d02c604880b0891b1d840b183430c25058e0b1848d0f62082c3d046138ea2184a33bc29115e509b6136803c8ce7002c52b45fb8ade33d42fd812516d519b65a681231771194659e8123174d1926401886f04162152320c95f047211c446246138c262134107887e8c4f34f44d48c728b13189c2c48eff10e918b6430888d04221fd2313c81b0b1109561ec83f304a918761f18d7c8c2f31ec26c8c728adf15bc5be81271661184e3a887f08adf04a40918bde8a1705342b740b7816e142a300c4df18ed17f667c8cfb09b233d22fdcbad12b62f4a1adc46301b5073e1ad81ce8be322243d9881d0a8e21822efc7eb0bb7))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c26c837f13c1069609583f30bde15fc31c80150cba128c1618015056628aa06dc015004204ac4b0843b12ca25241f98463094605844a9405d802a082c010800d025605e4118805d12c2255c49f843b12ca0d8c1f98187048611842bc857701b610340d2894680bb005416180150042007c282814902a204cc1b482b300ba244c0e78987131e20044c0405d802a007c10582b300ba061c2c0855f00420bf415e892b12763b8449142bd802a007c10582b300ba061c2c0854d067204ac15e802b09c207640d384eb0842156476189cc89d7028405189da89c30054010801f001e003411881e10b6e06da256c23f009e13d21f2c3e501660d4a210c12b02f204945318a6d148a28ac4e883d908c2028c20f805a86db10141b643e581661f04001431187c60b3a15ec015057a23e217eca4b14ce24d4188896485a32574192895282c30acc00a415b858600520abc3f305a102ce2848015052a055c14d832f00060bac405405d94e624c45318995064a28c201bc161129e0bf200ac015006e26a44744015884200dc7668015016604ac147802b047a05e40d381b11216266c4b78905009e0bd439d80a70baa140c06181df127d005600a805c816726a44ca405d8256056c059805d099a24c448d8935127606dc1f98463032a128c777415b806e08c40ad8dc907ca29cc4cd890b120d0f9601b84ad006e109c4ad857d07ca18bc2708a31051e23d2270c5ed09d6242c33f44ad932a26044bb89a111d20a3c150c413054111d628f84ac889f3a34037804b03810afe14882be87db0f8432341f9845a122438541eb851e02f20cdc0e701ca19c2029c3db08c602f4124866b09a2132c2e585d50b9a1584029405b8482016c7404085849e173429585d10c7211f41dc8df480a70c2416e815d0b3a1ccc07c864b08c602840be823d1bc202140fc84150aee014c0cd83ed0d0d014e01380530a490216244822d01aa02840be823d0b5e16c42d685a50ca6050431281eb0f0a02141f68453081e06f4227412d81f2138409684750cca24040138140886f0f5422a84990c6210da290c3ed081e370a283c41300a2371473189e2841b0c741a7404585ea17542a185cb0b0a0a3c1f9802b1e163c1c0ba8251041a0112281c06b007e00221abc35716e114065ce84db173d066e0cd86590f090d5e5cc84db172d071e26d83db038d026604c83bb06ad02f605e824887bb0f541ee44c787ae118c1eec4dd07b902661ed8098886b136c1ed8415125e18ac097c58d0b3a118c09743dd88fe384417a41c3888e070a1e7c223036d0f2e31c865a859f17bc75a82cf0b0103861e580e0864b0f7c72c416d87ae21ea085c10b0a0502ee192839f02d9018605d80608603090418041f583e607d20b4c1390c8100460088168840b0f7421a40e1879e0382081c17f020502961f180a482230444263820489f7145c288889282c305740af81610e69027e04f8f03029513e627c85190a36219227cc8910a42219a21dcbbb087626a45f2443b97760acc5f882c317ee0b145fd82c716760d8c72c42f3851200b475381851b9a2a2417981650af2145c21d8a4289eb00b44d58eb689db33546a2873317c10ece1d98c7281df20d407787ba846718d411944cd858e1332275ca7909b629ca273c9d314e513360348420895f144428f8214839712bc0e58e7e898b3bf406544bb8786006225bc65117f912c628f822909123aac2614493832a06da16dce1b0b0215342bc85d7082601441558e2f00e20d5416d448f83da3722245cc2d091616042e9848f108e3362247c48f058e2da2247c48f19d630b41ef848b0afa18bc2bc85d705660b0c66e8ce700a2162c215837511cd123e24781b316d1123e0d58cb70916160424781b11999123e2a6860f0592339a245c18318590bce1ec818705120bca241c3d905e60612237c3d9051200b4753420f809e36342a4862f1d7a01c4107892e88d311a45938aff05162c72234c469051a0a3c6b944699a8a0a4469d44659c3e37aa22cc7390f561e4c73287cc88a3025c273832488871a2411c4321918a21e43ba8e65104d0bee1ef82fa84f30c8413c443f85d20b6221ec6031b7910ae4a1818485a3090c168419d833a130a1cbc46301420e5a1a2c07f088e128209ec16500820d1428d813d147d067e20a819e885316fc247442588521a3a210c645006d053e0ef814e86e30dc44878d4c87d70a341f5440b90e620b4438875b08d21e9a1fbc22d045220aa077c04101dd0fae13f8b02878f3c2c57b42778ce609da1dfcaf119f60a3c68e43bd889a27643ff434789da16ca13dcc2f190e095c570427784ee0d1c13d43b58b522bfa1d6cac701d22eda149c405110a16ec149437798e60a2462a41ff85b207fa1b8c3f107ee32a21b3c28d05162b1a02fc17f07d2017a005c27504e6002c50f436580a2239a1b0c41506ad0cc624484b5097508ce119833086af0f6c21c8db51b55098e55d8291189502f61f088a280c702f4031836104c5049e1ea812686870ce463c83db18f50ce61ec83d507a631f20cec40503390cb61ed854a8657061470d861c816f054c05b8060864f114c464416d8d1205b2192c689064a05943ae43258d1205b43d5432399e20d5c677416782ce05ac39b431f874217020b6c16d08550c4e3ad88a70ed90c0611e823f1a410bf61e3877e85f3) (ReplayFast.packedGroup 6 0x65e0cb817e833306340cc419787c2065a0ccc17f07c200bc0448937125a065e21e8a5483232864527418d805e022416582b5126e247c4928a4f0bae172c423891481bb0a5c06e402f832205fc0178197056a0f6c6de85d50b0606342138982832f0f6c6de85d10c0a29542ea85831c3626420c8c02f02fe06440cc82b30586260c0cb8a2c833306444fa802f02fe25f415a8a01032f29547878608832305fc01783950c9a17a42c181911c3625f20c8c2c3072a19342f2860514aa06444c8402f811200bc50582b3146e29d44ce81870af2175c153402f833202240bf83e1005e296c0c68a37032e069450e4197811205fc13f8197049106961ca82df12120a34440402f82fe0f840cc8089034a28740d58a4d005e063451b402f863a0b7c13a82f900c60ebc01741ab82fe0bdc2fb85d11b550696044817f1b56065e2e58527032e24220ccc395071e0bac1738896831b09a4153408587c20212044c1b302fe06c40d582c9056e0b1404489a9139227d40cc85ee811324544be897112f226441f0804f025202220bfc9a3031a29fc1628a11056e28f4166893d02fe0a9a0cccdad055906360c689a2832f0e541c9802d050609920c6c18d127a06fc50882c3056629bc1928a3c83230e543268f0f0bd106360c682c7142106360c682b9147906361ca839108260a940bfc5a10bd105be26c822482c32c1c58a8b13154e2a2c2838ae682b705ac5094153913e054c14583ea82a7054c143828515f5054e33b8d2482a300bc13a4139858e0a7206dc81510461d2406d8821023605ba06dc2eb104a1d2440e8139103e02043c880db104504e6412881d02720cfc17488208273209417488210e92146474d86190b8e04e440a41498386376423a413f884a1dea084c385021104ce0c3832a82572d3c0928c76821311044fb40f3969603cc61d40038006125a01dc003007503fe0018278816f000c05b40b1800602c207bc00305c100be001802e8173000c05c40ef8006054a075c3190ad20aa445740e7800623dc16b40db888a1282059cc3d12b633e204cc109080a0d1a03dc0a10359016e26d809880872eb40218bd300b62f6416382b305862cbc5ea832517ad01ae24d843a80bb3adc778833d1e09016e1628bd3008726a45d6401f88c2028c780401582fe06a403d82f0801701442098e80800b0a443f34003803e001400180db14fa133449d800b002a0c941618a6c801700541598a3a8007001402e801f0006036c53984e7030a01742be862f002a10e426c82c314c5000e002801f099a000c47285ef0afa18bc059801504620f9c161890711fe0c9477b88f51b9223b2001c4cd000a017400f800300d60a2402d8043030a15fc31c819101b6039c05980150a0a054412e83c505860acc1b580eb1c0a002c5118325148903ae168891081cf02cc00a89651436292c06ec019078a37fa021c289000604ac01583f300ba061c2bc85810afe15ec2c285d70a82153431c852b1e0e3c2c0c8840701ba010c07280e70016111c113806f0b26113c07b80830b2a16640a08eb103d1002e05980151242249c18e834b05d2002a06ec44700821ebc261816b0c8617142ab85330416030405980150a0a13f40a4815101d60bb416182b305aa04cc271836b0c9a037451540eb841603041998505046213f40a48151075604cc271816305d21ebc19a80ee80b713340358289000a04ac015805d080a126402d818711a615e42c28f0b0f5a27ac34f87cd0b8a177422682e90f71016e24c84cd00d610140028003066604ac02e8041030a15e42c28f0701aa016c3af80a98152105a02dc12b030a15e42c28f0b1e0e16742c1849900560fcc07380eb08c6028439980ff0dea08e42de85ab027e06e40dd805a827f06142bc859d0e6602842bf8639044a392c2cf40ff825605e42bb8525031a112c0cc84b301fe020c467868681d7039c09581850af2161478380d51e1615fc31c8495093200ac1f98179044e14f42d385a30b4a165c2de82390dea056c09f80eb09e206f429485350a4a03dc2cf413f825605e411385770896070409f8621094e11fa0adc12b02f208c40dd80eb0aee066442540eb844e117c230862111ba3b44468406b800a000c199812b00560fcc02e80b302f208c40c28dcd0fce0c342bc857b093205942c2852b1e0e3c2c090820b01d601ac29e85a70b46165c2de8deb066e065442286e7079e066438b886880d7030409585851e16111c03f8f070b3a00ac0598179038a118c050873303c2069c110805b1cca246437387e900d6149202dc015025605e40cc81f500b60acc46c40eb81aa0594059812b02f208c412580eb108a1b9c2b18dd70b4637ac24381970d45000e09583f300060a4424d89b0800b26844ca83d502560fcc00f801502f2036c4cd815b131e136415989810482104c00289871da225d42318dc281b702cc1f3801480bb0f644b5401f802a008400f812b02f20f94105805d1da2058406d891311d224fc4cd8981134226541a18edd12ea0904028841308c63a0206dc1611da2005400f812b01b6073c0d2890d127628ec245802b0482014420d41cf802a007c095893514e6241c4f48a35067200ac2b841a58bde15f4317857f0c720f8c7688015003e003c09581cf0cba0694498890313ca298c01580a10576156451841cf9da20eec22d84630872)) (q (ReplayFast.packedGroup 6 0x3da0dfc7d702121f3a08fc22f1452047c308860d037e194c6c9415f82be09d2183c00701460274154830681f703ec0de432989be137459442fd87b60bf20e5c5bd0b5617142ab85c90a66072c71a40f581ea14ca15fc02b057d0c9e10b81ed1d9d0c6626d809c861f01fc0b281aa861b02542b6411d87da0472071c0e310150c2611d8c4f09b63132183cc8908de2ff2181c7a5089a1e3a17ec12509b20e5a17dc5c50b7a17746eb844d1b9e28e2113c4d9044d072e20a804f008e0cec29d853f0b1a15dc10781cb033d0be628f821e85ef1eb43d587350f1e1a5434c87990a3a15541d3405387da014a101c37b0475062e10d818a83ff080c0ff42f1841630aa172c3d30a4103660d480d885c7134421b4015835e0052113c3df1c36089c71742d1845a0b42077c1e901dd0b566238d370fce324a11dc007185d07ae12d823a8317062c16081ea858b0fec39b42ab92b630fa10fc447043d03864ad8c1304a500d601a80e0803700d400d42a5806a12a2119c0350465019e01a8066851700d4171426f806a2562102c035097d07ee01a863483d700d41e841b5836a13020ccc20914ca04120c7c35f087d028e0648ae101460b1457740a381922b841598ae501462a140c78aeb064a2ae20c7c0c905862b82036c60b0b960f5c11e817b031e0d841ff806c819326a455c40c780a2213c08a84130b96173c2eb862f055617b41aa80c881472ae416389a915c101b6229802c807f05e4137402d885e07aa004c1b51b89001e00382c51879001e1618007187210b461f808f09d2136445d4007800e0b1c5a04007813a2ae416282b305360b0c61e8c3318720f4c209800911520f1461f84e909b222341448c311bfe30d477a84610bca001c31c840108f100261628c3d056630cc209805104820b0c61c829b157201a402181370c5200b41028c350a8a156c0518ef500da031c2f48041007e1adc004402d987a30cc5a08199005a02720ccc1fb168230cc02885e10bc617640cc80a1183a0c14185831d18623adc04e41fb80562ff20cccc33048214b40bc8bfc805b104c028824107a6193447382d506aa066405f8c31183a00b41f8817d014214c41528573061607ea102c41300a209042eb8ef50c9a239c61a82d506aa066405f8c31183a00b40be894a813b081404e82b3058601a4105828a813b02745ba42e180a2028c73c8ef4859f100c176409d813a0b1c67b423781d2010a102ccf7013b26a461d4029805202742924087840a0edc043418983120b3c2bf83bb079505ae28a816b046e17142ee8557088a12f4334835912ce10c433042dd87e20fcc648427387c609ca16bc8651056219c0ac87a285a312240c642cf89b60bea166c7d10f921ec2164cd5b1ade2e641928c70852f26d463e40d1852e02be0688951015e0d32097c415025d08d611a85c10ca6127a15ec3ef0361066614b8198856f0f644d883b908f90ab611081b6843f01fc34f815b043e16f2154cdcb1df502060408445097238c207ac06901e9033e3e18871019e22243b7813d116d033e3e180cf05d622c2067c8710cf622da03bc0cf00ed066618e8198828b126c0a2417587e605d2000c3df01d2000470d421f9bae087c0e0427581f212ac0d8427387be26b2070c25b01c225620ccc27304ea0f2452840c3833218ea05cc0b9018503d622385970c7a37ac07a87e2816b126c05a413982720bb2153c3f107e6327a142c23f07aa0c0a136c2df05a5026e26c809a801709040be80a1001507fe21181fe81c7038c13640ff89fe03fa070c49101c1027e28f8284809b013404f40b18ce602c2152c23f09e906fe22a81be81ff13dc07f424384860fe20d6c5951bd505761f8861a828f05c41c38df681eb065432b40d9834e051a061c0e7060d02e632a80b8814f00ac1eb823d02f20144053889505ea1cec0ae80930b9616142928f0701b2030c07a81ac83d705fc2bb412d8142131208ec463047a161c05081eb04920c2413482dd0b96047428780e50b3a04b4399426f8482002a046cac912b62bf200dc63500360234137832905c90a361f984a28517346c5ba8d071a2a0c9461d4287858613a20aac0e90522098a0a2c291061d002e1e9800a821b043417a4003828a05546c0800282ff121425284770a1e05fc31f42858a36145446342299a3e345c114804280ab00ac2ac4027804e0154327428382f23a0213fc2b318bd09e65898aaf165207e45904229987a07e46864181845a08a4115882880033ad42c08001030109a6231866a84cb082c0db426387aa0b3a125c24b051a0a2c592424b9a860a4457e424386ce098a118c0e90b1d089e2bf83bb0a5d089626c84df19f501de03b802283f317bc2c0855f0af217cc4c28da506ea36a20faca8d16122b0c58d8325162d07a61d7817283bb18346eb83cc805f00bc0fc419b805e066a022c02f0089014e0178052825b00bc09641cf805e12c20dfc02f064d06f60178690836700bc0fa41b1805e19c20d6c02f119506ae01781dc834b00bc2944199805e3ab20a0c02f0281065e01784f2832300bc31b418d805e188a0bfc02f0c3d022629385cb05e900be0c6802f0112064449b817f05860acc4968a4912490646163818d831a00bc044817f0322247c5058a0114920ae44fa419183320634044819714d2064415c8a2c832f02240cb89a91339) (q (ReplayFast.packedGroup 6 0x7f4030819503b6036c00789f7002e38a405f829b069e0c2c1a9803704e606142bc852703a207a417480f7005a033c27d88610472399417d8762805b0ccc0c5802d07320272016c273031600b405940178566007a007c2c3003d00361328dc90416003c006801703ae0f1412e82c30591003e132820b0b6e398400783c31dd900b613981850af208bc0bb809d04520cac1ce80991362120c4468447005902ce0518a8102c209e447081e70875026604e828906550236161846c80af324c1e38d36804b24cc23484db01fd008e5f08bbf1e0e2a8200fc1db0416036c0ec81c5003e04540118025041604cc2bf85b505fe036c0ec893308d203fc26d821902ce033c1b684808047007c10581db01b607640e28023004b0454099857f0c7216042af85790b0a0bfc4ad802500ae04c405d40258146010c04e827b190e33ec18880cb056e01fc0b281a51e0d008e00f81db04fa04c41a9401f8416076c06d81d9038a00dc00f8023004a015e099857f0b6a18e42c0855f0af2161417f822f019e091c223808d09b6196c240845f08ba145c0c885c70472085410c875b105a1e9c07c830e8047007c01b820b01b6076402b81ed0045015e0ec801f126611a410580ff09b609f401b82ff01b6041408480cf09020264324402592b6028c0218cf3000202ca011c1330afe16d417f893308d203fc26d818909020db410a401f8416076c06d81c500ae042400f8119032a06a4011814103da04cc2bf85b50b02157c2bc858505fe033c07682471cca0cd4046402383b6008c10581330afe18e42c0855f0af2161417f80db03b207140ab81d303421594012814a82af0e7c10581330b02181c0ec8ecf1b920eac0e641198212082c0ed81330b02174c2bc80db03b20714132831500d204640a081ed026615fc2da85810abe15e42c282ff019e03b412384af00fe023426d815b04290506084858882330bfc1278156803f015c084820b03b604cc2bc85f301b6076413e834f023205040d48315003e062e067840b05f203b200fc27d003d05060e9820b03b604cc2c083e903b2008c13280610342062c2b282710502119c1b98350823309f47678105003f010c1df801f1419015e01b820b03b6036c0ec81c5043e06a41a9827d053e07b4099857d0c5e15fc31c85810abe15e42c282ff00ae091c0e3808d92b62f8c6a18141011a326408c82631e0e0c3c12b405792b604cc2bf86390af216142c682ff0146010c04e80b319f632e413d8c87056e0c440cf807f1e0e015c0d5429f92b601a410581db026615f4317857f0c7215e417f80db03b207147678157048e0a7c23081c71a690a7e23f865b099213bc26a866f0839091e4ad81330b02157c2bc8585087635146a38aff193604643f38f0705520c3c4b94157813a02cc67d8cb9190e055c678421f8666076413281950416036c100c313019d052e4ad80a3008602745b5827b19f6321c15b8ea702960c3c78341f985ae033c27c8e6508861d9c39b831f0e9907364d481cd19f633e419183788397072c5c141dd9de633120e5c22716f9054657e8aff044e2be2063c43b1662031c5e34063853e0b7c18e83af00c605420b1c32517d905066a187e7193104fe5988be3145e2f1a082c105026b184c100841d068a058a089c56b02820394123410380fe147c2128a1707a60ffc7328149147e00ac0e540f185ce166a077c13d111901e60b8838700f2040a075c0370efe04fc3c440d38f5e1e2c3eb84290f3d034659c8b9103f22e72063c3e3030a15f431785810a9a15e42c681b512da3af47618ef7061902be21d8c0d169e318c63481790056090417040a98152136426f82ab044902a635084db18ee26a46a0405f9d960eac05d805f04160b2c1b7833301820b9c1c481b7032a027c05480c503ba0e92054c4590152044a04fc849013e144c43c405f8416031c084885906a6017c01080d080bf030419982cb018e04241a9834d041603c41fe82e701d60e0c42c86730dde0dbc02f82990a1a0c04057800f036e04d40ca83f501a603ba075c38305b20992063c2b505860b2c1058ecb018e030417580eb16d625a46c882db19dd03ae1c5814f05961d84100841d01d6087a063c27d12aa256c175824f069a0a642e580c70616149c6e78c5b18b230c41508c50866b136c10a431386260be408d886e818f302c60180c716790cc614c824a818f17542a780c6831f0b4c0c781b68657340c67e8b6d064a33fa17bcd051a260c945b842c181460a4404e42af97462a541478b82853f082c125429d85860a72115cafd05862c8210fc1df073e081c0d6821e81d714741cf820b08860e342e2836f0bba13a407582d3055e0a7c70a889b1c7a1fea10fc8190f1e056440841ad8416124c08dc465145103d645082071cca046a054c32108e202ec10f80d5035a05a405485c50b8622842ab80f501b506b605d820710ee205c1d081ac826b1cdc089c1130e9e0e343a541138eda0e3410383a281df116416088a704561eb43d787950f521dfc19887a481a70ccc0698ea3015221ba069c33301a603540778113043e04d445388310da21554408421f8416204c417821f107d0b0605d8459114e0bda119c1a1058208ca176c1df03b231ec5db805318510b2614d82d284db0b246ba409b967e0bc4611809b184d092e13682ec81ff092c23540f781fe) (ReplayFast.packedGroup 6 0x181c2bc858507b200340a28f071e16001409082a9091635ec0f2849d02b2151c223845702520df4061821280a335b417782b31ab101266478d1f028a344a019cb97174a05145ab40298012061c2bf86390af2149c1ec80270416003414d81e111520acc1a7835307820f0c18583af05d23adc02a80290066339402c8d4f015a03746b440338afe18e42c0854d05de359c6a58a6101ba3552014cba5173a29845c480dd1721002616180290182061c2bd852b0afa18bc2c085410af2175c2c2852707b2009c10584e900120144019820f00920a4402e807100e632c41598f0b1ac202361de864c80e7371424d83b7136101c60c385790a4e15ec29585810a820f6402e82910afa083c317857f0b6a18e42c283490252137c03982191c5e223473283bb052a3c2c0938ca28093061c2be862f0af216141ec800d009235bc6538cdf1b8a062426d80a500563c1c207841108aa10146e681e305a23a9c04a81f08093061c2bf85b50b021534105812909be01c410b8e2f009207b42068e608067023416082b301a20c9468c80331919034668480331915014627481870af614ac2be862f0b0215042bc852707b20144068829100ba040415980ec82032e7c0198b5481db137c2c5888d052a2e12068c1870afa18bc1ec83570b160acc5c5405196a22dc40a28b768013009c105802909d200840c3857d0c5e15e429383d9049a0ccc45482b305360f041e1800306a60d3c1cf83af05d20c2c75b805100aa083c06580d10856104c08a800904ee3542068c20b198e352401d8277043a3982065c3d9069204a426f845300e622341498041037d0156105832b04ee050c132405189d20f6402880550a02159c5c6405587b200341a484df0b16114c4468b8f16c20a4c052405196e62dbc7718b76806b00340f0402d9cca0862014c00d03c2009e0d78027041600a45928b27044e0b0c58f4029804e082c0ef81330b02157c126800d00522a4c5578adf01423ae41154029804e082c01482c3056602fa014c0270052089c1618ace8053009c014846307e6128c11382b305862c2a014c00d044e0b0c56d40278416077c09985810abe00340138029005a35c467488bd17f100b601480270416077c099857b0a5616042a0855f04e600b4659843b057e35d2016c00d005a05546558b9719c200ac05085591d72356415d8d6c8053009c0ef800d005200d42458d73046210ea01ac029004e082c0ef81330b02157c01a80510142089c6f082c31ad501462bf863902de0b0c5fa4035801a089c1618ce28053077c02a843b041604cc2c085410af614ac0138051006a0b0c159826d00520a4407482a91961015610581df026601440138055044e02844da84630b0215042bd852b006a0b0c653803f0566355a02ac20b026615ec295857f0c72077c2318055028a05bc1618bc280ab2f041f982b309462fa201ac03508762e6415f8b58806b00d44da822705862e4a028c0270416077c099857b0a560034245805102aa089c1618cde80a32f340a28bbc804f082c0ef81330b02157c065802700a22fe45d080a105863ae46bb40518196009c10581df026616042af827302ee014402a80a105863ae402cccaf056600ac2ac8d5e80ab160c21d8bc508c60fcc1598bef0482069c2ba841f1795014610581df026615ec29585790b3a16141398ba50586014414d80d1041a2302028c1df04162e9459c8b570c961ccc3f38f0b0552048412b849902ca111c03f81b3034e2d72013c2c301960164105827303be009c02880a100aa089c19282b31ac90156656802b056615646ae405197ea0acc0b140278196016410581df026609cc013843b01420acc0148cb100aa3582014c5810a9a0c9477981a71991009e0658059041604cc2be862f0b0215342bc85d70b3a1614139817708c60b8c07680a10c961ccc113822d05660404120835d1b7e10ac0288365094600a4013809508a6045c25a82bc82033294785806f034e088466380ff806e03e60dd81b281db032c23180590416077c099857d0c5e0acc0768bc3051a2faa076c1df064a3bdc0d38bc880b3032c199820b026615f431785790b3a161413982c3056601645d18227173501660ef80ed014203e45ac8939173e2e3c01583f31e0e079412085671b7e128c327802709ae040422981c902fe01640cd821b0f3d03e6231822716aa0a345c640ed88762cdc7708b328197082c0ef81330b02153400680cb16ce2f440d38cb51d8604941618ce481970034245820b03be04cc2be862f0b0215342bc827301960b0c2c2800d02ee0acc1138bcf1906338c4ef8cdb00560fcc785824109460d746df805100de013422f845d012a115422980290361032e006822705862d8a05fcb29152a2c8c1928b0e811b343c15982f6806b2cb40a28b34805b2f140a28bf2803f1fdc3ed82350fd1003600682c7003d003e0c5862c801b007c0ed808d003e0764132800d001e00d41058287005902ce0678201040e0be4162403584b63b3c18281a1034607ec01a402d803e0764132800f04b2096c13e8061032a076c10580db05d60a54100802d101608cc2c4400f832a082c0ed80db03b2003c4fb846d0107033c0418e650eca1dc407684050139020e205886080df01fc041806e8133126c15b402d860e005e11b80a2801b007c0ed808d03b2099400f820b001a)))) (q (q (ReplayFast.packedGroup 6 0x1441348aba804b00040ec827d00920a54012805501d230140ba82d480ab000421d8085175d00ce39b878b0fa61f5c3d7816b0f7500b60f581d9001a088c13e80db045e00d4019802c806b000401a402d80021cdc291834303b2082413e80db005a30146368c6f059a2ecc6128c71182a05e4015840901421254027811f0d520cea016c0010686076413e8051004a126c016405185ce096414a82b310160a2c03380e70172381c137832f040a0e6a024c04900a100ce0198295000200d400081d9004a00bc011802718e201b4623400d80020034541405180020d0c6028c6d18de0dc46298c2518e230540bc823f08c6105430d404980020d0c1d680e90046009c5d5843b176205ec20a8463047e0572019c001006600d65638ac309362b2a019c001068600bc6028c6d18de2ecc6298c2518e2305411f8463014210540278282805f00041d680e900d500b6000848b0876383c62740278002305460d8ba9136a303a012c00118f20bb46254023800231bc1788297177100360008b2b169e2cfc5a589b5168d00162cd82ce800326a4105800500020bfc0c28579004606bc0d48cc30416003466b89690b1a229415c8d2e8047082c002800115fa32646a182ff030a15ec295857f0b6a16042a68b810046077c4b482651a8e051469c805f1a7e04a417784dd1a5e123c10b4023800a082c0008afd05fe06142c08c9900562e042af800d19ae2f8c05085591a5e335c5f180a11d720ad469f400193520002004c4630cb9000600081df0012028c70d8579000a003456c8aff025e2b440d48005001200040ef80a31c3615f43178aff1b8a104c57a83df0afe18e426d800d15b2118c23d818915f6101415a8024801326a400482b90002003403e801d03be001410582cb12a206a46cb8e2f044a1a942fe400980460ad400081df00be00240028e1b0af614ac2be862f0af2175c2c280c1004e00b46a28d2d08263712016c3df001a00b42458c9b17060bcc698831b011a3c2a016c4db1b8a0eec20980b51a51009e04e8c8713aa05141d84023801200040ef80051c3615f4317857f0b6a15e42c283df0416003401180250916326c6a08b830636095c11281291a8a3c2c0168254804b001410582d30002077c274800d09b63714446840d05ce07fc730806504c9008e16984e9001a17f4260888d01e232e2004ce1b0afa18bc2bf86390002077c1ef80050416002402f82b508d224cc0128db91b8a0eec209867508f5002600081df000a082c00682d30012054c16f859b04c9002670d857d0c5e15fc31c85790b0a00040ef800504160ccc01180271a8a002464b40278002077c10584e9000a386c2be862f0afe18e41ef80270312136c6e284051281009e144827d055e350427280cb073e092a011c2d304fa0d44031818f0495000601a81af001a078401180051352386c2bf8639001a000457d83b515b1000670d857b0a560034013800104623352000ce1b0afe18e4000402797c210ec0a28bbe8047008c4d48027000a386c2bc859d001a13b466a8d450c9600146a2800d19aa325c5bf8e1b0b0215341ef820b034e0ab406d8cc1006e01bc0da84d101f1009e00289a917c1008e0118005041626a4006815115b22bfc566846307e6128c15a8af48047008c0028e1b0b02174c2a685790b3a16141058027001a0bd46498cd116f634ec02b8f0700de118c39982e3034e0ab407f8cbc804f008c10581a7055a0f3c10d80db0302009c01b8e1b0b02174c2a685790b0a1634002800d05ea0eac04f802f09162e0c64d8cc500de3c1c07c8ebc805f0eac04f836f006e16741ef800d005e32045a98c7f0e6601bc0da867d1d8607cc0e181490b32185408983a90f5500be1d5809f006e16742c283df001a00ac783802f00de00cc05087330ab203e415a8cba80670eac00682b505b6333a017cb5f16b600a639981bb037206ca013c21b0302069c10582ad006e036c0028e1b0b02174c2a685790b3a003417a81cb0052089c6698c95004e192a014c1dd1a81009e03783df001a089c6698cbf08c61ccc0f281e3036a3b0c0dd82e304e9008e002802317ba242c55440238876001470d8579001a069c0118aa115322a7454d823d07e60d6a011c20b000a386c2c085d30afa18bc01383cf0756027c10582ad006e036c0028e1b0b02174c2a685790b0a0bd40638bbf00462cc45e3813f00de03e2013c02713522a82013c43b05ea2f1c77b8bde80030a4400080990875001616380270416003400280a300522b7459283df1c3615fc31c8b2709b62622014c20b004e001400681870b0215fc2a685b500522a4c56f82c301462c8409482ef06522c3410b81ed03de372456a40298416009c00281870afa18bc01482c301460acc05f81f51b8a136c1dd80b480530b0c013820b09d200140c3857d0c5e15fc31c83d9014600a414d82b3017e371426d83bb111a101423d402983120d245914005804e082c00281830b02153401482c3174202746bb82ef0566358a014c2c3000a009c04e81830afe18e4017857d0c5e071c1598028805f00345cd8b6502de2e8a014cd79064a3592004c3df1b8a062426d83b70776103c2088e8b08f6145c0174005858600240c3857b0a5616042a68027041600340148033009201440028caf190a32cc23184dd0169001614881870af614ac2bf85b50b02) (ReplayFast.packedGroup 6 0x4ac00f4027800226bc26c84cb18aa301c61382a7047e05e4231866301420a0c01f8267031a012c2f340178002185a004c001001a002416382ff00d209f401b8299002e31e45648c0b18b211cc6268c7d004b02ac2e585cd1daa02142c2852b09323c2c337816c802f002401282eb0002003414c82c705fe09f400b81db00be0ae40d48027182610640548db6802f00040068299058e0bfc13e81e10056005c01780c91596136c05e846103520c54560402f800201a401b8333135e1cec482824f0b9617442e785850c7218bc01781751e0e3c2c1d0807f0aa61142017c00117fa071c606401780022b1c6048c7b18ae005c4d78249139602f476a85cb0b9e11c41dd85270c5e10cc13085ed010100ae00081e1038a0034163829905fe00dc55d8bff1882312c18489af000208fc0d480db182206e420a892f0c56149c2c280fd1d6e037c7834009800200ac01282eb001a00bc0ed805f001231e461e8ac918fa0bc462684c718e90026000829905fe09f40228047049e174431c804900862cfc5a780091691010e13e824f0b9e00dc199820f008501260008c1d187e002461c4047800213a45ff8c1f18822d0c627823b061231240bc8463047e0a1409482e508221fcc406880f0fba073c3a34045800231ec6258c2903ee31ca017c001001a0a6401582ff004a0bac13e8037066600bc63c8b4d187a2b245dc8c0b0cda31f462c8473189a386415180851daa00c604981a4805f0bfc01b801d805e00040db80db032a00c401a804315062cf45958b4f135e007412480e51daa175422481bc8087036c20c80870baa111c22a854f00de07042ca85991bae18542de83a902d20c8422c83a1105d00d6000823d03c20714051804317fa2d044d78179009a0112018c00103c22aec6208b43189e08ec1848baf024617fc2838c4513ce3b3c78481ed006100be0008c7b013a016c625402b85360032012c1af0049009e0008bff183e312c62782dd1892310c0bc846309b20ac2012c1a7004900560008c79169a2b244cc8014804b0004006829905d607640ef829b04fa0ccc10d8181004e0d34185802b004a00bc5658ab3156a01b40ba402f805e022475b402f80022ec4610805318b500ae0008abb17fe2ebc60f8c4118962d0c6088179014212b2013c00118f22d3400a8ac8804b00041768ac6804700045d78c1f1686313c17e8c48802b2ee463e82f1023a3132008cb4f09b22d22006c00d03be076c0088023000231bc61b8c7109b63094231817d18da0d0c60283f3002a0acc15a824313ee2232011c001001a004463881df186e076c6128c6f004606a421a8c14804700046378c3718e2136c612846302fa31b41a181b7180a0fcc07880158002005200ec0db08b2102408d8736802b0ac462e4011801a077c012802303be009c03e801d002a123442c80111015005603e81db0ce60052013c0db03be06dc0ca8050804700340ef802502120bac01181a900fa0244085814c804b00041018024804706dc01180db036e06540848082804b000404e823b011e021461f402387020e1c06c82e905b212ec1694017800231e418c8c7a801b0034011807d0002036c11782ad08da065400b8025180a31b45618b4705860ad41218c47014e3172012c36f06822284103829d1cca0e34173825f077a1da2011c00d00fa1cdc06d8221055a11b40ca836f04d6116407a80c502361eb200bc2210a16041c0b880b703c1003601b80db004a00340d781a90046005c0138001058e0ae4165824300b9009e00081af002e036c1638243005a00d4034888d033208443ac882b10c6035407d40238002008c6028c6f158630dc60a897f0056009c20a84c9087218cc2a082c70486011a011c023004e04243e04027800201a4082811103260b1c121402380020b040248bfc801b009406d800d036e0654011802f004e00d60848340805f000400b8c6d15862ecc5a38123005a01043a284050e8500b6067873f05f21fa2013c08301b5008e00081b7032a036c39b802d096e008c019810908b21f040d688a70f59008e0008c3705820122006c001004a036c01b81d90446069c10d8343001a00d40118c0518da31bc5618bb3182a309463880a1009e1054231803f0506317411e82b3188d008e0008343075a015401780e9004e008c1488ba7175610ec0bd84150dfe0fcc4df405580022b2454b8acb156a2acc55b80a108c60c5c0dc855d05c603e201ac0db006a00e639b807f045e1e2c06987d30f2e1f5c3d7879f0292111c28881e503c6057a01ac001001a082401a8039180a31b46378bb3184a31c4050807b08c6311c01f82b318b900e606d8055019e1e043d180391c690156000824305220b0c1d980ea80731cdc01b80cf0d3a1e0434d81030f450096012805503520bac02b801705d601d40f5827d058e0ae416582e7027200e402e84e900b101760008c6f18d6311c26f80e080b3123408580e30ac9015e01b80db0e6e01fc03482e70272025c12f85511b0e17ac2e181690605015601280db04ca065417580b280a3081c4508e6505890126000823b04a2028a019c001045e1cdc016808b03aa03cc3368455088e39946f587b10f2a165c2678489032d00b639b877f1cca1e2200bc001002e30da012c00104fa08240ec8223034e06bc175852302e60b9c0f5802d006600945618acb156e)) (q (ReplayFast.packedGroup 4 0x2c00881db00be005c46b8331036e0ba4002401789d2005a008cecb000213a400b80110405005e054888c8017001c004800d03b2077c1118ecb00020d0c011801713720a3c4468027001604ac096848a8017000426c8053184d001e00080090586002c00384e9003e2d3463e8c750252137440787470fe603bc3c6401f80020034161800b000e07a4004801100420d4c17480b0802313a4008888d01b604d40db819503a207a40f08061006607f407b801f00522a044078747027a1fca014c001051201041bb8b4518b60cb45d8401f80022b1c07980410e8d004600084db0c01002e000800d05860d0c004803703b2077c0058b4d181631f41788bb918ea118c05081251d720e5c6f2855b034e134c2ce80db00523062005c0010446082416183330022005c015801f0566069c10d80db1826002c3b9804100721f540ce87b0805700045658a9715062adc17e8ac4803f000400b828906ee2d1462d8c2105fa2ec200bc00116962edc63d8c2905fa31ca008c2c30666033c00f888d056610bc00b8011001708340054011800200aa005c0010022009c00580af18ed002e00084d90136301c13f84630015007e00080cf111a13ec00b80270022007c015cacb09b22b12008c0010021009e000843b09b22ed200fc001019e114c21783f7004e) (q (ReplayFast.packedGroup 3 0x2ee405d8e19004a04ec08680310109005600083dd09ba0bd423184610baa0bc463385b9064d003e006800904fa0a64003829b0666003c02f83ab059602ec17f801c801f01f414c8137007a076c15281b7021e3724164400b8002027411d8c3d187e002c61c805f075602ec16580348017035c26c83bb04a5002611080078002001c00482cb00160b1c27480110406003c06d4011800213a444680a918fa30f426e8c74801706bc003c001001200dc0068333000e002c63c8b4d159226644558c0b189a029c6308011187a06dc06d81951b9200b40fc866d029e10fa008c001115607640ef8014801700040038009001a) (ReplayFast.packedGroup 2 0x416002c0068ecb0002003400380090016003c00888d700ee09140ed807d019a000c12581b7069e08340b88381000a00ec21f801a801f0b1c09b801906a60f0c03c814700263982005c001001a0a6c17f829904fa002400381150016003c63c8ac9181631f46268c5908e6005463a805f0756))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19430 : (runProg 6 (evenMask 217) (s19430,get4 s19430 0) p19430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 57] [30] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6433 := (m.poolC false [24, 45] [30] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h42 h68 h82 h84 h86 h88 h90 h92 h102 h104 h106 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s19430 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5173 u42 42) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1495,Z6555,Z1495,Z1495⟩,⟨Z2655,(R (R Z7179 u82 82) u83 83),Z2655,Z2655⟩,Z3742⟩,⟨⟨(R u15 Z309 15),(R (R Z5761 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1821,(R Z6713 u68 68),Z1821,Z1821⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z7322 u83 83),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u15 Z634 15),(R Z6016 u68 68),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z2130 u106 106),(R Z6851 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3254 127),(R Z7702 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩,Z4586⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6202 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2378,Z6999,Z2378,Z2378⟩,Z3495,(R Z4911 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5490 u42 42) u87 87) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z6600 u122 122),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u113 Z2727 113),(R Z7218 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3771⟩,⟨⟨(R u1 Z414 1),(R (R Z5838 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1885,(R Z6738 u68 68),Z1885,Z1885⟩,⟨(R Z3096 u28 28),(R Z7368 u83 83),(R Z3096 u28 28),(R Z3096 u28 28)⟩,(R (R (R Z4093 u42 42) u76 76) u106 106)⟩,⟨⟨Z686,Z6066,Z686,Z686⟩,⟨Z2223,(R Z6879 u68 68),Z2223,Z2223⟩,⟨(R u63 Z3274 63),Z7733,(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4710 u120 120)⟩,⟨⟨(R u86 Z1057 86),(R (R Z6230 u82 82) u122 122),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2475 u40 40),(R Z7034 u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3560,(R Z5001 u76 76)⟩⟩,⟨⟨⟨Z159,(R (R Z5651 u91 91) u120 120),Z159,Z159⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6654,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7248 u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,Z3831⟩,⟨⟨Z459,(R Z5858 u124 124),Z459,Z459⟩,⟨(R u102 Z1960 102),(R (R Z6758 u68 68) u82 82),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z3163 127),(R Z7450 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4178 u120 120)⟩,⟨⟨(R u15 Z741 15),(R Z6104 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2260,(R Z6906 u82 82),Z2260,Z2260⟩,⟨Z3357,(R Z7765 u122 122),Z3357,Z3357⟩,(R (R (R Z4761 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1153 u24 24),(R Z6288 u83 83),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u113 Z2525 113),(R Z7063 u83 83),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3616,(R (R (R Z5038 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1782,(R Z6688 u122 122),Z1782,Z1782⟩,⟨(R u49 Z2920 49),(R Z7270 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3874⟩,⟨⟨(R u79 Z551 79),(R Z5942 u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 Z2009 104),(R Z6829 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z3201,Z7625,Z3201,Z3201⟩,Z4482⟩,⟨⟨(R u15 Z761 15),(R Z6158 u116 116),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2339,Z6963,Z2339,Z2339⟩,⟨Z3420,(R Z7814 u122 122),Z3420,Z3420⟩,(R (R Z4858 u72 72) u96 96)⟩,⟨⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),Z6434,(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R u49 Z2549 49),(R Z7134 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3663,(R (R Z5131 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5177 u42 42) u106 106),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1500,Z6562,Z1500,Z1500⟩,⟨(R Z2670 u20 20),(R (R (R Z7185 u82 82) u83 83) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3749⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5771 u42 42) u106 106) u120 120),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1828,(R Z6722 u68 68),Z1828,Z1828⟩,⟨(R u63 Z3025 63),(R Z7344 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4032 u72 72)⟩,⟨⟨(R u79 Z648 79),(R Z6023 u68 68),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2135,(R Z6858 u68 68),Z2135,Z2135⟩,⟨(R u127 Z3259 127),(R Z7711 u122 122),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4646⟩,⟨⟨(R (R (R Z889 u2 2) u22 22) u26 26),(R Z6212 u82 82),(R (R (R Z889 u2 2) u22 22) u26 26),(R (R (R Z889 u2 2) u22 22) u26 26)⟩,⟨(R u102 Z2394 102),Z7007,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3505,(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5587 u91 91) u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6612,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2745 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3799⟩,⟨⟨(R u1 Z423 1),(R (R Z5842 u42 42) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1894 u38 38),(R Z6743 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z3127 63),(R (R Z7389 u83 83) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4107 u76 76)⟩,⟨⟨Z691,Z6082,Z691,Z691⟩,⟨Z2236,(R (R Z6883 u68 68) u122 122),Z2236,Z2236⟩,⟨Z3319,Z7743,Z3319,Z3319⟩,Z4720⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6242 u83 83),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2479 u40 40),(R Z7038 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3578,(R (R Z5007 u76 76) u96 96)⟩⟩,⟨⟨⟨Z194,(R Z5659 u96 96),Z194,Z194⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6664 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2820 63),(R Z7253 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3847⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),Z5882,(R (R (R Z483 u2 2) u26 26) u42 42),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z6762 u68 68) u82 82),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z3177,(R Z7467 u122 122),Z3177,Z3177⟩,(R (R (R Z4344 u42 42) u87 87) u106 106)⟩,⟨⟨(R u79 Z745 79),Z6118,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6913 u82 82),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3375,Z7772,Z3375,Z3375⟩,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106)⟩,⟨⟨Z1248,Z6311,Z1248,Z1248⟩,⟨(R u113 Z2531 113),Z7074,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3620,(R Z5047 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z5716 u96 96),Z247,Z247⟩,⟨Z1789,Z6695,Z1789,Z1789⟩,⟨(R u49 Z2932 49),(R (R Z7282 u82 82) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3880⟩,⟨⟨Z580,(R (R Z5962 u68 68) u82 82),Z580,Z580⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6834 u68 68),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R Z3228 u122 122),(R Z7630 u116 116),(R Z3228 u122 122),(R Z3228 u122 122)⟩,(R Z4522 u96 96)⟩,⟨⟨(R u15 Z765 15),(R Z6168 u122 122),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2344,(R Z6970 u122 122),Z2344,Z2344⟩,⟨Z3439,Z7838,Z3439,Z3439⟩,(R Z4879 u72 72)⟩,⟨⟨(R Z1364 u28 28),Z6442,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u122 122),Z7147,(R (R (R Z2593 u82 82) u116 116) u122 122),(R (R (R Z2593 u82 82) u116 116) u122 122)⟩,Z3670,(R Z5138 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5432 u87 87) u91 91) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1516,(R Z6567 u122 122),Z1516,Z1516⟩,⟨(R u49 Z2705 49),(R Z7192 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3760⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5784 u124 124),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1838,(R (R Z6728 u68 68) u116 116),Z1838,Z1838⟩,⟨(R u127 Z3056 127),(R Z7353 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4070 u76 76) u91 91)⟩,⟨⟨(R u79 Z660 79),Z6030,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2198,(R Z6870 u68 68),Z2198,Z2198⟩,⟨(R u63 Z3266 63),(R Z7724 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4660 u42 42) u106 106)⟩,⟨⟨(R Z940 u20 20),(R Z6219 u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7025,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3524,(R (R (R (R Z4959 u42 42) u76 76) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5605 u91 91) u96 96) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6618 u116 116),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2764,(R Z7239 u82 82),Z2764,Z2764⟩,Z3814⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5847 u42 42) u106 106) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1923,(R (R Z6747 u68 68) u122 122),Z1923,Z1923⟩,⟨(R u63 Z3138 63),(R (R Z7394 u83 83) u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4118 u76 76)⟩,⟨⟨Z718,(R Z6090 u116 116),Z718,Z718⟩,⟨Z2241,Z6891,Z2241,Z2241⟩,⟨Z3325,(R Z7747 u122 122),Z3325,Z3325⟩,(R Z4732 u124 124)⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R Z6262 u83 83),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2503,(R Z7044 u82 82),Z2503,Z2503⟩,Z3595,(R (R Z5011 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5665 u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),(R Z6672 u122 122),(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7257 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3858⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5903,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u102 Z1968 102),(R Z6783 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3188,Z7592,Z3188,Z3188⟩,(R (R Z4425 u91 91) u96 96)⟩,⟨⟨(R u79 Z749 79),Z6136,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6921 u83 83),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3392,(R Z7793 u122 122),Z3392,Z3392⟩,(R (R Z4838 u72 72) u96 96)⟩,⟨⟨(R Z1260 u26 26),Z6334,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2540 113),Z7105,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3637,(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R (R (R Z272 u2 2) u22 22) u38 38),(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1811,(R Z6700 u122 122),Z1811,Z1811⟩,⟨(R u113 Z2956 113),(R (R Z7286 u82 82) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3884⟩,⟨⟨(R Z591 u28 28),(R Z5990 u68 68),(R Z591 u28 28),(R Z591 u28 28)⟩,⟨Z2096,(R (R Z6838 u68 68) u122 122),Z2096,Z2096⟩,⟨(R u63 Z3244 63),Z7691,(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R Z4538 u96 96)⟩,⟨⟨(R u79 Z788 79),(R Z6175 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2351,Z6987,Z2351,Z2351⟩,⟨Z3463,(R Z7846 u116 116),Z3463,Z3463⟩,(R (R (R (R Z4887 u42 42) u72 72) u106 106) u124 124)⟩,⟨⟨Z1454,(R Z6522 u116 116),Z1454,Z1454⟩,⟨(R u49 Z2597 49),(R Z7151 u122 122),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3688,(R (R Z5146 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5462 u87 87) u96 96) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1526 u22 22) u26 26),(R Z6592 u116 116),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 Z2713 49),(R Z7200 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3764⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5821 u42 42) u106 106) u124 124),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u104 Z1849 104),(R (R Z6732 u68 68) u83 83),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3082,(R Z7360 u83 83),Z3082,Z3082⟩,(R (R Z4079 u76 76) u96 96)⟩,⟨⟨Z677,Z6042,Z677,Z677⟩,⟨Z2212,(R (R Z6875 u68 68) u116 116),Z2212,Z2212⟩,⟨(R u63 Z3270 63),(R Z7729 u122 122),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R (R (R Z4668 u42 42) u106 106) u124 124)⟩,⟨⟨Z1038,(R Z6225 u82 82),Z1038,Z1038⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7030 u122 122),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3542,(R (R Z4991 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5634 u42 42) u91 91) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6624,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7244 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3823⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6753 u68 68) u82 82),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z3152 127),Z7434,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4150⟩,⟨⟨Z723,(R Z6097 u122 122),Z723,Z723⟩,⟨Z2249,Z6899,Z2249,Z2249⟩,⟨Z3342,Z7761,Z3342,Z3342⟩,(R (R Z4747 u72 72) u76 76)⟩,⟨⟨Z1141,(R Z6278 u83 83),Z1141,Z1141⟩,⟨(R u49 Z2515 49),(R Z7051 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3604,(R (R Z5033 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5692 u42 42) u106 106),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u102 Z1750 102),Z6682,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7263 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3864⟩,⟨⟨(R u15 Z524 15),Z5923,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1990,(R Z6808 u68 68),Z1990,Z1990⟩,⟨Z3194,(R Z7596 u122 122),Z3194,Z3194⟩,(R Z4446 u91 91)⟩,⟨⟨(R u79 Z757 79),Z6148,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2302,(R (R Z6931 u83 83) u122 122),Z2302,Z2302⟩,⟨Z3399,Z7810,Z3399,Z3399⟩,(R (R Z4849 u72 72) u96 96)⟩,⟨⟨(R u92 (R u90 Z1315 90) 92),Z6412,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u49 Z2545 49),Z7126,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3644,(R (R (R Z5095 u42 42) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5748 u96 96) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1815,(R (R Z6706 u116 116) u122 122),Z1815,Z1815⟩,⟨(R Z2986 u42 42),(R (R Z7290 u82 82) u116 116),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3943⟩,⟨⟨(R u15 Z621 15),(R Z6006 u68 68),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2107 u42 42),(R Z6844 u68 68),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3250 127),Z7695,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R Z4550 u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6191 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6992,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3488,(R (R Z7850 u116 116) u122 122),Z3488,Z3488⟩,(R (R Z4903 u72 72) u124 124)⟩,⟨⟨Z1471,Z6546,Z1471,Z1471⟩,⟨(R u113 Z2632 113),(R Z7170 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3722,Z5156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5174 u42 42) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1496,Z6556,Z1496,Z1496⟩,⟨Z2658,(R (R Z7180 u82 82) u83 83),Z2658,Z2658⟩,Z3745⟩,⟨⟨(R u15 Z314 15),Z5763,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1822,(R (R Z6714 u68 68) u82 82),Z1822,Z1822⟩,⟨Z3018,(R Z7328 u83 83),Z3018,Z3018⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u79 Z645 79),(R (R Z6018 u68 68) u116 116),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z2131 u106 106),(R (R Z6853 u68 68) u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3255 127),Z7703,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z4624 u42 42) u106 106)⟩,⟨⟨(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),(R Z6203 u82 82),(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26)⟩,⟨(R u102 Z2382 102),(R Z7000 u122 122),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3496,(R (R (R Z4914 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6606,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2731 113),(R Z7221 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3773⟩,⟨⟨(R u1 Z415 1),(R (R Z5839 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1886,(R Z6739 u68 68),Z1886,Z1886⟩,⟨Z3124,(R (R Z7369 u83 83) u122 122),Z3124,Z3124⟩,(R (R (R Z4096 u42 42) u76 76) u106 106)⟩,⟨⟨Z688,Z6070,Z688,Z688⟩,⟨Z2224,(R (R Z6880 u68 68) u122 122),Z2224,Z2224⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7736,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,(R Z4712 u120 120)⟩,⟨⟨(R u86 Z1058 86),(R (R Z6231 u82 82) u122 122),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2476 u40 40),(R (R Z7035 u116 116) u122 122),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3572,(R (R Z5002 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),(R (R Z5652 u91 91) u124 124),(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6656,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,(R Z7249 u82 82),Z2806,Z2806⟩,Z3832⟩,⟨⟨Z460,(R Z5864 u124 124),Z460,Z460⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z6759 u68 68) u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 Z3164 127),Z7451,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4184 u124 124)⟩,⟨⟨(R u79 Z742 79),(R Z6106 u83 83),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2261,(R Z6907 u82 82),Z2261,Z2261⟩,⟨Z3359,(R Z7766 u116 116),Z3359,Z3359⟩,(R (R Z4765 u72 72) u120 120)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6290 u83 83) u122 122),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u113 Z2526 113),(R Z7064 u83 83),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3617,(R (R (R (R Z5039 u42 42) u76 76) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5712 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1785,(R Z6690 u116 116),Z1785,Z1785⟩,⟨(R u49 Z2921 49),(R (R Z7271 u82 82) u122 122),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3875⟩,⟨⟨(R u79 Z556 79),(R Z5950 u122 122),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 Z2010 104),(R Z6830 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3224 u122 122),(R Z7627 u116 116),(R Z3224 u122 122),(R Z3224 u122 122)⟩,(R (R Z4488 u42 42) u106 106)⟩,⟨⟨(R u15 Z762 15),(R Z6160 u116 116),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2340,Z6967,Z2340,Z2340⟩,⟨Z3432,(R Z7815 u116 116),Z3432,Z3432⟩,(R Z4860 u72 72)⟩,⟨⟨Z1355,Z6436,Z1355,Z1355⟩,⟨(R u49 Z2550 49),Z7135,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3665,Z5134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5189,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1503,Z6563,Z1503,Z1503⟩,⟨(R Z2671 u20 20),(R (R Z7186 u82 82) u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3756⟩,⟨⟨(R u15 Z320 15),(R (R (R Z5772 u42 42) u106 106) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1832,(R Z6725 u68 68),Z1832,Z1832⟩,⟨(R u63 Z3030 63),(R Z7345 u83 83),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4034 u72 72)⟩,⟨⟨(R u79 Z656 79),(R Z6024 u68 68),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2189,(R Z6859 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3263 127),(R Z7720 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4651 u42 42) u106 106)⟩,⟨⟨Z934,(R Z6214 u82 82),Z934,Z934⟩,⟨(R Z2397 u106 106),Z7011,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3506,(R (R Z4919 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5598 u91 91) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6614,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R Z7225 u82 82),Z2750,Z2750⟩,Z3810⟩,⟨⟨(R u1 Z424 1),(R (R Z5843 u42 42) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1896 u38 38),(R Z6744 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z3128 63),(R Z7390 u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4108 u76 76)⟩,⟨⟨Z694,Z6086,Z694,Z694⟩,⟨Z2237,(R Z6884 u82 82),Z2237,Z2237⟩,⟨Z3320,Z7744,Z3320,Z3320⟩,(R (R Z4724 u120 120) u124 124)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R Z6250 u83 83),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u104 Z2491 104),(R Z7040 u82 82),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3589,(R (R Z5008 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5660 u96 96) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6666,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2821 63),(R (R Z7254 u82 82) u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3848⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),(R Z5886 u82 82),(R (R (R Z484 u2 2) u26 26) u42 42),(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3182,(R Z7585 u116 116),Z3182,Z3182⟩,(R Z4352 u87 87)⟩,⟨⟨(R u79 Z746 79),Z6120,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z6914 u82 82) u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3376,Z7774,Z3376,Z3376⟩,(R (R (R Z4827 u72 72) u91 91) u96 96)⟩,⟨⟨Z1254,Z6312,Z1254,Z1254⟩,⟨(R u113 Z2534 113),Z7080,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3632,(R Z5050 u76 76)⟩⟩,⟨⟨⟨Z249,(R (R (R Z5725 u42 42) u96 96) u106 106),Z249,Z249⟩,⟨Z1799,Z6696,Z1799,Z1799⟩,⟨(R u113 Z2952 113),(R Z7283 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩,⟨⟨(R Z588 u28 28),(R (R Z5964 u68 68) u82 82),(R Z588 u28 28),(R Z588 u28 28)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6835 u68 68),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R Z3229 u122 122),(R Z7632 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩,(R (R (R Z4526 u42 42) u96 96) u106 106)⟩,⟨⟨(R u15 Z766 15),(R (R Z6170 u82 82) u83 83),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2345,Z6982,Z2345,Z2345⟩,⟨Z3456,(R Z7843 u116 116),Z3456,Z3456⟩,(R (R (R Z4884 u42 42) u72 72) u106 106)⟩,⟨⟨(R Z1366 u28 28),Z6444,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2594,Z7148,Z2594,Z2594⟩,Z3680,(R (R (R Z5141 u42 42) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5439 u87 87) u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z6568 u122 122),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2706 49),(R Z7194 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3761⟩,⟨⟨Z354,(R Z5788 u124 124),Z354,Z354⟩,⟨(R Z1839 u40 40),(R Z6729 u68 68),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u127 Z3061 127),(R Z7357 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4074 u76 76)⟩,⟨⟨Z669,(R Z6034 u82 82),Z669,Z669⟩,⟨Z2203,(R Z6872 u68 68),Z2203,Z2203⟩,⟨(R u63 Z3267 63),Z7725,(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R (R (R Z4662 u42 42) u106 106) u120 120)⟩,⟨⟨(R Z941 u20 20),(R Z6220 u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7027,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3536,(R (R Z4962 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z5610 u42 42) u91 91) u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6620 u116 116),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R Z2775 u22 22),(R Z7240 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3816⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5848 u42 42) u106 106) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z3139 63),(R (R Z7397 u83 83) u122 122),(R u63 Z3139 63),(R u63 Z3139 63)⟩,(R Z4120 u76 76)⟩,⟨⟨Z719,(R Z6092 u116 116),Z719,Z719⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,⟨Z3326,Z7755,Z3326,Z3326⟩,(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6264 u83 83),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u49 Z2510 49),(R Z7048 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3596,(R (R (R Z5014 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5671,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1735 u2 2) u38 38),Z6674,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨Z2860,(R Z7260 u82 82),Z2860,Z2860⟩,Z3860⟩,⟨⟨Z512,Z5914,Z512,Z512⟩,⟨(R u102 Z1975 102),(R Z6789 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z3189,Z7593,Z3189,Z3189⟩,(R (R Z4426 u91 91) u96 96)⟩,⟨⟨(R u79 Z750 79),Z6138,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6922 u83 83),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3394,(R (R Z7795 u116 116) u122 122),Z3394,Z3394⟩,(R (R (R Z4842 u42 42) u72 72) u106 106)⟩,⟨⟨(R u90 Z1267 90),(R Z6338 u116 116),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2542 49),Z7118,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3639,(R (R (R Z5054 u76 76) u120 120) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z273 u2 2) u22 22) u38 38),(R (R (R (R Z5736 u42 42) u96 96) u106 106) u124 124),(R (R (R Z273 u2 2) u22 22) u38 38),(R (R (R Z273 u2 2) u22 22) u38 38)⟩,⟨Z1812,(R Z6702 u116 116),Z1812,Z1812⟩,⟨(R u113 Z2958 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3885⟩,⟨⟨Z618,(R Z5992 u68 68),Z618,Z618⟩,⟨Z2099,(R Z6839 u68 68),Z2099,Z2099⟩,⟨(R u63 Z3247 63),Z7692,(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R Z4542 u96 96) u120 120)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z6176 u82 82),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z2352,Z6988,Z2352,Z2352⟩,⟨Z3464,(R (R Z7847 u116 116) u122 122),Z3464,Z3464⟩,(R (R (R Z4888 u42 42) u72 72) u106 106)⟩,⟨⟨Z1464,Z6538,Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z7165,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697,(R Z5147 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5463 u87 87) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6594,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2717 49),(R (R Z7201 u82 82) u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3765⟩,⟨⟨Z406,(R (R Z5822 u42 42) u106 106),Z406,Z406⟩,⟨(R u104 Z1855 104),(R Z6733 u68 68),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3085,(R (R Z7361 u83 83) u122 122),Z3085,Z3085⟩,(R Z4081 u76 76)⟩,⟨⟨Z680,Z6050,Z680,Z680⟩,⟨Z2214,(R Z6876 u68 68),Z2214,Z2214⟩,⟨(R u63 Z3271 63),(R Z7730 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4672 u42 42) u106 106)⟩,⟨⟨(R Z1044 u22 22),(R Z6226 u82 82),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7031 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3543,(R (R (R Z4995 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z5635 u42 42) u91 91) u106 106) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1659,(R Z6626 u122 122),Z1659,Z1659⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7245 u82 82) u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3826⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5852 u42 42) u106 106) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u102 Z1955 102),(R (R Z6754 u68 68) u82 82),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z3153 127),Z7445,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4158⟩,⟨⟨(R u15 Z727 15),(R Z6098 u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2251,(R Z6900 u122 122),Z2251,Z2251⟩,⟨Z3351,(R Z7762 u122 122),Z3351,Z3351⟩,(R Z4756 u72 72)⟩,⟨⟨Z1142,(R Z6280 u83 83),Z1142,Z1142⟩,⟨(R u49 Z2518 49),(R (R Z7052 u82 82) u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3613,(R (R Z5034 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5704,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u102 Z1751 102),Z6683,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2912,(R (R Z7264 u82 82) u122 122),Z2912,Z2912⟩,Z3866⟩,⟨⟨(R u15 Z525 15),Z5930,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z2001 u40 40),(R Z6814 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3195,Z7608,Z3195,Z3195⟩,(R Z4452 u91 91)⟩,⟨⟨Z758,Z6152,Z758,Z758⟩,⟨Z2303,Z6936,Z2303,Z2303⟩,⟨Z3412,(R Z7811 u122 122),Z3412,Z3412⟩,(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106)⟩,⟨⟨(R u92 (R u90 Z1317 90) 92),Z6426,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u49 Z2546 49),Z7128,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3649,(R Z5117 u91 91)⟩⟩,⟨⟨⟨(R u102 (R u86 Z292 86) 102),(R Z5749 u96 96),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1817,(R (R Z6708 u116 116) u122 122),Z1817,Z1817⟩,⟨(R Z2987 u26 26),(R (R (R Z7291 u82 82) u116 116) u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3954⟩,⟨⟨(R u15 Z622 15),(R Z6008 u68 68),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z2108 u42 42),(R (R Z6845 u68 68) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3251 127),(R Z7696 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4564 u42 42) u106 106)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6194 u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z2373 u38 38) u42 42),Z6996,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3489,(R Z7851 u122 122),Z3489,Z3489⟩,(R (R Z4906 u76 76) u87 87)⟩,⟨⟨Z1490,Z6548,Z1490,Z1490⟩,⟨(R u113 Z2634 113),(R Z7172 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3733,(R (R Z5165 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1497,(R Z6558 u116 116),Z1497,Z1497⟩,⟨Z2664,(R (R Z7183 u82 82) u83 83),Z2664,Z2664⟩,Z3746⟩,⟨⟨(R u15 Z315 15),(R (R Z5769 u42 42) u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1826,(R Z6720 u68 68),Z1826,Z1826⟩,⟨(R u63 Z3019 63),(R Z7330 u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R (R (R Z4022 u42 42) u72 72) u106 106)⟩,⟨⟨(R u79 Z646 79),(R (R Z6020 u68 68) u116 116),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z2133 u106 106),(R (R Z6855 u68 68) u122 122),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3256 127),Z7707,(R u127 Z3256 127),(R u127 Z3256 127)⟩,Z4634⟩,⟨⟨(R (R (R Z887 u2 2) u20 20) u22 22),(R Z6204 u82 82),(R (R (R Z887 u2 2) u20 20) u22 22),(R (R (R Z887 u2 2) u20 20) u22 22)⟩,⟨(R u102 Z2388 102),Z7001,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3498,(R Z4916 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5492 u42 42) u87 87) u106 106) u124 124),Z88,Z88⟩,⟨(R u86 Z1546 86),Z6608,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2732 113),(R Z7222 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3774⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5840 u42 42) u106 106) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1892 u38 38),(R Z6740 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z3125 63),(R Z7373 u83 83),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4104 u76 76)⟩,⟨⟨Z689,Z6071,Z689,Z689⟩,⟨Z2229,(R (R Z6881 u68 68) u116 116),Z2229,Z2229⟩,⟨Z3317,(R Z7738 u116 116),Z3317,Z3317⟩,(R Z4716 u124 124)⟩,⟨⟨(R Z1075 u87 87),(R (R Z6232 u82 82) u122 122),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2477,(R Z7036 u122 122),Z2477,Z2477⟩,Z3575,(R (R Z5004 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),(R Z5653 u96 96),(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6658,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2814 63),(R Z7251 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3842⟩,⟨⟨(R (R Z480 u2 2) u26 26),(R (R Z5869 u120 120) u124 124),(R (R Z480 u2 2) u26 26),(R (R Z480 u2 2) u26 26)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z6760 u68 68) u82 82),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 Z3165 127),(R Z7452 u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4186⟩,⟨⟨(R u79 Z743 79),(R Z6108 u83 83),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2262,(R Z6908 u82 82),Z2262,Z2262⟩,⟨Z3372,(R (R Z7767 u116 116) u122 122),Z3372,Z3372⟩,(R (R Z4766 u72 72) u124 124)⟩,⟨⟨Z1235,(R (R Z6292 u83 83) u122 122),Z1235,Z1235⟩,⟨(R u113 Z2527 113),(R Z7066 u83 83),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3618,(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5713 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1787,(R Z6692 u116 116),Z1787,Z1787⟩,⟨(R u49 Z2927 49),(R Z7279 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3878⟩,⟨⟨Z567,(R Z5954 u68 68),Z567,Z567⟩,⟨Z2029,(R Z6831 u68 68),Z2029,Z2029⟩,⟨(R Z3225 u122 122),Z7628,(R Z3225 u122 122),(R Z3225 u122 122)⟩,Z4510⟩,⟨⟨(R u15 Z763 15),Z6162,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2342,(R Z6968 u116 116),Z2342,Z2342⟩,⟨Z3434,(R (R Z7816 u116 116) u122 122),Z3434,Z3434⟩,(R (R (R Z4861 u42 42) u72 72) u106 106)⟩,⟨⟨Z1356,(R Z6438 u116 116),Z1356,Z1356⟩,⟨(R u49 Z2551 49),(R Z7136 u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3666,(R Z5135 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5191 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1504,Z6564,Z1504,Z1504⟩,⟨Z2700,(R (R (R Z7187 u82 82) u83 83) u122 122),Z2700,Z2700⟩,Z3758⟩,⟨⟨(R u79 Z341 79),(R (R Z5773 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1833,(R Z6726 u68 68),Z1833,Z1833⟩,⟨(R u63 Z3031 63),(R Z7349 u83 83),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u79 Z657 79),(R (R Z6026 u68 68) u122 122),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2191,(R Z6861 u68 68),Z2191,Z2191⟩,⟨Z3264,Z7721,Z3264,Z3264⟩,(R (R Z4652 u42 42) u106 106)⟩,⟨⟨Z935,(R Z6216 u82 82),Z935,Z935⟩,⟨Z2401,Z7012,Z2401,Z2401⟩,Z3517,(R Z4920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z5601 u42 42) u91 91) u96 96) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6615,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R (R Z7226 u82 82) u122 122),Z2753,Z2753⟩,Z3811⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5845 u42 42) u106 106) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1897,(R (R Z6745 u68 68) u116 116),Z1897,Z1897⟩,⟨(R u63 Z3136 63),(R (R Z7392 u83 83) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z695,Z6087,Z695,Z695⟩,⟨Z2238,(R Z6885 u83 83),Z2238,Z2238⟩,⟨Z3321,(R Z7745 u116 116),Z3321,Z3321⟩,(R Z4726 u120 120)⟩,⟨⟨(R u86 Z1112 86),(R Z6254 u83 83),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u104 Z2497 104),(R Z7042 u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3591,(R (R (R Z5009 u76 76) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5661 u96 96) u124 124),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1712,Z6667,Z1712,Z1712⟩,⟨(R u63 Z2826 63),(R Z7255 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3849⟩,⟨⟨(R u90 Z491 90),(R Z5891 u83 83),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6769 u68 68) u83 83),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3185,(R Z7587 u122 122),Z3185,Z3185⟩,(R Z4356 u87 87)⟩,⟨⟨(R u79 Z747 79),Z6130,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6915 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3378,(R Z7788 u116 116),Z3378,Z3378⟩,(R (R Z4828 u72 72) u91 91)⟩,⟨⟨(R Z1257 u26 26),Z6318,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u113 Z2537 113),Z7102,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3633,(R (R Z5051 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u38 38),(R (R (R Z5733 u42 42) u96 96) u106 106),(R (R Z269 u2 2) u38 38),(R (R Z269 u2 2) u38 38)⟩,⟨Z1800,(R Z6698 u122 122),Z1800,Z1800⟩,⟨(R u113 Z2953 113),(R (R Z7284 u82 82) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3882⟩,⟨⟨(R Z589 u28 28),(R Z5970 u68 68),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R Z6836 u68 68) u116 116),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u63 Z3241 63),Z7688,(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R (R Z4528 u42 42) u96 96) u106 106)⟩,⟨⟨(R u15 Z767 15),(R (R Z6172 u82 82) u83 83),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2347,Z6983,Z2347,Z2347⟩,⟨Z3458,Z7844,Z3458,Z3458⟩,(R (R (R Z4885 u42 42) u72 72) u106 106)⟩,⟨⟨Z1447,Z6494,Z1447,Z1447⟩,⟨(R u49 Z2595 49),(R Z7149 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3684,(R Z5144 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1522 u22 22) u26 26),Z6572,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2707 49),(R Z7197 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3762⟩,⟨⟨Z364,(R (R Z5817 u42 42) u106 106),Z364,Z364⟩,⟨(R u104 Z1845 104),(R (R Z6730 u68 68) u122 122),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3073,(R Z7358 u83 83),Z3073,Z3073⟩,(R (R Z4077 u76 76) u96 96)⟩,⟨⟨Z671,(R Z6035 u82 82),Z671,Z671⟩,⟨Z2204,(R (R Z6873 u68 68) u122 122),Z2204,Z2204⟩,⟨(R u63 Z3268 63),(R Z7727 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R (R Z4664 u42 42) u106 106) u120 120)⟩,⟨⟨Z1023,(R (R Z6222 u82 82) u116 116),Z1023,Z1023⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7028 u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3539,(R (R (R Z4980 u76 76) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5630 u91 91) u124 124),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1628 u24 24) u28 28),Z6622,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7242 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3817⟩,⟨⟨(R u65 Z441 65),(R (R Z5849 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z6749 u68 68) u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u63 Z3140 63),Z7421,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4146 u96 96)⟩,⟨⟨Z721,Z6094,Z721,Z721⟩,⟨Z2247,Z6896,Z2247,Z2247⟩,⟨Z3327,Z7757,Z3327,Z3327⟩,(R (R (R Z4740 u72 72) u76 76) u96 96)⟩,⟨⟨(R u86 Z1122 86),(R Z6270 u83 83),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u49 Z2511 49),(R Z7049 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3602,(R Z5016 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5689 u42 42) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1736 u2 2) u42 42),Z6676,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2870,(R Z7261 u82 82),Z2870,Z2870⟩,Z3861⟩,⟨⟨(R u15 Z518 15),Z5915,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1977,(R Z6791 u68 68),Z1977,Z1977⟩,⟨Z3190,(R Z7594 u116 116),Z3190,Z3190⟩,(R Z4438 u91 91)⟩,⟨⟨(R u79 Z751 79),Z6140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2295,(R Z6928 u83 83),Z2295,Z2295⟩,⟨Z3395,Z7806,Z3395,Z3395⟩,(R (R Z4846 u72 72) u120 120)⟩,⟨⟨(R u90 Z1268 90),Z6344,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 Z2543 49),Z7120,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3641,(R (R Z5055 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1813,(R Z6703 u116 116),Z1813,Z1813⟩,⟨(R Z2961 u122 122),(R Z7288 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩,Z3886⟩,⟨⟨(R u15 Z619 15),(R Z5998 u68 68),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2102,(R Z6840 u68 68),Z2102,Z2102⟩,⟨(R u127 Z3248 127),Z7693,(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4543 u96 96) u120 120)⟩,⟨⟨Z811,(R Z6182 u82 82),Z811,Z811⟩,⟨Z2358,(R Z6989 u116 116),Z2358,Z2358⟩,⟨Z3465,(R Z7848 u122 122),Z3465,Z3465⟩,(R (R Z4899 u72 72) u124 124)⟩,⟨⟨Z1465,Z6539,Z1465,Z1465⟩,⟨(R u49 Z2609 49),(R Z7167 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3699,(R (R Z5150 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R (R Z5466 u42 42) u87 87) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1534 86),Z6595,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2718 49),(R Z7216 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3767⟩,⟨⟨(R u1 Z408 1),Z5824,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6735 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z3088,(R Z7365 u83 83),Z3088,Z3088⟩,(R Z4083 u76 76)⟩,⟨⟨Z682,Z6062,Z682,Z682⟩,⟨Z2217,(R (R Z6877 u68 68) u122 122),Z2217,Z2217⟩,⟨(R u63 Z3272 63),(R (R Z7731 u116 116) u122 122),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4696⟩,⟨⟨(R Z1046 u22 22),(R Z6227 u82 82),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7032,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3553,(R (R Z4999 u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R (R (R (R Z5636 u42 42) u91 91) u106 106) u124 124),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6627 u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7246 u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3829⟩,⟨⟨(R u65 Z450 65),Z5853,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u102 Z1956 102),(R (R Z6755 u68 68) u82 82),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z3154 127),Z7448,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4164 u42 42) u106 106)⟩,⟨⟨(R u15 Z735 15),(R Z6099 u122 122),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2252,(R (R Z6901 u82 82) u83 83),Z2252,Z2252⟩,⟨Z3352,(R Z7763 u116 116),Z3352,Z3352⟩,(R (R Z4757 u72 72) u96 96)⟩,⟨⟨Z1148,(R (R Z6282 u83 83) u116 116),Z1148,Z1148⟩,⟨(R u49 Z2520 49),(R Z7055 u83 83),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3614,(R (R (R Z5036 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5706 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1762 u106 106),Z6684,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2914 49),(R Z7267 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3868⟩,⟨⟨(R u15 Z530 15),Z5931,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z2002 u40 40),(R (R Z6815 u68 68) u116 116),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3196,(R Z7611 u122 122),Z3196,Z3196⟩,(R Z4466 u91 91)⟩,⟨⟨(R u15 Z759 15),Z6154,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2304,Z6944,Z2304,Z2304⟩,⟨Z3417,(R Z7812 u116 116),Z3417,Z3417⟩,(R (R Z4855 u72 72) u96 96)⟩,⟨⟨(R u90 Z1320 90),Z6430,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2547 49),Z7132,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3658,(R Z5126 u91 91)⟩⟩,⟨⟨⟨(R u102 (R u86 Z293 86) 102),(R (R Z5751 u96 96) u120 120),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1818,(R Z6710 u122 122),Z1818,Z1818⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7292 u82 82) u122 122),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3959⟩,⟨⟨(R u15 Z630 15),(R Z6012 u68 68),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z2121,(R Z6846 u68 68),Z2121,Z2121⟩,⟨(R u127 Z3252 127),Z7697,(R u127 Z3252 127),(R u127 Z3252 127)⟩,Z4574⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6195 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z2374 u38 38) u42 42),Z6997,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3491,(R (R Z7852 u116 116) u122 122),Z3491,Z3491⟩,(R Z4909 u76 76)⟩,⟨⟨Z1491,Z6552,Z1491,Z1491⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z7177 u82 82) u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,Z3737,Z5166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5176 u42 42) u106 106) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1499,(R Z6560 u116 116),Z1499,Z1499⟩,⟨(R Z2669 u20 20),(R (R Z7184 u82 82) u83 83),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3747⟩,⟨⟨(R u15 Z317 15),(R (R Z5770 u42 42) u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1827,(R Z6721 u68 68),Z1827,Z1827⟩,⟨(R u63 Z3024 63),(R Z7343 u83 83),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R (R Z4024 u42 42) u72 72) u106 106)⟩,⟨⟨(R u79 Z647 79),(R Z6022 u68 68),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2134 u106 106),(R Z6857 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3257 127),(R Z7709 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4636⟩,⟨⟨(R (R (R Z888 u2 2) u20 20) u26 26),(R Z6210 u82 82),(R (R (R Z888 u2 2) u20 20) u26 26),(R (R (R Z888 u2 2) u20 20) u26 26)⟩,⟨(R u102 Z2389 102),(R Z7006 u116 116),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3501,(R Z4917 u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5504 u87 87) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1553,Z6610,Z1553,Z1553⟩,⟨(R u113 Z2733 113),(R Z7223 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3794⟩,⟨⟨(R u1 Z421 1),(R (R (R Z5841 u42 42) u106 106) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R Z1893 u38 38),(R Z6742 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z3126 63),(R Z7388 u83 83),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4106 u76 76)⟩,⟨⟨Z690,Z6078,Z690,Z690⟩,⟨Z2230,(R (R (R Z6882 u68 68) u116 116) u122 122),Z2230,Z2230⟩,⟨Z3318,(R Z7740 u122 122),Z3318,Z3318⟩,Z4718⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R Z6234 u83 83),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R Z2478 u40 40),(R (R Z7037 u82 82) u83 83),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3577,(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),(R (R (R Z5656 u42 42) u96 96) u106 106),(R (R Z165 u2 2) u20 20),(R (R Z165 u2 2) u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6660,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2815 63),(R Z7252 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3845⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R (R Z5872 u120 120) u124 124),(R (R Z481 u2 2) u42 42),(R (R Z481 u2 2) u42 42)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u127 Z3166 127),Z7464,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4342 u42 42) u87 87) u106 106)⟩,⟨⟨(R u79 Z744 79),Z6110,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2273,(R Z6912 u82 82),Z2273,Z2273⟩,⟨Z3373,(R Z7768 u122 122),Z3373,Z3373⟩,(R Z4767 u72 72)⟩,⟨⟨Z1247,Z6310,Z1247,Z1247⟩,⟨(R u113 Z2530 113),Z7072,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3619,(R (R (R Z5041 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨Z244,(R (R Z5715 u96 96) u124 124),Z244,Z244⟩,⟨Z1788,Z6694,Z1788,Z1788⟩,⟨(R u49 Z2930 49),(R Z7281 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3879⟩,⟨⟨Z576,(R Z5960 u68 68),Z576,Z576⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6833 u68 68),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R Z3226 u122 122),(R Z7629 u122 122),(R Z3226 u122 122),(R Z3226 u122 122)⟩,(R Z4515 u96 96)⟩,⟨⟨(R u15 Z764 15),Z6164,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2343,Z6969,Z2343,Z2343⟩,⟨Z3437,(R Z7817 u122 122),Z3437,Z3437⟩,(R (R Z4866 u72 72) u124 124)⟩,⟨⟨Z1361,(R Z6440 u116 116),Z1361,Z1361⟩,⟨(R u113 Z2573 113),(R Z7142 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3668,(R Z5136 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5192 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1510,(R Z6566 u122 122),Z1510,Z1510⟩,⟨(R u49 Z2701 49),(R Z7189 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3759⟩,⟨⟨(R u79 Z344 79),Z5775,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1834,(R Z6727 u68 68),Z1834,Z1834⟩,⟨(R u63 Z3037 63),(R Z7351 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u79 Z658 79),(R (R Z6028 u68 68) u122 122),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2197,(R (R Z6862 u68 68) u122 122),Z2197,Z2197⟩,⟨(R u63 Z3265 63),Z7723,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4656 u42 42) u106 106)⟩,⟨⟨Z936,(R Z6218 u82 82),Z936,Z936⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7015 u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3521,(R (R (R Z4955 u76 76) u87 87) u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5604 u91 91) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6616,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2755,(R Z7238 u82 82),Z2755,Z2755⟩,Z3813⟩,⟨⟨(R u65 Z434 65),(R (R Z5846 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u102 Z1899 102),(R Z6746 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z3137 63),(R Z7393 u83 83),(R u63 Z3137 63),(R u63 Z3137 63)⟩,(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z715,Z6088,Z715,Z715⟩,⟨Z2240,Z6890,Z2240,Z2240⟩,⟨Z3324,Z7746,Z3324,Z3324⟩,(R Z4730 u124 124)⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R Z6256 u83 83),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u104 Z2498 104),(R Z7043 u82 82),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3593,(R (R (R Z5010 u76 76) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5662 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6668,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2829,(R (R Z7256 u82 82) u122 122),Z2829,Z2829⟩,Z3854⟩,⟨⟨(R u90 Z502 90),Z5895,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u102 Z1967 102),(R (R Z6775 u68 68) u83 83),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z3186,Z7589,Z3186,Z3186⟩,(R (R Z4364 u87 87) u124 124)⟩,⟨⟨(R u79 Z748 79),Z6132,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z6916 u82 82) u122 122),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3380,Z7792,Z3380,Z3380⟩,(R (R Z4834 u72 72) u91 91)⟩,⟨⟨(R Z1259 u26 26),Z6330,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2538 113),Z7103,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3635,(R (R Z5052 u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z5734 u42 42) u96 96) u106 106),(R (R (R Z270 u2 2) u22 22) u38 38),(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨Z1809,(R Z6699 u122 122),Z1809,Z1809⟩,⟨(R u113 Z2955 113),(R Z7285 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3883⟩,⟨⟨(R Z590 u28 28),(R Z5986 u68 68),(R Z590 u28 28),(R Z590 u28 28)⟩,⟨Z2095,(R Z6837 u68 68),Z2095,Z2095⟩,⟨(R u63 Z3242 63),Z7689,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R Z4534 u96 96)⟩,⟨⟨(R u15 Z768 15),(R Z6174 u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2348,Z6984,Z2348,Z2348⟩,⟨Z3460,(R Z7845 u122 122),Z3460,Z3460⟩,(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120)⟩,⟨⟨Z1452,Z6514,Z1452,Z1452⟩,⟨(R u49 Z2596 49),Z7150,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3686,(R (R Z5145 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5460 u87 87) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6580,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2712 49),(R Z7198 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3763⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z5819 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1846,(R (R Z6731 u68 68) u82 82),Z1846,Z1846⟩,⟨Z3079,(R (R Z7359 u83 83) u116 116),Z3079,Z3079⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z676,(R Z6038 u83 83),Z676,Z676⟩,⟨Z2210,(R Z6874 u68 68),Z2210,Z2210⟩,⟨(R u63 Z3269 63),Z7728,(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R (R Z4665 u42 42) u106 106) u124 124)⟩,⟨⟨Z1037,(R (R Z6224 u82 82) u116 116),Z1037,Z1037⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7029,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3540,(R (R (R Z4989 u76 76) u91 91) u124 124)⟩⟩,⟨⟨⟨Z113,(R (R (R Z5633 u42 42) u91 91) u106 106),Z113,Z113⟩,⟨(R Z1630 u24 24),Z6623,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7243 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3820⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5850 u42 42) u106 106) u120 120) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R (R Z6751 u68 68) u82 82),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z3151 127),(R Z7422 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4149⟩,⟨⟨Z722,Z6095,Z722,Z722⟩,⟨Z2248,Z6897,Z2248,Z2248⟩,⟨Z3328,(R Z7760 u116 116),Z3328,Z3328⟩,(R (R (R (R Z4744 u42 42) u72 72) u76 76) u106 106)⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R Z6272 u83 83),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u49 Z2514 49),(R (R Z7050 u82 82) u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3603,(R Z5020 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z5691 u42 42) u106 106) u124 124),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u42 42),(R Z6680 u116 116),(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R (R Z1737 u2 2) u38 38) u42 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7262 u82 82) u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3863⟩,⟨⟨(R u15 Z519 15),Z5922,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1989,(R (R Z6792 u68 68) u122 122),Z1989,Z1989⟩,⟨Z3191,Z7595,Z3191,Z3191⟩,(R (R (R Z4444 u42 42) u91 91) u106 106)⟩,⟨⟨(R u79 Z752 79),Z6146,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2300,(R Z6930 u83 83),Z2300,Z2300⟩,⟨Z3397,Z7808,Z3397,Z3397⟩,(R Z4848 u72 72)⟩,⟨⟨(R Z1287 u91 91),Z6410,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u49 Z2544 49),Z7124,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3642,(R (R Z5056 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R Z5747 u96 96) u120 120),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1814,(R Z6704 u116 116),Z1814,Z1814⟩,⟨Z2966,(R (R Z7289 u82 82) u122 122),Z2966,Z2966⟩,(R Z3931 u96 96)⟩,⟨⟨(R u15 Z620 15),(R Z6000 u68 68),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z2104 u42 42),(R Z6843 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3249 127),(R Z7694 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4546 u96 96) u124 124)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6190 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2364,(R Z6991 u122 122),Z2364,Z2364⟩,⟨Z3467,(R Z7849 u116 116),Z3467,Z3467⟩,(R (R Z4902 u72 72) u120 120)⟩,⟨⟨Z1470,Z6540,Z1470,Z1470⟩,⟨(R u49 Z2610 49),(R Z7169 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3703,(R Z5155 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R (R Z5481 u42 42) u87 87) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1536,Z6596,Z1536,Z1536⟩,⟨(R u49 Z2719 49),(R Z7217 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3769⟩,⟨⟨(R u1 Z411 1),Z5828,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1871,(R Z6737 u68 68),Z1871,Z1871⟩,⟨(R Z3094 u28 28),(R Z7366 u83 83),(R Z3094 u28 28),(R Z3094 u28 28)⟩,(R Z4092 u76 76)⟩,⟨⟨Z685,Z6063,Z685,Z685⟩,⟨Z2219,(R (R Z6878 u68 68) u116 116),Z2219,Z2219⟩,⟨(R u63 Z3273 63),(R Z7732 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4704 u124 124)⟩,⟨⟨(R Z1048 u22 22),(R Z6228 u82 82),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2454,(R Z7033 u122 122),Z2454,Z2454⟩,Z3557,(R (R Z5000 u76 76) u124 124)⟩⟩,⟨⟨⟨Z146,(R (R Z5647 u91 91) u120 120),Z146,Z146⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6628 u122 122),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7247 u82 82) u122 122),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3830⟩,⟨⟨(R u65 Z452 65),(R Z5855 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 Z1959 102),(R (R Z6756 u68 68) u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z3162 127),Z7449,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4174⟩,⟨⟨(R u15 Z739 15),(R Z6102 u82 82),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2259,(R Z6904 u82 82),Z2259,Z2259⟩,⟨Z3353,Z7764,Z3353,Z3353⟩,(R Z4758 u72 72)⟩,⟨⟨(R Z1151 u24 24),(R Z6286 u83 83),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u49 Z2524 49),(R Z7058 u83 83),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615,(R (R (R Z5037 u42 42) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5707 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1765,(R Z6686 u122 122),Z1765,Z1765⟩,⟨(R u49 Z2917 49),(R Z7268 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3873⟩,⟨⟨(R u15 Z531 15),Z5935,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 Z2004 104),(R Z6816 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3197,Z7623,Z3197,Z3197⟩,(R Z4470 u96 96)⟩,⟨⟨(R u15 Z760 15),Z6156,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2318,Z6961,Z2318,Z2318⟩,⟨Z3418,Z7813,Z3418,Z3418⟩,(R (R (R Z4856 u72 72) u96 96) u120 120)⟩,⟨⟨(R u92 (R u90 Z1326 90) 92),Z6433,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u49 Z2548 49),Z7133,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3661,Z5128⟩⟩,⟨⟨⟨(R u15 Z308 15),(R (R Z5752 u96 96) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1820,(R Z6711 u122 122),Z1820,Z1820⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z7297 u83 83),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3971⟩,⟨⟨(R u15 Z632 15),(R Z6014 u68 68),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z2125,(R (R Z6847 u68 68) u122 122),Z2125,Z2125⟩,⟨(R u127 Z3253 127),Z7701,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4583 u124 124)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6196 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z2376 102),(R Z6998 u116 116),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3493,(R (R Z4910 u76 76) u96 96)⟩,⟨⟨Z1494,Z6554,Z1494,Z1494⟩,⟨Z2652,(R (R Z7178 u82 82) u83 83),Z2652,Z2652⟩,Z3741,(R (R Z5172 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19430 ok19430)
