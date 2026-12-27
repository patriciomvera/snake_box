import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s24771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 12953329817) (lf 1080947480969052184) (lf 12953329817) (lf 12953329817)) (node (lf 57730333745161) (lf 115461539381284) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194343) (lf 129749620555812) (lf 16175194343) (lf 16175194343))) (node (node (lf 84122371432583) (lf 100066497314844) (lf 84122371432583) (lf 84122371432583)) (node (lf 11745419407) (lf 1080959575597105180) (lf 11745419407) (lf 11745419407)) (node (lf 1728595) (lf 6936642379230459625480) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 882808888037507132) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971784712) (lf 1008913531129298998) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424633159703) (lf 1080959576402952238) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191345281055680184474) (lf 9002776796880513089548) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457297) (lf 15838576744) (lf 3457297) (lf 3457297))) (node (node (lf 720660063086346376) (lf 117660831416406) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12886450356) (lf 1008911877969543232) (lf 12886450356) (lf 12886450356)) (node (lf 7852630117) (lf 846758099712180244) (lf 7852630117) (lf 7852630117)) (lf 3375433))) (node (node (node (lf 1204363) (lf 107212047613968) (lf 1204363) (lf 1204363)) (node (lf 30239724199943) (lf 7084369463003828371480) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416455883) (lf 891817741525762098) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248952557) (lf 7231970447087142141994) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403029131) (lf 10939760668) (lf 10403029131) (lf 10403029131)) (node (lf 1466419) (lf 918836583665713180) (lf 1466419) (lf 1466419)) (node (lf 16443482309) (lf 97865662087176) (lf 16443482309) (lf 16443482309)) (node (lf 1007679) (lf 9002956967253887303740) (lf 1007679) (lf 1007679))) (node (node (lf 10403094675) (lf 1080971125435793466) (lf 10403094675) (lf 10403094675)) (node (lf 532533) (lf 7896107282434980642868) (lf 532533) (lf 532533)) (node (lf 15101305051) (lf 9002857861673805905932) (lf 15101305051) (lf 15101305051)) (lf 3473695)) (node (node (lf 12550627467) (lf 7379382255796850196496) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 1008916276016054344) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 846770192460890148) (lf 16040911047) (lf 16040911047)) (lf 3227987))) (node (node (node (lf 4630814725) (lf 981874338628845584) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 7527172385566955733016) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551710733) (lf 945864786217418822) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846315731) (lf 134151828045866) (lf 16846315731) (lf 16846315731))) (node (node (lf 5167620109) (lf 981880387217866798) (lf 5167620109) (lf 5167620109)) (node (lf 4094074931) (lf 963882476215304220) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215052822) (lf 129751499767816) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8658067569) (lf 120959433146436) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182836929063844724740) (lf 107215269625920) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138001260109995) (lf 1008905280899776564) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 9396092940) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359023)) (node (node (lf 85837127663781805736230924) (lf 8855220860888101011472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490495621) (lf 860285394489851912) (lf 13490495621) (lf 13490495621)) (node (lf 16040943787) (lf 1098976173398310948) (lf 16040943787) (lf 16040943787)) (lf 3440993))) (node (node (node (lf 11208302727) (lf 900827138058944536) (lf 11208302727) (lf 11208302727)) (node (lf 4093943821) (lf 8855401009271242670104) (lf 4093943821) (lf 4093943821)) (node (lf 130306960629901) (lf 129755190755432) (lf 130306960629901) (lf 130306960629901)) (node (lf 16577781943) (lf 7748524321546269409330) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301985295) (lf 1008905283517022260) (lf 5301985295) (lf 5301985295)) (node (lf 103915996995733) (lf 837765196524503086) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288921) (lf 945832893064970252) (lf 6510288921) (lf 6510288921)) (node (lf 3227907) (lf 108858631192646) (lf 3227907) (lf 3227907))) (node (node (lf 12282175639) (lf 1008918479804039244) (lf 12282175639) (lf 12282175639)) (node (lf 4362575925) (lf 864793391358541882) (lf 4362575925) (lf 4362575925)) (node (lf 1876163) (lf 81370840072212) (lf 1876163) (lf 1876163)) (lf 3350935)) (node (node (lf 1564827) (lf 7527172381168909221904) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 909832137485139980) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057873101) (lf 108858631045156) (lf 132507057873101) (lf 132507057873101)) (lf 3441009)))) (node (node (node (node (lf 548869) (lf 3539325) (lf 548869) (lf 548869)) (node (lf 15101075617) (lf 7527055291976643887128) (lf 15101075617) (lf 15101075617)) (node (lf 13490503876) (lf 129755190755364) (lf 13490503876) (lf 13490503876)) (node (lf 16040911055) (lf 1099008059235991588) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731907717) (lf 105564055535644) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971407) (lf 900818886352863260) (lf 131403384971407) (lf 131403384971407)) (node (lf 12470512453668770955282) (lf 765686706262540296) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846119099) (lf 108864268189756) (lf 16846119099) (lf 16846119099))) (node (node (lf 88520417976457) (lf 107214598537270) (lf 88520417976457) (lf 88520417976457)) (node (lf 135801968320663) (lf 819754096549871668) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 801717705391882252) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 129749620686936) (lf 3178773) (lf 3178773))) (node (node (lf 87971199107208) (lf 119857707188314) (lf 87971199107208) (lf 87971199107208)) (node (lf 516151) (lf 918844283468480584) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 129752305074196) (lf 7852564517) (lf 7852564517)) (lf 3244363))) (node (node (node (lf 1597587) (lf 819744752043212816) (lf 1597587) (lf 1597587)) (node (lf 10847144912192639614982) (lf 8264961083723387158552) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416439435) (lf 105015306682418) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679251) (lf 8117414162626811232298) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 819750800632234030) (lf 13624270987) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 918839882200645660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184259268) (lf 846751503716155400) (lf 134155184259268) (lf 134155184259268)) (node (lf 2105591) (lf 1098981670956761148) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 918839888039215168) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 900818889842688052) (lf 1531963) (lf 1531963)) (node (lf 123160135155916) (lf 8117450174931155845132) (lf 123160135155916) (lf 123160135155916)) (lf 3195173)) (node (node (lf 51129237069845) (lf 8043465042451602014224) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630403) (lf 981896877275037772) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 93464394285092) (lf 15503777959) (lf 15503777959)) (lf 3359063))) (node (node (node (lf 10000375941) (lf 1080971122617221136) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022219) (lf 8265042148516679974936) (lf 129205167022219) (lf 129205167022219)) (node (lf 59929625468941) (lf 111063493050442) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727329415221) (lf 103366038880306) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 79174300680324) (lf 1080959579020197934) (lf 79174300680324) (lf 79174300680324)) (node (lf 33538661834789) (lf 112158508154908) (lf 33538661834789) (lf 33538661834789)) (node (lf 999917328870719638) (lf 6272559594774731063308) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056865) (lf 945863679793578052) (lf 1056865) (lf 1056865))) (node (node (lf 10268876947) (lf 927851487487967304) (lf 10268876947) (lf 10268876947)) (node (lf 9224227824150619963546) (lf 7600923349557583544374) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564941984) (lf 990868890010189836) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522863)) (node (node (lf 516129) (lf 7379508356586416799760) (lf 516129) (lf 516129)) (node (lf 1630279) (lf 12818907144) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 990895278289027108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539297))) (node (node (node (lf 11208417415) (lf 963859940656201752) (lf 11208417415) (lf 11208417415)) (node (lf 1351139264657915916) (lf 981868289972715544) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1062970472097464460) (lf 630578717038575624) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974953) (lf 11946229810) (lf 974953) (lf 974953))) (node (node (lf 11745222795) (lf 98966986260532) (lf 11745222795) (lf 11745222795)) (node (lf 103366241173652) (lf 7896107279136445759534) (lf 103366241173652) (lf 103366241173652)) (node (lf 67626206978123) (lf 1062926485121433612) (lf 67626206978123) (lf 67626206978123)) (node (lf 3318163) (lf 129755928952906) (lf 3318163) (lf 3318163))) (node (node (lf 12282159239) (lf 112163273277516) (lf 12282159239) (lf 12282159239)) (node (lf 8389140541) (lf 7527172407557188288576) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 765693306419363860) (lf 1892547) (lf 1892547)) (lf 3506497)) (node (node (lf 1318945) (lf 900799098633388048) (lf 1318945) (lf 1318945)) (node (lf 8486466154191170060422) (lf 105013292859412) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080994218402152652) (lf 111056580591652) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539313)))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 783709906368053272) (lf 319523) (lf 319523)) (node (lf 13490503816) (lf 891817740988891178) (lf 13490503816) (lf 13490503816)) (node (lf 1974385) (lf 8117414160427787976742) (lf 1974385) (lf 1974385))) (node (node (lf 110511187435657) (lf 113260637044764) (lf 110511187435657) (lf 110511187435657)) (node (lf 1974447) (lf 1008905279020367900) (lf 1974447) (lf 1974447)) (node (lf 14698569875) (lf 9127100424) (lf 14698569875) (lf 14698569875)) (node (lf 114852675792889672658419772) (lf 8707773033276978577468) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720655664502898824) (lf 918841538850160698) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107989974220062870) (lf 7527136372163099492404) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605901) (lf 7231970430594467725324) (lf 68725718605901) (lf 68725718605901)) (lf 3424537)) (node (node (lf 3959660571) (lf 123156242071648) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 8043744296414825070664) (lf 1564855) (lf 1564855)) (node (lf 16443547845) (lf 1062930883168501780) (lf 16443547845) (lf 16443547845)) (lf 3391821))) (node (node (node (lf 1409359877) (lf 878307490117713936) (lf 1409359877) (lf 1409359877)) (node (lf 12282290311) (lf 837753101896597528) (lf 12282290311) (lf 12282290311)) (node (lf 8634058123378647646346) (lf 891817742196850748) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7718199347) (lf 882798991359115306) (lf 7718199347) (lf 7718199347))) (node (node (lf 7453250302387237781643) (lf 864786796906020910) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816485367955) (lf 918844280247222300) (lf 102816485367955) (lf 102816485367955)) (node (lf 1098999269451923604) (lf 882780299661443080) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 2056431) (lf 1098981670956892220) (lf 2056431) (lf 2056431))) (node (node (lf 7748434236364146507923) (lf 963877535526600768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178124558541550600218) (lf 918833288352202804) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 108861046964236) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 51129237020685) (lf 783705503086903312) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940561512800755778) (lf 1008923972597448790) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282160193960349040712) (lf 882803388063301668) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3359067))) (node (node (node (lf 1105927) (lf 107212584484888) (lf 1105927) (lf 1105927)) (node (lf 1053944578863022218) (lf 7896125281440327368728) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130305886871749) (lf 778328) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547829) (lf 9002857882564526833714) (lf 16443547829) (lf 16443547829))) (node (node (lf 112159649513604) (lf 837768497676632116) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987412501) (lf 123153624596508) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 666609717644263436) (lf 53332287348809) (lf 53332287348809)) (node (lf 8657838145) (lf 1098986069003272260) (lf 8657838145) (lf 8657838145))) (node (node (lf 12147957909) (lf 1080973869248479267) (lf 12147957909) (lf 12147957909)) (node (lf 4362575931) (lf 7527172402059630149686) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 1062926485121990668) (lf 942181) (lf 942181)) (lf 3326259)) (node (node (lf 778255) (lf 8264952072126085890064) (lf 778255) (lf 778255)) (node (lf 118211393167559) (lf 105012488110088) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501035) (lf 891820483057057828) (lf 8389501035) (lf 8389501035)) (lf 3342691))) (node (node (node (lf 13745036271623) (lf 1008913529116033048) (lf 13745036271623) (lf 13745036271623)) (node (lf 61026049810471) (lf 810743593928343580) (lf 61026049810471) (lf 61026049810471)) (node (lf 12322920488879339945998) (lf 7305541231908302716936) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 958553) (lf 1062947375842787378) (lf 958553) (lf 958553))) (node (node (lf 13892968591) (lf 864791194952532022) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675319574676) (lf 900815591307804718) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 121510733439179) (lf 8707610877302113878028) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178761) (lf 14093582418) (lf 3178761) (lf 3178761))) (node (node (lf 1253401) (lf 1008919579315667022) (lf 1253401) (lf 1253401)) (node (lf 68723570810909) (lf 8265042170506912530496) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925283) (lf 97866467393556) (lf 1925283) (lf 1925283)) (lf 3195205)) (node (node (lf 6509830173) (lf 819738698689249304) (lf 6509830173) (lf 6509830173)) (node (lf 57729259987013) (lf 105015977410596) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 852004) (lf 1957999) (lf 1957999)) (lf 3342709)))) (node (node (node (node (lf 1138823) (lf 131952334995523) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 7600869289869380583448) (lf 1400995) (lf 1400995)) (node (lf 50033081278475) (lf 105014769811498) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657395039200723052) (lf 120957419880486) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1138699) (lf 123156241842204) (lf 1138699) (lf 1138699)) (node (lf 1974465) (lf 900819985864507420) (lf 1974465) (lf 1974465)) (node (lf 14832787605) (lf 1098953083654012936) (lf 14832787605) (lf 14832787605)) (node (lf 114852675792886373586534460) (lf 12617318460) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3422773267) (lf 981891933633462330) (lf 3422773267) (lf 3422773267)) (node (lf 4362526745) (lf 8855301945472603127860) (lf 4362526745) (lf 4362526745)) (node (lf 53332555702301) (lf 846753701665669132) (lf 53332555702301) (lf 53332555702301)) (lf 3490077)) (node (node (lf 3959644171) (lf 684626310076760080) (lf 3959644171) (lf 3959644171)) (node (lf 12953559201) (lf 8265123239698251857992) (lf 12953559201) (lf 12953559201)) (node (lf 7047274535) (lf 91265370996772) (lf 7047274535) (lf 7047274535)) (lf 3457359))) (node (node (node (lf 2483134469) (lf 918841536031588368) (lf 2483134469) (lf 2483134469)) (node (lf 1360008) (lf 7896071238244798824472) (lf 1360008) (lf 1360008)) (node (lf 59928551710789) (lf 107764958167108) (lf 59928551710789) (lf 59928551710789)) (node (lf 16443662547) (lf 11409227818) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944059559941) (lf 918841538044854318) (lf 15944059559941) (lf 15944059559941)) (node (lf 8929043885775664726162) (lf 1008916274136809500) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587159) (lf 8707754990291166740488) (lf 48934106587159) (lf 48934106587159)) (node (lf 1958111) (lf 8707755023276515573828) (lf 1958111) (lf 1958111))) (node (node (lf 29139004497941) (lf 1008913531800387648) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 8265123228703135580212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 111060070252556) (lf 1827023) (lf 1827023)) (lf 3162411)) (node (node (lf 85837127537679366701088780) (lf 918813493921284112) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940561512599404548) (lf 860264503768612872) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040960235) (lf 945853783786012708) (lf 16040960235) (lf 16040960235)) (lf 3277149))) (node (node (node (lf 2617434119) (lf 878301993096364056) (lf 2617434119) (lf 2617434119)) (node (lf 7315218469) (lf 918817895189413912) (lf 7315218469) (lf 7315218469)) (node (lf 130305886871693) (lf 1826920) (lf 130305886871693) (lf 130305886871693)) (node (lf 974903) (lf 7748515314347014651954) (lf 974903) (lf 974903))) (node (node (lf 1140973575) (lf 927848737702264884) (lf 1140973575) (lf 1140973575)) (node (lf 7852171301) (lf 810743598760230958) (lf 7852171301) (lf 7852171301)) (node (lf 48934106505241) (lf 846753699786424332) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303352131776) (lf 13288276038) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 3691192343) (lf 927853684363739212) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 7896125297933001785398) (lf 68723570860085) (lf 68723570860085)) (node (lf 106994141370981130044981282) (lf 801722100888141844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 1319055) (lf 7379517363785671557136) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 105012755988492) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584194637) (lf 107759119400996) (lf 7584194637) (lf 7584194637)) (lf 3178861))) (node (node (node (lf 9740205138888510980100) (lf 95668450738204) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11142328850567594819598) (lf 900815587817930780) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 630578721601978376) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615707) (lf 107764756545596) (lf 8389615707) (lf 8389615707))) (node (node (lf 10035172900632860393480) (lf 963870386754863158) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3691405335) (lf 963865986091106350) (lf 3691405335) (lf 3691405335)) (node (lf 121510733373595) (lf 93467883945996) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 15838576728) (lf 3178765) (lf 3178765))) (node (node (lf 5972893705) (lf 981902379597906006) (lf 5972893705) (lf 5972893705)) (node (lf 105565801365684) (lf 8043699256020504772672) (lf 105565801365684) (lf 105565801365684)) (node (lf 7315726437) (lf 8707664924895688933396) (lf 7315726437) (lf 7315726437)) (lf 3162439)) (node (node (lf 4362346513) (lf 918817891967795224) (lf 4362346513) (lf 4362346513)) (node (lf 57729259986953) (lf 111063492804644) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584210991) (lf 115455700910116) (lf 7584210991) (lf 7584210991)) (lf 3187075))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 90117) (lf 90117)) (node (lf 15100813465) (lf 83571205439512) (lf 15100813465) (lf 15100813465)) (node (lf 12101532535098123534344) (lf 12818513956) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16175194319) (lf 134148203937828) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731907719) (lf 107214597963804) (lf 9731907719) (lf 9731907719)) (node (lf 16040452263) (lf 95665833492508) (lf 16040452263) (lf 16040452263)) (node (lf 63227757748243) (lf 7231790284410349322248) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315707) (lf 8707746011679214305340) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971768328) (lf 1080963977066709046) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 7084369478396991160372) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 6936777489418304241676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490065) (lf 16375513192) (lf 3490065) (lf 3490065))) (node (node (lf 720660063086346376) (lf 1008926174237950042) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564735) (lf 7896125307828606435400) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 9932832788) (lf 7315693637) (lf 7315693637)) (lf 3424585))) (node (node (node (lf 1335435) (lf 783715955024183312) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 7379517368183718068248) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 12819251250) (lf 129206509478091) (lf 129206509478091)) (node (lf 140753663541484) (lf 7453331375972059414570) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11476770955) (lf 13087244316) (lf 11476770955) (lf 11476770955)) (node (lf 32439150206995) (lf 1008908577555300380) (lf 32439150206995) (lf 32439150206995)) (node (lf 14832672917) (lf 7231970428395444469768) (lf 14832672917) (lf 14832672917)) (node (lf 974959) (lf 990895278289256508) (lf 974959) (lf 974959))) (node (node (lf 12013707411) (lf 102265521143866) (lf 12013707411) (lf 12013707411)) (node (lf 434201) (lf 8043681235024925491252) (lf 434201) (lf 434201)) (node (lf 123709890977997) (lf 7305793435686459179020) (lf 123709890977997) (lf 123709890977997)) (lf 3490079)) (node (node (lf 14698111115) (lf 7526956208386795044880) (lf 14698111115) (lf 14698111115)) (node (lf 614467) (lf 1080973870054113352) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 882798990016725028) (lf 16040911015) (lf 16040911015)) (lf 3277139))) (node (node (node (lf 9463472261) (lf 1008895936393117712) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 7600959361861928157208) (lf 102816082649227) (lf 102816082649227)) (node (lf 59929625468997) (lf 108864469794886) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315699) (lf 9002956957358282653738) (lf 16846315699) (lf 16846315699))) (node (node (lf 81000833945388945089052676) (lf 981891932828155950) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187621) (lf 981896874993221660) (lf 3557187621) (lf 3557187621)) (node (lf 135804116164807) (lf 74773770731528) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658067553) (lf 13154189380) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182836931262867980292) (lf 918844286085726280) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010609527555859234970) (lf 1080962874937835572) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12987084341976450662432) (lf 129751768203276) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3408175)) (node (node (lf 270363) (lf 783705508321542160) (lf 270363) (lf 270363)) (node (lf 15369609413) (lf 882810539452432392) (lf 15369609413) (lf 15369609413)) (node (lf 16846250187) (lf 882808885621522468) (lf 16846250187) (lf 16846250187)) (lf 3473761))) (node (node (node (lf 13355786375) (lf 918823944382414872) (lf 13355786375) (lf 13355786375)) (node (lf 7315365925) (lf 963853891463200792) (lf 7315365925) (lf 7315365925)) (node (lf 1062970472097464516) (lf 134153237332072) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577650871) (lf 9002902918560800620594) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956875) (lf 1008913530995081268) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460787) (lf 7379562416274619760686) (lf 134702859460787) (lf 134702859460787)) (node (lf 5973286937) (lf 76971719819276) (lf 5973286937) (lf 5973286937)) (node (lf 3252619) (lf 1062958370959065158) (lf 3252619) (lf 3252619))) (node (node (lf 14429659287) (lf 1080976071694614604) (lf 14429659287) (lf 14429659287)) (node (lf 35738221977629) (lf 8855337977568157040698) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876131) (lf 1062930883167944724) (lf 1876131) (lf 1876131)) (lf 3375425)) (node (node (lf 1237135) (lf 7896107262643771342864) (lf 1237135) (lf 1237135)) (node (lf 8486466157489772093634) (lf 12818939916) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132507057823949) (lf 1062958370958917668) (lf 132507057823949) (lf 132507057823949)) (lf 3457393)))) (node (node (node (node (lf 155655) (lf 3359103) (lf 155655) (lf 155655)) (node (lf 1008911880453030032) (lf 7895990173451506008088) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 110514207752328) (lf 134153237332004) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040911023) (lf 6567806593440074252326) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268778629) (lf 107215269134364) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959233624260750) (lf 918833285130780700) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698602707) (lf 846751500763168776) (lf 14698602707) (lf 14698602707)) (node (lf 1130536563082215610) (lf 9002902924058358759484) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 9731940489) (lf 864793393975787578) (lf 9731940489) (lf 9731940489)) (node (lf 855784546461073558) (lf 7379535397975390371892) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555817037) (lf 801717706465624076) (lf 53332555817037) (lf 53332555817037)) (node (lf 3277077) (lf 1099008059235991656) (lf 3277077) (lf 3277077))) (node (node (lf 87971199090824) (lf 119859854671962) (lf 87971199090824) (lf 87971199090824)) (node (lf 516143) (lf 8265069196502723313736) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 134150351650836) (lf 6778560549) (lf 6778560549)) (lf 3260747))) (node (node (node (lf 7158066364012550996100) (lf 878301992559493136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 8855256894083166552088) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461643) (lf 1062954527366152242) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679219) (lf 846770195413827626) (lf 7852679219) (lf 7852679219))) (node (node (lf 11476885643) (lf 878301994572759086) (lf 11476885643) (lf 11476885643)) (node (lf 102816619602099) (lf 981890277923356700) (lf 102816619602099) (lf 102816619602099)) (node (lf 120960373522580) (lf 8707709954294892953608) (lf 120960373522580) (lf 120960373522580)) (node (lf 2105583) (lf 990895279094595644) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 918841539252813888) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 8043699249423435006004) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 882782499758440460) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 51129237069837) (lf 8264825971336519286800) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663171) (lf 1008918475039309900) (lf 1663171) (lf 1663171)) (node (lf 1108016365720617126) (lf 93465468026916) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 89619862355984) (lf 13221601413) (lf 13221601413)) (node (lf 837765199679471754) (lf 8855337958876459368472) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285601153036) (lf 1062960575552520266) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8389566517) (lf 846774592386596914) (lf 8389566517) (lf 8389566517))) (node (node (lf 918813498284261508) (lf 1080971124630487086) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538661834773) (lf 1008923970718318620) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 6567707499954620760076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056833) (lf 990899676335767620) (lf 1056833) (lf 1056833))) (node (node (lf 12147925139) (lf 963880284506996808) (lf 12147925139) (lf 12147925139)) (node (lf 9224227823600260169882) (lf 8265006136212335362102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1153045214564941984) (lf 76972793987084) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162419)) (node (node (lf 221199) (lf 7527082309176361648144) (lf 221199) (lf 221199)) (node (lf 47834058006599) (lf 945860934235734024) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 103361072824356) (lf 1941613) (lf 1941613)) (lf 3162467))) (node (node (node (lf 13355901063) (lf 963877532842246168) (lf 13355901063) (lf 13355901063)) (node (lf 1351139265865924620) (lf 8855446045267516456984) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 8707854107422429315212) (lf 6272523563778688778248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8658002025) (lf 134152364916786) (lf 8658002025) (lf 8658002025))) (node (node (lf 13892706443) (lf 98964368547892) (lf 13892706443) (lf 13892706443)) (node (lf 134153036538034) (lf 8043681231726390607918) (lf 134153036538034) (lf 134153036538034)) (node (lf 51133398212635) (lf 1098955282677268492) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326211) (lf 990902974870650954) (lf 3326211) (lf 3326211))) (node (node (lf 14429642887) (lf 963883583041880142) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 7600959383852160712768) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892515) (lf 8707628896098669903892) (lf 1892515) (lf 1892515)) (lf 3522881)) (node (node (lf 2214830105) (lf 8265105194513416765456) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 12819005460) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957302051020) (lf 14093533220) (lf 131957302051020) (lf 131957302051020)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (node (lf 352291) (lf 6715425574329711493144) (lf 352291) (lf 352291)) (node (lf 13490487432) (lf 909832139498405930) (lf 13490487432) (lf 13490487432)) (node (lf 62129856946281) (lf 8707709970787567370278) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490069641) (lf 117660831105052) (lf 13490069641) (lf 13490069641)) (node (lf 12953444497) (lf 1080962874132037660) (lf 12953444497) (lf 12953444497)) (node (lf 8929206034056095482002) (lf 74772696563720) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 114852675792889672658288700) (lf 9002920938456868274236) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1204243) (lf 927843788759089210) (lf 1204243) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7600923348458071916596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 7305757406889440149516) (lf 51133398229021) (lf 51133398229021)) (lf 3375389)) (node (node (lf 6107144219) (lf 123158389555296) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 8265105225299742343240) (lf 1564847) (lf 1564847)) (node (lf 134156258156740) (lf 765703198936973348) (lf 134156258156740) (lf 134156258156740)) (lf 3457357))) (node (node (node (lf 2483101701) (lf 900809545336029200) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 7379562404179991855128) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 1062954528037240892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 111830139851395719213236274) (lf 8707746001783609655338) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1155085) (lf 878307492130979886) (lf 1155085) (lf 1155085)) (node (lf 102816619585683) (lf 927851479636181020) (lf 102816619585683) (lf 102816619585683)) (node (lf 134155184144532) (lf 8707745983091911983112) (lf 134155184144532) (lf 134155184144532)) (node (lf 2056383) (lf 9003074060844199149628) (lf 2056383) (lf 2056383))) (node (node (lf 1220629) (lf 981890282822516800) (lf 1220629) (lf 1220629)) (node (lf 103916399648939) (lf 927840487606960180) (lf 103916399648939) (lf 103916399648939)) (node (lf 1843423) (lf 7748524300655548481548) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 51131384569877) (lf 810727101253779472) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953832472922519257092) (lf 1008926171620704346) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315742795) (lf 891810587452260388) (lf 7315742795) (lf 7315742795)) (lf 3391835))) (node (node (node (lf 1006706695) (lf 783715955561054232) (lf 1006706695) (lf 1006706695)) (node (lf 8633913991695749628042) (lf 8043699234030272217112) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 1826904) (lf 112713566560397) (lf 112713566560397)) (node (lf 134706416615604) (lf 7305793456577180106802) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 112159850864772) (lf 900818886352863267) (lf 112159850864772) (lf 112159850864772)) (node (lf 4094074917) (lf 7084360467899201519662) (lf 4094074917) (lf 4094074917)) (node (lf 6510288983) (lf 8707529812508821061644) (lf 6510288983) (lf 6510288983)) (node (lf 17248952545) (lf 1062957271447568452) (lf 17248952545) (lf 17248952545))) (node (node (lf 12147925125) (lf 1080973872671359048) (lf 12147925125) (lf 12147925125)) (node (lf 35738222026781) (lf 7600959378354602573878) (lf 35738222026781) (lf 35738222026781)) (node (lf 942183) (lf 1098955282677825548) (lf 942183) (lf 942183)) (lf 3277113)) (node (node (lf 86441664369572614215221262) (lf 8855247882485865283600) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127007486189767) (lf 1062954524547579912) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584194661) (lf 13153894436) (lf 7584194661) (lf 7584194661)) (lf 3178857))) (node (node (node (lf 40133315338245) (lf 1080971123154092056) (lf 40133315338245) (lf 40133315338245)) (node (lf 11142112669538808283150) (lf 819750793317302300) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12322920488879339913230) (lf 76974940848136) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 860249) (lf 1062947375842918450) (lf 860249) (lf 860249))) (node (node (lf 7600842263877932630150) (lf 878307492667850806) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134153036538004) (lf 8265060175009817395246) (lf 134153036538004) (lf 134153036538004)) (node (lf 138003542139091) (lf 6936741460621285212172) (lf 138003542139091) (lf 138003542139091)) (node (lf 3211529) (lf 120960372670546) (lf 3211529) (lf 3211529))) (node (node (lf 13745439023113) (lf 1080977171206242382) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 8855337980866691924032) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 7748434233061047418900) (lf 1990851) (lf 1990851)) (lf 3260741)) (node (node (lf 2214797329) (lf 837753097467166744) (lf 2214797329) (lf 2214797329)) (node (lf 40136939708425) (lf 107764957872164) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 15838576676) (lf 7584211051) (lf 7584211051)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 734170311808974864) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 8043591147639215128600) (lf 1466531) (lf 1466531)) (node (lf 99740291179273090748661770) (lf 1098983323848310826) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 1062940778773020710) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5033271307) (lf 123158389325852) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 918834384642424860) (lf 1974417) (lf 1974417)) (node (lf 16443400389) (lf 6936741458422261956616) (lf 16443400389) (lf 16443400389)) (node (lf 1056891) (lf 129754989428796) (lf 1056891) (lf 1056891))) (node (node (lf 5570453523) (lf 1008908582051905594) (lf 5570453523) (lf 5570453523)) (node (lf 532535) (lf 864790092823658548) (lf 532535) (lf 532535)) (node (lf 68725987057693) (lf 8117414146134136815628) (lf 68725987057693) (lf 68725987057693)) (lf 3522845)) (node (node (lf 6107389979) (lf 6641512492847125954576) (lf 6107389979) (lf 6107389979)) (node (lf 17248559293) (lf 8855419050058031251528) (lf 17248559293) (lf 17248559293)) (node (lf 7986798663) (lf 91266444738596) (lf 7986798663) (lf 7986798663)) (lf 3490127))) (node (node (node (lf 4630618117) (lf 927831143100301328) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1062957277017636932) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662515) (lf 120957688315946) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946296333) (lf 927837191689322542) (lf 1946296333) (lf 1946296333)) (node (lf 8929061900174174208146) (lf 1080973869248479260) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254343) (lf 9127526408) (lf 65426915254343) (lf 65426915254343)) (node (lf 1958079) (lf 111063828348996) (lf 1958079) (lf 1958079))) (node (node (lf 29139004465157) (lf 1080969474624847936) (lf 29139004465157) (lf 29139004465157)) (node (lf 138001394393259) (lf 8855419039062914973748) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843297) (lf 909804096448970764) (lf 1843297) (lf 1843297)) (lf 3326251)) (node (node (lf 85837127663781805736280084) (lf 6641611572038928285712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13758963909) (lf 860268901815189512) (lf 13758963909) (lf 13758963909)) (node (lf 16846266603) (lf 97862440861732) (lf 16846266603) (lf 16846266603)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 878304192119652376) (lf 4765048839) (lf 4765048839)) (node (lf 4093992973) (lf 8855364980474223640600) (lf 4093992973) (lf 4093992973)) (node (lf 130306960629957) (lf 15839256684) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880279) (lf 882803389405626418) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154255887) (lf 963877534721294388) (lf 3154255887) (lf 3154255887)) (node (lf 7852171285) (lf 8264961095818015064110) (lf 7852171285) (lf 7852171285)) (node (lf 5973401625) (lf 882782497342259212) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 120959567364166) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 927853686511222860) (lf 5838675991) (lf 5838675991)) (node (lf 4094124061) (lf 8265105215404137693238) (lf 4094124061) (lf 4094124061)) (node (lf 1892581) (lf 882786895388770324) (lf 1892581) (lf 1892581)) (lf 3473723)) (node (node (lf 1564833) (lf 7379562399781945344016) (lf 1564833) (lf 1564833)) (node (lf 127008023109831) (lf 860280996711710732) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389501029) (lf 1062957271447273508) (lf 8389501029) (lf 8389501029)) (lf 3285391))) (node (node (node (lf 9740205143286557491204) (lf 107214061027356) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452199) (lf 918829986595848220) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998050958) (lf 8707493781512778776584) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8389615675) (lf 7748515319844572790844) (lf 8389615675) (lf 8389615675))) (node (node (lf 10035172900632860393480) (lf 963877534855512118) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 3691307031) (lf 8265123225404600696878) (lf 3691307031) (lf 3691307031)) (node (lf 138003407855819) (lf 7748398199865981878284) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195149) (lf 16375513176) (lf 3195149) (lf 3195149))) (node (node (lf 84628054144109948558278664) (lf 1008923975214694486) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 105565801365684) (lf 8265060184905422045248) (lf 105565801365684) (lf 105565801365684)) (node (lf 7852597349) (lf 7305757411287486660628) (lf 7852597349) (lf 7852597349)) (lf 3211591)) (node (node (lf 6509830161) (lf 963853888912588824) (lf 6509830161) (lf 6509830161)) (node (lf 57730333745221) (lf 516132) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960495) (lf 1098993765584617508) (lf 7449960495) (lf 7449960495)) (lf 3219847))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 6641611576436974796824) (lf 12953329809) (lf 12953329809)) (node (lf 12101532535098123517960) (lf 120959097602084) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16040943823) (lf 129749620686884) (lf 16040943823) (lf 16040943823))) (node (node (lf 10268778631) (lf 102265520603164) (lf 10268778631) (lf 10268778631)) (node (lf 96218744414351) (lf 837768490630152220) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026183699) (lf 81372987424776) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846250203) (lf 9002893916859104002108) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956877) (lf 1080971125167358006) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 7379517383576880857140) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 7231925394598193938444) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3522833) (lf 134156257230956) (lf 3522833) (lf 3522833))) (node (node (lf 87971199107220) (lf 1008926176385433690) (lf 87971199107220) (lf 87971199107220)) (node (lf 532543) (lf 8265060189303468556360) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 120956211920916) (lf 7315693605) (lf 7315693605)) (lf 3162443))) (node (node (node (lf 1597579) (lf 810737552788455440) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 7527091320773662916632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813212455051) (lf 945860937054306354) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986913395) (lf 103365502009386) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624254603) (lf 810743601377476654) (lf 13624254603) (lf 13624254603)) (node (lf 63225878437907) (lf 102262903357468) (lf 63225878437907) (lf 63225878437907)) (node (lf 16443482261) (lf 103363220307976) (lf 16443482261) (lf 16443482261)) (node (lf 115457138689183988937637950) (lf 103361073053756) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161191059) (lf 107214866972730) (lf 14161191059) (lf 14161191059)) (node (lf 532505) (lf 8265042163909842763828) (lf 532505) (lf 532505)) (node (lf 14832853197) (lf 107761535320076) (lf 14832853197) (lf 14832853197)) (lf 3522847)) (node (node (lf 14698373275) (lf 7600743184681767469072) (lf 14698373275) (lf 14698373275)) (node (lf 680003) (lf 8265105227498765598796) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 891806189405683748) (lf 16577781959) (lf 16577781959)) (lf 3293523))) (node (node (node (lf 10000343173) (lf 1008913528579162128) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 7896107267041817853976) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132458639373) (lf 1062958376529264710) (lf 51132458639373) (lf 51132458639373)) (node (lf 16309182643) (lf 1062942977796276266) (lf 16309182643) (lf 16309182643))) (node (node (lf 112709673787531) (lf 1008901984982138926) (lf 112709673787531) (lf 112709673787531)) (node (lf 3557187605) (lf 1008918473160097820) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 1062924286098604040) (lf 118211661586583) (lf 118211661586583)) (node (lf 8658067521) (lf 129755526299716) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182836931263069331460) (lf 918844288233209928) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224227824150620029098) (lf 7379562420672666271798) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668572) (lf 134149814779916) (lf 140752589668572) (lf 140752589668572)) (lf 3457327)) (node (node (lf 270359) (lf 6862999522521609830416) (lf 270359) (lf 270359)) (node (lf 13758931077) (lf 891817738707189768) (lf 13758931077) (lf 13758931077)) (node (lf 16846250155) (lf 12616957988) (lf 16846250155) (lf 16846250155)) (lf 3490145))) (node (node (node (lf 11208351879) (lf 918841536568459288) (lf 11208351879) (lf 11208351879)) (node (lf 7315169293) (lf 8265123213309972791320) (lf 7315169293) (lf 7315169293)) (node (lf 990904631520952460) (lf 1099008064269221996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1112522164304265398) (lf 11946098738) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731956871) (lf 1080962877555081268) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573461) (lf 8265006131814288850990) (lf 134702322573461) (lf 134702322573461)) (node (lf 1794139) (lf 990868890009763852) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 13556711498) (lf 3285391) (lf 3285391))) (node (node (lf 12282159251) (lf 1080976073842098252) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311925) (lf 900822188377571386) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925351) (lf 6567806583544469602324) (lf 1925351) (lf 1925351)) (lf 3408193)) (node (node (lf 1564823) (lf 8265042144118633463824) (lf 1564823) (lf 1564823)) (node (lf 7896134315035445444742) (lf 105012756545548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080994218402152652) (lf 1098987168514752548) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8264925054926368129048) (lf 1335331) (lf 1335331)) (node (lf 110514207752328) (lf 12819152934) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040714415) (lf 6936741474914936373286) (lf 16040714415) (lf 16040714415))) (node (node (lf 13490004101) (lf 109964249595932) (lf 13490004101) (lf 13490004101)) (node (lf 1581231) (lf 927840484519739420) (lf 1581231) (lf 1581231)) (node (lf 16309215443) (lf 882780298319003656) (lf 16309215443) (lf 16309215443)) (node (lf 68727329366109) (lf 7748542341442337062972) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10805715085) (lf 878307492936286266) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220161190) (lf 837768495059386420) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057755) (lf 8707664920497642422284) (lf 68725987057755) (lf 68725987057755)) (lf 3293461)) (node (node (lf 1269787) (lf 1080987066810892384) (lf 1269787) (lf 1269787)) (node (lf 1581247) (lf 8855365006862502707272) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 990873288056700948) (lf 16443613413) (lf 16443613413)) (lf 3293515))) (node (node (node (lf 1089541) (lf 837759150552727568) (lf 1089541) (lf 1089541)) (node (lf 11745419399) (lf 7084387477402337886232) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478226456770) (lf 1098983324385181746) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986896947) (lf 8707709972986590625834) (lf 7986896947) (lf 7986896947))) (node (node (lf 13624369291) (lf 837765199141748782) (lf 13624369291) (lf 13624369291)) (node (lf 100617462112403) (lf 1008911876090232860) (lf 100617462112403) (lf 100617462112403)) (node (lf 134155184259220) (lf 7305793433487435923464) (lf 134155184259220) (lf 134155184259220)) (node (lf 2105535) (lf 9003002003250161090620) (lf 2105535) (lf 2105535))) (node (node (lf 14161240211) (lf 927847087293972544) (lf 14161240211) (lf 14161240211)) (node (lf 94902964506261946789871642) (lf 8265060178308352278580) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778331) (lf 8707745985290935238668) (lf 778331) (lf 778331)) (lf 3309861)) (node (node (lf 51129505521685) (lf 8855121781696298680336) (lf 51129505521685) (lf 51129505521685)) (node (lf 1728707) (lf 8265123247394833252438) (lf 1728707) (lf 1728707)) (node (lf 7584161895) (lf 1098971775351734308) (lf 7584161895) (lf 7584161895)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 107212048400400) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422562) (lf 900803496679899160) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 100344827939107644646129676) (lf 1098989372571549770) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13724936101522781798452) (lf 8117414167024857743410) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 918813498284261508) (lf 95668451377198) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 29140480991253) (lf 1008926169741606940) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 81373255860236) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8657969249) (lf 107759119564868) (lf 8657969249) (lf 8657969249))) (node (node (lf 99516071190661) (lf 981894683016511560) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548349) (lf 8855301946572114755638) (lf 1548349) (lf 1548349)) (node (lf 140752589668512) (lf 1062926485121859596) (lf 140752589668512) (lf 140752589668512)) (lf 3195187)) (node (node (lf 188431) (lf 7896017190651223769104) (lf 188431) (lf 188431)) (node (lf 98531217785703672605851654) (lf 105012487979016) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584194667) (lf 1062952873400696868) (lf 7584194667) (lf 7584194667)) (lf 3228003))) (node (node (node (lf 13356032135) (lf 981891931351760920) (lf 13356032135) (lf 13356032135)) (node (lf 1351139265865875468) (lf 1008889887736987672) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1062970472097415308) (lf 6936606350433440595976) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852597337) (lf 9002956961756329164850) (lf 7852597337) (lf 7852597337))) (node (node (lf 11745222791) (lf 107214464319540) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675319574676) (lf 8265042160611307880494) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608357357961242) (lf 6936723446222775697420) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 1062960569982320714) (lf 3350935) (lf 3350935))) (node (node (lf 14429905047) (lf 981897979403911246) (lf 14429905047) (lf 14429905047)) (node (lf 4094074909) (lf 7896107289032050409536) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 7231925398996240449556) (lf 1990891) (lf 1990891)) (lf 3547567)) (node (node (lf 2214830097) (lf 783709901133414424) (lf 2214830097) (lf 2214830097)) (node (lf 1646665) (lf 105014769303588) (lf 1646665) (lf 1646665)) (node (lf 130307833233612) (lf 720932) (lf 130307833233612) (lf 130307833233612)) (lf 3178869)))) (node (node (node (node (lf 1335429) (lf 89619861889040) (lf 1335429) (lf 1335429)) (node (lf 417827) (lf 7084360455804573614104) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 12819185706) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 882796792335859750) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13490135177) (lf 119857706909724) (lf 13490135177) (lf 13490135177)) (node (lf 16174669969) (lf 98964368424988) (lf 16174669969) (lf 16174669969)) (node (lf 14832787653) (lf 74773770305544) (lf 14832787653) (lf 14832787653)) (node (lf 114852675792889672121417788) (lf 12617187388) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3422724115) (lf 963877535123947578) (lf 3422724115) (lf 3422724115)) (node (lf 4362526773) (lf 7896071253637961613364) (lf 4362526773) (lf 4362526773)) (node (lf 68725718605853) (lf 103363488743436) (lf 68725718605853) (lf 68725718605853)) (lf 3391773)) (node (node (lf 3959644179) (lf 131952335093872) (lf 3959644179) (lf 3959644179)) (node (lf 1581121) (lf 8855401035659521736776) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 801731996492808228) (lf 1892455) (lf 1892455)) (lf 3359055))) (node (node (node (lf 4630585349) (lf 900827137522073616) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 7527136356769936703512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 891820491177246788) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 108863060230186) (lf 16577896691) (lf 16577896691))) (node (node (lf 15944059559947) (lf 900827139535339566) (lf 15944059559947) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 963880277192015900) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 108860778528776) (lf 1761367) (lf 1761367)) (node (lf 2023663) (lf 108864805060676) (lf 2023663) (lf 2023663))) (node (node (lf 15944596496403) (lf 981891934036115520) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916399648923) (lf 8265105214304626065460) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827035) (lf 891789699013197836) (lf 1827035) (lf 1827035)) (lf 3309863)) (node (node (lf 51131384569869) (lf 864770297587531792) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681079912863791333380) (lf 1080987064193646688) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315742763) (lf 909824986230177828) (lf 7315742763) (lf 7315742763)) (lf 3490139))) (node (node (node (lf 1543577607) (lf 878297595049787416) (lf 1543577607) (lf 1543577607)) (node (lf 4093992997) (lf 8265060162915189489688) (lf 4093992997) (lf 4093992997)) (node (lf 130306960629963) (lf 1564776) (lf 130306960629963) (lf 130306960629963)) (node (lf 2023543) (lf 7453367409167124955186) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 900827139937992756) (lf 1171471) (lf 1171471)) (node (lf 7852236853) (lf 7527082325669036064814) (lf 7852236853) (lf 7852236853)) (node (lf 53332287348761) (lf 765688905285795852) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248952513) (lf 9003074065242245660740) (lf 17248952513) (lf 17248952513))) (node (node (lf 810731505810817156) (lf 1080973874818842696) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 68723839311931) (lf 8265042165009354391606) (lf 68723839311931) (lf 68723839311931)) (node (lf 942187) (lf 9003074034455920082956) (lf 942187) (lf 942187)) (lf 3326265)) (node (node (lf 1319067) (lf 810727106085814288) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 1098983321566609416) (lf 113812943986823) (lf 113812943986823)) (node (lf 68727060930637) (lf 107758045659172) (lf 68727060930637) (lf 68727060930637)) (lf 3211625))) (node (node (node (lf 40133852274697) (lf 89620399226904) (lf 40133852274697) (lf 40133852274697)) (node (lf 11142328850567594852390) (lf 837765192095219740) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532684431) (lf 630578720528236552) (lf 131405532684431) (lf 131405532684431)) (node (lf 13872528069060857757784) (lf 7305793462074738245692) (lf 13872528069060857757784) (lf 13872528069060857757784))) (node (node (lf 1187857) (lf 900827140072210486) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 8265069182209072152622) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 7231889365801174908940) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 14764703832) (lf 3293449) (lf 3293449))) (node (node (lf 1677893641) (lf 113260637421646) (lf 1677893641) (lf 1677893641)) (node (lf 106115557187765) (lf 900825486912454720) (lf 106115557187765) (lf 106115557187765)) (node (lf 1990819) (lf 801722103438393364) (lf 1990819) (lf 1990819)) (lf 3293509)) (node (node (lf 4362346521) (lf 864774695634042904) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745223) (lf 108864469516324) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584211047) (lf 16375513124) (lf 7584211047) (lf 7584211047)) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 878285499884830736) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 8855247886883911794712) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233316286277107722) (lf 860290894866645042) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 6936777505910978658346) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5033517067) (lf 131952334995484) (lf 5033517067) (lf 5033517067)) (node (lf 16174817425) (lf 864793387331960860) (lf 16174817425) (lf 16174817425)) (node (lf 14161584277) (lf 93467615510536) (lf 14161584277) (lf 14161584277)) (node (lf 1056879) (lf 134153036005436) (lf 1056879) (lf 1056879))) (node (node (lf 82814444134824463330082835) (lf 1008913531397734458) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 450585) (lf 7527172400960118521908) (lf 450585) (lf 450585)) (node (lf 68725718491165) (lf 846753702739410956) (lf 68725718491165) (lf 68725718491165)) (lf 3359007)) (node (node (lf 12550627475) (lf 6715299469142098378768) (lf 12550627475) (lf 12550627475)) (node (lf 1153027620231151776) (lf 981894678251782216) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 1062940778772611108) (lf 7986798631) (lf 7986798631)) (lf 3539279))) (node (node (node (lf 2483200005) (lf 963859940119330832) (lf 2483200005) (lf 2483200005)) (node (lf 3959808043) (lf 8855301930079440338968) (lf 3959808043) (lf 3959808043)) (node (lf 59929625469003) (lf 1098986074036666436) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577880275) (lf 11409358890) (lf 16577880275) (lf 16577880275))) (node (node (lf 42333143965709) (lf 927848737299611694) (lf 42333143965709) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 109959484866588) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106488855) (lf 120955406614536) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445859000902036996286) (lf 909834882774548548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10182728842672787832836) (lf 1080971125838446656) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001394393243) (lf 981883683135504436) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695256) (lf 9395961868) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3391789)) (node (node (lf 85837127663781805736280076) (lf 7379481334988652527632) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 105012487553032) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 97863514603556) (lf 15906726091) (lf 15906726091)) (lf 3375457))) (node (node (node (lf 9597689991) (lf 864780748853870616) (lf 9597689991) (lf 9597689991)) (node (lf 7315365931) (lf 8043744270026546003992) (lf 7315365931) (lf 7315365931)) (node (lf 121509793800333) (lf 12818645080) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577880247) (lf 9002893911361545863218) (lf 16577880247) (lf 16577880247))) (node (node (lf 5301739535) (lf 981883685752750132) (lf 5301739535) (lf 5301739535)) (node (lf 33538661720085) (lf 819750798014988334) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288969) (lf 891789696731217932) (lf 6510288969) (lf 6510288969)) (node (lf 3187075) (lf 13288407110) (lf 3187075) (lf 3187075))) (node (node (lf 10268893331) (lf 963882483530252364) (lf 10268893331) (lf 10268893331)) (node (lf 8389107771) (lf 7379562422871689527354) (lf 8389107771) (lf 8389107771)) (node (lf 1925349) (lf 9932406804) (lf 1925349) (lf 1925349)) (lf 3506491)) (node (node (lf 1269911) (lf 7527136352371890192400) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 860285394758287372) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389501005) (lf 909835981346619428) (lf 8389501005) (lf 8389501005)) (lf 3375473))) (node (node (node (lf 9740205143287027277830) (lf 98966985670684) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452175) (lf 963865983540641820) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998018190) (lf 9002641686692668473352) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255332411) (lf 882808886963765308) (lf 8255332411) (lf 8255332411))) (node (node (lf 1224988445433233416) (lf 981884785264377910) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 30239992635415) (lf 8855446057362144362542) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 765688908372852748) (lf 120410684874907) (lf 120410684874907)) (node (lf 3375377) (lf 14764802140) (lf 3375377) (lf 3375377))) (node (node (lf 84122774184073) (lf 1008923977362178134) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886450362) (lf 8855355995265201438784) (lf 12886450362) (lf 12886450362)) (node (lf 7047258181) (lf 103364025614356) (lf 7047258181) (lf 7047258181)) (lf 3260743)) (node (node (lf 6510092321) (lf 981868287690506264) (lf 6510092321) (lf 6510092321)) (node (lf 48933166948361) (lf 1564708) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449731119) (lf 120952453791780) (lf 7449731119) (lf 7449731119)) (lf 3375485))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 7379481339386699038744) (lf 15100813457) (lf 15100813457)) (node (lf 110514274869385) (lf 12818645028) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943791) (lf 134148204068900) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004103) (lf 107214866432028) (lf 13490004103) (lf 13490004103)) (node (lf 131403384971431) (lf 864790088797028380) (lf 131403384971431) (lf 131403384971431)) (node (lf 12470512451469747699730) (lf 8117233999950018412552) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250171) (lf 7453376421863937851452) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956873) (lf 100066497888310) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418967) (lf 8855256909476329340980) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956382669815962) (lf 7305712370893166362636) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522835) (lf 1062964968028962898) (lf 3522835) (lf 3522835))) (node (node (lf 84122707067016) (lf 1080983768276009050) (lf 84122707067016) (lf 84122707067016)) (node (lf 516155) (lf 8855355999663247949896) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 9932963860) (lf 7852564549) (lf 7852564549)) (lf 3195211))) (node (node (node (lf 1335443) (lf 878300893047848976) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109418018) (lf 7600878297068635340824) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 120410282221707) (lf 105015306551346) (lf 120410282221707) (lf 120410282221707)) (node (lf 8255348851) (lf 846770194340085802) (lf 8255348851) (lf 8255348851))) (node (node (lf 11476787339) (lf 878300895061114926) (lf 11476787339) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 900825483422728220) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443285653) (lf 8117414143935113560072) (lf 16443285653) (lf 16443285653)) (node (lf 2105595) (lf 1062952873400926268) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 900825489529700416) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271735988248) (lf 8855337974269622157364) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 15101305037) (lf 882782498684698636) (lf 15101305037) (lf 15101305037)) (lf 3178789)) (node (node (lf 981886983751221386) (lf 7895891089861657165840) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1614019) (lf 8265123241897275113548) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 11408850980) (lf 16577781927) (lf 16577781927)) (lf 3342675))) (node (node (node (lf 13221568645) (lf 1080953530431176720) (lf 13221568645) (lf 13221568645)) (node (lf 129204361715851) (lf 8043681219631762702360) (lf 129204361715851) (lf 129204361715851)) (node (lf 59928551661581) (lf 1098987173548294214) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007157) (lf 1062942977796407338) (lf 2007157) (lf 2007157))) (node (node (lf 112709673787525) (lf 1008913530592428078) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852171315) (lf 1080976068271767580) (lf 7852171315) (lf 7852171315)) (node (lf 1108007568553951430) (lf 666609713080860684) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056881) (lf 134153572876356) (lf 1056881) (lf 1056881))) (node (node (lf 99516071190675) (lf 927851485340483656) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150620029082) (lf 7527136373262611120182) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709958095008) (lf 9002956940865608237068) (lf 123709958095008) (lf 123709958095008)) (lf 3506479)) (node (node (lf 270351) (lf 7084360451406527102992) (lf 270351) (lf 270351)) (node (lf 8412634141899923931268) (lf 909832137216704520) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772246187) (lf 103359999082532) (lf 15772246187) (lf 15772246187)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 927848735823216664) (lf 13355835527) (lf 13355835527)) (node (lf 7315365901) (lf 8855419023669752184856) (lf 7315365901) (lf 7315365901)) (node (lf 1062962225558880396) (lf 5460866824533992112136) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7986913385) (lf 120958225186866) (lf 7986913385) (lf 7986913385))) (node (node (lf 13892722831) (lf 98964368424995) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460757) (lf 864786794288775214) (lf 134702859460757) (lf 134702859460757)) (node (lf 51133398278219) (lf 76972793561100) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293443) (lf 120959835799626) (lf 3293443) (lf 3293443))) (node (node (lf 14429642899) (lf 112161125793868) (lf 14429642899) (lf 14429642899)) (node (lf 4362575901) (lf 8265123232001670463546) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 93468420816916) (lf 1990887) (lf 1990887)) (lf 3473729)) (node (node (lf 8191210140627507527822) (lf 8855337954478412857360) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486430125394151096454) (lf 1098983321835044876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957302051044) (lf 13556596772) (lf 131957302051044) (lf 131957302051044)) (lf 3506545)))) (node (node (node (node (lf 1106053) (lf 3408255) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 8855220865286147522584) (lf 303139) (lf 303139)) (node (lf 110514207752328) (lf 860285396771553322) (lf 110514207752328) (lf 110514207752328)) (node (lf 8855513644349823500462) (lf 846767995316830246) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268844169) (lf 112163272884252) (lf 10268844169) (lf 10268844169)) (node (lf 1433745) (lf 981883680853491740) (lf 1433745) (lf 1433745)) (node (lf 14430134419) (lf 891787497707962376) (lf 14430134419) (lf 14430134419)) (node (lf 114852675792889672658419804) (lf 909830484728037436) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10805715081) (lf 900827140340645946) (lf 10805715081) (lf 10805715081)) (node (lf 1107989974220161174) (lf 7379562419573154644020) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555816989) (lf 9002812825677532119052) (lf 53332555816989) (lf 53332555816989)) (lf 3326229)) (node (node (lf 1946378259) (lf 1080987068958376032) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 927851482723237960) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 1062930883168370708) (lf 15906676933) (lf 15906676933)) (lf 3342667))) (node (node (node (lf 872488965) (lf 864780748316999696) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 7379535382582227583000) (lf 15503581351) (lf 15503581351)) (node (lf 8634004080183119200394) (lf 882810542942093372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255332403) (lf 107763548586026) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624500363) (lf 878304193596047406) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 105561438289948) (lf 133602945179827) (lf 133602945179827)) (node (lf 134154513055892) (lf 107761266884616) (lf 134154513055892) (lf 134154513055892)) (node (lf 2056439) (lf 1062952873401057340) (lf 2056439) (lf 2056439))) (node (node (lf 14161436819) (lf 927848738507571264) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550665754) (lf 8855355988668131672116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778327) (lf 9002893890470824935436) (lf 778327) (lf 778327)) (lf 3326245)) (node (node (lf 33537050976269) (lf 684626316519211024) (lf 33537050976269) (lf 33537050976269)) (node (lf 1613893) (lf 8855446079352376918102) (lf 1613893) (lf 1613893)) (node (lf 7584161865) (lf 846774590507466788) (lf 7584161865) (lf 7584161865)) (lf 3490135))) (node (node (node (lf 882786900221427845) (lf 89620398440472) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1053937981793255562) (lf 7600977376260437671960) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249124504285601103884) (lf 1564760) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443662517) (lf 8707709977384637136946) (lf 16443662517) (lf 16443662517))) (node (node (lf 112159850864778) (lf 107214061666350) (lf 112159850864778) (lf 112159850864778)) (node (lf 64324987412517) (lf 119855089664028) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 666609716570521612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657969217) (lf 1062957271447437380) (lf 8657969217) (lf 8657969217))) (node (node (lf 10268876933) (lf 1008916280780783688) (lf 10268876933) (lf 10268876933)) (node (lf 35738222026805) (lf 864791192335286326) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 8707854071681992327180) (lf 843877) (lf 843877)) (lf 3309875)) (node (node (lf 516111) (lf 8043591143241168617488) (lf 516111) (lf 516111)) (node (lf 98531217821732469624815622) (lf 990896930509520904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478797) (lf 1098981670956531748) (lf 68726792478797) (lf 68726792478797)) (lf 3309923))) (node (node (node (lf 1122313) (lf 1008895936929988632) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 1080947481775046680) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 7231754255613330292744) (lf 1695823) (lf 1695823)) (node (lf 958569) (lf 990889780731117618) (lf 958569) (lf 958569))) (node (node (lf 13892706439) (lf 837769597188259894) (lf 13892706439) (lf 13892706439)) (node (lf 134152566751380) (lf 8855337970971087274030) (lf 134152566751380) (lf 134152566751380)) (node (lf 104576584825608357357895706) (lf 747674509863337996) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3383707) (lf 9003074068540780544074) (lf 3383707) (lf 3383707))) (node (node (lf 7896026202252887867526) (lf 1008919577168183374) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 8043681241621995257920) (lf 8389107765) (lf 8389107765)) (node (lf 1925315) (lf 7305712375291212873748) (lf 1925315) (lf 1925315)) (lf 3178821)) (node (node (lf 4362346525) (lf 810731499300290584) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964805) (lf 105015306240036) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957302001868) (lf 14764703780) (lf 131957302001868) (lf 131957302001868)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 10939293724) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 7379508360984463310872) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 11409285162) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657386792662171752) (lf 11140792358) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7379382255801213173892) (lf 119859854393372) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1581201) (lf 864791188308672540) (lf 1581201) (lf 1581201)) (node (lf 16443482323) (lf 1062924286098178056) (lf 16443482323) (lf 16443482323)) (node (lf 114852565098911132447113276) (lf 120958896275516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 5570207763) (lf 981886984287633466) (lf 5570207763) (lf 5570207763)) (node (lf 450613) (lf 8265006135112823734324) (lf 450613) (lf 450613)) (node (lf 68725987057741) (lf 7748479264659274694668) (lf 68725987057741) (lf 68725987057741)) (lf 3473693)) (node (node (lf 6107127827) (lf 131954482577520) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705601568) (lf 963880279742267464) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274567) (lf 846767993437601828) (lf 7047274567) (lf 7047274567)) (lf 3408207))) (node (node (node (lf 1409392645) (lf 918823943845543952) (lf 1409392645) (lf 1409392645)) (node (lf 1368201) (lf 7600923333064909127704) (lf 1368201) (lf 1368201)) (node (lf 51132458688581) (lf 13154902084) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846332147) (lf 9002902914162754109482) (lf 16846332147) (lf 16846332147))) (node (node (lf 42333143932939) (lf 918829992434565166) (lf 42333143932939) (lf 42333143932939)) (node (lf 8929061901273753084066) (lf 981894675969933340) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 891787498916200456) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023615) (lf 891820484265033796) (lf 2023615) (lf 2023615))) (node (node (lf 29139004465171) (lf 1008911880586788928) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001394393267) (lf 963869284625989684) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827031) (lf 9002902897670079692812) (lf 1827031) (lf 1827031)) (lf 3326247)) (node (node (lf 85835946946058649289785356) (lf 900799095143366672) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940559313576148996) (lf 12818571300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7181262891) (lf 11945787428) (lf 7181262891) (lf 7181262891)) (lf 3178845))) (node (node (node (lf 4764803079) (lf 819744752580083736) (lf 4764803079) (lf 4764803079)) (node (lf 2885984269) (lf 8855355973274968883224) (lf 2885984269) (lf 2885984269)) (node (lf 121509793849485) (lf 852063) (lf 121509793849485) (lf 121509793849485)) (node (lf 974935) (lf 107764085456946) (lf 974935) (lf 974935))) (node (node (lf 1140973579) (lf 918841538447507508) (lf 1140973579) (lf 1140973579)) (node (lf 3557072917) (lf 8264952088618760306734) (lf 3557072917) (lf 3557072917)) (node (lf 5973401673) (lf 801717702841630732) (lf 5973401673) (lf 5973401673)) (node (lf 17248821441) (lf 111063962566726) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237015) (lf 109964250021960) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 900819989354315830) (lf 33539064504349) (lf 33539064504349)) (node (lf 942115) (lf 765693303332306964) (lf 942115) (lf 942115)) (lf 3359035)) (node (node (lf 1319063) (lf 7084369458605781860368) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 860268902083624972) (lf 127008023060679) (lf 127008023060679)) (node (lf 8389533805) (lf 990899676335603748) (lf 8389533805) (lf 8389533805)) (lf 3309929))) (node (node (node (lf 9739988966106397196292) (lf 107212585271320) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594852366) (lf 864786790262095900) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 8117197971152999383048) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056315) (lf 7453367414664683094076) (lf 2056315) (lf 2056315))) (node (node (lf 9346855575561) (lf 918841538581725238) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691405351) (lf 8265105211006091182126) (lf 3691405351) (lf 3691405351)) (node (lf 138003542139083) (lf 7305676342096147333132) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326217) (lf 852056) (lf 3326217) (lf 3326217))) (node (node (lf 5972893717) (lf 113262784905294) (lf 5972893717) (lf 5972893717)) (node (lf 105565801365684) (lf 7896125303430559924288) (lf 105565801365684) (lf 105565801365684)) (node (lf 8929278100447367282850) (lf 801722104512135188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3342661)) (node (node (lf 6509830169) (lf 900803493189877784) (lf 6509830169) (lf 6509830169)) (node (lf 48933166964745) (lf 122608834625572) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211023) (lf 115454627168292) (lf 7584211023) (lf 7584211023)) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 89619861569552) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 810731504132325400) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 882810542271004722) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 9002812842170206535722) (lf 16175194349) (lf 16175194349))) (node (node (lf 9597722763) (lf 131954482479132) (lf 9597722763) (lf 9597722763)) (node (lf 131954281660560) (lf 900822184887795740) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443400341) (lf 8707628889501600137224) (lf 16443400341) (lf 16443400341)) (node (lf 1007727) (lf 945859281747066940) (lf 1007727) (lf 1007727))) (node (node (lf 10134659219) (lf 1080966176089964602) (lf 10134659219) (lf 10134659219)) (node (lf 4362510361) (lf 7600959377255090946100) (lf 4362510361) (lf 4362510361)) (node (lf 12839492372788972978204) (lf 8707709956493916209164) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3408159)) (node (node (lf 14698111123) (lf 7084234350616960499728) (lf 14698111123) (lf 14698111123)) (node (lf 565315) (lf 8855446071655795523656) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 801734195516096548) (lf 6912794663) (lf 6912794663)) (lf 3162451))) (node (node (node (lf 4630683653) (lf 963877532305375248) (lf 4630683653) (lf 4630683653)) (node (lf 32438747488267) (lf 864774699660869656) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132458688525) (lf 909835989198389318) (lf 51132458688525) (lf 51132458688525)) (node (lf 16577880243) (lf 129753781469226) (lf 16577880243) (lf 16577880243))) (node (node (lf 5167521805) (lf 963865988708352046) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 927853678659469340) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 9127657480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1056893) (lf 13154058308) (lf 1056893) (lf 1056893))) (node (node (lf 10182836931263069331474) (lf 105564056027200) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 102816351084699) (lf 8855446060660679245876) (lf 102816351084699) (lf 102816351084699)) (node (lf 106390194929471084095537184) (lf 120955675049996) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3457325)) (node (node (lf 85837127663780156267462668) (lf 8264925050528321617936) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15369576645) (lf 860280996443275272) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 1062947375842476068) (lf 15906726059) (lf 15906726059)) (lf 3408225))) (node (node (node (lf 10134560903) (lf 878307490654584856) (lf 10134560903) (lf 10134560903)) (node (lf 7315218445) (lf 8265105198911463276568) (lf 7315218445) (lf 7315218445)) (node (lf 130305886822541) (lf 134153237332056) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781975) (lf 7453376416366379712562) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154239495) (lf 981891933230809140) (lf 3154239495) (lf 3154239495)) (node (lf 64324987297813) (lf 8264979110216524578862) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287234073) (lf 9395535884) (lf 53332287234073) (lf 53332287234073)) (node (lf 3219847) (lf 129755660517446) (lf 3219847) (lf 3219847))) (node (node (lf 10268893319) (lf 981896882039767116) (lf 10268893319) (lf 10268893319)) (node (lf 68723570860061) (lf 7527136375461634375738) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990885) (lf 81369766330388) (lf 1990885) (lf 1990885)) (lf 3522875)) (node (node (lf 1269903) (lf 8265006115321614434320) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 891817738975625228) (lf 127007486173319) (lf 127007486173319)) (node (lf 110016824881924623630630988) (lf 13288128548) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408241))) (node (node (node (lf 9740205143287027277828) (lf 107214463729692) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 16040452267) (lf 1008901980485435420) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 666607514057605128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255135803) (lf 8117450201319434911804) (lf 8255135803) (lf 8255135803))) (node (node (lf 1224996691971784716) (lf 981891933365026870) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424633258023) (lf 1008901982364893230) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675210) (lf 765688909446594572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 129757136912476) (lf 3408145) (lf 3408145))) (node (node (lf 88520954912905) (lf 1080981571400237142) (lf 88520954912905) (lf 88520954912905)) (node (lf 12685099188) (lf 8265105220901695832128) (lf 12685099188) (lf 12685099188)) (node (lf 7047258149) (lf 7748479269057321205780) (lf 7047258149) (lf 7047258149)) (lf 3293511)) (node (node (lf 10805780625) (lf 1008889885857382424) (lf 10805780625) (lf 10805780625)) (node (lf 57729259970569) (lf 1826852) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194347) (lf 6980042788) (lf 16175194347) (lf 16175194347)) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p24771 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14cc2a645498a6615227bcc5371ef13d8610c8f8e9e7b07ec7b14f378c8a3d823e6c21b0f991cde1d08f368a730e9c79e4535874e1cda145c393051511fe29c847e84970864125424f8432093a126c21904990f1e1d383c689ff14d427f4433875610ca216c3ab085911e629c847888ef14e423b447d8a7211f2186c39106190c461c8831086270e44189434b871e0d2a1a2c38f06890d0e1c78342846b085c11a42518432094278ac0a71e290ad610d82b48573086c15c4493875a124a1f4c3a907d1133e29b84ce899b14dc26644cb8a6e132a185c39106150c3e1c8830e857b086c15e42b784360ada15dc21b0575094e10c825287d70ea41f543e787520f9a1f1c3a907c50f961d483e4885f0eac2174431875610c2263c537098d132629b84c8873b0e341ce4fa38c063c82283c5350a0d140e29a85028a0314d428045058a6a14122a3c5330a8d151629985448a9714cc2a54f9b87523e6a7c1c2191f051e3629b878c9e570e4479547118fee1c4238fc71f03a53e8601f83b69f3f159c32947af8f8e1eba7cec27d014e093a7cdc06d0b520faa076c0ed01d200aa1dbc39f076d3e660c881ba9f2307c43e481bb0e371db438d4ca783fa3e42643c1ff0301150e2958542990318042ff857698ef0e440b0830a8feb1fdc3fa4c6d98da31dc0d981b518cd31de64381af18ed31b66408c6d0362329a7cbc27b04993e561cf803f02823dcc1db4f93875a0e9c2574f918a561b4429f8f471e353e3e1d585c70aed3e3602486ee868f0e3c1a345498406152239dc7610e753e2e15e802b048606841a445a78b4e168c35e42a7842a0a9a7c4c7d70deb1eec37a474183fe06222d6c5ad0e813e1e06d82789f0b167431682ff0ab208a431387d086930e3c1a44f838b8e02bc1284f818d7e192c3494f7f8c16181c2bb454d8da615327becf810a4e3dfc7be84d309ae29224f0c9e101762ac2770cee11d9a0fe475b4f819f02136c2718b83017e278a7c0cf7d09ae290405f89a09dc30ffc1f98ee09eff136c2708b9389c62e4a7bec9fb0176269a7bdc17902ea333a581c3ff0afa0eda509ca2114260c741928b0294272884509831b14293de60b184ca9eef07540ee81828773160c1dc47758f761dd27bac1d503ba0622386c7bb0e193cee2c686528fb30e7c22281b10fb23cec7b9c7770e1f1d843874f718aca159c3454f6f8aba157c345447b8a66039c23d4f6d871a1b5c104839c9ed71b5c2a54f698bf20e2c06d82769ecf1ffc40087de872f1b0c1c281fd06d20e5a7b2c5f90bae18627b1c52b0d9a15020c5c6d703151d2e3fc874a831714cc104854c830f061c0eb818a9ec304bc2494f5f8de61dc27aec03507693d6e3b18f59901a1d027abc7bf0e2b200438a4f5184023ba60b1818881a716b43ca40cf819e00440694ec59dd23b147a88eba9dd33ba421d84391a853ba677484471a713d560e580fe9ea7064c2774f51888210e46924f4f8bf2186a371c53901e21b8a7a6cf4d1d8a11146a14f4d888611246924f4b9a7e3bfc2238ec09e9316f42f44f478ed21f163e387c49e8b0124039802a9e87058410081889e830e3c34385ff0d793cfe29a838f0d121af279ec04d078d3cee168811502853ce62bf821c9e6f167c02d83ce9e6b01e43fdc7290de71fec37943b1873e0ec2799c04302160332798c39f07713cbe10081849d23042406447399d221ce2795c66302da0c3a3c2c7851d231fe43b74bff82fe05f40f347d98b0e00fc1dc47cd8c861a2415d4793822e050a3c6c66302da132a3c3c1f103a614fc38e880d0f791dfe1d28629022e12223bcc72b0e171f6c385473780960f1a377c0a301911bb6299854c82430eac2e380af085d047e0aa802100e6043406440738242047c0f340038006036c03980dd01ea03543c68f350f0e00cc2298bff07762acc53c86e38c1a11ea36ec5390c1a11fa346c21b05ca3a42335c1610301199e29c847a8c4f1bb439b45df8f761dfa2d6c80d0fb907463fc8784800f1b743bc400381ea00cc016878d1e6a000c00380d280131f943c9400788be37ca001cf35006600c46ae8f2b1e6610d4019878d1e6a114c6f385b30006002406e841b0f121b8c3e687850dba1f6422e8def00623cc42bc80f50396071c017802d0d1a177c797825d036e1c4c377880b000d073e3fc8738800f199c335857903a2073c00480070c2616b435286270ab13cd601a80331ba53cce07a878d0f0f00b4069477b8ef61e1a3d1c16303cd1d5637687548dcb1b943d147d58b2e0f3236fc6df0fa93cc60198df08ef71b7c3bd4f2f8192028c6d347338e661fec3a64f2d8ff61cca795c4a71be91e36019802f19bd1ba6374878c8e631fe43984f2982061c063e185ef8fca1c020b3c16702d600aa2f5c5ef0aba17aa793c16902ca00aa792c15f02ba00aa791c0db02013c8629a842108f53c7e0e781cb0cf60cc434a8f1d8eae20343fe4f1b870a0e5a78cc083011200aa78bc0bb01f128861908323062e288278ac217050a092a748c1230c760ae273bc3ab074e3c5474884471ced3c56220843b1d053c4610b801f0ad208d265bc3f107fe0fec65b4e519e223942789cf1305820b4c6db4f139c920b0c6e24f0f9a0633641678d209ca33c3c6e782c31ca13c4616a82c105a63702787c2c705b236ba786c06500d2079a1d9c39f0765) (q (ReplayFast.packedGroup 6 0x3e9285ac3ad07561402850c23d1ed2428419850b38c763cea858c427034614127c2cf850312061c0a78f249f0b02140458f251f0941c62fb86fd0e061e543f39070a157108485550af8d8207b42eb90ad81763d32855c6a70d5642a628281df0ccd429e80281bca14b149434e50a38e321d72850c7590e85401e0c8867b200e06f27edc5d71fb5416604a8f5088e311cc238859720b2107284fc48b0f1906560ca832e831f04dc0c7509d8dbe1dc2831c38f20c5426e7ce853ea1330d9c84050978b8e199a84ac2090dae3f7a849c28f049d42460b08184a013093c12585c72011423e14d85eaa11b3d9c400508b8f5a1f02828d05108e1422611d8348a10f07541ce50858e02413a841c7b30f7d420678d81bd20ff1c643b4507d81ba03fa83dd027076d41e62fb80dd1e9941de2ea9052a0eb1f142a0504983224122839c5ad0c3141261af9048a0e311cc1fa861aa0df17bc38e47978f661e5a82fc7dd0c311e163c283b68f3b17e406d879d0f2a1c143a487dd20bd41b62fc80db0f7a1f0c7ac85ef0fc6417e7b4905f01fd41ae3628369207941a632d86bca0cf105c832c5fd08e1418e34183470c7f18fc35e50618bfa09da82fc25f0c31417636f8728a0b71da43e28542a0b31ba439050578d0e0d2282ac6af0995414e06d85f91e993fc61b58ff0a0a33ecc07f504f81b603fa826c51b0d861502825c191209319ec19850478da6152a822c5bf04991e8e29b87a2a0871b14820cf1b0d2a40fe3ed8764a07b07e405f8fd2a07708f419850398776104a81bc5090a8d40d603a81009f9707f47e54fbb9f761862819c5f9201540c62848544a05f1054238502d8176408a805c6cf201540ae0e58fd2a0530874813c72f0eed40963808542a047036c11e80ff1ed240867ac86fca03f3c9c188501d81c211ca80dc5d71e99406628d8fcea02f1a24283418f831e06ea7e7c1f101763cf47e787c3039617bc07f50158916141a809c161061d3f262fb8fc8a023037423983f90c35403e20a8468a01b036c7e9cf1b1fa603fa805cfdd0fd218627f2c5d50d8214740c98679082e1a547f284eea0130694282471f8e2a1c7a803c695200b1c6c404500384ca33e2800c19b0cfe0cc27ffccfd04ca39127fecfad01fd3fee1dd840a9ff30acc1854ff782c20c427fac6c30a2e17747d2cfa50a813d567aa81bc9fe73f4c78d4ff18d8a3c6a7f7c5f708e13fb62d483e89fd7077c0884fe9832614547f3c67909dd3f963b088069f9f07c47e74fe3884a02c27f0c4210dc53f6e3608fdb1e793ee633d88010bf208f43ee8f590eae3ee413b4f1f8cf61a5478f87fd1eb209da7efc5270a951a76210861d834a1a2428246178c3a1a7430b4fdd83de3f627edc7bf0f861f6c3f18fd69fb31b3c78d4fd78d2a1a7c30c4fd5840e1bb27e9c7030ed13f463688f1a9f9f3cf47e6cf5703793f2e3688f1b1e8e15027e4c0dd08e13f1e0738fa29f8b1f8c30d4fc3832206f27e0c0a501a13efe0de8f570a811fa63b587e89f7b081c2a54fbb9f6a150a7dcc1cb06613ede2a08fb58f8a1f9a7a5cf4b02013ece3ca86fc9f6317f413c4faf9e96186a7d6c5ef0e2d1dce37287729f5719e42764f679ece1a527d4c1e303113e9e29f8fa58d2a3e763ed87be9f2f1f6c34a4f8b84061bb27c3c7750e413e16015814903093dae05380af0ccd3ca60fd80bf1e5215027b2c05d00be079a7aec6e70e413d4e0e987ca9e9b03fc30c8f4b8e0a1fa279cc6030c453c5e1e884cc8fab19e43ea4e9181ba0402581c6c31027146c29f475f8ebe1f22408c12f0c8a0aea2c0c6930b021a52407c21b1f15047e024811e901b012406447878a561e1a405c2111f0920063608f648fff3d347a547f983da3c5a3fbc03516051fce10b8f968fdf0e2c7c347eb8a663daa1dcc39f07711f961cf8f5c8fb300fc3ec47d58a5a3d4a3e3c3a10fa91eee1078f388f6b010c7484277871609da120c2130481107e1d1841e8edb07e479145418a5615021e7c3a1079d08a61088228844f084411342258422089213cc38b04f109ce1c5827288370e8c20d4275871609d210ec20f04390aa610a82a8876b0e7c1da4487874a121a1e6c3a1079913be29684ee88e314c423847078eda1c1a08ec76d02391dae3b6876a8ebf1db43af47498eda1d22382c76d0e09074e3e381d28e331f1c38c479b8f8e1e6a3b0c7c70f691c0e3e38702801b1d84006472f8ec21cba37bc7610ded1d463b087508dcf1eec37347a58f761e923f1c7e50fc51e663f287988e8b1f943a2473f8fca1cfa319c7f70c651eb63fb87ac8f071fdc3c147db90021ffa3d9c8010f651e4640087908eb320043ac473d90021cf2392c80d0e491bae40686ea8f6320343d847a9901a1ea23cac80d0f291d5e40687568fa31f6c3f747b98fb61ee23a9c7db0ea51e263f987888ab31fe42ac46db8ff21b6a3cfc7f90f3d1a9640986a48f9f203c35247cb90221a92392c80b0d4918ce3f586328ab31f2c2ac47238fa21562390c7cf0ab1074e39181d28e3b1c840e947078e4a074a375c71d03a50476383811c801b1bac00646e78dce0032370c6e100191b6e36d800c865b0e1c196432f870e0cba198c387066113b629684ec897f14bc25f44c18a5e1302239c53108e510761d1841c89130e94244453f8a5614fa29ec52b0a793e3e10c8f9c8a9b) (ReplayFast.packedGroup 6 0x2f4e11b8bc28cdb19b45e3c23717a519b65ee866d046e2f1a336cbbb046e19b25eec4150d652efe89a8391072616542cb823500c22f12359c6b3071e1aec1c88393177e15942e482350032092a5edc23717892efe1c7839304b209344fdc237177d1f5e1e787c7846e2ef21e7d135071e0e344fd83cf186a2fd4622804107fe1f1c61f8439076a1ddc39787bb057e0b241bb8c308f8f44d45dd825918210f3e1c187c717e62edc60486ad079e2fe2356c0350b2e0fe402b83a1042a10e42d983b50ede1ddc3b880070ab21bdc35643cf806a2edc2cb83f900ae0e8410a838317762fb42da8bcf0fae1c842d886310c5e18b4363861318021f2c3d78bdb076a1dbc3bb80070dee0f3c878807a97b7110c24b8c0497b3159411a4bcf806a0fe43ba83b68deb00d41fc872d0eea1f9422384390de91f1e61b8bcd07f21f1c3f24bcd8066165c1fc805707260e343bb87710dee1b7c03c85b101ea184414f47c78066165c1fc805707421fdc3b787770ee2001c37b86df0f8e01ec03c85b103e6037405f86c70bb217dc7a646f58b2e0fe402b87270e5a1ca400386f50dbe1f1c03d80790b6207cc06e861320a12f2e1c7838d0f760afc164837718652eee1c78393174b171c057825293f70e3c1c98c3d188e302c632804107fe015c12c8c1b13f61f94223843917ce3134052911893f71ddc37b872f00f60c8c3dd46ad8dbe1f1c1e786310c5e18b403d85b10bee43c436387af0f9510be2cb83a1085d00b6016859118bd10be00385590f8e16dc2da846f085e312a336c259177d060e82e85b0805b303489a81e50d6e060c4fd84cd005a14e429a83c7008e2f145dd866d177100b6606802d012a2f2a016cc0d0d6e44d40f289fb099a00b435681db0dda2dde5bb8ba509c229424fdc18313f630325acc5b7083527ee11b8bcc830700b46068b5900de079435681db0dda27ec29c818316ee313a4fdc06f13f52dde26984db14a92d66037802d181a44d40f281db07221adc1c684cd16ee2d640c4831914a12f2e89a81e503b6060c3bec4110a7100b6606802d078e08dc4fd46e58dca1df24fdd135082127ae26d84e113d519b60bb8bd1179a27ec0d88bcf094219b24fdcbd1179a076c0f2818313f62f2c24d866d8cda2f524fdc4b713f52f5e29880e103a526764ce831b133d1de61258c0e8dcf093460740b7822a0b343bc402da26a0e3c1c88393001e0044009802d009a011c02582350aca159c2ca8253057a1b9c05b8c1104ae2fd205bcbeb071e0e4c12980b7177a095c5df40b787420e3c1c882bd0726094c02b80b708622f6c21f809b17ae2f641fb83f918b92f66107805707420e3c1c882bd17c2001c36d83cf022e045425a849318492f5e6038c0509422f6205bd13717ae02dc6038bd9980619b46054bd79852309c3368c2c816f083c1668115016e1eec10e858918c502de393872d0db61c3405b81428dcf0e3c1c9825317ca2f5c5ef8bdd17722f6437383f9059a015c21787bb08de1c9c00387c697c31bc405f807897b7304c12b8bf88dcf2f945eb8bdf17ba2f845dc8bd917b60e8410a82cd022a015c04e87bb0dce1cb289bc6b303c2126c2508502a26b0e441c991338b5201b411a4c5fa266317c3378c5ca26719cc3388c62a263159400c8234a0530afc8148f30a25f1cbc10e507fa0fe06ea896c06307d144ae04e85b7083944a61c78391224f04bc32282bca24b011c1e3512388be0f1a890c31d1699447e3a486a4a23b0e3c1c99044a23718ec15b51198b8e094a88bca87150a0d5454a51158146092a3bcc1410ef21eea889c3f90b2e015c1e75111807a05043bc821ca21f18c408d8486a21b05dc0a0510b8bf21862878c4db21e144261c3867b0e493f4e3678b0b83f23f4a321ca8916520d7c585463f8c8618fa883c67b0d293ef63698fbca20b1aa426651038cae135c33a5101840e153283ac1d90ccd419607090648d1f1a3c83a8806a177143433c86c303e241341b890baa1ff00cc2c482d900f61fec10e50bd834a1a2428140e58d8642f2071c0e301ca00aa87ec1910cf60cba87dc2090fd543e6361850d0a8141f60fd907ca1ef163c2f350f583f6150a825c373047a412a879c51b037943c60ad8657097d0bc632382f0a00f0d7c8034fcd9e4e00ac156830e9e8b028c10c8f44972707c40c9850f1f9a14fa52fcb931492135c52f4b9389b62e4a522c4dd148943be0d981b5199d43b626e84d3156a146c5cb50eb82da133a874c50d1405439e33c8fa4948b134c2708a44825304b409481e6a1cb134c4fd4eed9dda353421d8ece959f145c28c850b159d438e36286790a224102870c6cd0bae19e42868694a1bf08ac1455097849e181484b4fd183fa1d8c7e850dd8c1a03c423e4fe381d63f8a800c351047a400286cc33121b23c6a86dc1fd047a0d4433f819b1fa20cc486cc7590ec9435e2df824ea1ab07f47e85009a16206948048348a14319fc850507783da1b0405e9076a0bf1c9482f4f5583da1c0c38c8f54a1a703740f690d1a09a41e638080fe829f1b340fd9078829305240a7802aa0df41bc07f50cf80860322866c48b0995432e2e28250a19319e434a50c7a14606ea862c045012d430e0b2830a8f331e643e150c182da133285fc163099942f629f90bb9f3a1a4a85cc3c5009d42de0f990789e3f08f478f4fa58d86))) (q (ReplayFast.packedGroup 6 0x32b60fc900c984f07ec6134c658216433a608c03d1821318e2c685e698c300ec5f34bd787162f5a62ec0e120cd316e0fc904e98a70dcc80c4c3382d230ca626c3671fb92eee0208bba98970d7c87e4c498a4e151a623c1ef1fe131160f8904c8fd7080c7744205840a1faa5f7c57d17dd310e02584531f8131062788430987f01048144c3d8cc643023ccc5410f3211ca61dc06b07c930e62d083e6986b019c0f34c3384620c42618cc35186230cc1fc8ec2986330c46574c35986a30c46564c359d6a30ce1ff83f31db930c665f83f1196921ae31f82ba90d321a44358576985f07bc0fc81f5133130b62fb80dd0ed21d9c381879b0fc640440804c2b8c0a15da614c523084242ac2a581d503b214143588666984f036c83c8f3c984b07c436890989847175c3608618984303742fb847289f302b427c8430983f028c1284c1d83e206ea60dc67318a51a8627686a10dd5306631c8492982b18ec3294c138b1a2faa608c2d70439303e2c68f3b0ada179a2aac0a304f6092a030c4e70aaa0182606c02100260322565c5151595060e0c1821c9817042c4064bd9807a2f62604c1172219301e24984ae980b00f40a04c03812a06221e7c04107f60f3a600c0a3049d2fe62c7804b22452fd614d85e68e371c6c3524bf3804205525f8c12302a92fbe1ff87e497db16fc12844858db612142ac4beb8b7e179a4fdc4e713f52fa637087890835173e2ad85ce96572cb4545850f16552f9e21d8f3097cb18ec15d4a69803203221bbc33306ed29961878311055e08cc2bb49fd93fa2f94532851b14d12f96287851514d92f8e070906097c33ed430d4bdf9f8a1d9a5eed03f0d250f363bb86f7079a0e0a5edc3ad1e6d2f6616f821c879b1dc436f87770dee1dbc0038597079a015c2d890b700f12f5603183e497a71b0c34c4bd18a3a02f40f686c106d640ac8404bcf8d1206941a44bcd8d8a19e48204bcb80da3fb24fec9fd21d227fa5e4d09d0b612f1e0ea8fea978b0a441274061813610fc03047a584ae327a2aac55509111d3e3d2874e97871ad43114bc18b7e17b220dc09b0b66106a1e6c59707f2015c1e6441b8882106a5dfc66321d52ef61f183eb00c6104a5ddc039006631ba3b9c7731e611d2e1fd8c548e67162c2a9c0410439153e2c4862b043a0a9c3a58726844f154c393821d0aa2153c1538733044d154e398874b0aa52ee67f886eb0ec52ede0f7908093f7046c31884888fef2f5c3e547d78b1a11643e3c5bd0bd91c8e15487510e45154e1138553054d1dd626083c908f91ace89787f08cdb157c2b685ec8227087c11c406189ce1072016cbfd181a00b402080330cda2f4a016cc0d00c21acc0898bfd18aa15fc016843518b6308c60a8bdf04ae0afc5f187bb08be08dc3968c3717921dd41ff83b48d672ff4606825900c23052089cbfd181a01840898be304ae3052089cbfd02263034030802d08be316c12c8c148cdb2ff40168c0d0cda1f5c22f84530d662f1a336cc0d00c22ff412b89fa8227303411b87c7186e30345fe8c550afe00b421a91350cda0ed45e487770e5e303403087c717fa31542bf9135179a1eec608811304b22f2a3ebcc0d046e2ee23e3cc0d046e2ff40198bc88ef3165c2d846f5843a409c1da46e7863a2d12356c76f076d19b61f883ff1789173e2b285ec80c30e3c1c8839300a30934898824a805b00b402880610afe15f45f940619872162c6034051805a3034028811317fa018461c8041226a310c10e872d0eea08dc5e883f3076d01863378060885f156c2b285e880c3303401691350fae30340168bfd00a2044c129802d187a16346069135005a30d42cb80610e521b7c2d886110bd501861c88393043a00cc5e185ed00c22f621dcc12305790e7e88585ad0fdd0e0e02b807a858315b43294113857e2f7c0898bef057e0e3c1c682c106f22fc2089c2bf05862f7c1c7838d223a303c12a8379183901460898051057e2f7c1cf8383180e0b3c6144383857e2f7c89a82d917ea30245f7862b07050e7e5f982cf183d014608980510cde30e2028c11300a219bc3364383846e2ef45db8597042a0e7c1c186ad17f22eec5f685b5179e1c82028c11318aa0e7c89a805117ea3084622820f008244a46208629043a1c9c396872b0eea1f443fb83b90c9a2efc2e7855880a30fc43bc80511812094e02083ce80a344a41f88597073e0e3c1c883930dce30043148051046a15942b382bd0042048c1298be917da00fc10985b51f0e0eda028c3f1073e0e3c1c8839300a2006400d8061057a2ef42b687f704a61dbc5f68213085d1b9e02083f1079f41ec10e4113a26a0e3c1c883cf18aa2f6c37382bf0ef2044c00d8061057a18ec61e8c4717aa302c63280350dea0872089c6e7057e1de45ee838f07220e4c11a8567057a048c08982bf17822fa47ca81750f8d2f06020907b0f751de689a8c1f18422fbc615804117821eea373c38f07262f7c5f78c2b0ef2159412c86e697831bd411b8bc08ef30e3c1c88393046a006412c877897bf0e3c1c88393056e0ad42b3801b04692f761c78391187a2fcc61d8c1f04c618ec15b82e3185d2f6e89a87d78fae30d41fc8bd28faf44d41f883ff17b50f3e1e78c390cdb301c630823717a244d462183f3008219b462484390fca1ddc39782c3043919b65dd825918310f3e1e7866d0fad) (q (ReplayFast.packedGroup 6 0x3b4a314c6290c99464e1a991929c5f38bc64e51eb994a3a641ff8e7898d731ac12c8c68944f0c6c5134c7b84ae391a3d2cc7b0f4a325a7ffc2591ffd3cd60ba8d5e843b00cc79a821c9d07376c71982551d0547a6792818899871f9401a8cc2990700f46414bef99563abc6e68e83006a2fbc81387baa38b47a4553835b16b93a068e28e809fbb0c9452a4bdf8d9e2f7c7ee51e986ce0d4454f519383222eda5a4c31d16913a0674091929a3b34741328dcaa3cf347c71682571b9947966a18e9b04b638fa8f1c6ab1fa92d7e1ad8b5e93e30c944f851e1802a008c0684be1a21a16bc5f051df8b5e186a514c31b064a28a260ec1930a1e30728eec89d0a1e261a8bbcb7f09b628ea512c31b064a2892860d0c1064a45da29ec53d1f6b3ed430b4d35847a09d21f9c3f31a69476e10b8238a3b3163c2094857864a0c6c42b51d783fa3d1e36885431e8e43528eac0932071474e2108478a3a31fa47ec40c7818a031c7934a65a2d62992088c1d703c604428e7c6cf0c3147360498412a397138452051c9957213844fb51c787520e9c20551c59d0207d40f789fea38704bc25751c18cf2064c28a84ec8d731ac40ce86b90695450e8a186948ebf31143af9048a33b43342945165833e46728a9d15322c946fe15c85731e4946f60ee81e301623c927dfc1fb017a14647df51bb817a34528dcc05b0451204e35f84e1102546de29786571ea546d629090faa36717548835181a30241221acc35706b22aba35dc6cb0d7526d60fa81eb13693bee77d866f1ded46c658d8317169d03ee7d680faa34f469c51951afa35e0c84191899ea35f271c192899aa30b0aac8c28346a09b413437649d78086025a4cec99d064a0c744eb47998d861e62603c525180d46b627084db15ed46ae09284a8a353005401180caa34f0c8c58751a586b22a7a8a3d1471975468e1b58cb8a3430fc43bc49f193ea0c6c4f850c1a2ee0c6c42c50819abe00e466746bb8d7e2e0235cc6bb0d72049c8604baf83424202307c56b0ae2183a5bcc50f16f129865d78a6114d52ebe27084db175d29862698a60a33f16841f5519d8922141a8cdc63b057146660738478945728ac18d8a3ca2430c94890519799763b641fc8ef6a32b2dcc1928a4a9d0307f40f881f713e932a66198fcc994732a41fd8401194532a674083fd1951455665d8ebf07fe3bda8a3c1751b0541ee61e836494bf41ec58c4a49864a2922522d14714a90d965228a5e86c745748aa434f869e0d8c1b28aa4a32728ec0f58aac942f0c941908a16a32346448c984d31295464e26e919095d313742698ae8a32325f426b894ea31f13742698b6c974f147428a8ba69dab175476a518d8142027c0f350fd809603221e5c657079643f4260518b8b82093a8c4c0ab03cd2e5626e84d31729461e04a9172a30b077418750f1a1e2120485e5183875a0e9c25451819e3a441a89bc01907cd401633c8515032640123c3c50f03261e1a7dcc51b226e3ee28bfc5c1049945f626b8a62a2f7175c2ec8b30a2f307c40c8910d0ebe0cb28bbc85f063a23ca8bacbbd081145ce0a88186a2e3023c0b08740a00b06ec8028f80a2df45bc189448d891a132a0dcc133037145be0ee834aa2db16e42f3516b842e086c18651698b8230028b3c18d0a0d431e625835f0322431a615c609185545968ae8576a2c7005c01280d0840b149c1025161a17e3fac3f5515f84560abc186515d875a0ea4263515b855e0c3a8acc67f033613b26f0cde107e637628abc645095d45560b384cca2a712347bc5151840615328a7c0f303cd45360f889b4a297029c12751499dee3afc1f88ed8a28f138c5c247978f2e31728a2c67903261a4c8a1d005037545063ab904aa27f1c0c3ae513d8d92150a00dc021003603ca89dc2090a9944e61558f2a9c5f38f41ff8e2ea13705b41894bd383d61afc28d84e121362f4a7c8cf910a8144de7ab853ea26b35043378d44a26331cc6a083ff1a4944be0ea8502a2530d9c73e51238a4e151288ec1dd06253f0e0f8835b1f85446632b84c0a21b1b342a1453d8d9a14f287ec1cd08e532de7708cb6a1e70ffc1fc8dd0a1d732446e983ff1be143a60208f3080f3015c03c8778a1cf0cfc0f34593877e19442c950c18256079a85bc16d062142ae00d8096a09b075c2664ee383ae1bb271ace2f1c6a0fcc64e4eb987ee3b72662c12b20991ece3d987649973064c85390c899673ae46628cb907de32ca75ccee31d720fdc7674ee387e60ff477141c186660bba0dfc1bf0386070238dc52b0e363ee284eca41064a2da284cc33306f942060ce8f18a0f70c8c51e50679c0a325c1ff8ddaa0c30284064505d808e025a828c5d70bb22e227afc1a50695330e7af807e996f330c65b8cb0a09b0cd415d50298cb205647a94eef8d9207dc270854294d3003c5344d959bea0b1c6db42d185a2365239ac0492051177e39a85df0e6d1ea60088eee8f031ea43c050418062323281fc123057140ae039815480f33e2403c502982aa0084064501982a20bca808c22b062140361158ff6a0133d7c3f24ff18fc61852143c2870c1d3bbe00c80969dab3b54777843b1aa93fb602180cc9fd7018c1f34bc997920ed25f3c03f17cd0f3e2be83ce8a9f0b3c2a74fc58a1a439a05bc03d016d0e7e2fc839e9f7307c48794f878d12402279bc35d1f71) (ReplayFast.packedGroup 6 0x143c4c5527ba4f6145428d8984a4f7226c28688969ffb3ff493cc0bd037923ce1d483ad0cb2195c4798bbf126149be148926ea4ef1f0c2f7907ca4eb0aac1755273804a0e9c00b83ab019211925f0c4dd17c149be9378830a4e30ea41d68163099149be934892f127a17dc06e888b215e2502936c35f220d49a63069268a4d7243433c9017126949a61d483ab01e211fa933c60308ed499683e902117c51b7607886dc838307041794e9d9bea0b4c74e526382c60612930c3110b4a198c8964f9183e2143c7c8435586aa441a92fc51b03e23e92219c0ad0865439e3018c388b7316e42dd86bca0d346348a74c4185b20b4c75446398b7a31042c6863920d212aa6edc30321cd31066208455096537660608f6285831574160464d85ae094a215c0eb0855160e32685831bb615e46ec525d9bfe19bc70144f18a5213c4257525ba2ca14a292cc03f0769495e2be8599179118e631c9228885710ac33342538b16094a8cfc603233d4956073922c9947064c65152539f36102a8fec1f10a1e150289ed1ef1b89426e2ec85190b45120e0fd913c874b198c84d400780ae0e9400386db0906444a88bc5a91e5608d22e3c0af0b8e093a2e1c4f70b85300e10181611805420e0fc8367017647f20dec19106be06f27b1c5151971328e0f8850f1ec6420c2764ba5849603ac5d24359994632da1a7d117069e0d6454e506988aa17b2817c7690f3617dc06e902f01ba1da43b387030fc603fc90c80b30b9611a229bc53720d1494631f82bc988312cc62084ae833f067c2488500a3c710ec1d9447ba3c611ea092c045024903f607e81c70205493e0ee8346a49b1b140c98515176d492e06e8fd2a493150484184eea3671b048d94fb59f6a3cf28c4c24b014e4622923c6cd20da4852816c1ed2059219649589290055218e43288630055491611b8722a487179476242a782360a9a909c5bd0861483e2b885630bd911b6232921308d917962b785610bc938ce10c920e855b0ab41854d2d812a061a66cccd91c66376c12b8d2c844b089c393800b0e620892769c1f503f226aa108c2111da51ace2c486b30c514906020803f1ab13d262c78f48a47f114c02580caa47b080c0c2523b8a3607c407243938726182c35e523985c63caa917c1a3245d48de11b840c9013202434850a7a14e1a4a91ac5272467081c2a352318842118a404c8090ed63c6a914c3ab0b1a48a278bc6ab0d523c5a917c19f0055405e0d290168d0b172c23346818d021a142bb522d8c06199a915c5bb0b7a13fa914c5bd0aed489e30f86bc9fff01247ff4109814246345ff810913ad489604f80a50ccd422e22f80ce824b04940154f398da615123a0c6d31e710a9e31882a6810302043a0441d8b661072260d10d211613027b5c6031ed6435a5d2d17f174a199a64ac06d192943ce10185469e1b1b4c301854b03b211f26f0cf0d0469323e64790f31bc132562d483e6991f325464683f1191d432e19d90ca9e3b190431e86bc8c6f3c7419846358c6e18d435e522383da0dcc05d81bca44307e490fc3691e3542b60f690ac9f6303847d8521d86d6307290dc3c921b948662fb86189e2f0f4478b81e308f944660ad84db2231485e14f80f10c1a483437152158d9a43d203fc4c500d60fa203ec07f000201f2909c5bd086548462d286bc8797135c1e5520f842e0a2a906cf83051530662598c190955482e2fc911ea41307e478d4c2d83f21b3c6168f1a8b5b17e413c85ad223d477e2fc86190b5a09e288fc6c723bd3fce298838b0bfa447c13c43cb8bee1b1c2d7861b0fc21f9c3d6879b079503e60fc8ff301f1481e1d583a70ade15842f3846280cf019c23b52058bf21c92901d203161e0da4594520386c20dbc5ba5201875a12aa8ffc5f70fd147f67f98102a3f3156c2b285e69b9709746e551bf843605740b091bea3cf0f8c033c3e900ce199a8afc1ed06e602ec65c45c38b8610b28adc5bb0bcd436635886a70c45316679588110f192f863638be098370d4411e86cf0bf2306c13b81c70396436260dc7431eb21d643b1833103863f620a2cbe320ca1e6c3a3413f98363162002c145000a04fa4dac117022a3962143c5c1050d160e2c585828d771b2435d465b83e626d2246c65b091942de32e915aa03b19748af4eeb8bfa40723ddc0330f751c8e33190b6879b0fe41e64485874a121210ac2150e4525ee7658d4908763baa437d1e710de136c4bd51e789c2134c4344fc199aa479a7dbd0031f6e350c12b8df299eb115c7e04cd999b2099412f8da299b333d412c8cda99ab335466c4c7b9c0a31ec6a84cd584ce09741318cd499b3391466c825919e539161328e449d6b47e475a83f51d8547ee73e86f51b8d30e60318c38a3f30fbc1fd8edca3ef37b48facd3d04ae38e28f9c3d1187947c60ee85029a7310dc69c44fd815a13f40d351ef84ae389237ac58b00821bd27ffc0a508b2034263ccfff18f13ede8018e3e8b471b347db8618850f168c1435003a3de096480151ef99be097c6d351ed8afe0fe402b821c9c8b097c1338da098d739146354fff9ffe36a412f8ce2a39f097c1328da69c8b097c1328c8898f339146a682571c011fa63f48fd898e331c41f88c788fd31fa48e74b59813a2d62713cd191b8e095c7134f5d84b63222769c05b1eb9160e2c1857d1c0919362bf85850b16)))) (q (q (ReplayFast.packedGroup 6 0x2fdc6d28cdd0b0e026c21d825f0b6e31846f1876f039e07441208b5904de11bc1c085e704020a748a74627875a12dc16c8dea89730ea41d68e6d096e398a243c18b052510e6014801702a90fbe31384870a1210e425c82e107de18c433882531b8118c61d386711cb90fbe1d3863107de395a318c63107520e9c7298db31a0e162c21d8c3e8c630e9c1d483ab1caa0fbc72f44b98052005c0aa927111b510e61a685730052005c1d583ad0c620b845f8887f0576405c46f84d70d42064c297813311aa471c048882703da10e40dd87130c9a1bac25c868c8d430e141c581c9114d1a361d483ad017634ca326c7b10a5e12dc25e86a08c63135c31883a90c9a12dc3388e628c9b0eb41298db88c630e9c1d483ad1cb212dc7294627890e3e4a2a8c0bb176d121e2b98561094a194c17183a7075a189c31884b70c9a36c46828d6d007226d460487090e161e7c39584870aa23042326c6270c6249041f7864d04a63562326c3ef0756045c3268cd71b6a30247b991e28c9b0fbc2c581771f2918c61d383a90756397c7298db31ade341c920858b17ce3dcc6044627874e0ea41d68e591b7239846b983ef0c99154e2a9826104aa33f22a9cce304b636a2244c46101a1111e28483a7075a223c4af8969095e07bc0c98c47026641fa112cded0236111c2b0856f044a17b423085610ade179c0128291049e47d2112c0250ade0e9c4878c79049e09bc0e4827b0912099476782251c3512266938cef044b0c6c11244478ae6158415f8652886f346475382a984ca371a08dc573004a15bc1d380170756046c15f83210392093c79d8c0b18f1046e08d83a707563af476583ad1d920ea475b801f0ad227ec3d384ab0c4e1d4434682a71c2a0bd418d81c90469046e012856f07560eb42238de91bee37f421b811b0c62139c24487a70f421d443c482a922560ca41288da8888f154c2b98025074e005c1d58f3b1816111c23588d69817118c0684553862a00943b982e70aa6098462d8c0b1a91316e62d858b086e30fa62dc315004a0eac6058d3a8aa701042c583ab075a3a7c2a98e8e8ee70e9c90045539d4610dc3b989fa844b162c02082250aa525ee17383808e9b0bdc153874d1e5a22f24a4d277242903ee0df81ed01f52506006878f083d23661ce90c08d1b016c2cf822905ea0bdc3468e5a8873037421c88d924d2229a18fceed063e3af42208d26921f0c540128c64888f25ec2238ebd087e349a3e6c7cd09fd10e606d80e1104e23cc46c431f88720c7a47ac1c9049d111e21b84451a750c7e2238d3a862b0e9c1d48cb7062a0afc18f82531bd922d6155830d06161abc927431f862a0eb41d38ec907563af48e380250ade0c7c0e48293116a0a6414b824f12aa20d4718823d2512243c27383751eda39f44a7825b184d0c7e1d38dd5064a0e9c65883a91d6e015c8e3886121fe061c76882e72252223218ad1c711aa15cc014831f128223d415c8dbb062a0bdc0e48f111b3125068e388d50642471c0e4829305320a5c4a08834863f471c46a831f053224e61908292863f471c46a831f0642072218fd1c7127223544a08835052e45c4149831f10c125068e388b512aa03d414f8f4310c207cc923818b129d24e62b980290572399416188d4926b17e42fb88b924d2256a497d00900f522f62cf91b88edb07ec36885430f921dac3e185ef0f7a3d643b6806f125e219436880250ade0e9c1d48291049e482449a88bd129224e462d4935804a15bc12783a7075241f449a893984b638d249ac8b504b62f8a498c909177e2602497c1fb07520e9c206806f0edb1db443282911d2222f2495c51b1041243614b829291e70ea41d5919885270a4c4a048b383f603fa445c1fb10bf41e42a0479786ba3c7a383c1fb0b450a4e4458fe5039222cc1c5879711e61afc65c892b12720a4c38387cf0eb2412a383c52d0a6224d4614892e85270a4c0f487971256312449c42939fca0eb41d5890d202e24d40c986bf11e60724459838b0f2e32e429686a5125624e414987071ffa24c40ad885f22c7149c8794ffd82ae4a2a7f2c3ab075a19ec935492b99721afc47981c911660e2c1d583ad0a5607c428d892b0a7e1ef43e287cb221249aa65cc1c911660ea41d585f10bfa11dc497492b89a61384498927110bd20c61d383a908110a4e0e488b307520eac06d80e1052620c23cbccb90bca3f94432892f0f2e24ac41885211f7924ae1d683ab19721794432892f0f2e405c48681c911660384495851d03da02f47fe4fe5997217941d483ab24ce24e40f886c3125614740e488b307560eb449785410f7a1efc3ca87150fb631748328935202e24340de844124d91e5e49a892b0a3a072445984170f2e1f5265cc92b074e0eac49ed1631d8921961d483ab24cd0a4e8cc892e839349bc149894103924a44947893d0ac215bc1be85e70bae3a6a0e4d29124de0a4c4a0928f127a1b04934892f0bee14c44458029003e1584012856f074e005c1d583ad202e24d433c85151fca21942f385d721921ff423380b3197207244798724a52349bc149894106e6222a947c29524dd49f693d927d11454a362d98210a5170ea41d684c8a5130eac1d6890f202e2532943c3a9075a05640ad8901250b2efc4be52838bae441a937c28d24dd49f693e8992a503220c5df8892a4ff17dc2d1851b24fb) (q (ReplayFast.packedGroup 6 0x46c04885090ac200942b7801703920a4c12783b3091217b42a9852501ca389c1ba84b48767024418a802518ca31e208dc369194d032e0658091004a15bc25282251abe35d41718d8106d209540e4824f1ad10396048923b01ca07dc42840cb8a7602441d583ad02361dcc17282e71cde392c28d927b06ba405c443409180520e9c00b83a9075a02440658bbf22ba132493886a903ae12a4255815505ce236214ec84d11e625da065c0cb075a02441d384ab02a212a42b985610ca5032e04880cb087225f487d864d0525032e1d383a9053a1024065429d8ae615842b7856909a2137c43440cb92961354430409181220ecc318409181220a748808025002e149c065429d87660a7426b86a10f4e02443d080b30a1225544ab888d0baa1d4424347a78d4210d40488025002e1e9a3d0c6a1086a024401280170f421e9e065840b874e0ea4049840a8f430ecc14e852109ae25323a8c1ef0d9e468a350c3b3053a024426b84db0a4e1a82385c36b24991a86014801f004a005c06588630e1625121d9c3a9075a13240eb915d0d52024401283a70dda0ecc632840a87670ecc93886a110c10a7644987a112fa07c43a88293012202cc1d483ab13021e9c07a829d0faa14948cc896b0bae49fa3eac97d13021b0c44981f10a120eac1d6895d0a52175480b900712291e9e0488025002e03223d0c4870ea319343a8832111b51d4604880b30a121d440a885211f2626044bc864711261b2c0c9867903de0dac8534751a30e4642326c5730ac215bc2b4832510d112d633d86791231073e1c2838b0392231a048c1cf012212d431846278d9e186a25cc5f70bf20fbe4b89269118d073e0488439039e02441f784d70a4e25121f7c09107de454421c43ef886a0fba21cc4db09ae19321f7c3a70756490a048c09124e210e41f784b90c4e21421f7d27107de0ecc32688310d4313844a743efa4e200a400f8025002e0fbc293886287df0fbc29381eb0752457435a83ab075a13240f1847f03ba1abc283838903ae1aa44af895b12d214b40c986bf0cf215347ea8965107224d406e902888730ea4048915d07560eb426481dd0d5e141c21a852908720242313c4e111350ece271927109ba21c20e7c095238d02462b985610ade15a40e7834d076625f48c884e110d2224c4be89810d7e0eac1d68091202e149448a895d03223efc455409192fa14244bc80910a510ece4c086bf069a14242938521112625744bc867903260ecc41f81ed017a19c485343b392ba0e9c1d588a6839f26041d982931126073c15085730ac215bc2b4862712ba1a842f2886909c2062c4be46a18ae615841d383ab11b6194c1b8864b1e1e3a1421d8e928c4f224c28485730ac215bc2b485270a4a25f48c8897909c2024443445e582a20ba21d9c89313020dac0e78509076625e42908fcb12f90ece1b581ef0d960a843388321228a236c09982e8839f17940e78893039e0ecc269889a89b307740c243b38a4e0ecc42884d9106222321d9c883111d073e3d387d5039e1a843a8803b0c4e135c1d987770e1e1e8426d85090a4e14844b4895f0d7e064c41384a510b11e9e3d087d509b6073c3d3882b017a235443b881d06d63f5436b829291ab10d4441c3a707564544921482b8a4e20ac4b447a18faa073c3d0862701821e9a313c6270d4210ec3a847a189a61e840c984db10e2135c28483a9075a264c35f83730d421d4401d83b30eee1c3c41384a502a2238c3258ea1096e3a2a413c6790ae615847c988270c8e194c34982bf100e05043b0811709d91f562f281cf0a1215cc2b0856f0ad2220c8c8897d09c21b2443487d512ba14944bc80918d9226041d383a90756102c23380910b96457c41f47d592fa07c428483ab075a10d44c08529202e2454863835f189619ec3ea48ab8e1620fa441c981074e0eac293895d110620fc453d1012485220e1b991bb0a4e2572415c36b1055209e1d483ad104d2166223882b9eda0a4a413cd7b096e35fa3eac75702661ff47c986470d251e9e012856f075a1e9c25b8ce106ce09540e4824f19f51e9e012856f0752337412a836711ea33da3a8c3a707520eb43a847a1874e0ea41d583ad130a405c292891d12c2264c1af86270d4210ec3a8ce7b096e39d2385c091238d1a861d483ad1a2612dc68b468da0fe4822326c83110c118c61d383a90812464214ec97f053a20fa313c3a907560eb474384b71d1917960e783a9075a2efc8ae84c924e21aa40eb88d88973149c4474439a2ba1aa41d483ad1dc6132220bc4170fa90fbe1d483ad0992075c8ae86a924e22efc42c84e1120215347ea8527120a20ac44188f712122f4483b81c91155073e1f782bf039e49c421c85730ac212e20e7c3ef057e15cc2b081cf0973194c7c941cf87de0afc01483a7002e0eac2528155039e224c269889b0a4e080c2a6888f1146179444f864b1da9073e1f784a51272073c3388573057e00a415c84b9062e23ea0e7c2bf002e00a40aa8133069a15cc1d583ad1e86189c15d81cf1302405c4bc900503da023c41f4627846e31da2dbc1ef032606ea0e7c573057e15843298573057e00a415d833306520ae41c88cc5004a0e9c00b83ad095e05548df81cf0b6e12dc6a38dfb04ae390a2dbc3a91a6e379412b8e36839f0afc31382d9003e1584012856f074e0ea41d58dd11bba) (ReplayFast.packedGroup 6 0x19ec0c8821b05de04cc26a91430e2a17743df88b71026105a1a9c21b04320d4c1ba843886a722942058353082f4254462440b919a21e410d88b723c2483c2ee80c11a1a0b0c6744353919a192c4668879062a42ec4604315834a0c52103c1ef06a63c6c3b187570322233433d9049040e2edc12f9042840f081c81b43ef8c0e0a2a1d9c6990d361a5a1d6c1f1160507260f58c4b0a361d7486387c502ee07221d5c6af0d520dd4843834687530d1c1a183a78b8a30021afcba1157214545cc431f9a2a3a5c0d88d7c862b086c10c868906950bb60f781ed105d0a5600b81e301d603bc0c4812503090a4e2f38fb6844b31ac3d241cf870a064c5dc41c98d8614fa0e1c0db0e3e488a0dcc035125d046e0e18636819714c408d409183f6120c05f9084804b172c821401f8f3e443a00bc01f002e1584012856f01960e54048415983f6491a065c93911d9005e00f801706de0dcc43f40178ac2005c14980250ade02460e48488805308d411c4017872a007c2b985610ca6005c01483ab075a032c80b82bb06f6394404888e310fe146c65340cb803e49f40488ca70642238a00bc561002e0244012856f074e0eac1d684a90a42149c2f680d1063e0ecc46b888f049e0dc422381c8803f02442b080250ade0e9c00b83ab075a007c0a880cb095612bc28485210a4e191c2f680d1063e0ecc4b4895f111e093c35f867906e607245ee8c46819702440658159037207f4361905b072d06e60ac801f230e032c0e4829304020a640e78295073a06e435380250ade093c361852b01220eac1d6822521ea405c1a487bd0f7e49f4243818d053b1c549114295839e0a4c14c81c906ea0896112889f1196248411e875e844b024488687bf0f861f6c3f186c30bae200443d88af0a3649b20e7c293053207ec0dcc091052e20d449588490b5e175c29e41599146032c364801f230e054404881590372213487a87c30f921f8c3b581cf189a1db44cb41cf83920a4c46782991e9e265a0dcc1ff011e19ac484831b1219056636489570b5e265c14c8293063624240b081b902b2023c64341b981220e9c1d48ee082b3420c42640cb803e054404883a7075a264c44d8315095e0dcc0478091044a226c0128017108a032405d8d1905c6342200fc0cb02b2226c00f840b0529007e0ac81b9039e0afc2b0856f003e0fb42f3829d0bae227a14ec091074e38041298ece839f073c8808820839f20c407a801f8122007c00b8097062906e645181598196073c4c981b902b225a20dcc527037249ca0e7c0cb02b20a74438896105da211426888c711e625c407085fd039d0bb617681cf0972263c43289710bfa134446341cf8d7e07ac94381cf07520eac1d6835f130a149485a84ff031a07743578677099e46dc4be435f8d7e07ac94381cf07520eb429686790326074c81487cb1202195c94242ed81ba036c1f7429d874e0ea4204829581220c5400f8561004a15bc00b80972202179c84983b283733ef49034159886a15842b783a7075617b449e40cb874e0eac1d6853b0196056414e81b905da10d41af90170a5212c40998295064a137c149435f85da06e40ac829d01960d7c192829286bf024428d86c303e214fc3df871506be04cc14a84d512320dcc20b435f886a14ec1d383ad096214a41af834d082f07c4361809107560eb47fa80c10cee459c7dc435f872a0724048851b0d8607c429f87c30fc61efc3ed871506be22bc14c880112410d7e1af81bd24da172c73b42ed837202440ac829d0a361b0c0f8853f0f7a1d5c06583ab075a105c19281c905260bb445c895f202e412c48842ed8122146c36181f10a7e1ef43ab84b51186137c09982ed20962462176c2ed063a23fa176c37505560bb226fc0910a361b0c0f8853f0f7e1c5426a891906ea0c7493a88fe89ab0d7c7cc44b58122146c36181f10a7e1efc38a83a707560eb429284b1216a13fc099818d03aa1a9c0dd834d0739105e048851b0d8607c429f87c90ed6105c6238292882f064c048851b0d8607c429f87bf0fb61c541b990e124460a6414b8848852b024428d86c303e214fc3df8715096906e60488159053a146c36181f10a7e1efc38a80cb0052007c01280170372218c20b886d0cf2064c14a84b586e6307214ac37301221b0c0f882951f71105e1d383ab075a405c292885b09620d7c0c8813303750a56059801f002e00a401288630122146c36181f10a7e1efc3ed83a7075606bc34286948373024428d86c303e214fc3df87150a760e9c1d583ad086a0a5440e9279017a216c80b886d0a52064c0dc84b0852b0ea41d582952332219a14ac0910a361b0c0f8853f0f7e1f6c38a87bd0f621e541d583ad082e21b480b885b06be06f493691b3088221cc832829510a90a7614e8850832f065c7d5429d83ee0c940e48293053a0a5c410429d90f602449238299113d056645183ab075a05640c981911316405c4924159812221dc0fb86c9096a142429f87bd10ee05640fb852b053a233c268c32503910a761c586eb01b6038414e44b58196460a0acc3a9075a056c0ac89308197032c43b8561004a15bc19281c90526122612783b301cb0a642f340cb819603941d68133074e12aa243c87b112e227c243838b0cf24812243c3a9075a195c32c928088730d0c1a281d50d4e0e7208dc5fd0fed039632380910a12))) (q (q (ReplayFast.packedGroup 6 0x33d42b444ef85fa070c3b981030ac615c410c8e2917c6244c2778e2d04d6179c9078fc70add13be0e185730046086400a85d719aa247c0648cf524a90bf625a85730ee6070c17e8103111222544428679047a40040cd8c1b0eba1d6c3ab889d0ec21d143b184ef17c61d7c20a925511210bf60e187730ae612d4081821905fa24cc48b86c5047a46048c982651b410bf60e187730ae612d4081867903260bf4485823d20961d743ad87570e321d843a287fd244613bc21c882f082a24ec92a82ff97c624b217ec1930ee615cc10c86c503de0bf45db41c38ee615cc10c83150d32070c17f88fd110207bc28a924d05fb39145e6427185fa146c13842ff8636070a17ec8950a1a2262138c5151305070e10d82190686063434c83150ee615cc25a81030716008c10b8015126623c4444852d0a2a09c441780c905da02ec0e18ced05fa340a138c4b5043608644448573062a24cc28a852d0d3223c41a286770ee6085c3d082ff0ac21dcc2b984b5043209c471685d7053624ea138c4b502061dcc2b9838b043609c414d893b0d82175c34a8e4f0ea21ff217fc21b04320d0c8f080b3096a22242b983151266145434c88f103aa06341a286a70cee1dcc081838b042e11842a58e4d1c52384449b82ff04e21b0c38d47a18ee6158c2b8821917ea3f023b9c573096a0da41b988888ae712d449f857306ce22822b9c1030ee608f449186990ae51dce25a893f0436085c10c8e0d1c3a0bdc4838c77064a21d23b6d0d52412210a3b5c7631eb21da41c580db03f21fbc18081d28ebf1b149048c47103d1d4617f872485e3086c0df83b302660bc238fc79b20c91bae36991228d431424286854b11311a6610d821704320d141a186af223915867068d9704b2384a268c103042e086411e835d1c1912d614b86a109a23db414c86990ac6008c2b88219002a179c0648fc106e631e425a85608d430a6434c86eb0d422392375c5750436158c3298e508d4320947b688e118a621f234cc6990ae7241c2ba821b0ac615cc26886531ca223a234cc21b042e0c3418586a90d2f075c1ce4573863a21d22b7c885017620b22b4d20f1f8115861b9889889a3086c2f244b589c2213a235c21b042e0e942ba85630ae215ac63b886e88931b342fb8faf20f90ca66b182c51b7d081e1dd846a82071a5c1038103051e0a344178291108e0ca441683150ac221041a68fcb0a1e207a194c4d1107617dc0fe8023043200541a884490fd1040e08180f50d2e081c268802304320054148828d127624b419484498192400a194c0dd0bee1b340fd8619029e3eec3f380bf0e061e6c4948101184201bc1fb83c91ff6249a081c697040e12d4194856903f61b442688fcb21aa3d1c22487670fc61da438182190ae6035471985f10fd2186c2ec900312b202cc081806f0add15ce0fd86d11f9643547a384490ece1f8c3b4870304323f4c080903d016601bc4ac90030c2e15be2009039128d15a610383950ad10ca619483950d420a442b780dd0da22c2c05d889c896b1a5c1038699096a0d342b08291123d12d610386970d323f2c14884b5123e0c542b946a189a20a444b946998da207ec26886991f9643542248913062a25b4287889088931da43cd87030a12492c61691ff205e3a44610844900de0f2420889428d3313441a685611226086434c814f04ba098c6d346998432096c1308da68d2f12d410384d112de0a444c6828d051e24dc4218697069a0d442b0891a8d2f07e42fb82192496473c3f446859dfe37bc12c8e3a8a5f0d545e6852e8c9b1b1491046379b6e0b146ae463181662c2a243c93b0da2265448f85630ae2179c10c837d113a3f0428d84868ae747744c64569869a15842b4888906b6242a2b4c35106ce221225ac207096a085c10c85690d560a2c0ec8c488adf24ec1a8891e8ad3448c25a4561843608641a1834503be1ac4719453f83b23f7a29ec1f923fd14be4208315105912d6103828f040e46a414884b489a303c43068e32896b15c42b185e906a512c69078fb686a708647db420786a621e4466820706fa0c544608353116212c436281930a2a154441184d1179a175c25a44df862a0df2268c353116207bc43c42078046005443c84d10166032410388cc89ab0a6c2f444d18962086489e84b11a29133e8f78d1489730a6c064420789620d4c45886c5249a230418a88ad2326081c28d88c4896b0a6c46444b186a622c41b488cc890f02cc8c9444784363ab46e482cf1c99102e28c8fca86a70a5c4118217053223241a988a90436158c0118571002a23342f388790192175c05d8cf105ee34321a9c21b042e0e9445f830d0616195435a81e3119a121c2058353115a19ec35f82991192122422388530a5e0d4c456838710061ff43d68725223217dc1e4847d1175111e10d8217088e31dc45444898d82175c348444790f20d4c45688cd0cf60a6446486c7090e102c2b18571042e179c2eb86910ffa1d5c625844705ee3672223c48705322324363840b06a622b4466867b0bae1a443fe87570ac615c42f38353115a008c10b801510f2312c82482f704ae111c678440b8816121e1a988ad06b621e2205c87908162332223c297019110e63609282882f086c20b440b8c8e086c32588a50816214c20bc15105dd102e205851b0a3a231484a88b6881707ac35f8353115a) (ReplayFast.packedGroup 6 0x36c18a8119069a02ec8278fd30dfa1e544c8893f12ea262462e909512cd016600e8315020617e402c80db215d01663608119069a040c42086790a2a175c846401d8196016400e8119069a063c09b813b111222147e5831504e2228209dc1fb02320d3408180bb209e17bc3e18767188a435449f41378206036c08c834d113224dc40b86c51321032e02c801d02320d34081838b103e20ec40a8843105a07c429880e10bfa0c5442081930a1e032c1ba884b104a31143618fc50cf21e6485d87bd09aa3e442ed85d10e4a19241688419027604dc2cd8210819704641a68fcb105d016602c801d02320d34081881f1076210c0f88191047a05145f184150e8e1d0c3e2879b17ae1d64775903b0d3619dc33f85410a86210428484bd09fe122c41e4059803a040c02c896f113208f40f680bb17c6408482740598206036c02c8119069a0a6411f8891019624b211fc119069a040c11e926517c602ec7ac8fd11111063e14c8059913a211c00e898d12e601644ca40cb8da2205a02cc0bb21a50076011810304de007407982ed0c1e25cc4ca8847113a07b408185fd0a6204641a680590196261c18a891f0cf6064405d903b227e413a065c847113a07b408180db02320d341c585630ae2064c33c8515019624ec362875f039e1d8c0ab87250caa1dac3b98902819704641a6810306ea247c05d903b1eaa1d7202cc995108e22740f68103103214cc1c58575004e008c2b888e5031e0e3410486d706f6247c33d819100b202f44b1823f034e1a2c0f386bd02ae195435f80ca847f148c87d4059832207b4298810301b604641a6838b041a03fc83786fd0dfe3d643ab87950e2a2f8c7d88c4b20ca06f40db823f00b20a8c28a851d02761b843c4912a86f707b40818315130e064c28a80bb24463eb4827418f91ca2654423889d03da040c2fe8531103204641a6838b06f624ec18a86c50ebe261c65687690ec61d9433c8515016a02e438c87610f363d643ed87250d261a540c785811fd23bac7d8859d0c4a4a32176c2990a9e207c176882f109604641a6802304320054064837d062a210433c85152006410a2a7c4b90232008c00a829901920df418a871f10560864801854f12ea224436288208e3f040c06d8889127e24cc0f680bb0326145407f8fad2445153e10c900302320d3408181f91056153c0c988a10ebe2f343b484eb0e3d20ae08180db02320d344c48895104f1b1440b454f83f2040c2fe853102320d341c585630ae2209c45086c50ebe19e43b4876317ae3d64392815717c619543b587730a9d209e08180db02320d34365881689730a6425c48238206413c811870312461f9c400406b80d630d2410c51522bd207605e8f54902f02ec58548139c3a36bc12c8e4e8d5b1214356480f81de00aa26ac19303e249220a0c0a50096114c066858f0b7a1352000c001001605023fec1f121351fde290854b03ae43322efc1f300ea3d2c88f45a18bbe22f2092c5a12421005e00b81248d03005c34047d5802e48ba3d3c017203d1e9600b91e8818f005c06347a1802e46f23b9c01714c91d6e00b8bae8ea3005c6544745802e30aa071c01701c51c6e00b8fcc8293005c0a44699802e3d1233ac0171efd18ae00b8f848c4f005c6404615802e203a302c0171e4d17ee00b8f2482cf005c0b34577802e3c62015c017005515ce00b85768adf16bc88145698c2a1a8c33a42d18436085c16f82d08a9f04641a68103047a23bc483831506ea220447e854f11e115862878c24842b045431582148a9f07bc28a870b04be2f32277c03b19c913962fc862689a301b488b44b98702046225ac57f182102060af8080890f07f47694447814a48fa156c165055910e62288f488857118406743558c0a10aa076c01704de040c0764331980e12ca17fc39513e10bf60f588128337066c85042f181ce199a167c0bf0bb23d32110d0d51eb609e20e1c103033309bc14f411b8bf21b348398f688233040c10d8023041a086400a84b50ae61dcc0e1811b05e20b3c0648cd506aa09c417e82ff09ca1b143af823d09a219ec3b187651c3a36846798f590eae1f6c01c8be320960cc434888171122072c08c81990a9e108413b82211c4617ec4a04355896a0b3c00a802301920bc43b98573020608641aa823d19e610e444480bb105d10e6081823d0ebe1d8c7ac875717c640048258895185222421aac773059e12d40e185730206242c416856f0d8a32b2167c2f1246a046c0e1857302060bfc11e829b059d0bfe442851b12350bf6444851b126d0bc63b9821923c215a2167c1c30ee615cc25a85630ae208642f38e2d0bae121c4c6411b83861dcc2b984b50206008c10c8015059e2224442823d0cf6306c44e811b0972335208dc67b0d8a0d5408d9042859f0bf40e187730ae612d40818219059e242c11e8191209638a43ae875b0eae1c643a287fd244610e4417893b0ac20bfa167c2fd0ee615cc0818219188e1d8c3b28f590eae1cf482584ef059e335412c91e10a4a3722167c1030ae6311c3b18f590eca1cf43ab904b09de1f6c3b4871903861dcc10d8023002a0ecc3238447059e03242b782f11e1e2342223c7730ae60ecc32381c31b92111c12b82f111a10b3e3b9821b0ac615c410c829b0bce3f046e68e4f23c2042c167843508ba2fba2b0c7730432005407392551f46)) (q (ReplayFast.packedGroup 6 0x66a2d0cf610b7e119a2cec48b0a4a42f22cdc20324c51606076828a8aeb09ec2e3406980d201940f3454f80ae0fe40ba803100f515062c38fa08a7f02ac0f34533a0a22e1c2ee8ba2827f04fc0bc817718fd04fe79a8c9280d704fc0354125827e04920abc13f02ad14c609f902a8a5f04fc834452b827e16e228fc13f1bb513ae09f918889d304fc9284393827e0e4a084c13f0211137e09f886a89ab04fc8c644cd827e3c7225ec13f0c6912ee09f8de0897304fc5ff44b7827e18fa258c13f0d3104a609f812888d704fc831443d827e3d9220cc13f0b4d0ede09f8f4080e704fc039411f827e047a1cbc13f0d79079e09f81e686f704fc03583e683872b3c0e1435381463192196cb2509a62c8218ac739076d0c06010825085470fd415142f99356134c4d342ed808a02545f842d187fe094a030c1d10f3e0182151c4b705461b94887423f8b160b5c11f4155808a0552151c4b70e6d0a4e5ce850f157909c626e84d3172d08fe87490270e65088e010849284431ccc2c5902721d1034e2fb86cd1f92034c30c421581ba17dc80d42118bfa0882106cb791551074e14c8aa8838706ec564850d158506ee287851b175106ae14d80ce804b0094311419b8756461418786a70d2d055e310922681cb17842f18572819703ac0778148803b0af415c82e3179d005600a884b002a032c4748015003a07b4450401d802a046400e892306ea228408180db01ca1fe403791da81cb24fc08c834d0bde1d9c3659208803b005400e819111410076081823d01b608640728c1702060e2c10d821703a6055c00e830b120d007617c801c81cb040c11e8119069a1d1c3ae82770d3e40ea00ec119069a040c1c5821b042e08641968e0b0eba0bec0e9401581ca0074081826f053e00740cd8837108e175c36081030bf2032c4128119069a0dd441680151e3d066e42385d70d82040c2fc80cb104a04641a6826f053e0dd4416881f0a3a3c7a00ec01d033608340cd8837053220bc3628119069a210c3b6851703fa1d943ed85dd0a5d066e14c882f0232066c0d581bb09be21020ddc119069a1b143b687650fb61da438c884303fa032c40a81030436085c10c867921b614342978ca70b021a4c2e8826504be11ac40f8d931b3e20a490e8223042906ae0658825053220bc362801d02320d3410d8c29103e1d7c42081ef0ed21d9433c851503261c643ed81bb02660a4a0cdc299105e00740cd88431852207c385884083370a6441783970ed21f140cd883309ba0eb440f419b8196209414c882f072e1da43e2918710360bf440f40e583860a640d580cb003a0464081801501ca0dd40cd86c1113a247c0f680bb2096428c0de419b8206066c1088c29047e227448f898d0176412c8518fc2847f04641a681030bf2175c7ed8f1f1235066e081819b1042064c2eb9223123e4504389419b82320d34081889d03362212108c119069a040c4c389170bf2175c78f40e5823223941bf887d0d82175c18a882111b900560118015019200742b185710a1243ec138842101ca11a20e1c1190386084411f837d062a09c211fc1c3042204641a6823f11123f2c44c423f82320df418a871f0206036c08c834d104d08460d5801d0046005406486d31852180c10888891266064c28a92230e261ec47f484150a7e199a108c11906fa0e041a6821b043207e43628f1b0ed21d9438c87db0422225405d823f0aa206fc0998293031a19dc1a542938d26191c177423f8da640c2108c1f902320d34369821120622f32108c219200508369078740835708648d484b0831f02ec868414580de45ca08dc3e91861032e08d8563004615c400a80c90bce086c10c80cb05b20b1c66b8d9f04be36fa065c0cb031e051412b819984be38220a2c0cb0436343c06582c3028a33aa0c7c21b0432387c1618dac828b008c00a80c8827702cc7db40cb8196046e15f84b8819715c46318023002a03241a9409d83b21bb202cc4310ccd0076081801d00b204ec04e81fb0d9a1e7204ec01d019604ec4ba8fc91842027402c813b03f60074366852b020608640ac906d0a8213a4275811b0166400c1e481030bf20e2c10d8217073e186482f87e70caa12ec5eb815706020c4c26688f8823707ec08180db0d9a14ac2fc838b20fa41bc37e9071097a3d6439282790602168204ec13b003a032c4ba8fc900b207ec08186cd02361d1c3f38f69221602740a2912b0f1641b43dc851f0a81051621e8441184d027608180db0bf21d1c13c8c2100b63da47e4809d0d9a1f9c88583a3020617e436687e70c3615e42da874704f214ac1c5821b0046083400a87fd04be0964064847119ae18bc40587ca823707ec08180db0e0603fc08d80bb1121046e0fd80db0e0603fc08086cd0f8a150490a852b07163f24610809b087e0fdc0a284bd03a606ac28f87b703a21074895811a828b036c2fc81450fba3d647b4827922561dec39b41458bf2442c30d841d0ef6444a09dc84b0197007402c80cb0206207c62287c3026f1f8c40040cb80b207ec00e86cd0206175c82980b30c22158c2b882190525016606580591132007402c88a10d821b5c1048119069a040c79b85d7100222143ef83150fb6225435090c88197040c00e86110331016600e8059019620b40818f371095032e02c801d03da02ec4114059803a016442581ed0206) (ReplayFast.packedGroup 6 0x108e1e984230ae5172635a85c8909b156c7cf4127824e213244fc4c5081110ce231847d0865204607286010b550ade30e88108257466c31d812b024e227c15b446d892e11b221fcd25087e3aea21dcd3108763b5a480cbd5225a182417848ff86e60d9c58d48fd8246470a478c8f10b8d23ee69e8ee5087e3bd247cc519157923de34f9042835f3a5c69f81af1b0923d66a481af1b1916862b2855d0ada1682479d157066123c686e812091df0bcc43282ee91db18741be48e99b0634f40d78e948abf157c2f348e5a4521192030cd831a7a3b9477a80611de1238e3a2847c89e713ec279846491c3163c228912491bf20c43d34037a10200dc671407987e201e240bc367102d0a560ec8294839f07bc0e74109813e042246ec29b22d906ee28c81ba803b18ec00e456f8d8e15ba433c6c710cd236e0b28ff881cb039414d80148d1b02340438093002a00aa20cc21f0831155e1d189408a5b07b434641cf8a5a073a003c557000d042600c81088aa30d9c2a8451f8722147a38dd16b0e35236605380ab0971235e1108ebe91ab141c24a850491a33b9c69f843b1d8113d629484f5095d1e9e8b587a6919f2934466c32516e9208e19088228b4f28a42d3484d8256079a1a1c84d15110ac6158834291972b6c18b8ad69193059c26540b79b0637b405b8e64918f138426e8a32918b07dc51a484d862e2a62347c4f3095d14de361868e829b14dc1cb4147829a051c0154419805a10623a5c74b186d1436092884c86bf11443e3429386be143414948c384ae326a460c1dd0162181245fc361150e0da454a435186a20d9c55048bda3d643ac12a8e2e917730dc1298bfc8aa7154c71348b989421022070c0e11fe522de3618fa6867b0cf41be416f887a05ba458c2ab202522be71d82571bdd22b6208907a818f031c08848ab9ed6435c454c01907d5229e32f85aa914b163c89248a39a8a095c72048a184ae38c244fc38f03cd225644a8263112a09647154889992e222464f4883910609641318e24913b1aa45e1489b86fa0e04155834a913309641328cfe912f225c644825d1915225e12c8263193522566e58daa91270b8c60a48919a8637cc1308e9a8c93338c3248d18911f18941be488d99be098c68a486990d21e921fbcddf1bda0fdc648488984aa32aa443ce3f04aa3a6a442c3bb16ed220e6d3825d1b8921ee64e8259192101ce2fd802b00e6061243cc87910f62a741ae8aae8c7f3a9c31f8e00910309946ff487f99ce097c6d543a586ca41ec64a83a490fb058c33246e790aa1b9c1c781250dce0ce41bd434f90f20d3a43dc35106d22a9243cc36706e60d6c5b046e7849a092c2b2913686db1b9c511831b14650d861b0836d06de2aba1bcc5bb0bd90ace15983788dcf0c943734877949a28cc4fb870b148d20d641a8a2514691ede3db82db85b60b646c5487589aa2032439c5bd0ccd21c6418901290df0ccc15b856d183d21b6055825090d746b450648698092061a433c6c90d7e2ed2343c34b0d061a1a122c24506f92196155837c90c7175c7e247518cc61d42422c38f072e0ede1db884490c3052c015474f8e9e443a2e4c6af0b91209641284ea90bb163442dc52b0bcd21562e288548b93172441846898d123d7a42cc4bd1e7515c62b885630bcd215e280868a90ab0cec1264853884a199a428cb55062e2c921f3c5cf07cd213e2ad84ba909b01ac1f4484b8dae3e2a1f9c84b18e20ffc1f94833801e20ca425cd231a560fe46374849a02e14a2423c5bb108b1a0c2b945378a6e197c2b948438a362a2a420ced10cde3b322d3c5a7169520fe2c78bc0907b07dc4cf46878d0e15ca41dcf050cde3c0241ccf7b18ce05dc63a48379a5e19bc6954835864a0c745a34833824a0f9a418c6610cba15ca17cc9eb05f120be3ea8504905b324c6ff83ff1ba920ae332839690530eec2f54827872e0d2c25b8664904b0ce40f34823862e2d122d3c31d147515de1b98a3e830307640f185a7030103ce05380f281c715dc07180b0903f207c75886711d49207e33786731d51206e73c8e9907e23a2203cc0350afa01e240cc0c1017e26da40ac0bb154d202e3338c951861200629585ec8ffb2d3c18e8a3e8f97087c01684b7060a14ac2b947b9843e00b40f3860509751db63dc876d154d1ee61b4836715791ede16d8d5c8f3b0fe403c479995760d9c5b9478985ae44420b7c16f03cd1dee2c685ec8c9f193c179476b8b2e1daa3b9c9b706e627a23b6c37316e91dae2be8bc88ebf2b8c1928a06819b1354066475d916a47123accce70cde33aa3a1c12300551ce6086810503cd1cde39b8ce90af2339a39bc57f0b0a354238fc9d90636276a37fc31716951b961c0909905dd140e3ea85028dc3215c42e831d11e118d631a91268d7b0454113c2f7044d1a8689382ee85b70b5c16d8df48d33448451545898b122f6234bcb7106362d52349c167099102b605680a9097119fe1928a4285733be41328dec828712dc15c41178d021412030c117036200dc0308709028518d630e8bda865b18d4196464984c618fe1308d4c8c6b137426b8b34884f038c0158493018a1f5421380b08c5f0b5c1618d708a1b146c2868ab68c4b06840ce802a8c1f02b421845db8a8e15140eb91048ba33ad48a445b9872205840f345b58bf234d22d3c147029a03b20cdc2ab06ea))))) (q (q (q (ReplayFast.packedGroup 6 0x12c487982970946077424e850103ca0a6c288820d090e1a12106c6850dfe0c8410644179556012c0ff818902c207940ee89df052e0a3c20b85fb018a14d44278238882f046420b8380955707fc08881888053159c0144923979608e2322ca950a322d02243c645090e2caa055c0ab124522661338ce690ff31ec43f889918f52a966f88f0104b238f24efc4a70597023c0c342c9859236dc1658dc490573a5c6c282dd1bdd14468b691f91055142e14990ed09ae2ec45658bac890f14442898b38841b14ec10685190a150ad624382b491ff121c47f81f313bd04c60f18131101d28ee12c8d0091ff121c15a8a3a91931b0c2a148bf84b23882247c021091e232241ec18b070110c647f88be856b07ec41e4223844610c20a1c2b50285124e2798492872719841c94a9d985e27d231bc62f0c6d289e5138a3690e321c44b74983883208d2288c6451521070e3548982837706ec0e18ac515a214445664a63a1ca27fa46cc5170a3a2a42438c7cb10e10a1646c814881e70a14079497f92fe1322285caad0a162aaa10ac6c1042912ce3079152837706ec25948678a76219a2e0c6c5243d091e074824685131704144474384361d0a4a9c0150536254a413c38f104d202e1f6880a81c7022407147b9842e1ee23e5c21b0f95221644283649057157c8ad86d91055244e2f583bb12250f561ea8852922717ac21a83ed12260b543388a629227244c46b4a979c42095c68847fd8ffa0bfa3eac32516910f561ea87d494cb1aac83a4a639d8e1bd46fa4a499d821bd46f7497f83ba078c4bf4a4790a60faa522cf5d191528ae6f8866f1be928a673c86f51b8928961158580923700445f941b392360e5a0d7c1b3035d0c061808396944705dc0bc8c84929707dc4a5411380de044a505c237082527ee115829e93e7033c267c9f313f6133a4abc0bf13650a26144914a8b8b17144ab9212941308ac39149fb84c2095467c49f399be369c12d8dc493e308dc929460f8d52183a16ace9d05aa0b646e249eb9df6278633886731e0526d60fd914c934f211c1a449978d6a16024cacb19064a28724c9c40d226608e2259cba7096526466f682611a79263e1fc8eda87a70f4c30484768c8b2cac2858519151d176e33384790c120fa2097c645025e203c24ac7450ccd0c7e18f84950bb50c7e26384c90d523b8a0d9c1b3063d23f664a86e307f923ce47e88f2931b004c855498b9cfe08846e440fb817a03ea3eac80f08f90ad61c782b48a0f1f5428348d791ae37b24c2c4dd1489214e015880f10a521ae25482cd09250016387800489672eac2898bb2836b261443541b3836606d466642cda35612ca164c2cd05ba0b246b849898d3e168a4c3c6c70c31261626984e11415190e01a803f18fd0ff65e5878d22650dc68aa837107f6100465743719d860ff465f43578c860d5c8d28abc86af0dc41ab8b6485970b2c6ae480f81d6203a4c1c6ab0b55260630784ca92ff02c40b3497d82c6132c27ec6a90d5e1ad40a6412d825a13f22ccc5991ba51ade01d8cde8c1f1abc35a86b7029917162de860e868b0aac45886af068913a61ad837316c90c062e28341060213a2283c6810a0d25e64bc8b2486a30d445af8aa892f30c845b8497786362a624bac97517020dcc556497586d20d9c568418f83f6063a4b9c0db20d51bfe19086fe92e32d4418d8b6892df20c47fb496d86fa0b843444935904624d229fc0a70a7d06060c0828a92d730dc37a8bfc92d309646b34935960a0c6c587446b88d624d24b3c6890b8e405a44bc81913c115de2bb889713e915de1b38576915302fc4ce41ab886a06aa1aac355115125965048a3513f21b2c06d881692c7171c7db4961996638d412c8c8e902b20544ed48098d8a202244bc36914051a2e1a0868a9113225c444495f942e469a4aeca4916e1256e19289a092b302ec17fc2ff152e0c744fa40a9815210c2460c1e311811ff61b983670ff9255e05481e692ab0f5c423814c929f0a442e3494d9fba2dea4a5c1fb03e226624a3ca6309a629b2499c4af098a24ca1dcc2eb07720bca345c5c50d150f8e64a83e28dab080436a839c928b0e6c42a8396928707647d4494185c20dda123c24705151b7630686dd01e2483249fc83106210f8e39183e318761694188493da1ae154a49bc60d126d24ee6f68ef904b238e249cc2591c6124de078828a926b415c2b94933895e12cc261919c9263472c5c2492f872e0494332492d93e63cdc4f6492b90620c320cccceb033236b2494c49908c9249e52585d7149901461cd839910aa01448bf8f15072e0c244124925824e0af2491c33f034d034605180d09243136c5d8491f8bae1b04410491d8ece22de3f1891690c3054c430411f820a047a17ec5d703ee1b2428d82fd06e62f4c45b87c30cde1a7c7f8491b84fe462a48cc74505e124561b789151845245e2eb8616922b1a7c24449139882371c16a8e02922337b469e82611d29243e3a2847691a31c0c748488184c23542324cd4b11023c2231fcd1d1d5d157e2b6855e8b330fec6f842a98c7e0aa432442cd9c920b346be41838afe16640c1444591a210fe222843e912337c46a082651e010aa613382a8911b2244446826504ce3712486cde7088237ca485ccd523c9242678582651aa511162228d38920f030413549058d7e3d8a481c4d31471) (q (ReplayFast.packedGroup 6 0x40d25d4c081053d288e5119146876f1abc1db41f783ee07ac5624ad5851a2b524eec1ed03de28d404089dc80e726d429f8072974f26d40c3808b00e518ae101862a97331b4c2a549859f3a1a42498c9851261108e2118494972344cc3c68f9a85970b2c1be411b87da046a5c1c3c309510a2686e85c7051112ce25985da96f322ec899426796f2099c6e782651d65099e13082671c112de66758d5504c63482596c9b516f11a5628a86790eca1f6c2eb86949613294c52b89f91346247c52c4acd810a022c3124a9da392137427189fe944f0e8c04d8be88fab1f54513495992b2267232dcb2d0cb62a72015c085011600aa4dacc550ce6313a4b6c28b126e30e212ec25d04c609546b5425d9ac609746ab48bf9d0625b413188be92db368c12e8dc2910f221c6f949699b1225a46ae4031959a35740188c90920345fc1c648ff9846175c3608f668e6b1174067457785c62f92011c0230aed07860ef81e0896315f48d0448f8026123a084c093120100b60168108856b00b425842b1808e1cd20cec19d056103ce47f853b0569019603280f2848f181c123495585362c2208fc02d023d07f60fe853b1d0202044da438f871e2552219c1df086525164b6838088d70464235438d871a251217ec4e105f904be10d812e90eb00b443a4b81882a3fa25bdc3e31879152e10185210a952de629f824e965b07ac0f681ef133d2c2660989ea86bf163c1af48af915e34fa421c8431e092b36019803d19090b766c182dd1bd9182636486cb16e1162e0fd902516590f7e44b8d3c87a7025c30484770b5208e2198c3311be215f46e943318afe162c76140978ad6182423b83d305e20f7c33381d901d60cc402380968663182423b86e307a60bc41ef83db0cce07640758b09159a156c2b285670ad62de4198862b06c90cc621a862b218a26341988653057e235a5bccf330bda3eda5b2c9c901762a2204bc62b012d051e0a390c4965744940239163012d2c2630482f10cce1b8c0ec854d03160a7a566c6090aca171c566496b858639aa47cc8f90a3a145c55c48f991f22e82451c8a31be922ee79587cb0e451d2e89c8bcb061919f67cd830c87230d5c1498ea2805b317c33e83ed005a087c11c809507220afc25388ba87230e441c68a128cfb313c016821f0472129c3a584a70cfa10d408580ce8cfb25ac1c8838d1045065633e82a503292976584831b16350a2623b828908f1241613d823883c307740f08824834706940d18b2a884f049c4928b2b06061352094c129084d21de17484a705d520ce5a5923284872d7c12182ab0d6a1ac48b745778ae619d412340598da614840c580590dda07a48a885cb0536225c3b681db064a21da0edcb7516de241455340598aee14842e786d30dda07648a881db0c3e01620edc5cf0da61bb40ed81d90bda0de42de922d14720f1c419831e947317447f5837080b30a6c2ae858f0ba20dc47f587a900b115de36986ed03d245440c585090536172c2908f7d16ca28e427185769473138c52e8a39179a45f251cc4d71471297626b8a5c96cb1db443b84db17062e445cb90e316d913f627e84c696c307640f1818493c7278c26989e485bb0b7474a4b5f80420044121858096ab23042e4831096a313445e547fb896a05d43fd807c8e6b018c2038096823f047c39a4b4f885611848474b4b88b617aa5a4cf8907052d1e22d88a49673114c29a4b3580864184406809f09721ea20a6c14d13bd2cb607f88b311fd2cae015823105792c96116829e96430a7c140c2810471069e1ba81a6960b0c1411a46818862207a04ec6810139230e25290fa84e70d1445a823b043e09ca2efc0db0bf2177a04ec3d11e2e027423e468187a21aac35a904c877b108423290a907a60ef4340482d913e12a212dd13123d620b4130825b118610046d5493d927a0aa20d9d0cb03650fbe60983ef18c52c0e6648cd304b2331a272d1d109c923164628b7b03ea2952462c1fd11892b4624685da8d2b1b1434a4acf8e0203f2221c44304411fde290848b0fee152c357912e959b452c3334a4583aa1412098c1df02610e261c48385168912ce1ed84b2905b47ac89882611059230e522826111852b2e1e0804e956f071c8ef411f8102047a3bec58f0ef923d655b90ef11e92ade6c08d1903623a8a557c5f90fd12ab629481bb1d2d258e8fc8beb0dfd11a64b184688d0f47e42c7857117d61a1a555cb7315762e6c3858ba28c7b18f42574a9f9bea3c141328d448d1712dc34583968c7b130c2d2863d0cc9277e09283e8934f026c20e48d996ea0c6c5ab485d842e01b4015484f9dbe33046f991ed1e01210e72082591be91bfe08c89a68cd72dcc8eb8b9e8c8b2e848eb8b7487e7087c016866b1eee12ea1acc22519b20ffc43f42cb85c61a1a0f2c1e51571023e047835883cb475c553408f9c6a096c1f94081a2e2023c08581e508260a5c0f283710eda0b2c04081e506e20a3c0c38151047208d42b3903f1cf23714789825288630d8421845118a22236432245119662210c59642cb852e0b2c0a883808a030c6c58344e989d22af41ae8a9e890f23bc1c0408f811e2aaa20bc29707010efe294886a841b1abc353885c83cb023c0f240ab872216e409380aa83ff2f547f5865f1ef107965558c4303fe06240b0816302be07940f1841707760efc8c38d2d0946) (ReplayFast.packedGroup 6 0x10448ec841310523ce422d854d03b21b4c400829106be48b4272c35104710e1614d80931066104a1a8cf9b09862e421a2cc0d0dde1602153c74f054d059624d885680270ccc60f886f0ada0aec662801302ca1ce437742738cda3cea01dc03b006a0104634426b899e2554446421186f2055a0fbcf2b07d6169433e41d391921b0c4c241bf96ee47cc49840ab8c22175c04e8a35188e1d9c3f187650e7a1b141b980ab134602ec90c826b149e0a7c11d80f10c1a437c41a40ab8bae02744ee8a3506e602ac821869f201502ae284851b2466295204ec09d155206fc54d80ab158e074c4fc832315160a340cd8a7b15423cdc56441d3813a193455441bf813a2aa418e83848157074c04ec31b064a0c8454d89f9151607dc56281bf156202748a88ac6813b07dc5628203010226e40b0809d15820f2c55f821114f64044115893701e21aa4185854b015508462d781f9072a036c2d684e5043e0d3445a835083ef02044dc8395013a2b0426981f7158e475c90a834d06a21ef445a83451eb208ac11d8f6914f507de04e8ac109a602044dc86cb052229ec06d839521ea475c3de834d06a23d64139409d813a2aa4192872513f1027604e829903ed027604e8aa904220c944fc409d853202741c2c64d13f10276563809d158a19544dc84e10709027604e8ac88cab02044fc8325052e2aa2326c64d10962b12326c29903ee080404a8ee91582134c14c8ac7010226e41c2c1590e4d08f62699214837f0c6c6018a9a813b0274563829b22a244ec2a68f390da626e432d8aa903ae1424290864d070a1b141b48ac30ed21d8c3b286790ec21f6c7c08a8b047a06fc2f88024847b142432a865909962a6c240915922722a8204ec09d157e062c554821113f2175c0fa83690a7a26e491985090a422f3456141f7958e2ac436489f901020a344dc8a7b01b6482c2d687e10fba087c3fa8f591ed207dc11e8aa083ef07dc7b685af0d8e0dd45458ac9062e192c54d91030e462b02364c297051a26e42ef8a7a83ef2b1436489f903ee2f842fc87268d9302044dc86c909ba43d43e187e305322b1c2d78f4f0e4f0a3453d4725872a0844558872506360c845628a9b1516137433188b106a2475a108caa9010226e40b18725158a0c6c1908a9b15161c8c331901123e622c410f8a7b157e0d4406d82108e4b166c1908151151513660ea84d88e3b011408f810b101a418404f84b88e1b080484847019652175c5934483959e120a23fc05d08fd1ace3d4880c8d4b138c4fe458989c6135c52840338066320a1dbc29b002a0edc41342df807a1624396870d0e4e1e7c16f86b30efe14543c943098f52010c4eb90610f6a10f213fc30903cd09f613f84df004209f409346758146433a31ed18f16fd189e11c829113050e4e1c9802284fb09f412545c38e0248522c5c0db0b15140e14d80150c4d13ee13781030ce909fe13f917e89f345dc270890289ef21f47a9444d90fa4422216c87d20dd10a643e871c862721f4352422390fa1f3a0dfc87d0e49017e02f90c480132acc14d835f0b7a102403180090ef6173c00a808d037e10b41f5882d044613ec26181568447415428141bf86be16f4204877b0b9e19b41e881bf059a24020dfc42910d502a641b82530eb1002614c835f0b7a10243bd800909f2055c4a7837d07020d2c44d82e10c790026284829b15660d7c2de85ed0cda1dec1f6861f0b960d3420a86af09ee3dbc2e180a9066e11f41e882230a5245442a6818b0702075c11b84af057e0c4c09982ff106a25640df87170e7e0024136825308992ace1af841292031a3489646d18eda0a6c47c82930da22e844f28ab916e22e1405d86c51616035406e8fa317151b4614988f90eda0a6c480851b13d22dd45c480bb0da22c2c06a80dd1f462e3a480c1fd052623e43b6829b157a26dc5538ab10b82475c3b48703120204040378ab322e62a72559caa706422a22480c29b136e035406e8fa3156515465d089e515722dc436288170396154243ecc510ce6315a3fbc7f70d521a9c5d847ff849a240427585650ada058443e45dda2f62cbc2ee8b428b8b22345f684ce87cb1ffc2e2844480d701ac1f2491d923a1932434c04310d12f0e2109266977f07cc05d819106b603f40ba81b6977302b400b45a38bae168a2e4c5c9061d0a0e141829e84bf2c0c12f82651aad2ede6c88d6104ca33425dacd8f199e09946af4b6596ca27264e48b0f164e492c58f49b5812e44b49334925936a2492094c9b50251109e4da8426815b26d40564b35936a2cd229fc9b50a7d05364da814c89fb26d427e4051936a01420d9c9b50365277e4da89de8d1726d43454285936a0a122e2c9b50b890c064da830092fb26d44be40cd936a0332497c9b5125d049e4da812690b726d442d420d936a0832412c9b5104905be4da816e8a1b26d42864859936a2162034c9b500d120064da88008e7326d439c437b936a0dea035c9b500d504964da812482af26d40ab4531936a14c2297c9b50a5d14ae4da852a89d726d427544df936a137a26ac9b509a913364da84cc897b26d425e44bb936a12ea3d1c9b50f4512e64da84b8896f26d425b443d936a10f21cbc9b5072d079e4da81e68ac3064c2b04bb388023ae25d8d0cd091647c25d7c0dd0b150fc616182d71aee35b41f88d6e975b02ec55d4bab83e6))) (q (q (ReplayFast.packedGroup 6 0x30cc38d405184f60142130c01108b9010620382608067010401941e183aa0782013c027091d109e10d84268347086c0d144938c82124a2e2c2ab0e95051e00a81468b5b0fb451c45a185560c2a2c4c38106fa0cdc177414382860c1416c4563897a48a22a9d12d124500ee058803b19d514e605d89ca8a03030426f429d91ee1fa20c7c18f188a072c14e87be89df02ec7e481bf9f6641f2055c4ef14ae2964055850114aa29642778a57052e06fc4d141f186e607c428d85d70b461a7c92f4501813a140427785eb134614e452b8a591612033c2eb80bb0a9b14846a7453994b2142487d84ef0156295a280c09d14b2062c51a836b188e13bc52b92330d2a148452944ef85320a6c4d1829112c913a6717825721d51236892859113d50d46112817504bd06fe629809c807b00f40c1c4a713d500f624680a90bd618842c785ed0a560a4414c83ed0c2234b40df8237007a22143318834807b3bdc6c18ded1c2e00f416b8182837f34b42088239144644cc1a88a59146a29541b481bf23ad12362f586210c3e163c8928539078e003c14882390b9e08d43e588bb16a2061c5118a410b12465a23fc0a321f9117601080a30b010e46441888686af0b5c1698d7c868f297c192832114390d0e1a18b4d062e2c621a1c3210a010b1e0f781f9136500ee1638cd6807300ec02080391a4900ee35b8dd2805f00ec5dd8c8d005e336a142c2851a5200e46eb4285808213ba02fc17d00bd00de840803d006d07fe2188381022d050605284591ffe05040ff829b002a173c31c41ff88b216f42f48563085e05047ff80a50c71070e14f828b03be0b2a0c4c10b04d5058e06587a10cce176c246874482bf2b4448c415d83fe0ac208cd08b099d045e2168e9481931db426e897480e718fc03988811c0901ce131889880d7018c23f404d84020464026807302be058c0268201010201ac0be887480d7058c026823702ba08041ce86ab1eda020408c8b6109b22e9c3d180a3014a489403581c30192033c2e883c308be117408b850b0d09058e0ae8f6d030e3d44064815106e20cb425382d480e70044434404d8192080408c807302c60114026837082c700440078b61174d01ce36a81630192080408c815f00e5058e2f5888c82bf006404287a480e71b54039815f0aba133c5f5888c82bf1b5487b888c80e7080408c84cf0ba216847c7828d00e6171c0b185db187505760648201073a1aac36a811902ba0a34045808502be24f41548553004217ac5f591f910a6163c51c415f81021bbc74a8ded04aa38e20aec0c91ea2248c8cb40c986860d1c100839d0d4e1b547b68081051a05740c389431eea06247a1815f0052371c1428349124a392c16185530092032406780a5086a1bd473e84a708ba0bac2828390850b3e3411c85ad097505762748343068e08041ce86a70d521b541ca808102e208dc0428dc70a9a3a94707828509b206146be815d05ae12d4395881f0ea60c9c17b8e4b0c760af41ab834907d219d42d6d1f905510a16040811902fa21d4142855289d30d0c100839d0d5204647bc81631dd2061404280170a7e00b42a94343868e08041ce86a906863de40b18185093e207a1a1c34704020e7435386a90daa02042a6834302a245cc5b084d9203217943278651124a258c1a486750ce618fa1a1c201073a1aa47b6854d01021b544f1834310a22e546298270868f0d1c100839d0d4e1b547b6808102320a34274917300de2b3484485c50bf61dcc2d68ab906e62e822fdcba306e62aea2d6c1fb0b59171653c837315e116b62fc80db1e46408413b4357810208041ce86a703ba0d2408c808b046e19d42fd89eb038609242b9858d11190d1e100839d0d4e04641ab85ad030a06240458085159a12e41a38349014e1d0a2d6c201073a1a9c0ee816102ba0d1c8cd89ea8197032c5b0419f833e1f32216c6731d3101560bb878880a7014c02a842c829331b404e40ad815a05222a6cf43046e3fda095c2010e1a2d8409542bb80422d7c15d454b860a260a205c3670815137e4ab809c8933399476c8ef10e9a385a1f7c0410c8500fe01f803d20810e5e29087f684bf097c5818d6304ae35aa1c2ca45208d0c7e65e898f1df90b661cb833709bd0986892855b225904ce433854281f70b8481f40b185b225aa054c5ad14160fbc79c852707de15341c281d903aa3ce418f80a90cda173c21580150b1a48a45e086ff01621712054c3ef0a9a08241c285ad1e7210ac18f83ed0d020afc07d8a2b04c202a207dc3850a960fbc2a6820909320c7c8a882f302660afc2d68f3908561424037864d1ed6411445a80fa8c9b0fb46e28253152d16b61f7854d04123ce418f84a109461696179868089330a441f7c54b070a0c7c7b68237011a0a7c41483ef0a4e17aa1f7c385002a15143558913068a0ede2f591f90abe239218fc385002a062c2d285eb0b9e15340ea8381063e16345e082ca863f0fbc0c585a50bd615341be838103aa187c36985cf0a9612642c78407094620fc18f88ef076d12661f78385031616942f5854d06fa0e0400481d9245a45442e78509069a152c037840922ea44e424c84af026603ee17f8835133a1f5406e80fa8933126426182ef066e055a2d2c52707df0e140c5854b002a3ce414f8087046e20f42a285470d5607641be828b07de2d7c43086e48a97) (ReplayFast.packedGroup 6 0x2a4031806f053600541f5922d053207640f1880f019a03cc07cc835087e0492079c2ad0566430a065c23700d9005e036823700da018c14d8015052203e400b80f30b1e2fe41af82b1008e032c0ae4125933a20d42d386bb1e5103ce148862100da03cc07c80170532018c1f38f6b0536053409291510dda0e5c3d481d9242648b20a6c4a912f612aa092c37d070214a44b3894505c613c2079c0f9002e1c8c310806d21ce0a64031834d0536005421a85e30bc226040a6897d03ae017c07986ed10b212ac15f85090b4e235c7e588c681f31884036829917aa44b44da85cf06be115421084350a8a0e0415f80f90a16235a07cc249044237ba036c29100da08e45e580f907f901b68ec806d045a08e2036d1d9082608e41d780250f8e16a40368f9b233e1b8c89986210f9600b63a780b6802f08e426184c50536005c24e82b109363cbc2c48156802f130c092829907c20f6c2e7829b02ae005c4eb87a901e613cc23640178986055c31081250c020a642e7843507c21c8c262829b002a45440c28017005a2ee449441858cee130c262834d0b9606140f4837d07023cfc15f82a311b21a5c1498fa4854709241108558824b130c14d80150472018c8738feb0c420a640ab84cd0a5603943bd833d024a43142c44125852a12e42c440f989860a44116815722662d4419b909f1edd03ce35886a70d5e00942f1829b002a0e041be8589108a1a0c07982370b5230c4119836c81e7009414d82391022018c3d48146804b10d41dd829105320d3c1bd838f07ae16a411c8621024a01bc05483a5069a0a8c15f861f0b96235c14d80f30cee06d417c83a109f2036c3628025101203e4284864701660b3424984a8874b0fb41dd8299069e0a8c1bd838f07ae02a415f843511ae0e8427c836914510e3e1dd840886f70eec204837b0472021c14c834f0546188430f85e10bc60a6c00a8573097a12dc175808d111e0a441be838f108e22ac1a5437b8776282a1a7c3bb0522188430f85e10bc60a6c00a8095047210344c985a910e10a8e2f085e305360054310861f10b20a641518239011a0e041a788310f4e246c2d2434f8532284a151c5e10bc60a6c00a86210c3e21641dd829905220fb421a8237081a264c2d488310f9621141c0834f1ca228a2116c5a90c3e18841488b78832f325411c413189a23e6a05bc9eb00c220a4033c06107760a4430f8621097a018433e80150b1e126c1e0835f026217b4295806709ca1042033c61f0c4212f479d82e90b1e018433e80150b9e2f041e08299010e223c165406186be0184310861f097a0a6c2508bf90b1e3ce403385e101ca0f4c24d819702ba08dc45385ab0d5e13fc0e18171016e142c76d8e191de63bf41518e66816f02dc77b41c385361ea41b28bc523ed065e14d8015030e08e414c8495046613f41b2919706d9019e03084a11e720d7c310861f17f2163c01e88a5078e173c1bc81870472003c0338627074a23ea030c49b082e12846078877038621dc2bc858f002a10e42af85eb078a04c421a91f917d62fe423b839b0732216c0cb837b12fe19948488060832f0e6400a81dd09b20a340cb823906160ac44bf8664832f065c03041c38bd60f142c7916d23f22fac00a829f0c72070c116888e8af343ec2a381d50c71105e20b8877052e15c45fc863906fa1d6c5e3441792aa2fe420b84ce88ef060c31b406780ce11dc37184d08ab316646f6447b84420922073c0811d8a11ec46285d1053620d44a6893107c6475c073866716fa17c45f0447b9d8a11ec2e8808106e21a045ea4537931214da263d1d10c2d12ee292861c883b19fc5b543a1928e1384490419787fa131c3c684c90cbe077425d40078b66165c1d085790ab2015c1d081d10db6001c0cb841c8eb3058c639475383760eec149474f830609223a6c5791be51d2e0858b348683191c4f5433b86820cec17544b3851a12ea24acc950dc62d42124cec30ce63afa0b1cc9104ca3302098c1310929032e0b180cb212e2e9412484b282bf039c0af40e3824e038a265c49709951d16132817985ae0b0c6bc41498526292204ec0ab029202740bc88f48e7f0e44600888c8e7312944b446318c623eda12ec25d1af900fe01f8d5a893f127c174469b882a034a28bc5171e511a3e361851710bd186e059900e89eb1a6c34f861a89e31a3c27a84f12029139e32091c109ce2f321e6cdf1079a377a396c62506911cae6ae8ccd04ae359a393c81b1fd647aa392c5bf16590c7e77e831f0ef23b6a38dc5cf178221e4312846a8e1b018c4ef4687917a117c26746398d0e0df2030c88500c10eb60f683ad1eae18e231fc3bb0c7d063e28d818e8dff41f422485ef0ce61f0c90a46e596ea1b9406d829115e11b96365881715791b5636a89e9052e233236ac8cd1742138414c8ba3064a2dd4146815915e11b2611b8c308adb15742b685bd121d1ade3a084551e191a06922883483333c140cc826514750bde4c68154854f0bdc153467da3aa423a29cc32516e5140628e881c8847108c47144df89be140429c465581623652327c399053d111621a80cf0889193622687dc8c87199442d4641988e1ecc7f4463f8a4a48c231cc51b017606f22fdc0a3036517a604081d503ba21d47bb45e5a22a0e420e2c7af0e0612fc0e681c501fd0d562b28354891f297419091b088bb)) (q (ReplayFast.packedGroup 6 0x2ec19289f6805f00bc013c95f004a002414d8017004e276c5198b6d09b6056c01e860912ba2ebc5b582910ebe22741c580db16ea2a9c14d89db075a1e1c5ae8b6f0b8a2f0a01ec02516da28cc0ad829b13b607cc4af8009002e0a443a090d90ebe2dac553838b01b617f401e8bd708521d1c2f787ef02261fe201ecaa7031a064c0c88b6f16ba148c155834b0b8e0e12013c0090536256c01382910da61d7c31180db0bfe1cfc1a686cb1615009e14d895b004a18244ae83650b160a443af402580120a6c00b8a09004a257c3af9139004e256c06d803d0e8218245d291c50c6100f65bd8016804f005c5bd802500121d044ae801712be44e45ae8a331e560a845ba81c9154d009600b87230466198c0138609004a0a6c4ed8a0915c6036c33187230466009c5b88aa7005e222c28d8b74805f0a6c40a402780121d048b0402585361db43688fcb0aa1005e00b836d01021c7c0128026802f00bc571803d06da020438f88d9002e2a9c0f88b710c221db401285d7042a076c5b58c2912e217ac06780418a3a153201ec29116e500e65b588150dfd00be553836d01021c7c00b803916e600245a286590712236435f803d16e21d045b585fd005e2e645b7403d954e23641b68081031e1c7a017c679032600ba01ccaa706da020438f80170bf21b1c06d8025059e25c446c8215123e314c5b58b6f18522dc2017c0db062613dc3a482fb0fdd009e18d802706ce2a62013c6cb01021c7c0fc89351e361da4381814501f9009640a80bb12ed006e2c68009182647e4165401783da07e455340098012009c00b926700360d7c91b401b8012009c00b92670c22006c21a84510d6e116422a84210ba209241988039076a1dc436f823705260c7a00dc0270082009c00b9267053600542b685ed0b1a050444b91348013009c00b90dd1ed6005c013860308fa078c14d80150ada499c3088009086a178c2288459127e17441248039007a0a6401288228013009c00d80170c0611f407780eb053600542b692670c22010401785ed06be163411c8249007244d402287430caa00f440c8009099d006e301829b003608e2020c01724ce0d7c2e8402f804e005c933802f0b1a44d43db829b112e137c00482f2805f005c013829b002a15b42f6402793d6163400b829b004e00942048bc1094e019c4498118804f009c14d8299008200bc37289e88083009c14d8f390a4e016421583de805f00bc01389eb053201bc32385cb05361db4368855107663f2c0fe880716d623444ed403d8dea01046f840278536005c2e8858f07da00bc89285e1075e1d3c05b8b471e722fe447080470c3e188411b84b7004e039445381c30c6a12b4449811712220134064402f805e005c01ad197176632d41fa8cbe805f00bc01a8025053218841d7874f08b60a6c51181870a8a26845218a330c12037440b89f6806b00bc00b829b007a0a64148877d0822288c0c38a4d1342281c4b98a32805f092411c80170c22188430f802f086a00d415f885900af0afc3db865505aa048c0a140358dea32446f88035008100be14d80cf002e1034198824905361844017805702e2225c6988c731a822d2425840578532015c15f895e80af005c0368edd1a8237c465f80570dea02fc10e406d8c3e188400b829b002a1844020806d0e661ca436f85b10ef2165421d85630cde23c4451406d9922377c66f80bf00f1010637a876b1bbd009e00a896f0f52237a00ec3ed04a6092200dd2251fd9005e00d8027004a173c00b8f9b07d6018c11c4017804e00942e7861f0152005c310801d23b2104c14c8bc106f20d7c91681df08d6235443c8aac803b009c012861f0036005c020801d004a02a41bc858d0cda1884357881f077e3cfc14c8878803b01b401380250036010431085cf0536033c30f80a907da005c3088bc10bda16f41aa922d03be07640f1823708d60e7443c868d22ca496c0dd83e51c220a1473f92571d55006e00e8027004a19b41e883d90152005c14d8015019e025c04e858f0b1a476402282990416133c09080a702aa006c29840a790c20bac29f80a7113e05b44928849095102760138017004a0a6c066409782a209cc4f5401d804e34b40138025003a02a414d8097056214a449984ab0b1a130c1084097802e0a64013802523b200741ec83d701520a6c06785290376027456580250536033c3368503002a188445d871b1152346a00ec02707b20f5c01280170536005484f848b1a5a00748ec85ed0b7a033c5658506803b19b40548015056212bc255858d04e648a45e0837924b600741744027802e0a6c30f86210522009c5e580cb012e08e42a9806317aa1c342b38f6b136a109422a84211ee221ac42c8147033a306204bc0270c3e0d7c8f380f3012e2f52079c0271245032e01385cf0aa5009e0368017019608e403182910536009c02f90c502fe1c9443a84ce804f005c14d8027019b2f044f940278dd60a6c00a85e10c1e005c14c80cb0472018c0668435002e032c39186210c3e0a6401385a501e6216415f82e906020074267843508c2262c151829281e703241b088d6819b0a6c5fc8b2b022e03244c840cb845a01b62c689ea802f005c012829b019e005c01280cb05320334391800900da025420380a900de0a6c07c401b85360a4400d40cd8196005c01285cf001201b40468095080e) (ReplayFast.packedGroup 6 0x8e408585d11f6e171c08440f984d60e440868105222a147c15a82e881e719f4064829b01020d1c34c805911ba03e413580f3075e10e45a5874f05e202dc1f1821b05c60abc01a808992aa19f48928107021e02240418c3d025212b2079c29b0cfa0324040869900b20d1c46e80f900b6255427480f30ba208dc04480830ad610bc1f182ad10a503e6076810b020a08e40a0880a8193156c064867d12aa163c079810b0472163c4aa867d0ab60a6c04083470d32016411888bd0ba20fa489c837c81e70a6c040805b0d3201642e884e9248a44b2064c55d05360a3c064824f00321cfc126855b01020d1c34c91390b2601641f485d1075e16443a7848681930a6c0408fb70192164c1a340c9851e157439f829b0216156c040823900b20d1c34c82310192164491c811a8193032455240ef804a257a076c67d17f1039600a80430dde1cb2070cdbd1a16099473940cb84021ffa053c33304f9025e1a68879086246143fe4091867e13aa035c091001222440358091053600245528675047101ae0358097012200247808df104c63a6204bc09100120a6c11b82911e022a946f88cbf222a3e342c283331b0e39a40ba81150f1102461488009014e3edc07080cb014e024404b800905360964067843501ca38ec39c8091047e0922072c29b0012025c04880a701c2033c124850908c60294406896905ae110a070c0cb014e002407084a10536111c86c804b019a033c00484a10d0a22743a9849b077624ec3528f790a1503862508f38819b0054534882e8197029c00480c98cde210a053c29b014e0324065823708fe0dc2065c0a706a608e2064c0a7014630042ae829b019211fc048829b04921bd440682bf0f6e305431740c98356029e048809704ca016a04ec2e306ed025e00486731df102463398dec80f3164444940738afe1d32036cdf318223622035c0091122016c33982b880b734f43398d40807b00242f5402f805e102c5cf402f86ce1b2c04089e7017a32b4577853b072a254c008803880570e541b9802f13ce02041028a4b0a662e1c0f5802b1bb100be28a819303da488c5d687130e2e1ec42f78fe7082a413c07f8aef01ba1b8c5c6402b8d8e1afc5ba82991745009600880251752233c02c80110d8e1d7c2fc838b0056005c79b85d7005e28cc5ae913905562db4553876d0cae136c0ad82fd16e200f45b786790a2a3e5c111403d8cae259c0d28689090208ec2e384bf0a0a1eac291873d120e4272017c0590bae00443af832506d240cc4fb402b8022005c35786770d6200ac3af802f22720aac2e2830f061a233c0f1821f007a01660129194807b1afc2eb803d06d2477c0e38aae807b2db432b80e108fa2daa017c75f0cee00940178539064a2d7479b88ce805f28cc5258c1b145d00ae00880251751004600b822b0472005c02d806b04560ab41378027020600bc015895d00b222d41288010805f0a3c13781030f5200f4017406b84560ab4147823900be011480885a101da1ad486f825110da12e43d4405b802e08ac156828f04de040c303824700b608e4015805f008a1acc18585a10b020b841728bed04ce19bc039405b802e08ac11c80170456091c156826f004e040c015805b12b9004600b826f0206004402d822b055a0a3c11c90c5008a265c619405b802e08ac02c88b504de00f40818011051e282401288cf00d6016c51989a1149628bc49381f9123a19ec337880880d7009429c86c7119e005c45a805b0bae35f40ba806d083a183449b86dd04a22fb47c18565195601ac1f4406d80da14f44ad406d8bee2db45ae89870cae1932033ca331342292c52189270a7901661378103002e2194115830d06160bbc35a81e30ca2437c122892a807b040c0138039002e08ac14780110f5208e2008c22b055a058480682030d6a00f4008853f144900f611582ad005608e201cc0170456257c8068c770d6a197415d862b12f1009e0818025002e14ec30480270456282401e895f010231dc1509203007224dc11d805923ae0c84196405993b6463c5b98aa7102a3f3c8bc8b930a1214645ae8b6f0d3a2da201ccb650642276c01c8b72807b00f400b822b00b2016e1a6875c80b314ec00b8a0906ca009432281e503e219aa01ec0170456403435a853b005e24140c0402f802e08ac0b085a1055a471480686b518ee0a3c045802b01da28941a2824710da27ac25c802f05c623a40f2402f802e403435786a904560ab480e917300560e4c32889e0804f14ec3048025002e2bbc3af8ae3010226f4013920923ae1d9c57486730fc61e3427a8481091629e46518aea804f2b8c1b38a78804b0094017802705222ba402c8ae2804f00bc013829115d900be01780270c12036c14d8025007a205c55a8ab909a601663b691d6807b18245b68b7109a607ec2a187c30bde205407f402f804e009414d89db13ca278c8eb8367136d009e8a880090536005c17a82910ebe009c84e803d13b628cc0f980590e8200bc5b54059804a00f45b68a3309b60a6c4ed8027213a0a443af809112b900f6013909d05221d7c012829b12b600f4304895d06ca02fc2c5403d8536256c0fc8027213a005c148875f00120bd43a0867f005f17f406d80090536184405f904f0dfa3d643ca87ef04ee3bac02d859f045208ec39887d3019e1cdc3bc887e804f0a6c013802f12b6)))) (q (q (ReplayFast.packedGroup 6 0x541de41ab802a20ba0d2c01507a901960098064833b004c4c64193802a21820c6c013112d06260098c0c830b004c43a41818026252a0bcc013102905ce00a890e82db004c5344167802a1a4a0b1c015111d057e00982f882bb005414a415b802614ba0abc015245105560099216829b00543d24147802646ba0a2c01506c5050e0099060826b004c3d4412980262032093c0131f19049600986ee824700543024121802a059a067c013019d046e009829e8233004c1054117802626b2089c0131389044600989d4821f004c4e3410d80262732085c01313a10426009899a820f004c4d84105802626ea081c0131385040600989be81f3004c4d240f5802626ba079c01313d103be00989d881db004c4de40e780262792071c01313a5037e00989b2818f004c4d540c580262662061c0131381026e009899e812f004c4e74093802626a200ac013002902262c88893016d02060bc832880fb01ac015407381aa07343ba40598daa2932017c0bf0d1d00ae0098abb13ce2e8c015818f173d00ae5d1802b16e62aec0178b9b0a2a01640388a4b22c62e1a015c02f17362aec0158ba280e307bc385864106d611045e6405980e601c45c6402f9746016403e8b87010246d40178b7280fb02045d1916300b3016403e8081973e2e8c040818f1575020600989e680fb2aec01591b5173501ce55d81eb0a2a064c362836b188e031c3b489e70e0603742968e9102e6073a038c0c713ce07d436283950f323c6c3b4870315761d843e28c45173e14045c3807d020201c403980b90e3225442378c2917363fa427385150b6e04d4513407d81ba036c5c68aef18521b8c5c08b9a80e72aec0fa86c5072a1e6478d8769018e279c2808b87161601cc06e8b8c80e707d436283950f323c6c3b4871915762aac6148b9f0a3606f4292869d16c500be0178aba8027004c04491cd01dd01b60f8892c8027060c0098a23051e060c040829b00fa01b402d80731f6e2d2c457809313d901ce14d806d00b601f40098239043e0a5c0c180c701023edc2e584cf069a2d2c457807313ea024e0d8872a80e717e43678ab70fd101b603e828f030601cc621806c80e703b4009896901922a940398df3012601de200893a80e7020407180c680db03b403e80130472087c0c180c70bf2025c3b18f591f6209d413c80df002600c406380f512d20324552807700e61bc437981d10e5201b425a85d916b2379a04bc0c70bf203b4025807d052e004c11c818301363d643ee80968137031c2fc810d020a087c0098031010203d47d88279038e037c1c880c9154a16d41a6807700e63f643798a37145a1ca417891990d7201b442e85d9018a02aa04bc0c70102308c5018297018e020407940918ce624ea03ec0130472087c14b828f0306031c040823b12aa15d403e85f904ea1d1c7ac879b0ec61f7404b804b020a04340518c01222a15943dc81dd01220ce431b82e913de313450a4097802600c402d8097013635741328d888137031c2fc898700b6031c2fc808101ea09946f88de7121a026c61180e7018603ce6268a3e81cf1be437d81d10de6106c2a78eea812f004c0b1407d802625541478183012e016c448875912aa031c2d7807301ea01f4379872901ce01b41328d5c81cf020406380f50ff637cc071c5d71421025e0098239051e060c040804b020a04340518c01222a15943dc81dd01220ce431b82e91409024e07a87fb01e50226009837081070fec124401380de004c84780f30126042c14782970112004c1358fb7069a171c0734013a46a024c04081070216025c0098083051e49141b285db0b8e47da009c10b00b6022412480c700de020414b801314421564081825712aa38e41e78e3c812f024c085810f011201bc14d8297051e004c36c85d11fd647e413586e71f6d0226083808901c6025c08580930102016c11b872306ca0ae2044c08301c6042c02383af01260a6c4aa88e10b1e2d1c2af85711182057c1f1874f016e022408784cf024e42cc155857681c70a5c07c810b008e0ebc049808105361b8434c80830e9e09ac087888f0206255447080e3016d040e2d78890812f042c14b8093010248cc7ea8b470d521a9c0ff8097022e0df425084a303823eda079c0f301f3024c077c297010203ba079ccbf0ce632ea009c01301e6024c14b802481e7092400980c70536034421a85d90bd63302068c2bf0dea3242009c249018e034407c80f30cfa33042ec8c910dea1d6406482c300263282079c29701e503e614b809301e702044af40d183123244652824905a6094a064c87b1981031e14b80f301920a6c04083470d32040c063805901a20ebc3a7828f111a03e489284690942121a07cc28f1f6e171c10c805b057e03d408890b712320f8c427826507ed0346085853500962ce48ed80c508ba1d4435a866123ce00d2063c103075e020414d8699068e03cc14780c901260424119823101f21d3c089810d020a012c62180c705de0aac1578426818f085c082810d05c604640ee80c701a20b2a08cc8250b91044e0498103053604241d7828f01e602041a38699046203e43a78031042e0afc06480f500b61d647db88910222171c039879d216e246408982e303ee213c1328dde822703cc448866f153d042604982388207020414d869901e6473402c8103046e0dc2081c28f0e46) (q (ReplayFast.packedGroup 6 0x138c88c8781080501ce58780bd00d601cc58a90dd0dc60f740a987eb015a166a039cb0f017a2c3c26b8657150e01ac58c85af00e6245c58d40738fce1c0c3f087ad021e07b43068073017603fa05ec06b1632043c56980db0bf2482c2ef87e7142a1c0c54381ed17c203fc58b80bd02d503c60358b130292284c08d860d01e208ac86f86e302aa02bc46d868d12090526543814900d6052a0b7c06b023505260a4816ba2c62c420a4ca87021e02f421a814882d306fc610415f89a6195c26081cd0045054e543814b96362c6458b8c53021d0526067805a828b033c05f805a8283241408d40718a2601c2099c5870c5104be3618516801300245f54121801245b2076c2e3033d03ae004820c81cf002460940d1801247e2046c2bf0465021e0c58020805b163c0048021015200b402383af0e9e2d1c2a286a903920064031814508721a9c2a381d50a0a2f6c25681ff1866062c87982ff112606ba03fc36b0d2901760f7838080b3002411440318c1a182c2d6402b815200860cf8021007a0eec15f843502dd0086010819f00ba08e464a803500560a34008402b833e0024010805d0472325401a802b0d8e087c8b980590b9603b40728a9d073e07c4073402180ba067c01080310b7e0a2411c8905226644e43f94031833e017415f8021007a10d4018807f08aa116c371824506e2021c24b80ea80ff01740cf82bf007a10d403f845108420dc40a4408787fa132203fc07f0012157c01e84650b1e00b41e28173025e23f4122407f833e017400491f9057e008401e84350282117c230816d0dc609141b88235213e0522018c00923f2078c018814108c200fc23c858d00fe2e0a018c16b03ba3f8c090819321710086010819e8047170c4594021807a04cc1dd8413007a04cc00491f9077600840a58153004616348b681a522e9008e01e8023047604cc00491f9230e0084018815302960eec15f843510d61424068834d06ea0a340438409042e17c4046884104424972046c0310012172c1d0815f14c206d47ed86c10f2e2d9c4108aa2804300f409983bb004223cc0e340218266002401e803123f2021c04683bb0b1a45b40b48021183206941f588b882d300242c68beb0266318c01e8031004608ec8fc823707761a3415686650a560e6c1748bdb09561184267413380ba45cc1b2805d04722f2c011828d01db017401a81328047002408d80090db203b4011855f23f2163410684fb17d6216c332822b055a437c1c9868d050103b600486d9048a2f2c2af91f903ae199442d858f0ba2005a011c1a3001247e42af86d9004627c40eb858f0c85008e004855f01da008c0b482ad06fa0ee20b4c68d0471008e0d1800923f2157c0d5802281db068c0b48021034203a41218239012a03b20b4c00923f2157c36c81690cca216c0d5c58f22e905a62d088ef02d2064a0d1c00923f2157c36c803d01e2183486e8667084a068c0aa893704720cec48082ad125d068e01e80f10012157c0f5858f141503460048912806300c413180d1007903ae123824881a30eec20483bb001247e406886b122b647645de8f21036203ac63240d1877600248fc80d123b22ef40468087084206aa068c00923f245b42f385bd08ca42a40b683ea8063099c018804d0012098c133819f23f2157c15f828d007a017421a836501a2068c0ab84ff09360dc409941a3807a098c21a82670062067c15f836500120a3406890b10abe3e1c02e823907720bcc118819281a300248ad858f11ad00c601e800904c609cc2de855f0b761414915849100ba08e401883c5034600b2018c05d04722f2c0cf82bf007a10d42e5833104d61744232824905ce01f406886f50d8e02cc1d88031079909ce0cf800900ba179c631858f04722f2c135c2bf007a10d412485d1048d099e02e82630012046c133819f04722f2c13585e70b1e1744008426b8b7a23b2133c05d04c600242af91f9033e002408d8239120a075c5e783b9041a055c27f9127093d098e292803c838f0bbc0cf412183ba3f8c0904133801200ac36385cb01ca09142fc821f0c32477c1cf87e7038e039c3e2813284af0e6c16c4251886a11ea126d0fb0a4e00f2123c6f5145508ce0ef82330ca900b61d7802c848b017411c423b8012157a119d0b313d5077e0048c0e80bb01740cfc009181e27aa030cd271142375202ec2bf00ba00f421a89eb05c60b9c030816f8492235c11081198ce637c2076c11902dd0176004855f13d6163432989eb0b1a03b4004855f007a10d415f82e9033e077c0ec81e300ba2d844b1822d033a08dc15e831124c241ec35485d123f60e743b6419f801227ac2c6916d17d608dc145811b009a04d463284ce81db27ac3a58009094e129411440e595e22bb40768c5314f100fe00485e722da21ca01cc2b7033d00ce1f78033007d004e00980e4802b005401c40cd8026033200dc0150035019e0098066845b004c82e4229802a0eda111c01305ed087600984448437004c327421980260b1a10bc015148d0846009847e815b0054056420b8026137a102c013068907fe009908a83fb004c184405f8026017a0fbc013139107d6009828283df005416541eb802a108a0f4c0130cb50796009873483b7005431241d7802627ea0e7c013218907260098b2a8387004c59041c180260ac20dec01516a906ee0098b248363) (ReplayFast.packedGroup 6 0x64c03880ad02a9003e2188381043e082c0678d1e800f003401781f9072a00e4007808d11a62c7c2fb80dd012e05c45449203188e2f445ef853d03ee1da405c80b50e061d843cd8e911fde11cc1c186f103a2001c28a80f0812f285c046c02f001e022c006400f807200bc1ca800300462ccc19283cb143e123c0078b3680730e542188039005e008c1928a1f0b5e003401781f9098e000c8b1917a807300bc0068039011716bc48e4039801a00bc0018a8917a22c742938c291646190420a814a805f0e54115802f02c2000c05e923c801f080c3c687eb16f63164007815d0116076c2dc402f863607aa006c003001a142401790f3021100be0068509000605c487d8146801b003401c80e30006044414681050bf200bc04688ff1846042433c87e1012e1eb41cb852121e2043201cc00d069a3db4001402f9096000a006c0e3022201cc2eb836904320a72001c00301c602bc0d8818f03dd000e001802f022200e48bd4003800600bc08880390a21000e0068003005e00e4598400d805e0442001c0af005e044436681fb1e7a1c1c7da80bf1e521f043de87bf0f9241b4351869f0bee17d42f9888b0eae1ec439e87910396073406b80d90006112c22783a307fe15f406680d109da107c2ab878f0dd2026439082a5032a003431940d18d5a1e1420f40cd841e084c134400d8afa0ffc1d180cd0e5e02643dd826904260cac00680d1083e1e2c0e887d10ede04cc2a0811c81a313b424287ed026503363c787f1083e04cc27640998e761cbc12087bb04d100be05786cd0bae026406681fb01a2144479e8fdb0e0e3ed429b87bf20da0d742f9857b0e7a1e4456a80bf025e00bc22780d700060ffc06982d104d1034e18a824081a302bc066809900e60da42888fda819b02bc0f880de813302bc0f880df007302bc0fd802100722a542eb8099019a14240688a8d042a186c06940d1815e00e454a8099019a14242eb80d100421a74542835d1d35033654a86cd03f63cf42d1906d0bee29c47f08a8c813300e454a85d7015e1b340fd8a8f21f23f1483680e7086100e605780bb18a600e459e85610a1e01cc61380f2807300e40578c530842026425d8b0c813300e40578c53205a3f8456c4039815e314c47588e701761b3421a80d100422ccc06a85f709de03740a7907d089205a483884151116174c2e682210dfa1c141e485090a1e1e540a98b3d0072081c207861d008631941a98b0d019a02641c3835b0cee11c4409862d06250346057834d01a2042c0f8811106fe3f3c28485110a1e2cf434e861d16661054277410b81a202bc071818f036103460f78a95021603441a680af0bae3f1406f8fdb0a122a3c1bf869d0a21042e05781fb01bd034606f80af03f603440f78a8d0bee042c28485a31529042e05781ef152a0dfc2eb869b0c3903ce1468ad881a302bc0fd80d081cf0a3453840d1869a07bc5478863152902be5a080af021601cc0fc81bf0d9e24741b485d70b821fa43b2869f0fb619bc34840af95220a340df810b15ae17e406d90af1681023679b811281131a84256408585ae097a01ac249006a3edc23380af036500d608f80eb0bf61bd416b8968801300840548035169e02144f5858d0012133a01ac9eb00421514353854703aa00b404680851eda16340048349099e1f5c10e814b01a221e42d68a28805b067c0108085075e07fc1af802d0e9e288c0c382f30942052c0d78197006a27da042c021049a008405489eb0042039c068803d01e608ec0cf816f069a163417380850472055c04481211446149c140814b1016019a087c1d5003503ce0cf816f046e00b449b810e81cf039c4f540eb823237b206ac1b102222d044a48b32800b49643bb8005198502160cf808701d6039c07682e706fa13641a540058176001203dc0f50bae045a029c0230bae01f200cc7e50eee1bdc09c81ad0352330c029807a801f003c00c80850299008e00b8b75064200945944017802e062c5d04017802e0354138878d09162e741198abc802f2d5c18e8317002e2934594804d040203cc03e834d157a008c7e740d581e601f40ac8af1051a009a011c0f303f614ec03e8abd052623e405d8b8902a2498c5cb827102be008c1e480d501ba474c5c7423380fa1b3407981fb0a1e47f43e185ef01763f3c827876d051a2bc20a0c2dd11ad01ae035814080cf01ac033421b80d6086a118c06b068d08ae0358994845301ac1a1422180d61c020fbc06b03ed07d603581f4843f01ac2ee41d780d6075a0e1c06b038506ee03581ba842f01ac493420d80d60a1a08bc06b022d07be0358a9283d701ac58341e380d6283a0ecc06b14b507260358a6a81c701ac07141c780d628720dfc06b167d06d60358a00818701ac06141b180d62d0a0d5c06b15f906960358a80834701ac53341a180d628f20c9c06b165d05ce0358a6e82d701ac580415580d62cea0a9cb2907762cc20a5c54714ca1512091c12306150196032806904fe260a0a4cc7d1e0a099464c411b881e30c403e40ef863203bc29e8b52821f16b4012403f804200f423090fb01a21634015819f0a8e076401f8727004903fe0ff805a81e311044d340bd8406151c25289ea815b1484879407396362a1c087806b163201cc06e85f7215d01ce589806b1632043c0788b0f0b5e02f40398a15142601d45048b152436))) (q (q (ReplayFast.packedGroup 6 0x9c0088014805b002473882651a1100a60048bb6804b002404188908037342435e8cee8033002455280770191002e3a5804913d618ec021800118ca06240b68205026a1ad43588ff70c29001611c80018682001400d800b1f6e0064002800101fe1b8c0158c950d9200140cf800b004a339c3398ce2804b00f407f82bf086a006c00586f51a5619cc030401980e6006200dc019001609ec00d816f0dae08247b6823710aa00a420c80030076230c1f99095107200d2002c01900160014012802d0332242c17388c3070100b6002801904f605bc461801904f605bc7b68029000608dc00d8005005a2d44012800b029200cc13280531c0e0fe46f2403381623822012c019033e00cc13d8029004900ce002802d0032067c0058001046e27ac17384a71eda05bc3718c95011e0042016c019006602a40164033803209ec039402d801606642538a0a800b001400d813b0056001400d800b1146001400d800b006601e4016890a8067001400d800b006603b47db4033800a006c00c800b00023db466a816f03ae08dc371818704b601f40bc876d01de019a00dc01904f6006c012cf6d02dd006e014833300a20dda002c005057e067c0128237000a1d140408187027e43ac2098216800b27ac024800b000608dc012804f0052061c00d8351001a001200dc0870376058c00d402984f605bc1ba8050800b160c005825f06b208941a8800519b1009605b802502de09ec09d40258316006601480210016223413d816f00a20ccc00c80210016000423380250776125200cc033007e00a413d816f226601441ba833300821ad4809801900690106019803f005209ec0b78051066604c41ba8003073600043338f8f0582015a01fc00b00422232019c0210016223401280298042002c7db402584f60a2442a81e102de086c106839b00ca0e3200cc3230005005e12c82c305ae3592005c00b0032282a005c9eb0066005c11b800b04f601ac0099114802f00840678461010e067c0878546801708dc00580170052004c0c5828d030e009462c8365127500960098029000608dc00c89eb223644cc040896100a5005e00583810065002e11b800b038607d400c800110160092005c033046e27ac173818705c60afc00c839b03160a345a880cf02da258408d8435002e014c36380e5007e41ec00586f51c0100fe019834d13d6191c4c186770d2204dc40240338066004c2aa89eb006600a4024863b046e00647b680210b06004c1ca88bf04ba010421a8889007e05d43f287770eaa012c15f8189057a0bd4193404b802606245f2404985d20b240014041806608dc7b68021005209744448175030e00d201fc889117e0ffc44a8e991c8e0954833403382de09ec4f58019046e0104067803f00561a1c3b6401983fe0064019804182de09ec1c84033803207fc009828d0bc90066067804b0286060c4f581ff000210d400c801307360e640c5805100d200cc11b8187008201e47958885127501062508235130615942b3816480670a3400cc04b028627ac2c8816f045e09ec02e400b9d9e24e46ea40018082016411b80410092114c12480710aea25a4020804908a6160c21a80710066115c0598575047e43ac11f8f310eee1c3c064868517f605d40dc800b0002006409e4073831605ba038c0410aea01647db80a50251016622c845506be01644f540498aea3eda020c03d0aea033c7db4035801a02aa014c029023e08040c2817d0052033c009837f20720132014c041010e033c02482e7030610d409282bf11ae19c4421401380260dd401a811f02520804050809f0b7212e4014884d096608e2014c01306ea00d40018655023e080409480a1013e12e42dc816d01f60a34014403580260dd401a87b7000500d6009816d0312033c1ba81df00e20ccc19a919b051a04ac01a823906060c141cc825702b6079c84a8475115a24ea01ac01318ca00d41cc84d4806b004c1ba8071025607f406783ed0312466c03c81df086a0c1c1cd803480e3004c1ba8637000501060938040802727ac009828d074e01067b680210721004e7b6828d02da004c0208c0100e608e416086a90a960eaa020c16d0026033c0208f8700420d240ea81dd03b617a411c839d030a012c35486ab00e201ec0019185226610ca03dc82b064627f2020c0cf086a05b425080410d520a340098073069212940ee85e90996104c1b2814080e705b4600823900e315941609185046901060b680cf073a0a3400981d507520d248b48c01047214943458565160900e60038a11204628c2017c02f036a0724003818f02e500be00680ab005e001c0b986c5001a02ac01c8c2903b2037440b81b48073003405581a3036a05cc00380bb0e1600be84a81a0801f14043f388071fad003600384350289001e06280070156033c060805a800f001c07a81170136003404980c500fe311a003c0c5022e425400380c6801b0034007852321f6045c006800f185203e42fb80c501ea0dcc03d809b03d21fa2007c00d00f603d406280ab019e00f40608040801b031c0628117000f07c407a4003800e01cc0c58002800f0c941ca8003033e001c0078a1e800f00bc0018007033e1b2c00681f9007227bc6238bd10156149c1dd902f08c6286420a84210c82286a01cc003033e0e54007c2031892003a017c0030362071c0f782031892) (ReplayFast.packedGroup 5 0x17e400380db14da175c3608007215a27fa006c0950009002e005884b0019002e36b90951f1602aa000c07302de007c0118ae5000204040d58015069a29fc57f81ed0176247c10a800b15f62bd48528af2802b00540118ae50002004c080802114fe02ec68f8373005100560118ae50356175c01440018316006c000800703c628345088c5313d9000600082010316006400f801515fe04040d58a7f15b6232c1ae81ed0176175c0c88659200e461c0a88aed24c616bc57b891709ae1f843f387df0fea1c640e2873d0ade06dc16f826c800308040008c7702c23fdc354839d06fe0b84797402d833219bc43f401b8036007c014c18b15fd006e00d818b020207cc00c835d0062175c36080210cf629fc05d800b104208545798afb15ea18fc57684e3005200b42444031803606aa014c1f30d8219ec2d780750c2e1f843f387dd0fbe1c443c187030eae1f6c2028bab01fa441c0e580290fb20cba016c8050fc6200c3fa85af0ad100660b7801903162b7a014c1cd01ee05ea011c39502dd006600f801b15ce00648eb83671505006600d801f15ce0c9450884dd0032008a00fc01f00362a0c0148a111dde1efc3e187150bde0c8c001831d177e2b740cd8ae08053006c01484dd09a6008c82c8af88053006c00f8a830176120c03791731e86000c18b8adc803f040c00dc01b018607c4083401b831e069400f8a7900360d34000836f06ba000c53a9187116a27b418e8a728037006c0d2801f14f200c4014802d000500c60d28eef047a27b482c8a7c805b192c0d287bf0f861f6c3f189148053069400d801f14f207ec361918713da138477787bd0f861f8c014866f0cd20c74539819b14ea19ec226861303a500a648b81a4803f1b0c26e85af21ea22dc3e1401b834a29dc00d808b14f1006e53b832513da00668c383210005005636386bf02d500460c5800f801205ba005c6c10baa1474007400980160a34008826f0012000400c801518f219242d7866f0052027400d823118ee08a200dc00918f21924000866f0052027400f82bf05ce2ed401b8115003638041138e1a803700245da80371bda0004132801a8053002454f401f805a36ea00ac0190022135c271800b004a19cc3388015001200042538079093600a407082c5003e366c1538df8803f04541628055180a1614384801f1e0d00660088001003200cc632803104c100ce008837100330044019803b0422006201dc01109ae13740f2828d000231940fe80e9014609844b686b50d5642fc7fb85490c7a0c6c5ad40338012084449d400b800a002c004888c804f00246bc8d5904ca332a00ac0091212381a008c28d04de)) (q (ReplayFast.packedGroup 4 0x24003800300160e6c1cc82d7058600ac04280a7004d002e0038380801300243a58007033e000c0fe8c650146002c007812b002e0202004c009000e088c006804d001d00360048007044605fc02f819f07020a340088fb70a7e0032008c007033e44d4132883a8013001c001800905b60d5c03c86368013001c00183570016001c0cf800300222d8426c800f04020e6c09587a30102002404288550a1a0fc40294011800e067c00181350016003c1468085001b0b04127400b800e0b6c0014007800e054400381830016001c15f81cf00c61744129874e800f001c04a8007001a27ac0088035002a05dc3398d86802b126c11b840700560afc06782a900f21262008c00707760036003800b857e0072003c011000e123400380cf000e016c0c6802500b6008415c40078042001c005821101222a92005c0070042003c146800b094211a2005c00f000e002c146802105e60dd4065802c8017011c010813503820a34005849b02ce0d941548375049631e2005c22d026a067411b804700420bcc1ba8399049610f40d383c30a4a12b4044812d0379001e15f82508003002c006802f000e00d4000801503021b340ac906d1e7a00641d08a0313fa02ec2ce80388033001c01780010d9a06048368f3d02b200d4629806d14c616744fe4015805e) (ReplayFast.packedGroup 2 0xeb000a001c001800900020d5c005835305a60b0c01582ed1025002e004800700060004169802b085a10da000c009012a001c005871d008a000c004802b046e0034146832300010036001816f14420034091830d0d6a2d7c1be400d92823eda005c00700160034009837e801b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24771 : (runProg 6 (evenMask 217) (s24771,get4 s24771 0) p24771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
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
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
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
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h60 h78 h82 h84 h86 h88 h92 h104 h106 h108 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z790 79),(R Z4918 u78 78),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1838,(R Z6210 u82 82),Z1838,Z1838⟩,⟨(R u127 Z2837 127),(R (R Z7285 u82 82) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z172,(R Z4138 u78 78),Z172,Z172⟩,⟨(R u88 Z1161 88),(R Z5099 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2083,Z6737,Z2083,Z2083⟩,⟨(R u127 Z3162 127),(R Z7694 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4456,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1361,(R Z5507 u126 126),Z1361,Z1361⟩,⟨Z2343,Z6945,Z2343,Z2343⟩,⟨Z3395,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R Z612 u92 92),(R Z4692 u126 126),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R Z5749 u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2546 49),(R Z7123 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3980 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,Z4980,Z934,Z934⟩,⟨Z1899,Z6414,Z1899,Z1899⟩,⟨(R u88 Z2900 88),Z7434,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4186 u78 78) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1235,(R Z5129 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2179 106),(R (R Z6811 u40 40) u104 104),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3240 63),Z7722,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4504,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 (R u28 Z1407 28) 60),Z5545,(R u60 (R u28 Z1407 28) 60),(R u60 (R u28 Z1407 28) 60)⟩,⟨(R u106 Z2375 106),Z6991,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3464⟩,⟨⟨(R u79 Z658 79),Z4741,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5785 u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7191 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4030,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,Z5012,Z1049,Z1049⟩,⟨Z1934,Z6578,Z1934,Z1934⟩,⟨(R u113 Z2955 113),(R (R Z7473 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4350,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u28 Z1289 28),(R Z5159 u78 78),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2214,(R (R Z6867 u40 40) u104 104),Z2214,Z2214⟩,⟨(R u63 Z3266 63),(R (R Z7750 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4552 u126 126),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1491,(R Z5583 u126 126),Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3536⟩,⟨⟨Z697,Z4810,Z697,Z697⟩,⟨(R u106 Z1753 106),Z5978,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2739 113),(R Z7226 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1093 22),Z5044,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z1970,(R Z6702 u116 116),Z1970,Z1970⟩,⟨(R u127 Z3062 127),Z7599,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4406,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1320,(R Z5453 u126 126),Z1320,Z1320⟩,⟨(R u60 Z2261 60),(R Z6911 u82 82),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3321,(R (R Z7788 u108 108) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z544 79),Z4608,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u22 Z1511 22),(R Z5662 u126 126),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2528 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3613⟩,⟨⟨(R u79 Z749 79),Z4859,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,Z6070,Z1811,Z1811⟩,⟨Z2782,(R (R Z7262 u82 82) u116 116),Z2782,Z2782⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3879,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z794 79),Z4957,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6226 u82 82),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R Z7292 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4146 u78 78),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1171,(R Z5105 u78 78),Z1171,Z1171⟩,⟨(R Z2108 u42 42),(R Z6749 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3166 127),(R (R Z7698 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z390,(R Z4468 u126 126),Z390,Z390⟩,⟨Z1387,(R Z5520 u126 126),Z1387,Z1387⟩,⟨Z2348,(R Z6966 u108 108),Z2348,Z2348⟩,⟨Z3412,(R (R Z7846 u108 108) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4706 u126 126),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5760 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z7156 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z4987,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1912,(R Z6438 u116 116),Z1912,Z1912⟩,⟨(R u49 Z2920 49),Z7440,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4318,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1260,(R Z5139 u78 78),Z1260,Z1260⟩,⟨(R (R u106 Z2183 106) u108 108),(R Z6836 u116 116),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u127 Z3249 127),(R Z7726 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4518,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z5550 u126 126),Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u126 126),Z6997,(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,Z3489⟩,⟨⟨Z678,Z4746,Z678,Z678⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5810 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z7197 u82 82) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4040,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1069,Z5017,Z1069,Z1069⟩,⟨Z1944,(R Z6618 u116 116),Z1944,Z1944⟩,⟨Z2972,(R (R Z7581 u40 40) u104 104),Z2972,Z2972⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4358,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1293,(R (R Z5164 u78 78) u126 126),Z1293,Z1293⟩,⟨(R Z2237 u108 108),Z6886,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z7754 u108 108),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R u106 Z489 106),Z4560,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1497,Z5600,Z1497,Z1497⟩,⟨(R Z2503 u108 108),(R Z7027 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3543⟩,⟨⟨(R u15 Z729 15),Z4816,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1765,(R (R Z6002 u40 40) u104 104),Z1765,Z1765⟩,⟨Z2750,(R Z7244 u82 82),Z2750,Z2750⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4098,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5050 u126 126),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z1974 u104 104),(R Z6714 u82 82),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u60 (R u28 Z3080 28) 60),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u60 (R u28 Z3080 28) 60),(R u60 (R u28 Z3080 28) 60)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4418 u126 126),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1335 u82 82) u92 92),Z5467,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2303,(R Z6915 u82 82),Z2303,Z2303⟩,⟨Z3326,(R (R Z7801 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z555 79),(R Z4620 u126 126),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u22 Z1515 22),Z5708,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2532 113),(R Z7077 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3618⟩,⟨⟨Z758,(R Z4867 u126 126),Z758,Z758⟩,⟨Z1815,(R Z6102 u82 82),Z1815,Z1815⟩,⟨(R Z2802 u86 86),(R (R Z7267 u82 82) u108 108),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4965 u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6314,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2859,Z7349,Z2859,Z2859⟩⟩,⟨⟨Z185,(R Z4158 u78 78),Z185,Z185⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5111 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2116 106),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3199,Z7710,Z3199,Z3199⟩⟩,⟨⟨(R Z401 u104 104),Z4480,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1392 u92 92),Z5533,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2356,Z6982,Z2356,Z2356⟩,Z3434⟩,⟨⟨(R u15 Z621 15),(R Z4718 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5774,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2575 113),(R Z7170 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z951 84),(R Z5001 u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1922,Z6498,Z1922,Z1922⟩,⟨(R u49 Z2932 49),(R Z7448 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z244,Z4326,Z244,Z244⟩,⟨Z1267,(R Z5148 u78 78),Z1267,Z1267⟩,⟨(R u106 Z2187 106),(R Z6843 u108 108),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3254 127),(R Z7731 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z455,Z4532,Z455,Z455⟩,⟨Z1471,(R Z5558 u126 126),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7002 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨Z689,(R Z4753 u78 78),Z689,Z689⟩,⟨(R Z1733 u42 42),(R Z5859 u126 126),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2670 u20 20),(R Z7217 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3733⟩⟩,⟨⟨⟨Z88,(R Z4052 u78 78),Z88,Z88⟩,⟨(R Z1074 u86 86),Z5023,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1956,(R (R (R Z6635 u40 40) u104 104) u108 108),Z1956,Z1956⟩,⟨(R u106 Z3011 106),Z7587,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4374,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1298,(R (R Z5189 u78 78) u126 126),Z1298,Z1298⟩,⟨Z2247,(R Z6898 u116 116),Z2247,Z2247⟩,⟨(R u63 Z3274 63),(R Z7762 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u106 Z501 106),Z4577,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u22 Z1502 22),Z5608,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2511 49),(R Z7034 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3561⟩,⟨⟨(R u15 Z739 15),Z4822,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1796,(R Z6018 u116 116),Z1796,Z1796⟩,⟨(R u22 Z2762 22),(R Z7248 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3774⟩⟩,⟨⟨⟨Z146,Z4108,Z146,Z146⟩,⟨Z1142,(R Z5088 u78 78),Z1142,Z1142⟩,⟨(R Z2001 u40 40),Z6722,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 (R u28 Z3087 28) 60),(R Z7625 u108 108),(R u60 (R u28 Z3087 28) 60),(R u60 (R u28 Z3087 28) 60)⟩⟩,⟨⟨(R u79 Z346 79),Z4426,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1339 u82 82),(R Z5472 u126 126),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2326,Z6930,Z2326,Z2326⟩,⟨Z3351,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z565,Z4636,Z565,Z565⟩,⟨Z1519,Z5713,Z1519,Z1519⟩,⟨(R u113 Z2536 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3633⟩,⟨⟨(R u15 Z762 15),(R Z4908 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1821,(R Z6190 u82 82),Z1821,Z1821⟩,⟨Z2806,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z2806,Z2806⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3963,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4971,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1886,(R Z6338 u116 116),Z1886,Z1886⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7379 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z194,(R Z4174 u78 78),Z194,Z194⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5117 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2169 106),(R Z6763 u82 82),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3203,(R (R (R Z7715 u40 40) u104 104) u116 116),Z3203,Z3203⟩⟩,⟨⟨(R u1 Z423 1),Z4496,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u28 Z1400 28),Z5539,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2363,(R Z6987 u108 108),Z2363,Z2363⟩,Z3456⟩,⟨⟨(R u15 Z632 15),(R Z4733 u78 78),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u88 Z1646 88),Z5779,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2598 49),(R (R Z7183 u82 82) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4016,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z5006,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1930,(R Z6558 u116 116),Z1930,Z1930⟩,⟨(R u113 Z2946 113),(R (R (R Z7469 u40 40) u104 104) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z258,Z4336,Z258,Z258⟩,⟨Z1285,(R Z5153 u78 78),Z1285,Z1285⟩,⟨Z2193,Z6854,Z2193,Z2193⟩,⟨(R u127 Z3260 127),Z7739,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z471,Z4540,Z471,Z471⟩,⟨Z1481,Z5577,Z1481,Z1481⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7009 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3517⟩,⟨⟨Z693,(R Z4759 u78 78),Z693,Z693⟩,⟨(R Z1737 u42 42),Z5954,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2727 113),(R Z7221 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4072,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u22 Z1083 22),(R Z5028 u126 126),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1960,(R (R (R Z6644 u40 40) u104 104) u116 116),Z1960,Z1960⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7591,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4392,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u28 Z1303 28),(R Z5430 u126 126),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2251,(R Z6906 u82 82),Z2251,Z2251⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7777 u40 40) u104 104) u108 108),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z518 15),Z4590,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,Z5619,Z1507,Z1507⟩,⟨(R u49 Z2524 49),(R Z7040 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3591⟩,⟨⟨(R u79 Z744 79),Z4828,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,(R Z6034 u82 82),Z1800,Z1800⟩,⟨(R u22 Z2769 22),(R (R Z7254 u82 82) u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3810⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4130 u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1154 u24 24),(R Z5092 u78 78),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),(R Z6728 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3127 63),(R (R Z7690 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4446,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u28 Z1344 28),(R Z5498 u126 126),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2330,(R (R Z6939 u40 40) u104 104),Z2330,Z2330⟩,⟨Z3372,(R (R (R Z7825 u40 40) u104 104) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u28 Z585 28),Z4676,(R u28 Z585 28),(R u28 Z585 28)⟩,⟨(R (R Z1548 u86 86) u126 126),Z5720,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u49 Z2542 49),Z7105,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3642⟩,⟨⟨(R u15 Z766 15),(R Z4912 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1828,(R Z6202 u82 82),Z1828,Z1828⟩,⟨(R u63 Z2815 63),(R (R Z7280 u82 82) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z791 79),(R (R Z4920 u78 78) u126 126),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1843 u40 40),(R (R Z6214 u82 82) u108 108),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u127 Z2840 127),(R (R Z7286 u82 82) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z173 84),(R Z4140 u78 78),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 Z1162 88),(R (R Z5101 u78 78) u126 126),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2099,Z6738,Z2099,Z2099⟩,⟨(R u127 Z3163 127),Z7695,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4458,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,Z5510,Z1381,Z1381⟩,⟨Z2344,Z6960,Z2344,Z2344⟩,⟨Z3397,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R Z613 u108 108),Z4694,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1553,Z5755,Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,Z4981,Z935,Z935⟩,⟨Z1900,(R (R Z6422 u40 40) u104 104),Z1900,Z1900⟩,⟨(R (R Z2906 u104 104) u116 116),Z7436,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4188 u78 78) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1241,(R Z5134 u78 78),Z1241,Z1241⟩,⟨(R u106 Z2180 106),Z6829,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3241 63),(R Z7723 u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4510 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 (R u28 Z1410 28) 60),Z5546,(R u60 (R u28 Z1410 28) 60),(R u60 (R u28 Z1410 28) 60)⟩,⟨Z2376,Z6992,Z2376,Z2376⟩,Z3465⟩,⟨⟨(R u79 Z659 79),Z4742,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5787 u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7192 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4034,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,Z5013,Z1063,Z1063⟩,⟨Z1941,(R Z6590 u116 116),Z1941,Z1941⟩,⟨(R u113 Z2956 113),Z7478,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z269,Z4352,Z269,Z269⟩,⟨(R u28 Z1290 28),(R Z5160 u78 78),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2229,(R (R Z6875 u108 108) u116 116),Z2229,Z2229⟩,⟨(R u63 Z3267 63),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4554,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1494,(R Z5585 u126 126),Z1494,Z1494⟩,⟨(R Z2479 u40 40),(R (R Z7020 u40 40) u104 104),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3538⟩,⟨⟨(R u15 Z726 15),(R Z4812 u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u106 Z1755 106),Z5990,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2743 113),(R Z7238 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1094 22),(R Z5046 u126 126),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z1971 u104 104),(R Z6706 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3063 127),Z7604,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4408,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1321,Z5454,Z1321,Z1321⟩,⟨(R u60 Z2262 60),(R (R Z6912 u82 82) u108 108),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3322,(R Z7789 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z545 79),Z4610,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1512,Z5669,Z1512,Z1512⟩,⟨(R u113 Z2529 113),(R Z7051 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3614⟩,⟨⟨(R u79 Z751 79),Z4862,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1812,(R (R Z6074 u40 40) u104 104),Z1812,Z1812⟩,⟨Z2791,(R Z7263 u82 82),Z2791,Z2791⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3880,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z810 u78 78),Z4960,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6230 u82 82),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u127 Z2850 127),Z7294,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z181 84),(R Z4148 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1181,(R Z5106 u78 78),Z1181,Z1181⟩,⟨(R u106 Z2110 106),(R Z6753 u82 82),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z3175 u126 126),Z7704,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u88 Z391 88),Z4470,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1388 u92 92),Z5522,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2350,(R Z6968 u116 116),Z2350,Z2350⟩,⟨Z3417,(R Z7852 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4708 u126 126),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5764,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4000,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),Z4988,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1913,Z6442,Z1913,Z1913⟩,⟨(R u49 Z2921 49),(R Z7441 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4320,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1262,(R Z5143 u78 78),Z1262,Z1262⟩,⟨(R (R u106 Z2184 106) u108 108),Z6837,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u127 Z3250 127),(R Z7727 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4520,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,Z5554,Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6998 u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3493⟩,⟨⟨Z680,Z4747,Z680,Z680⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5813 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2645 u116 116),(R (R Z7199 u82 82) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1070 u86 86),Z5018,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z1948 u40 40),Z6622,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u60 Z2978 60),(R Z7583 u108 108),(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨(R Z295 u78 78),Z4360,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1294,(R Z5179 u78 78),Z1294,Z1294⟩,⟨(R Z2238 u108 108),Z6888,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R Z7759 u108 108),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4568,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1499,Z5604,Z1499,Z1499⟩,⟨(R Z2504 u104 104),(R (R Z7028 u108 108) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3553⟩,⟨⟨(R u15 Z732 15),Z4817,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1770,Z6006,Z1770,Z1770⟩,⟨Z2753,(R (R Z7245 u82 82) u116 116),Z2753,Z2753⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5051,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1975,Z6716,Z1975,Z1975⟩,⟨(R u60 Z3082 60),(R (R Z7617 u40 40) u104 104),(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4419 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1336 u82 82) u92 92),Z5468,(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2304,(R Z6916 u82 82),Z2304,Z2304⟩,⟨Z3327,(R Z7808 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z556 79),Z4628,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z5709,Z1516,Z1516⟩,⟨(R u113 Z2533 113),Z7080,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3619⟩,⟨⟨(R u15 Z759 15),Z4890,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,(R (R Z6142 u40 40) u104 104),Z1817,Z1817⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R (R Z7272 u40 40) u82 82) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4966,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6318,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2860,Z7351,Z2860,Z2860⟩⟩,⟨⟨(R u84 Z186 84),(R Z4168 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u88 Z1216 88),(R Z5112 u78 78),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2135,(R (R Z6759 u82 82) u108 108),Z2135,Z2135⟩,⟨Z3200,Z7711,Z3200,Z3200⟩⟩,⟨⟨Z406,Z4482,Z406,Z406⟩,⟨Z1393,Z5534,Z1393,Z1393⟩,⟨Z2357,Z6983,Z2357,Z2357⟩,Z3451⟩,⟨⟨(R u15 Z622 15),(R Z4720 u126 126),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5775,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7173 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z952 84),Z5002,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,Z6526,Z1923,Z1923⟩,⟨Z2935,Z7451,Z2935,Z2935⟩⟩,⟨⟨Z247,Z4328,Z247,Z247⟩,⟨Z1273,(R Z5149 u78 78),Z1273,Z1273⟩,⟨(R (R u106 Z2188 106) u108 108),Z6846,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3256 127),Z7732,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z459,Z4534,Z459,Z459⟩,⟨Z1478,(R Z5565 u126 126),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7003,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3500⟩,⟨⟨Z690,(R Z4754 u78 78),Z690,Z690⟩,⟨(R Z1734 u42 42),(R Z5865 u126 126),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2706 49),(R Z7218 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4062,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1075,Z5024,Z1075,Z1075⟩,⟨Z1957,(R (R (R Z6636 u40 40) u104 104) u108 108),Z1957,Z1957⟩,⟨(R (R Z3013 u124 124) u126 126),Z7588,(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4381,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u28 Z1299 28),Z5420,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u60 Z2248 60),Z6899,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u127 Z3298 127),(R Z7766 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4578,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1503,Z5609,Z1503,Z1503⟩,⟨(R u49 Z2515 49),(R Z7035 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3585⟩,⟨⟨(R u15 Z741 15),Z4823,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1797,Z6022,Z1797,Z1797⟩,⟨(R u22 Z2766 22),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3793⟩⟩,⟨⟨⟨Z154,Z4112,Z154,Z154⟩,⟨(R Z1150 u24 24),(R Z5089 u78 78),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2002 u40 40),(R (R Z6724 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 (R u28 Z3091 28) 60),(R Z7630 u116 116),(R u60 (R u28 Z3091 28) 60),(R u60 (R u28 Z3091 28) 60)⟩⟩,⟨⟨Z349,Z4428,Z349,Z349⟩,⟨(R (R Z1340 u82 82) u92 92),Z5477,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2327,Z6935,Z2327,Z2327⟩,⟨Z3352,(R (R Z7819 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨Z567,Z4638,Z567,Z567⟩,⟨(R u22 Z1520 22),Z5714,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2537 113),Z7101,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3637⟩,⟨⟨(R u15 Z763 15),(R Z4909 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1822,(R Z6194 u82 82),Z1822,Z1822⟩,⟨(R u63 Z2808 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4974,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1894,Z6346,Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7390 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4176 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5118 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2170 106),Z6782,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3232 63),(R (R Z7716 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4498,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u60 (R u28 Z1401 28) 60),(R Z5541 u126 126),(R u60 (R u28 Z1401 28) 60),(R u60 (R u28 Z1401 28) 60)⟩,⟨Z2364,Z6988,Z2364,Z2364⟩,Z3458⟩,⟨⟨(R u15 Z634 15),Z4737,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1647 88),Z5780,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2608 49),(R (R Z7185 u82 82) u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4018,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5008,Z1023,Z1023⟩,⟨Z1931,Z6562,Z1931,Z1931⟩,⟨(R u113 Z2947 113),(R (R Z7470 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4338,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1286,(R Z5154 u78 78),Z1286,Z1286⟩,⟨Z2197,(R (R (R Z6864 u40 40) u104 104) u108 108),Z2197,Z2197⟩,⟨(R u127 Z3261 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z476,Z4542,Z476,Z476⟩,⟨Z1482,Z5578,Z1482,Z1482⟩,⟨Z2454,(R Z7011 u108 108),Z2454,Z2454⟩,Z3525⟩,⟨⟨Z694,Z4799,Z694,Z694⟩,⟨(R u106 Z1749 106),Z5958,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2731 113),(R (R Z7222 u82 82) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1084 22),Z5033,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1967,(R (R Z6646 u40 40) u104 104),Z1967,Z1967⟩,⟨(R u127 Z3056 127),(R Z7592 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4400,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1304 28),Z5439,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨(R u60 Z2252 60),(R Z6907 u82 82),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,(R (R Z7778 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),Z4592,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u22 Z1508 22),Z5639,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2525 113),(R Z7043 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3594⟩,⟨⟨(R u79 Z745 79),Z4849,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1808,Z6042,Z1808,Z1808⟩,⟨(R u22 Z2771 22),(R Z7255 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3823⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4132 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u88 Z1156 88),(R Z5093 u78 78),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2027 u104 104),Z6729,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3128 63),Z7691,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4448,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u28 Z1349 28),Z5499,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2338,Z6940,Z2338,Z2338⟩,⟨Z3373,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z587,Z4678,Z587,Z587⟩,⟨(R (R Z1549 u78 78) u126 126),Z5721,(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,⟨(R u49 Z2543 49),Z7119,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3644⟩,⟨⟨(R u15 Z767 15),(R Z4915 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1832,(R (R (R Z6205 u40 40) u82 82) u104 104),Z1832,Z1832⟩,⟨(R u63 Z2821 63),(R Z7282 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z792 79),Z4952,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1844 u40 40),(R Z6218 u82 82),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u127 Z2846 127),(R (R Z7290 u82 82) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z175 84),(R Z4142 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1167,(R Z5103 u78 78),Z1167,Z1167⟩,⟨Z2102,(R (R Z6741 u40 40) u104 104),Z2102,Z2102⟩,⟨(R u127 Z3164 127),Z7696,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4460,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1382,Z5511,Z1382,Z1382⟩,⟨Z2345,Z6961,Z2345,Z2345⟩,⟨Z3399,(R (R Z7832 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4696,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5757,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z7154 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3994,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z4982,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1901,Z6426,Z1901,Z1901⟩,⟨(R u49 Z2914 49),(R (R Z7437 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4314,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,(R (R Z5137 u78 78) u126 126),Z1254,Z1254⟩,⟨(R u106 Z2181 106),(R (R Z6832 u40 40) u104 104),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u63 Z3247 63),(R (R Z7724 u108 108) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4512 u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u60 (R u28 Z1413 28) 60),Z5547,(R u60 (R u28 Z1413 28) 60),(R u60 (R u28 Z1413 28) 60)⟩,⟨(R u106 Z2379 106),(R (R Z6994 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3467⟩,⟨⟨(R u79 Z660 79),Z4743,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5803,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7193 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3704⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4036,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,Z5015,Z1064,Z1064⟩,⟨Z1942,Z6594,Z1942,Z1942⟩,⟨(R u113 Z2958 113),(R Z7481 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z277,Z4354,Z277,Z277⟩,⟨(R u28 Z1291 28),(R Z5161 u78 78),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,(R Z6876 u108 108),Z2230,Z2230⟩,⟨(R u63 Z3268 63),(R (R Z7752 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z485 u42 42),Z4556,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1495,Z5598,Z1495,Z1495⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z7021 u40 40) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3540⟩,⟨⟨(R u15 Z727 15),Z4814,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u106 Z1756 106),Z5994,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2744 113),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1095 22),Z5047,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z1972 u104 104),Z6710,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3068 u124 124),(R (R (R Z7613 u40 40) u104 104) u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4410,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1324,Z5460,Z1324,Z1324⟩,⟨Z2295,(R Z6913 u82 82),Z2295,Z2295⟩,⟨Z3324,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z550 79),Z4612,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1513,(R Z5671 u126 126),Z1513,Z1513⟩,⟨(R u113 Z2530 113),Z7069,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3615⟩,⟨⟨(R u79 Z752 79),Z4864,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1813,(R Z6090 u116 116),Z1813,Z1813⟩,⟨(R Z2800 u126 126),(R Z7264 u82 82),(R Z2800 u126 126),(R Z2800 u126 126)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,Z4962,Z811,Z811⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6266 u40 40) u104 104),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z7296,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4152 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5107 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2112 106),(R Z6754 u82 82),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3194,Z7706,Z3194,Z3194⟩⟩,⟨⟨(R u88 Z393 88),Z4472,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1389 u92 92),(R Z5531 u126 126),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2351,Z6969,Z2351,Z2351⟩,Z3418⟩,⟨⟨Z618,Z4710,Z618,Z618⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5765,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R Z7163 u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3668⟩⟩,⟨⟨⟨Z35,Z4002,Z35,Z35⟩,⟨(R u84 Z949 84),Z4991,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1918,Z6446,Z1918,Z1918⟩,⟨(R u49 Z2927 49),Z7442,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4322,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1264,(R Z5144 u78 78),Z1264,Z1264⟩,⟨(R (R u106 Z2185 106) u108 108),Z6839,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u127 Z3252 127),Z7729,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4522,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1468,Z5555,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6999,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3495⟩,⟨⟨Z684,Z4748,Z684,Z684⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5853,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 Z2652 60),(R Z7201 u82 82),(R u60 Z2652 60),(R u60 Z2652 60)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4048 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1071 u86 86),(R Z5020 u126 126),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1949,Z6626,Z1949,Z1949⟩,⟨(R Z2990 u42 42),Z7584,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4366 u126 126),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1296,(R Z5183 u78 78),Z1296,Z1296⟩,⟨(R Z2240 u108 108),(R (R Z6894 u40 40) u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3272 63),(R (R Z7760 u108 108) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z499,Z4572,Z499,Z499⟩,⟨Z1500,Z5605,Z1500,Z1500⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7029 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3555⟩,⟨⟨(R u15 Z735 15),Z4820,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1788,(R Z6010 u108 108),Z1788,Z1788⟩,⟨(R u22 Z2757 22),(R Z7246 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3769⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4104,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5053 u126 126),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z1976 u104 104),Z6720,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 Z3085 60),Z7622,(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4420 u126 126),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1337 u92 92),Z5469,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2318,Z6921,Z2318,Z2318⟩,⟨Z3328,(R Z7810 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z557 79),Z4630,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1517 22),Z5711,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2534 113),Z7097,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3620⟩,⟨⟨(R u15 Z760 15),(R Z4906 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1818,(R Z6174 u82 82),Z1818,Z1818⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3895,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4968,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R (R Z6322 u40 40) u104 104),Z1871,Z1871⟩,⟨(R Z2880 u40 40),(R Z7357 u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4170 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u88 Z1218 88),(R (R Z5114 u78 78) u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2167 106),(R (R Z6761 u82 82) u116 116),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3201,(R (R (R Z7713 u40 40) u104 104) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u1 Z414 1),Z4492,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1395 28),Z5536,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2358,(R (R Z6985 u40 40) u104 104),Z2358,Z2358⟩,Z3452⟩,⟨⟨(R u15 Z630 15),(R Z4726 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1606,Z5776,Z1606,Z1606⟩,⟨Z2594,(R Z7175 u82 82),Z2594,Z2594⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4012,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,Z5003,Z969,Z969⟩,⟨Z1924,Z6534,Z1924,Z1924⟩,⟨(R u113 Z2940 113),(R (R Z7454 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z249,Z4332,Z249,Z249⟩,⟨Z1282,(R Z5151 u78 78),Z1282,Z1282⟩,⟨Z2189,(R (R Z6849 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3257 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z460,Z4536,Z460,Z460⟩,⟨Z1479,Z5573,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7006 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3505⟩,⟨⟨Z691,(R Z4757 u78 78),Z691,Z691⟩,⟨Z1735,(R Z5870 u126 126),Z1735,Z1735⟩,⟨(R u49 Z2707 49),(R Z7219 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4064,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u22 Z1081 22),Z5025,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1958,(R (R (R Z6642 u40 40) u104 104) u116 116),Z1958,Z1958⟩,⟨Z3018,Z7589,Z3018,Z3018⟩⟩,⟨⟨Z300,Z4384,Z300,Z300⟩,⟨(R u28 Z1301 28),Z5422,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2249,(R Z6902 u82 82),Z2249,Z2249⟩,⟨(R u127 Z3299 127),Z7768,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z506 u78 78),Z4580,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1504,Z5613,Z1504,Z1504⟩,⟨(R u49 Z2518 49),Z7036,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3587⟩,⟨⟨(R u79 Z742 79),(R Z4825 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z6026,Z1798,Z1798⟩,⟨Z2767,(R (R Z7252 u82 82) u108 108),Z2767,Z2767⟩,Z3794⟩⟩,⟨⟨⟨Z159,(R Z4118 u126 126),Z159,Z159⟩,⟨(R Z1151 u24 24),(R Z5090 u78 78),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2022,(R Z6726 u108 108),Z2022,Z2022⟩,⟨(R u60 Z3092 60),Z7688,(R u60 Z3092 60),(R u60 Z3092 60)⟩⟩,⟨⟨Z353,Z4432,Z353,Z353⟩,⟨Z1341,Z5484,Z1341,Z1341⟩,⟨Z2328,Z6936,Z2328,Z2328⟩,⟨Z3357,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u28 Z579 28),(R Z4646 u126 126),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1527,(R Z5716 u126 126),Z1527,Z1527⟩,⟨(R u113 Z2538 113),(R Z7102 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3639⟩,⟨⟨(R u15 Z764 15),(R Z4910 u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1826,(R Z6198 u82 82),Z1826,Z1826⟩,⟨(R u63 Z2811 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z888 u20 20),Z4976,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1896,Z6406,Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),Z7412,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4178 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 Z1228 88),(R Z5127 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2171 106),(R (R Z6786 u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3234 63),(R (R Z7717 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z429,Z4500,Z429,Z429⟩,⟨(R u60 (R u28 Z1404 28) 60),Z5542,(R u60 (R u28 Z1404 28) 60),(R u60 (R u28 Z1404 28) 60)⟩,⟨Z2368,(R Z6989 u116 116),Z2368,Z2368⟩,Z3460⟩,⟨⟨(R u79 Z656 79),Z4738,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1655 u92 92),(R Z5782 u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2609 49),(R Z7186 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u22 Z1025 22),Z5009,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1932,Z6566,Z1932,Z1932⟩,⟨(R u113 Z2952 113),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z262,Z4340,Z262,Z262⟩,⟨Z1287,(R (R Z5156 u78 78) u126 126),Z1287,Z1287⟩,⟨Z2198,(R (R Z6865 u40 40) u104 104),Z2198,Z2198⟩,⟨(R u127 Z3263 127),(R Z7743 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z481 u42 42),Z4544,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1483,(R Z5580 u126 126),Z1483,Z1483⟩,⟨(R Z2475 u40 40),(R (R (R Z7017 u40 40) u104 104) u108 108),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3528⟩,⟨⟨Z695,Z4803,Z695,Z695⟩,⟨Z1750,(R Z5962 u82 82),Z1750,Z1750⟩,⟨(R u113 Z2732 113),(R (R Z7224 u82 82) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4078,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1085 22),Z5042,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1968,(R (R Z6678 u108 108) u116 116),Z1968,Z1968⟩,⟨(R u127 Z3057 127),Z7596,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4402,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1305,(R Z5442 u126 126),Z1305,Z1305⟩,⟨(R u60 Z2259 60),(R Z6908 u82 82),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3318,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z539 79),Z4600,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1509 22),Z5653,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2526 113),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3595⟩,⟨⟨(R u79 Z747 79),Z4850,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z6050,Z1809,Z1809⟩,⟨(R u22 Z2773 22),(R Z7257 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3826⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4134 u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u88 Z1158 88),(R Z5096 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2028 u104 104),Z6730,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3137 63),(R Z7692 u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4450,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1355,Z5503,Z1355,Z1355⟩,⟨Z2339,(R Z6941 u108 108),Z2339,Z2339⟩,⟨Z3392,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3392,Z3392⟩⟩,⟨⟨Z593,Z4680,Z593,Z593⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),Z5722,(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2544 49),(R (R Z7121 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3647⟩,⟨⟨(R u15 Z768 15),(R Z4916 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1833,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1833,Z1833⟩,⟨(R u63 Z2826 63),(R (R Z7283 u82 82) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z793 79),Z4956,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1848,(R (R Z6222 u82 82) u116 116),Z1848,Z1848⟩,⟨(R u127 Z2847 127),(R (R Z7291 u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4144 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1168,(R Z5104 u78 78),Z1168,Z1168⟩,⟨(R Z2107 u42 42),Z6744,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3165 127),Z7697,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4466 u126 126),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1383,Z5518,Z1383,Z1383⟩,⟨Z2347,Z6962,Z2347,Z2347⟩,⟨Z3410,(R Z7840 u116 116),Z3410,Z3410⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4698,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5758,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3996,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z939 u20 20),Z4983,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1906,(R Z6430 u108 108),Z1906,Z1906⟩,⟨(R u49 Z2917 49),(R Z7439 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4316,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1259,(R Z5138 u78 78),Z1259,Z1259⟩,⟨(R u106 Z2182 106),Z6835,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3248 127),(R Z7725 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4514,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5548,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R u106 Z2385 106),(R Z6996 u108 108),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3488⟩,⟨⟨(R Z669 u78 78),Z4745,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5807,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4038,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1065,Z5016,Z1065,Z1065⟩,⟨Z1943,Z6598,Z1943,Z1943⟩,⟨Z2965,(R Z7486 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z286,Z4356,Z286,Z286⟩,⟨(R u28 Z1292 28),(R Z5162 u78 78),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R Z2236 u108 108),(R Z6884 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 (R u60 Z3269 60) 63),(R (R Z7753 u40 40) u104 104),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨Z488,Z4558,Z488,Z488⟩,⟨Z1496,Z5599,Z1496,Z1496⟩,⟨(R (R Z2502 u104 104) u108 108),Z7026,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3542⟩,⟨⟨(R u15 Z728 15),Z4815,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨(R u113 Z2745 113),(R (R Z7243 u82 82) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4092,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1096 22),Z5048,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z1973 u104 104),Z6713,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u60 Z3073 60),(R (R Z7614 u40 40) u104 104),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4417 u126 126),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1333,(R Z5463 u126 126),Z1333,Z1333⟩,⟨Z2300,(R (R Z6914 u82 82) u116 116),Z2300,Z2300⟩,⟨Z3325,(R (R Z7799 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z551 79),(R Z4618 u126 126),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1514 22),Z5698,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2531 113),(R (R Z7075 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3617⟩,⟨⟨(R u79 Z757 79),Z4865,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1814,Z6098,Z1814,Z1814⟩,⟨(R (R Z2801 u86 86) u126 126),(R (R (R Z7265 u40 40) u82 82) u104 104),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3882,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4963,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6298,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2855,(R Z7348 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u84 Z184 84),(R Z4156 u78 78),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5110 u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2113 106),(R Z6755 u82 82),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3198,(R Z7707 u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u88 Z396 88),Z4476,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1390 u92 92),Z5532,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2352,Z6970,Z2352,Z2352⟩,Z3420⟩,⟨⟨(R u15 Z619 15),Z4712,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5767 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),(R Z7165 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),Z4992,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1920,Z6494,Z1920,Z1920⟩,⟨(R u49 Z2930 49),(R (R Z7446 u40 40) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4324,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1265,(R (R Z5147 u78 78) u126 126),Z1265,Z1265⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z6841 u40 40) u104 104),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3253 127),(R Z7730 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4524,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1470,Z5556,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7000,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3496⟩,⟨⟨Z688,(R Z4750 u126 126),Z688,Z688⟩,⟨Z1712,Z5857,Z1712,Z1712⟩,⟨(R u60 Z2664 60),(R Z7216 u82 82),(R u60 Z2664 60),(R u60 Z2664 60)⟩,Z3722⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4050 u78 78),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1072 u86 86),Z5021,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1950 u40 40),(R (R (R Z6634 u40 40) u104 104) u108 108),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u106 Z3001 106),Z7586,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4368 u126 126),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1297,(R (R Z5186 u78 78) u126 126),Z1297,Z1297⟩,⟨Z2241,(R Z6896 u108 108),Z2241,Z2241⟩,⟨(R u63 Z3273 63),(R Z7761 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u106 Z500 106),Z4576,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1501,(R Z5607 u126 126),Z1501,Z1501⟩,⟨(R u49 Z2509 49),Z7032,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3560⟩,⟨⟨(R u15 Z738 15),Z4821,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1789,Z6014,Z1789,Z1789⟩,⟨Z2761,(R Z7247 u82 82),Z2761,Z2761⟩,Z3773⟩⟩,⟨⟨⟨Z141,Z4106,Z141,Z141⟩,⟨Z1129,(R Z5055 u126 126),Z1129,Z1129⟩,⟨Z1977,Z6721,Z1977,Z1977⟩,⟨(R u60 (R u28 Z3086 28) 60),(R Z7623 u108 108),(R u60 (R u28 Z3086 28) 60),(R u60 (R u28 Z3086 28) 60)⟩⟩,⟨⟨(R u79 Z344 79),Z4422,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5470,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2319,(R Z6927 u108 108),Z2319,Z2319⟩,⟨Z3341,Z7817,Z3341,Z3341⟩⟩,⟨⟨Z562,Z4634,Z562,Z562⟩,⟨(R u22 Z1518 22),Z5712,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2535 113),Z7098,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3632⟩,⟨⟨(R u15 Z761 15),(R Z4907 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1820,(R Z6182 u82 82),Z1820,Z1820⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R (R Z7274 u40 40) u82 82) u104 104),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3903 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4969,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,(R (R Z6323 u40 40) u104 104),Z1873,Z1873⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z7378 u40 40) u104 104) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z189,(R Z4172 u78 78),Z189,Z189⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5116 u78 78),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u106 Z2168 106),(R Z6762 u82 82),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3202,(R (R Z7714 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u1 Z415 1),Z4494,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u60 (R u28 Z1398 28) 60),Z5538,(R u60 (R u28 Z1398 28) 60),(R u60 (R u28 Z1398 28) 60)⟩,⟨Z2362,Z6986,Z2362,Z2362⟩,Z3455⟩,⟨⟨(R u15 Z631 15),(R Z4728 u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1630 u24 24),(R Z5778 u126 126),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2597 49),(R Z7177 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3682⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4014,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5004,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1929,(R (R Z6542 u40 40) u104 104),Z1929,Z1929⟩,⟨(R u113 Z2943 113),Z7460,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z256,Z4334,Z256,Z256⟩,⟨Z1283,(R Z5152 u78 78),Z1283,Z1283⟩,⟨Z2191,(R Z6851 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3259 127),(R Z7736 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z465,Z4538,Z465,Z465⟩,⟨Z1480,(R Z5576 u126 126),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7008,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3506⟩,⟨⟨Z692,(R Z4758 u78 78),Z692,Z692⟩,⟨(R Z1736 u42 42),(R Z5887 u82 82),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2719 49),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4070,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1082 22),Z5026,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1959,(R (R (R Z6643 u40 40) u104 104) u116 116),Z1959,Z1959⟩,⟨(R u63 (R u60 Z3024 60) 63),(R (R Z7590 u40 40) u104 104),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4388,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u28 Z1302 28),Z5427,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u60 Z2250 60),(R Z6904 u82 82),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u127 Z3300 127),(R (R Z7769 u40 40) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z512,(R Z4588 u126 126),Z512,Z512⟩,⟨Z1506,(R Z5616 u126 126),Z1506,Z1506⟩,⟨(R u49 Z2522 49),(R Z7038 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3589⟩,⟨⟨(R u79 Z743 79),Z4827,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z6030,Z1799,Z1799⟩,⟨(R u22 Z2768 22),(R Z7253 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3799⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4120 u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1153 u24 24),(R Z5091 u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),Z6727,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3124,Z7689,Z3124,Z3124⟩⟩,⟨⟨Z354,Z4436,Z354,Z354⟩,⟨(R u28 Z1343 28),Z5495,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2329,Z6937,Z2329,Z2329⟩,⟨Z3359,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u28 Z581 28),(R Z4648 u126 126),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R (R Z1547 u78 78) u86 86),Z5719,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u113 Z2540 113),(R Z7104 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3641⟩,⟨⟨(R u15 Z765 15),(R Z4911 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1827,(R Z6200 u82 82),Z1827,Z1827⟩,⟨(R u63 Z2814 63),(R (R Z7278 u82 82) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3978 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z4978 u126 126),Z917,Z917⟩,⟨Z1897,Z6410,Z1897,Z1897⟩,⟨(R u88 Z2889 88),Z7422,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4180 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5128 u78 78),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2172 106),Z6791,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3238 63),(R Z7718 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4502,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1406 28),Z5543,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2373 u42 42),Z6990,(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3462⟩,⟨⟨(R u79 Z657 79),Z4740,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5783,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7189 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1037,(R Z5011 u126 126),Z1037,Z1037⟩,⟨Z1933,Z6570,Z1933,Z1933⟩,⟨(R u113 Z2953 113),(R (R Z7472 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4346,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1288,(R Z5157 u78 78),Z1288,Z1288⟩,⟨Z2212,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2212,Z2212⟩,⟨(R u63 (R u60 Z3265 60) 63),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R Z482 u42 42),(R Z4550 u126 126),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1490,Z5581,Z1490,Z1490⟩,⟨Z2477,(R (R Z7018 u40 40) u104 104),Z2477,Z2477⟩,Z3531⟩,⟨⟨Z696,Z4809,Z696,Z696⟩,⟨(R u106 Z1752 106),Z5970,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2733 113),(R Z7225 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4080,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1086 22),Z5043,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1969,(R Z6686 u108 108),Z1969,Z1969⟩,⟨(R u127 Z3061 127),Z7597,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4404,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1308,Z5450,Z1308,Z1308⟩,⟨Z2260,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2260,Z2260⟩,⟨Z3320,(R (R Z7780 u40 40) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z543 79),Z4604,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1510,Z5654,Z1510,Z1510⟩,⟨(R u113 Z2527 113),(R (R Z7048 u82 82) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3596⟩,⟨⟨(R u79 Z748 79),Z4855,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,Z6066,Z1810,Z1810⟩,⟨Z2774,(R (R (R Z7258 u40 40) u82 82) u104 104),Z2774,Z2774⟩,Z3827⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4136 u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u88 Z1159 88),(R Z5098 u78 78),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2029,(R Z6731 u82 82),Z2029,Z2029⟩,⟨(R u63 Z3140 63),Z7693,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4452,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1356,(R Z5505 u126 126),Z1356,Z1356⟩,⟨Z2342,(R Z6943 u116 116),Z2342,Z2342⟩,⟨Z3393,(R (R Z7828 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z602,Z4684,Z602,Z602⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),Z5739,(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨(R u49 Z2545 49),Z7122,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3649⟩,⟨⟨(R u79 Z789 79),(R Z4917 u78 78),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1834,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1834,Z1834⟩,⟨(R u127 Z2834 127),(R (R (R Z7284 u82 82) u108 108) u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24771 ok24771)
