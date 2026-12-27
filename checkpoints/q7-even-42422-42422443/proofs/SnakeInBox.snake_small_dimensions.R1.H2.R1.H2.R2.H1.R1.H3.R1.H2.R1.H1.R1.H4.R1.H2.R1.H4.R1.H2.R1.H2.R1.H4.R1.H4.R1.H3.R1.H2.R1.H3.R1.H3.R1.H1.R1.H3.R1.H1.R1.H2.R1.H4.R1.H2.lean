import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s24365 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 927853678659469328) (lf 57349) (lf 57349)) (node (lf 102816619585683) (lf 122607492284424) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045637) (lf 846770192460890120) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023615) (lf 8117414167024857743410) (lf 2023615) (lf 2023615))) (node (node (lf 7453250302387237781643) (lf 981896874993221656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138001260109995) (lf 1004418175557320724) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 6567788564747913576460) (lf 51133398294557) (lf 51133398294557)) (node (lf 3408193) (lf 972886378143219782) (lf 3408193) (lf 3408193))) (node (node (lf 12282159251) (lf 1135017065582231596) (lf 12282159251) (lf 12282159251)) (node (lf 47834057990151) (lf 860288695843356722) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 7748380189865518874644) (lf 7047274535) (lf 7047274535)) (lf 3416479)) (node (node (lf 1564823) (lf 136347495596096) (lf 1564823) (lf 1564823)) (node (lf 6241755205) (lf 108864469794886) (lf 6241755205) (lf 6241755205)) (node (lf 16712130743) (lf 828752498369429540) (lf 16712130743) (lf 16712130743)) (lf 136350381572160))) (node (node (node (lf 872488965) (lf 1135024762163740688) (lf 872488965) (lf 872488965)) (node (lf 7852154901) (lf 14966128648) (lf 7852154901) (lf 7852154901)) (node (lf 135804116164807) (lf 882808885621522440) (lf 135804116164807) (lf 135804116164807)) (node (lf 3318163) (lf 846777891995222072) (lf 3318163) (lf 3318163))) (node (node (lf 112160656171140) (lf 900805692213264412) (lf 112160656171140) (lf 112160656171140)) (node (lf 68723570860077) (lf 1004403882979688484) (lf 68723570860077) (lf 68723570860077)) (node (lf 138553297830044) (lf 7969795157547918180364) (lf 138553297830044) (lf 138553297830044)) (lf 3162443)) (node (node (lf 6107144219) (lf 112155823800366) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 122607492726834) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 7969822183543728963604) (lf 2056427) (lf 2056427)) (lf 113260637044752)) (node (node (lf 303139) (lf 1117002666804412488) (lf 303139) (lf 303139)) (node (lf 5302214727) (lf 1099000918718709842) (lf 5302214727) (lf 5302214727)) (node (lf 136905775554745) (lf 9002956954059747770404) (lf 136905775554745) (lf 136905775554745)) (lf 138549404860500))) (node (node (node (lf 1105927) (lf 119852807585816) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 1004410478438940684) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 972892974139195400) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 8117540271112959230008) (lf 3424537) (lf 3424537))) (node (node (lf 3422724115) (lf 9298059818845317169180) (lf 3422724115) (lf 3422724115)) (node (lf 532543) (lf 122606553202724) (lf 532543) (lf 532543)) (node (lf 876579) (lf 9002857861673805905932) (lf 876579) (lf 876579)) (lf 3391835)) (node (node (lf 51129237020685) (lf 918834385179476022) (lf 51129237020685) (lf 51129237020685)) (node (lf 7047159881) (lf 1098983324787834936) (lf 7047159881) (lf 7047159881)) (node (lf 7986896979) (lf 9002893894868871446548) (lf 7986896979) (lf 7986896979)) (lf 89620667334684)) (node (node (lf 127005875298439) (lf 9298140910026889052236) (lf 127005875298439) (lf 127005875298439)) (node (lf 598033) (lf 846753699786227720) (lf 598033) (lf 598033)) (node (lf 16980598971) (lf 9002857875967457067046) (lf 16980598971) (lf 16980598971)) (lf 927827290380009488))) (node (node (node (lf 9740205143287027277828) (lf 109955995140120) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 66524279136281) (lf 860278798225293332) (lf 66524279136281) (lf 66524279136281)) (node (lf 12765696388745191309338) (lf 8117234002149041668108) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3309863) (lf 990895279094595644) (lf 3309863) (lf 3309863))) (node (node (lf 1946361877) (lf 918834384642424876) (lf 1946361877) (lf 1946361877)) (node (lf 1630403) (lf 1098983323579875366) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 990868890815528972) (lf 7852597349) (lf 7852597349)) (lf 3260777)) (node (node (lf 8117414157133615939732) (lf 9150503897146556252218) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233316286277107722) (lf 1099000917242314812) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8389566549) (lf 7453232293481722200100) (lf 8389566549) (lf 8389566549)) (lf 10939269166)) (node (node (lf 128654337392778) (lf 122606687084582) (lf 128654337392778) (lf 128654337392778)) (node (lf 51133264076883) (lf 990873288056143880) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980599005) (lf 846770195413827626) (lf 16980599005) (lf 16980599005)) (lf 1116992771199516688)))) (node (node (node (node (lf 286739) (lf 1117004865827602448) (lf 286739) (lf 286739)) (node (lf 1089971177395601554) (lf 122608163454984) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 1098971775351734280) (lf 1761367) (lf 1761367)) (node (lf 8658067521) (lf 9002893911361545863218) (lf 8658067521) (lf 8658067521))) (node (node (lf 42334217707533) (lf 963883575726948376) (lf 42334217707533) (lf 42334217707533)) (node (lf 9224227824150620029082) (lf 1004423673115541524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241820701) (lf 9002758782482003574796) (lf 6241820701) (lf 6241820701)) (node (lf 3522881) (lf 1098989367538286666) (lf 3522881) (lf 3522881))) (node (node (lf 14429905047) (lf 981896874993221676) (lf 14429905047) (lf 14429905047)) (node (lf 118211393167559) (lf 882810542271004722) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 8117333085738890510356) (lf 15503777959) (lf 15503777959)) (lf 3383707)) (node (node (lf 8191210140627507527822) (lf 918844280784126024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 121509793849541) (lf 1004418179181199434) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577781943) (lf 8117414159328276348964) (lf 16577781943) (lf 16577781943)) (lf 963880284506996808))) (node (node (node (lf 1409392645) (lf 85764859985944) (lf 1409392645) (lf 1409392645)) (node (lf 3825508373) (lf 1004384090159480844) (lf 3825508373) (lf 3825508373)) (node (lf 9076798001593970114710) (lf 891820483057057800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260681) (lf 7969876246530466807864) (lf 3260681) (lf 3260681))) (node (node (lf 5301739535) (lf 1134992876326191132) (lf 5301739535) (lf 5301739535)) (node (lf 35738221912093) (lf 1004410480049553444) (lf 35738221912093) (lf 35738221912093)) (node (lf 761945) (lf 6936804511016068513804) (lf 761945) (lf 761945)) (lf 3293515)) (node (node (lf 10537361547) (lf 119852807913518) (lf 10537361547) (lf 10537361547)) (node (lf 40136939708425) (lf 1004406083345154104) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772246187) (lf 7231970434992514236436) (lf 15772246187) (lf 15772246187)) (lf 107212852920344)) (node (node (lf 1351843) (lf 9298140907827865796680) (lf 1351843) (lf 1351843)) (node (lf 61028197556295) (lf 1099000919121363032) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905708437688) (lf 9003001990056021557284) (lf 136905708437688) (lf 136905708437688)) (lf 4295163920))) (node (node (node (lf 4764803079) (lf 5637521432) (lf 4764803079) (lf 4764803079)) (node (lf 100617327796375) (lf 1004413776973873164) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221000) (lf 118754235842568) (lf 136354006221000) (lf 136354006221000)) (node (lf 3490077) (lf 9003002001051137835064) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 8043699236229295472668) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 860285396503117862) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 8117450174931155845132) (lf 1990885) (lf 1990885)) (lf 3318163)) (node (node (lf 85837127663781805736280076) (lf 927841584434233398) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 119310502125765) (lf 891817742196850748) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846332147) (lf 7969939277134040809492) (lf 16846332147) (lf 16846332147)) (lf 100066497314860)) (node (node (lf 1515687) (lf 1135020364117213262) (lf 1515687) (lf 1515687)) (node (lf 63228026216531) (lf 76972793364488) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846250171) (lf 8117540261217354580006) (lf 16846250171) (lf 16846250171)) (lf 1134992876326060048))) (node (node (node (lf 5033271307) (lf 117653516058648) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023577) (lf 1004400583371014164) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 6272631652368769122316) (lf 138003407855819) (lf 138003407855819)) (node (lf 3457325) (lf 7969903274725300846660) (lf 3457325) (lf 3457325))) (node (node (lf 83418980732527781374738436) (lf 102260219002924) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97926681115943860034904130) (lf 1004406082405629994) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 6789140490831622602772) (lf 7852564517) (lf 7852564517)) (lf 3482023)) (node (node (lf 270363) (lf 109956800512064) (lf 270363) (lf 270363)) (node (lf 8634058124478226456770) (lf 1004418178778546244) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135043461982863588) (lf 8117333094534983532580) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 100066497396790)) (node (node (lf 33538124898317) (lf 122609640030271) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 801730896981164040) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549821) (lf 8117459198623085019178) (lf 16980549821) (lf 16980549821)) (lf 112155286831120)))) (node (node (node (node (lf 1204357) (lf 981897974504865808) (lf 1204357) (lf 1204357)) (node (lf 3825623077) (lf 122608834625544) (lf 3825623077) (lf 3825623077)) (node (lf 12617969311018801217558) (lf 972875381952888840) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3162371) (lf 8117540267814424346674) (lf 3162371) (lf 3162371))) (node (node (lf 81000834017453136196747268) (lf 117653516222488) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4362575931) (lf 1099000914557960212) (lf 4362575931) (lf 4362575931)) (node (lf 105181121517887267174711324) (lf 7969759128750899150860) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3260741) (lf 9003002015344788996178) (lf 3260741) (lf 3260741))) (node (node (lf 18143619751945) (lf 136347495596076) (lf 18143619751945) (lf 18143619751945)) (node (lf 118210990497927) (lf 909832140035276850) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 7231925398996240449556) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 10939293740)) (node (node (lf 2214797329) (lf 9298077857433082495048) (lf 2214797329) (lf 2214797329)) (node (lf 121509793849485) (lf 122609103339594) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528440393833) (lf 7748515306650433257508) (lf 66528440393833) (lf 66528440393833)) (lf 112155823800355))) (node (node (node (lf 4630683653) (lf 981870486713761816) (lf 4630683653) (lf 4630683653)) (node (lf 7852236837) (lf 860280996711710732) (lf 7852236837) (lf 7852236837)) (node (lf 48934106603545) (lf 107759119400968) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244301) (lf 7969885253729721565240) (lf 3244301) (lf 3244301))) (node (node (lf 13892706443) (lf 900805692213428252) (lf 13892706443) (lf 13892706443)) (node (lf 8389107757) (lf 1004413778584485924) (lf 8389107757) (lf 8389107757)) (node (lf 1585337443753328672) (lf 7969822179145682452492) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3227987)) (node (node (lf 14698111123) (lf 900819985864589366) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745223) (lf 1004411580903374904) (lf 57730333745223) (lf 57730333745223)) (node (lf 2072805) (lf 7969840197942238478356) (lf 2072805) (lf 2072805)) (lf 10939269144)) (node (node (lf 1351717) (lf 9150512914241415659596) (lf 1351717) (lf 1351717)) (node (lf 122059683840142) (lf 1099000919389798492) (lf 122059683840142) (lf 122059683840142)) (node (lf 2056315) (lf 6936741474914936373286) (lf 2056315) (lf 2056315)) (lf 117653515730960))) (node (node (node (lf 13355835527) (lf 918834384642424856) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651826838) (lf 990896930777956364) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644776136) (lf 6051198665889813790732) (lf 16644776136) (lf 16644776136)) (node (lf 3490079) (lf 882808888037507132) (lf 3490079) (lf 3490079))) (node (node (lf 12013723795) (lf 963856087936303132) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288241696) (lf 1004406082137194534) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 8117477196528920117260) (lf 1990887) (lf 1990887)) (lf 3514795)) (node (node (lf 103914654638229) (lf 1135007169977679926) (lf 103914654638229) (lf 103914654638229)) (node (lf 14497161414) (lf 1004418178241675324) (lf 14497161414) (lf 14497161414)) (node (lf 16577880243) (lf 8117540251321749930004) (lf 16577880243) (lf 16577880243)) (lf 10939269164)) (node (node (lf 25841543503883) (lf 1117010363385823316) (lf 25841543503883) (lf 25841543503883)) (node (lf 102158438020455122562727954) (lf 801722100888010760) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727732084829) (lf 9002812842170206535722) (lf 68727732084829) (lf 68727732084829)) (lf 112155286667280))) (node (node (node (lf 9597722763) (lf 927851479636181016) (lf 9597722763) (lf 9597722763)) (node (lf 67623924949035) (lf 860290892853379092) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 7231862344203410636812) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424567) (lf 945863680867319876) (lf 3424567) (lf 3424567))) (node (node (lf 10000416900) (lf 5637668908) (lf 10000416900) (lf 10000416900)) (node (lf 125907840344261) (lf 909832139498405930) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876133) (lf 7748371182666264117268) (lf 1876133) (lf 1876133)) (lf 3252619)) (node (node (lf 1319055) (lf 927853678659469376) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 122608700686404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 138554908754148) (lf 7231925407792333471780) (lf 138554908754148) (lf 138554908754148)) (lf 102265520816186)) (node (node (lf 1351112876580175884) (lf 105013292728328) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 46734814781461) (lf 909817289648668680) (lf 46734814781461) (lf 46734814781461)) (node (lf 1056879) (lf 990885383489945642) (lf 1056879) (lf 1056879)) (lf 138546787123216)))) (node (node (node (node (lf 1204363) (lf 119852807913488) (lf 1204363) (lf 1204363)) (node (lf 4094058517) (lf 122610042732552) (lf 4094058517) (lf 4094058517)) (node (lf 135804250415315) (lf 882806686598234120) (lf 135804250415315) (lf 135804250415315)) (node (lf 3227907) (lf 7231970454783723536440) (lf 3227907) (lf 3227907))) (node (node (lf 918820095354028164) (lf 1117010363385823256) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4094124077) (lf 1004396186398179364) (lf 4094124077) (lf 4094124077)) (node (lf 138553297944780) (lf 6789203536828359393292) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211591) (lf 1098997064119681112) (lf 3211591) (lf 3211591))) (node (node (lf 84628054252200188107210772) (lf 1135043453861691436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8486466157489772093634) (lf 1004421476105519154) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449960523) (lf 7231952420594004721684) (lf 7449960523) (lf 7449960523)) (lf 102265520603152)) (node (node (lf 270353) (lf 9150512912042392404040) (lf 270353) (lf 270353)) (node (lf 13758931085) (lf 990907379560972370) (lf 13758931085) (lf 13758931085)) (node (lf 66527500640313) (lf 8117477209723059650596) (lf 66527500640313) (lf 66527500640313)) (lf 117653516222499))) (node (node (node (lf 13221601413) (lf 109955994976280) (lf 13221601413) (lf 13221601413)) (node (lf 31339772796967) (lf 1004403881369075724) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882073) (lf 1098987168514752520) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277077) (lf 9002920936257845018680) (lf 3277077) (lf 3277077))) (node (node (lf 18143082815497) (lf 7527172387765978988572) (lf 18143082815497) (lf 18143082815497)) (node (lf 12685099164) (lf 1004421475165995044) (lf 12685099164) (lf 12685099164)) (node (lf 942183) (lf 7231970430594467725324) (lf 942183) (lf 942183)) (lf 3408215)) (node (node (lf 1286173) (lf 1116992771199598646) (lf 1286173) (lf 1286173)) (node (lf 4899512329) (lf 1004421476508172344) (lf 4899512329) (lf 4899512329)) (node (lf 7449731119) (lf 7748515297854340235284) (lf 7449731119) (lf 7449731119)) (lf 89620667007004)) (node (node (lf 30239724199943) (lf 1135019264605585484) (lf 30239724199943) (lf 30239724199943)) (node (lf 647241) (lf 738667307118723080) (lf 647241) (lf 647241)) (node (lf 8255135803) (lf 7969822193439333613606) (lf 8255135803) (lf 8255135803)) (lf 85764859985936))) (node (node (node (lf 79791760533807327459983364) (lf 1116992771199516696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3825655833) (lf 1098983321835044876) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 7231790286609372577804) (lf 51133398278171) (lf 51133398278171)) (node (lf 3309861) (lf 9002956967253887303740) (lf 3309861) (lf 3309861))) (node (node (lf 14161436819) (lf 9298140883638609985564) (lf 14161436819) (lf 14161436819)) (node (lf 581699) (lf 1004418176765280294) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 9002956940865608237068) (lf 1990851) (lf 1990851)) (lf 3309923)) (node (node (lf 121508719730837) (lf 900822185693216826) (lf 121508719730837) (lf 121508719730837)) (node (lf 58829979639883) (lf 1004423675799896124) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007157) (lf 9003001981259928535060) (lf 2007157) (lf 2007157)) (lf 119857706909740)) (node (node (lf 58827026554891) (lf 1135043453861691476) (lf 58827026554891) (lf 58827026554891)) (node (lf 981902380672499858) (lf 891794094777597960) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 114852675792889672658288700) (lf 828755796904312874) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 136347495284752))) (node (node (node (lf 11476787339) (lf 1135017065582231576) (lf 11476787339) (lf 11476787339)) (node (lf 103916399648939) (lf 1004411578487455764) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 8117306059743079727116) (lf 6241869901) (lf 6241869901)) (node (lf 3391803) (lf 9002983993249698086980) (lf 3391803) (lf 3391803))) (node (node (lf 5838675991) (lf 927851479636181036) (lf 5838675991) (lf 5838675991)) (node (lf 1026930679425286276) (lf 1004423674591936554) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 6789149498030877360148) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 1269903) (lf 1135019264605519936) (lf 1269903) (lf 1269903)) (node (lf 5167996941) (lf 945864786217418822) (lf 5167996941) (lf 5167996941)) (node (lf 7986667575) (lf 6936804524210208047140) (lf 7986667575) (lf 7986667575)) (lf 112161125400640)) (node (node (lf 1466419) (lf 122606686879752) (lf 1466419) (lf 1466419)) (node (lf 51133264076821) (lf 1098968476816801800) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056439) (lf 7969822200036403380274) (lf 2056439) (lf 2056439)) (lf 963880277192015888))))) (node (node (node (node (node (lf 90119) (lf 112155823800336) (lf 90119) (lf 90119)) (node (lf 133603213631667) (lf 105015708942344) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995510293) (lf 882798990016725000) (lf 51132995510293) (lf 51132995510293)) (node (lf 1827007) (lf 846774593460338738) (lf 1827007) (lf 1827007))) (node (node (lf 1155085) (lf 1117004865827602456) (lf 1155085) (lf 1155085)) (node (lf 138001260109979) (lf 972882532805312532) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605853) (lf 6789149493632830849036) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440961) (lf 8117540281008563880010) (lf 3440961) (lf 3440961))) (node (node (lf 14429642899) (lf 927853678659469356) (lf 14429642899) (lf 14429642899)) (node (lf 56630687883271) (lf 1004403883919212594) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 9002758786880050085908) (lf 6912794663) (lf 6912794663)) (lf 3506557)) (node (node (lf 1826967) (lf 138546787287104) (lf 1826967) (lf 1826967)) (node (lf 5167947789) (lf 122608834904134) (lf 5167947789) (lf 5167947789)) (node (lf 16577880279) (lf 9002839860469435924516) (lf 16577880279) (lf 16577880279)) (lf 138549404860480))) (node (node (node (lf 1409359877) (lf 1117012562409111568) (lf 1409359877) (lf 1409359877)) (node (lf 4094107685) (lf 134153237331976) (lf 4094107685) (lf 4094107685)) (node (lf 9076798002144061571270) (lf 972880879511109640) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 9002857885863061717048) (lf 3178761) (lf 3178761))) (node (node (lf 1171471) (lf 918820090991181852) (lf 1171471) (lf 1171471)) (node (lf 4362575917) (lf 860290893927120932) (lf 4362575917) (lf 4362575917)) (node (lf 1827035) (lf 8117369110137863028748) (lf 1827035) (lf 1827035)) (lf 3195211)) (node (node (lf 3959644179) (lf 1117004865827602478) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 1098983324385181746) (lf 1646665) (lf 1646665)) (node (lf 1925323) (lf 8117396136133673811988) (lf 1925323) (lf 1925323)) (lf 10939432976)) (node (node (lf 319523) (lf 1135017065582329928) (lf 319523) (lf 319523)) (node (lf 7449731147) (lf 1004423677678944344) (lf 7449731147) (lf 7449731147)) (node (lf 136905775325369) (lf 8117540260117842952228) (lf 136905775325369) (lf 136905775325369)) (lf 1135026963804553306))) (node (node (node (lf 1006706695) (lf 136347495268376) (lf 1006706695) (lf 1006706695)) (node (lf 101717107957911) (lf 891817738975625228) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973286937) (lf 990907372917112840) (lf 5973286937) (lf 5973286937)) (node (lf 3490073) (lf 972878681561825336) (lf 3490073) (lf 3490073))) (node (node (lf 5570207763) (lf 7600977378459460927516) (lf 5570207763) (lf 5570207763)) (node (lf 516155) (lf 1098983323445657636) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 7453367388276404027404) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490139)) (node (node (lf 51131384569877) (lf 7896125297933001785398) (lf 51131384569877) (lf 51131384569877)) (node (lf 5973286921) (lf 1099000916973879352) (lf 5973286921) (lf 5973286921)) (node (lf 8255332435) (lf 9002902902068126203924) (lf 8255332435) (lf 8255332435)) (lf 981874339434151964)) (node (node (lf 1035927981061849222) (lf 963883575726997582) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1513252360850833424) (lf 882782497342062600) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 16846315739) (lf 7748515307749944885286) (lf 16846315739) (lf 16846315739)) (lf 85767544340496))) (node (node (node (lf 1138699) (lf 112155286831128) (lf 1138699) (lf 1138699)) (node (lf 4362543129) (lf 1004393986301149204) (lf 4362543129) (lf 4362543129)) (node (lf 121510733439179) (lf 666609717644263436) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162411) (lf 9003002003250161090620) (lf 3162411) (lf 3162411))) (node (node (lf 46731190542357) (lf 1116992771199516716) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663171) (lf 1099000915765919782) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 9003001976861882023948) (lf 7047258181) (lf 7047258181)) (lf 3309929)) (node (node (lf 8117414157133615939724) (lf 981886979388637242) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410416455883) (lf 1004411581708681284) (lf 120410416455883) (lf 120410416455883)) (node (lf 112434676557187077582389332) (lf 7969741127546529169444) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 10939433006)) (node (node (lf 1053944578863022218) (lf 122608700391487) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972369477) (lf 81370839941128) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980598973) (lf 9002857878166480322602) (lf 16980598973) (lf 16980598973)) (lf 1135007169977434128)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135019264605519888) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089973376418857106) (lf 107764957872136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 48934106587207) (lf 828760191729549320) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056889) (lf 9002902918560800620594) (lf 1056889) (lf 1056889))) (node (node (lf 42334217805837) (lf 981897974504865816) (lf 42334217805837) (lf 42334217805837)) (node (lf 9224227824150619963546) (lf 105013293416468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389369933) (lf 6567806579146423091212) (lf 8389369933) (lf 8389369933)) (node (lf 3547567) (lf 8117540285406610391122) (lf 3547567) (lf 3547567))) (node (node (lf 963870385950048390) (lf 1117004865827602476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127007486189767) (lf 1004410480989077554) (lf 127007486189767) (lf 127007486189767)) (node (lf 135255433986214) (lf 9002776801278559600660) (lf 135255433986214) (lf 135255433986214)) (lf 3441023)) (node (node (lf 2214830097) (lf 7896125307828606435400) (lf 2214830097) (lf 2214830097)) (node (lf 13758980293) (lf 1004421477716131914) (lf 13758980293) (lf 13758980293)) (node (lf 16577650871) (lf 846766896878944292) (lf 16577650871) (lf 16577650871)) (lf 981894680869027912))) (node (node (node (lf 2483134469) (lf 918820090991050776) (lf 2483134469) (lf 2483134469)) (node (lf 7852204069) (lf 860277698176778252) (lf 7852204069) (lf 7852204069)) (node (lf 1777753) (lf 945863679390810120) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 8117450199120411656248) (lf 3293449) (lf 3293449))) (node (node (lf 5301723147) (lf 7527091322972686172188) (lf 5301723147) (lf 5301723147)) (node (lf 68723839311917) (lf 891817740586237988) (lf 68723839311917) (lf 68723839311917)) (node (lf 8657805401) (lf 7231952416195958210572) (lf 8657805401) (lf 8657805401)) (lf 3211601)) (node (node (lf 12550643867) (lf 136347495596078) (lf 12550643867) (lf 12550643867)) (node (lf 5973286983) (lf 882810542673657912) (lf 5973286983) (lf 5973286983)) (node (lf 2072811) (lf 7305757411287486660628) (lf 2072811) (lf 2072811)) (lf 10939105304)) (node (node (lf 1368227) (lf 9298276015816687157320) (lf 1368227) (lf 1368227)) (node (lf 113813078204559) (lf 120959097700444) (lf 113813078204559) (lf 113813078204559)) (node (lf 1121531563521802424) (lf 1098968476817358884) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 109955994812432))) (node (node (node (lf 4764852231) (lf 136347495284760) (lf 4764852231) (lf 4764852231)) (node (lf 135801968418983) (lf 1004418175020449804) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376776) (lf 1098997064119549960) (lf 14564376776) (lf 14564376776)) (node (lf 3359007) (lf 7453367414664683094076) (lf 3359007) (lf 3359007))) (node (node (lf 10403094675) (lf 9150503880653881835548) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 1004400584578973734) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 9002893890470824935436) (lf 1876163) (lf 1876163)) (lf 3408225)) (node (node (lf 103914386186389) (lf 9150512902146787754038) (lf 103914386186389) (lf 103914386186389)) (node (lf 118760746303684) (lf 1004411581171810364) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662547) (lf 8117513229723985657876) (lf 16443662547) (lf 16443662547)) (lf 100060054863916)) (node (node (lf 1515685) (lf 9298122896727891165262) (lf 1515685) (lf 1515685)) (node (lf 50033618214931) (lf 1098955282677071880) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846119099) (lf 6936777505910978658346) (lf 16846119099) (lf 16846119099)) (lf 102258474057744))) (node (node (node (lf 2885902347) (lf 136347495432216) (lf 2885902347) (lf 2885902347)) (node (lf 16711622839) (lf 828743699524943892) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 6567779557548658819084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3359023) (lf 8117477227315245695044) (lf 3359023) (lf 3359023))) (node (node (lf 85771907383428) (lf 1135009369000722476) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681079912863791333380) (lf 882810541734133802) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 6936714443421567451156) (lf 6778560549) (lf 6778560549)) (lf 3195253)) (node (node (lf 10551816850932691550222) (lf 963880277192015936) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8043708269824413548682) (lf 1004421477313478724) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135043461982863588) (lf 765702103586127908) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1135007172595253302)) (node (node (lf 33538124849165) (lf 14966128703) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045651) (lf 828752495148040200) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664395965) (lf 8117477213021594533930) (lf 139104664395965) (lf 139104664395965)) (lf 113254932676624)))) (node (node (node (node (lf 1335429) (lf 1117005965339246608) (lf 1335429) (lf 1335429)) (node (lf 3825623061) (lf 111063492804616) (lf 3825623061) (lf 3825623061)) (node (lf 12618104419557713788950) (lf 97863514603528) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3187075) (lf 9002983983354093436978) (lf 3187075) (lf 3187075))) (node (node (lf 112710479093899) (lf 119852807913496) (lf 112710479093899) (lf 112710479093899)) (node (lf 35738222026797) (lf 860278799299035172) (lf 35738222026797) (lf 35738222026797)) (node (lf 121510733389981) (lf 8117333081340843999244) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293509) (lf 1098993765584797778) (lf 3293509) (lf 3293509))) (node (node (lf 31337759285257) (lf 138546787287084) (lf 31337759285257) (lf 31337759285257)) (node (lf 127007083520135) (lf 945860937054306354) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621361843598311496) (lf 801722104512135188) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 10938941456)) (node (node (lf 4362346521) (lf 927851480038883400) (lf 4362346521) (lf 4362346521)) (node (lf 13758980237) (lf 1098989372571549770) (lf 13758980237) (lf 13758980237)) (node (lf 70926621122665) (lf 8117450188125295378468) (lf 70926621122665) (lf 70926621122665)) (lf 113255335444515))) (node (node (node (lf 4630814725) (lf 1134992876326060056) (lf 4630814725) (lf 4630814725)) (node (lf 7852236821) (lf 860285394758287372) (lf 7852236821) (lf 7852236821)) (node (lf 5973401673) (lf 1098986069003108360) (lf 5973401673) (lf 5973401673)) (node (lf 3293453) (lf 8117459206319666413624) (lf 3293453) (lf 3293453))) (node (node (lf 13892706439) (lf 918820090991345692) (lf 13892706439) (lf 13892706439)) (node (lf 8389107741) (lf 945860936114782244) (lf 8389107741) (lf 8389107741)) (node (lf 843877) (lf 8117396131735627300876) (lf 843877) (lf 843877)) (lf 3277139)) (node (node (lf 12550627467) (lf 918834384642506806) (lf 12550627467) (lf 12550627467)) (node (lf 57729259986953) (lf 1004413779926663224) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876173) (lf 8117414150532183326740) (lf 1876173) (lf 1876173)) (lf 112161125400600)) (node (node (lf 10773348923200854310916) (lf 963882476215369804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 999912930287337614) (lf 134153237332072) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389615707) (lf 6936777503711955402790) (lf 8389615707) (lf 8389615707)) (lf 119852807421968))) (node (node (node (lf 13355901063) (lf 927841584031383576) (lf 13355901063) (lf 13355901063)) (node (lf 9076653868811560468630) (lf 1004423672578670604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 6567707499954620760076) (lf 1794139) (lf 1794139)) (node (lf 3522847) (lf 9002893916859104002108) (lf 3522847) (lf 3522847))) (node (node (lf 14161207443) (lf 981870486714220572) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705601568) (lf 1004410480183771174) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 9002920912068589207564) (lf 1892515) (lf 1892515)) (lf 3539297)) (node (node (lf 103914654638221) (lf 900822184887844922) (lf 103914654638221) (lf 103914654638221)) (node (lf 14497161412) (lf 972882535489667132) (lf 14497161412) (lf 14497161412)) (node (lf 16846315731) (lf 972858890352525332) (lf 16846315731) (lf 16846315731)) (lf 112161125400620)) (node (node (lf 58827026571307) (lf 1135024762163740756) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410953375891) (lf 828743699054886920) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926889558109) (lf 6936804527508742930474) (lf 70926889558109) (lf 70926889558109)) (lf 113254932512784))) (node (node (node (lf 10403029131) (lf 109956800512024) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665770) (lf 1004406080929234964) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 7305649320498383061004) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506487) (lf 9002956971651933814852) (lf 3506487) (lf 3506487))) (node (node (lf 85771907383428) (lf 136347495432236) (lf 85771907383428) (lf 85771907383428)) (node (lf 112713432342661) (lf 1004413778987139114) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 8117306064141126238228) (lf 16443547845) (lf 16443547845)) (lf 3424633)) (node (node (lf 1564833) (lf 112155823800384) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 1098986074036666436) (lf 1679437) (lf 1679437)) (node (lf 138555110105316) (lf 8117369123332002562084) (lf 138555110105316) (lf 138555110105316)) (lf 981886984287633466)) (node (node (lf 61026049810471) (lf 122605478772744) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 972867685371379720) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007735) (lf 9003001993354556440618) (lf 1007735) (lf 1007735)) (lf 918844280247222288)))) (node (node (node (node (lf 1335435) (lf 136347495596048) (lf 1335435) (lf 1335435)) (node (lf 7852236851) (lf 120959097602056) (lf 7852236851) (lf 7852236851)) (node (lf 119311441748119) (lf 972878680487821320) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 7748479288848530505784) (lf 3260675) (lf 3260675))) (node (node (lf 112159649513604) (lf 1135026961187029016) (lf 112159649513604) (lf 112159649513604)) (node (lf 4094124061) (lf 860285396368900132) (lf 4094124061) (lf 4094124061)) (node (lf 121510666272924) (lf 6936777489418304241676) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227975) (lf 1098999263142936668) (lf 3227975) (lf 3227975))) (node (node (lf 84628054252200188107210760) (lf 102260219002926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 7896134315035445444742) (lf 990896933328093234) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449960491) (lf 7305739396888977145876) (lf 7449960491) (lf 7449960491)) (lf 10939269136)) (node (node (lf 532513) (lf 9298086864632337252424) (lf 532513) (lf 532513)) (node (lf 14832738445) (lf 1004423677276291154) (lf 14832738445) (lf 14832738445)) (node (lf 113643749955258445950812216) (lf 909817291662245924) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 119852807913507))) (node (node (node (lf 11074183301) (lf 112155286667288) (lf 11074183301) (lf 11074183301)) (node (lf 30239992635415) (lf 860290892316508172) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 945866977925742600) (lf 5973385289) (lf 5973385289)) (node (lf 3293461) (lf 7969939296925250109496) (lf 3293461) (lf 3293461))) (node (node (lf 1140957193) (lf 7600959364060951412764) (lf 1140957193) (lf 1140957193)) (node (lf 16912982202) (lf 990896932388569124) (lf 16912982202) (lf 16912982202)) (node (lf 843843) (lf 7969840193544191967244) (lf 843843) (lf 843843)) (lf 3424599)) (node (node (lf 51129237069837) (lf 1135007169977516086) (lf 51129237069837) (lf 51129237069837)) (node (lf 57730333745221) (lf 1004423675531460664) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990771) (lf 7969876226739257507860) (lf 1990771) (lf 1990771)) (lf 837759151358033948)) (node (node (lf 10847144907794593103878) (lf 9150548943038434689100) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 647185) (lf 765688905285599240) (lf 647185) (lf 647185)) (node (lf 16980599027) (lf 7231970444888118886438) (lf 16980599027) (lf 16980599027)) (lf 85766202163216))) (node (node (node (lf 9740205138888510980100) (lf 1135007169977434136) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8120639543) (lf 1099000914021089292) (lf 8120639543) (lf 8120639543)) (node (lf 67626206978123) (lf 7453151215494289850380) (lf 67626206978123) (lf 67626206978123)) (node (lf 3326245) (lf 8117540273311982485564) (lf 3326245) (lf 3326245))) (node (node (lf 7748434236364146507923) (lf 102258474074156) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 614467) (lf 1004421475300212774) (lf 614467) (lf 614467)) (node (lf 1990819) (lf 8117540246923703418892) (lf 1990819) (lf 1990819)) (lf 3342691)) (node (node (lf 121508719730829) (lf 9298059835337991585850) (lf 121508719730829) (lf 121508719730829)) (node (lf 50033081278475) (lf 105015977771068) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727597867093) (lf 1098959680724336660) (lf 68727597867093) (lf 68727597867093)) (lf 136350381572140)) (node (node (lf 90068884532266470469812234) (lf 9150566962934502342742) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 909808493555515400) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 14020102025499227422780) (lf 7231970447087142141994) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 100059853537296))) (node (node (node (lf 13624270987) (lf 927853678659469336) (lf 13624270987) (lf 13624270987)) (node (lf 103916399648923) (lf 909832138022010900) (lf 103916399648923) (lf 103916399648923)) (node (lf 8389369947) (lf 738667311682322444) (lf 8389369947) (lf 8389369947)) (node (lf 3506491) (lf 990899677141106756) (lf 3506491) (lf 3506491))) (node (node (lf 3691175955) (lf 109956800512044) (lf 3691175955) (lf 3691175955)) (node (lf 1026932878448541828) (lf 105014769811498) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449944167) (lf 6936723450620822208532) (lf 7449944167) (lf 7449944167)) (lf 3219847)) (node (node (lf 1564827) (lf 1117005965339246656) (lf 1564827) (lf 1564827)) (node (lf 51132458688581) (lf 1004418178912763974) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130803) (lf 7453313358275015016484) (lf 16712130803) (lf 16712130803)) (lf 113260637044800)) (node (node (lf 3959873587) (lf 105014769303560) (lf 3959873587) (lf 3959873587)) (node (lf 64327403610181) (lf 828753594659684360) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056415) (lf 8117396152626348228658) (lf 2056415) (lf 2056415)) (lf 981894675969933328))))) (node (node (node (node (node (lf 155655) (lf 963882476215304208) (lf 155655) (lf 155655)) (node (lf 837769598262853778) (lf 122607894986760) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327672045589) (lf 972870983906312200) (lf 64327672045589) (lf 64327672045589)) (node (lf 137455464071358) (lf 9002857882564526833714) (lf 137455464071358) (lf 137455464071358))) (node (node (lf 24740957921293) (lf 1135019264605519896) (lf 24740957921293) (lf 24740957921293)) (node (lf 7010609527555859234970) (lf 1004421474092253204) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241820749) (lf 6936723446222775697420) (lf 6241820749) (lf 6241820749)) (node (lf 3473729) (lf 972888577166475338) (lf 3473729) (lf 3473729))) (node (node (lf 12282159239) (lf 112155823800364) (lf 12282159239) (lf 12282159239)) (node (lf 98531217785703672605851654) (lf 860290894866645042) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 6789167512429386874900) (lf 16577781959) (lf 16577781959)) (lf 3539325)) (node (node (lf 1564815) (lf 1135024762163740736) (lf 1564815) (lf 1564815)) (node (lf 6241755149) (lf 1098987173548294214) (lf 6241755149) (lf 6241755149)) (node (lf 16577880247) (lf 7231970443788607258660) (lf 16577880247) (lf 16577880247)) (lf 927851487487967304))) (node (node (node (lf 2483101701) (lf 1135026961187029008) (lf 2483101701) (lf 2483101701)) (node (lf 4094107669) (lf 134155384815624) (lf 4094107669) (lf 4094107669)) (node (lf 9076798002144061571222) (lf 103361072824328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211529) (lf 7453367412465659838520) (lf 3211529) (lf 3211529))) (node (node (lf 1140973579) (lf 85767544471580) (lf 1140973579) (lf 1140973579)) (node (lf 4362575901) (lf 1004406082002976804) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 801717706465624076) (lf 1827031) (lf 1827031)) (lf 3244363)) (node (node (lf 6107389979) (lf 113255335444526) (lf 6107389979) (lf 6107389979)) (node (lf 4899528773) (lf 1099000916571226162) (lf 4899528773) (lf 4899528773)) (node (lf 1925291) (lf 828743702276407316) (lf 1925291) (lf 1925291)) (lf 119857706909712)) (node (node (lf 352291) (lf 9150548940839411433544) (lf 352291) (lf 352291)) (node (lf 7449731143) (lf 122610042863704) (lf 7449731143) (lf 7449731143)) (node (lf 136905641107641) (lf 972867686445547556) (lf 136905641107641) (lf 136905641107641)) (lf 1135043456478969976))) (node (node (node (lf 1543577607) (lf 138546786959384) (lf 1543577607) (lf 1543577607)) (node (lf 135802102669491) (lf 1004411577950584844) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901657) (lf 1098993765584617480) (lf 8120901657) (lf 8120901657)) (node (lf 3522841) (lf 9002983986652628320312) (lf 3522841) (lf 3522841))) (node (node (lf 5570256915) (lf 918820091528314908) (lf 5570256915) (lf 5570256915)) (node (lf 516151) (lf 1099000915631702052) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 7748515293456293724172) (lf 1892581) (lf 1892581)) (lf 3539291)) (node (node (lf 51131384569869) (lf 9150503894947532996662) (lf 51131384569869) (lf 51131384569869)) (node (lf 7047028745) (lf 882810542942093372) (lf 7047028745) (lf 7047028745)) (node (lf 7718199347) (lf 909808495569223700) (lf 7718199347) (lf 7718199347)) (lf 1134996726765027356)) (node (node (lf 1368229) (lf 981897974504915022) (lf 1368229) (lf 1368229)) (node (lf 1728595) (lf 972854491231649800) (lf 1728595) (lf 1728595)) (node (lf 16846315707) (lf 9002893904764476096550) (lf 16846315707) (lf 16846315707)) (lf 963856087935844368))) (node (node (node (lf 1812045835) (lf 113254932676632) (lf 1812045835) (lf 1812045835)) (node (lf 8120705081) (lf 1004396185324437524) (lf 8120705081) (lf 8120705081)) (node (lf 138003542139091) (lf 9002677717688710758412) (lf 138003542139091) (lf 138003542139091)) (node (lf 3375405) (lf 1098981670956892220) (lf 3375405) (lf 3375405))) (node (node (lf 5704458261) (lf 102258876825644) (lf 5704458261) (lf 5704458261)) (node (lf 1728707) (lf 860285396771553322) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 1098955282677825548) (lf 7047258149) (lf 7047258149)) (lf 3342697)) (node (node (lf 8117414155484147122316) (lf 918844280247222336) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 120410416439435) (lf 909834889686761540) (lf 120410416439435) (lf 120410416439435)) (node (lf 139104933028083) (lf 6936741473815424745508) (lf 139104933028083) (lf 139104933028083)) (lf 117658683621422)) (node (node (lf 33538124898341) (lf 122608834625599) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327403610195) (lf 1098959680723648520) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067049149) (lf 882798992432857130) (lf 139105067049149) (lf 139105067049149)) (lf 1116994970222805008)))) (node (node (node (node (lf 1106053) (lf 113255335444496) (lf 1106053) (lf 1106053)) (node (lf 8929061901273685835922) (lf 122608700391432) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 65426781003847) (lf 846774590507466760) (lf 65426781003847) (lf 65426781003847)) (node (lf 8658034753) (lf 9002920932959310135346) (lf 8658034753) (lf 8658034753))) (node (node (lf 81000833945388945089052676) (lf 1117005965339246616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9224227823600260169882) (lf 122605479460884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241755165) (lf 6789167508031340363788) (lf 6241755165) (lf 6241755165)) (node (lf 3178821) (lf 9002984000946279481426) (lf 3178821) (lf 3178821))) (node (node (lf 13745439023113) (lf 113255335444524) (lf 13745439023113) (lf 13745439023113)) (node (lf 113812943986823) (lf 891817741525762098) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196222757368004680) (lf 6789203541226405904404) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506559)) (node (node (lf 4362346525) (lf 8043699260418551283784) (lf 4362346525) (lf 4362346525)) (node (lf 112713566560397) (lf 1004423676739420234) (lf 112713566560397) (lf 112713566560397)) (node (lf 9150697582724241866934) (lf 9002857874867945439268) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135017068199903304))) (node (node (node (lf 4630618117) (lf 927827290380009496) (lf 4630618117) (lf 4630618117)) (node (lf 7852204053) (lf 1004392886252634124) (lf 7852204053) (lf 7852204053)) (node (lf 5973401685) (lf 972885277557686280) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 882806689014251576) (lf 3326217) (lf 3326217))) (node (node (lf 5301723143) (lf 837755296893321244) (lf 5301723143) (lf 5301723143)) (node (lf 68723839311901) (lf 1004411579561197604) (lf 68723839311901) (lf 68723839311901)) (node (lf 1056861) (lf 7305739392490930634764) (lf 1056861) (lf 1056861)) (lf 3162451)) (node (node (lf 14698127515) (lf 138546787287086) (lf 14698127515) (lf 14698127515)) (node (lf 7047028807) (lf 1004410481391730744) (lf 7047028807) (lf 7047028807)) (node (lf 1925325) (lf 7453331363877431509012) (lf 1925325) (lf 1925325)) (lf 10939121688)) (node (node (lf 1400995) (lf 927853679062138956) (lf 1400995) (lf 1400995)) (node (lf 122059683872966) (lf 122610311299164) (lf 122059683872966) (lf 122059683872966)) (node (lf 136905708208312) (lf 6567806593440074252326) (lf 136905708208312) (lf 136905708208312)) (lf 112155286503440))) (node (node (node (lf 4764917767) (lf 100059853537304) (lf 4764917767) (lf 4764917767)) (node (lf 9076653869361651925158) (lf 972882532268441612) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644776150) (lf 1098999263142838280) (lf 16644776150) (lf 16644776150)) (node (lf 3408159) (lf 7969876248729490063420) (lf 3408159) (lf 3408159))) (node (node (lf 12013707411) (lf 9298077833243826683932) (lf 12013707411) (lf 12013707411)) (node (lf 11806208975238779568160) (lf 1004403883113906214) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876131) (lf 7748542315054057996300) (lf 1876131) (lf 1876131)) (lf 3440993)) (node (node (lf 103914386186381) (lf 981884780365381686) (lf 103914386186381) (lf 103914386186381)) (node (lf 13490503876) (lf 1004413780195098684) (lf 13490503876) (lf 13490503876)) (node (lf 16443662515) (lf 945837292588253204) (lf 16443662515) (lf 16443662515)) (lf 102265520603180)) (node (node (lf 12349391012) (lf 9298140911126400680014) (lf 12349391012) (lf 12349391012)) (node (lf 102158438020456222141603906) (lf 738671705165299720) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298289549712696230074) (lf 7231925411090868355114) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 4295327760))) (node (node (node (lf 5033385995) (lf 138546787123224) (lf 5033385995) (lf 5033385995)) (node (lf 16644513974) (lf 860288693830090772) (lf 16644513974) (lf 16644513974)) (node (lf 8191345281055680184474) (lf 6789140486433576091660) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3522863) (lf 7969939303522319876164) (lf 3522863) (lf 3522863))) (node (node (lf 85771907383428) (lf 109955995140140) (lf 85771907383428) (lf 85771907383428)) (node (lf 97926681115941660810297348) (lf 1004410480452206634) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2007269) (lf 7231862348601457147924) (lf 2007269) (lf 2007269)) (lf 3277173)) (node (node (lf 1319067) (lf 1117002666804314176) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 1004423676336767044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 138555110105330) (lf 6789203550022498926628) (lf 138555110105330) (lf 138555110105330)) (lf 102265520652346)) (node (node (lf 1351112876580225060) (lf 105012755791880) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 51132995624981) (lf 846766893925957640) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980353213) (lf 8117540263416377835562) (lf 16980353213) (lf 16980353213)) (lf 5637668880)))) (node (node (node (node (lf 1138823) (lf 1135020364117164048) (lf 1138823) (lf 1138823)) (node (lf 7852204083) (lf 122609103093768) (lf 7852204083) (lf 7852204083)) (node (lf 12618104419557713690646) (lf 1098976173398310920) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3195139) (lf 9003001997752602951730) (lf 3195139) (lf 3195139))) (node (node (lf 112710479093893) (lf 136347495596056) (lf 112710479093893) (lf 112710479093893)) (node (lf 35738222026781) (lf 1004393987374891044) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103053766813) (lf 765688909446594572) (lf 139103053766813) (lf 139103053766813)) (node (lf 3342661) (lf 990910672257384536) (lf 3342661) (lf 3342661))) (node (node (lf 48929945329673) (lf 1117010363385823276) (lf 48929945329673) (lf 48929945329673)) (node (lf 127008023109831) (lf 1004418177570586674) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598295112) (lf 9002812830075578630164) (lf 1621361843598295112) (lf 1621361843598295112)) (lf 89620666875920)) (node (node (lf 270361) (lf 7896134315027861192776) (lf 270361) (lf 270361)) (node (lf 14832738501) (lf 1099000918181838922) (lf 14832738501) (lf 14832738501)) (node (lf 66528306077785) (lf 882795693897973796) (lf 66528306077785) (lf 66528306077785)) (lf 113260637093966))) (node (node (node (lf 10000375941) (lf 100059182366744) (lf 10000375941) (lf 10000375941)) (node (lf 7852040213) (lf 1004400582834143244) (lf 7852040213) (lf 7852040213)) (node (lf 8120901719) (lf 972886377069330440) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 9002902921859335503928) (lf 3326221) (lf 3326221))) (node (node (lf 113259295359110) (lf 85767544635420) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723570745373) (lf 1004418176631062564) (lf 68723570745373) (lf 68723570745373)) (node (lf 876645) (lf 828739304229896204) (lf 876645) (lf 876645)) (lf 3342675)) (node (node (lf 14698111115) (lf 927841584031465526) (lf 14698111115) (lf 14698111115)) (node (lf 5973286981) (lf 1004418177973239864) (lf 5973286981) (lf 5973286981)) (node (lf 2072781) (lf 846758100785922068) (lf 2072781) (lf 2072781)) (lf 136350381572120)) (node (node (lf 125355399856260) (lf 981896874993287244) (lf 125355399856260) (lf 125355399856260)) (node (lf 647245) (lf 134155384815720) (lf 647245) (lf 647245)) (node (lf 8389615675) (lf 9002812839971183280166) (lf 8389615675) (lf 8389615675)) (lf 136347495104528))) (node (node (node (lf 13356032135) (lf 100061195714584) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 105012756545548) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 6789068428839538032652) (lf 51133398278219) (lf 51133398278219)) (node (lf 3178789) (lf 8117477222917199183932) (lf 3178789) (lf 3178789))) (node (node (lf 12013756563) (lf 1116978477548601372) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705568800) (lf 1004411579695415334) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 7969939272735994298380) (lf 1990891) (lf 1990891)) (lf 3162467)) (node (node (lf 103914386137229) (lf 102260219052090) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 1004421476776607804) (lf 1663051) (lf 1663051)) (node (lf 16846315699) (lf 9002983966861419020308) (lf 16846315699) (lf 16846315699)) (lf 10939433004)) (node (node (lf 58827831877675) (lf 1117012562409111636) (lf 58827831877675) (lf 58827831877675)) (node (lf 133605092909203) (lf 846758097832804360) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727329235005) (lf 7231952432688632627242) (lf 68727329235005) (lf 68727329235005)) (lf 136347495268368))) (node (node (node (lf 11476770955) (lf 963880277192015896) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550665754) (lf 882810540257738772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 7453223273088327909388) (lf 1810525) (lf 1810525)) (node (lf 3522871) (lf 8117540277710028996676) (lf 3522871) (lf 3522871))) (node (node (lf 10470203524) (lf 138546787123244) (lf 10470203524) (lf 10470203524)) (node (lf 1026932878649893058) (lf 1004418177033715754) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443547813) (lf 738671709728833556) (lf 16443547813) (lf 16443547813)) (lf 3449251)) (node (node (lf 1826977) (lf 963882476215304256) (lf 1826977) (lf 1826977)) (node (lf 5167996997) (lf 1099000917779185732) (lf 5167996997) (lf 5167996997)) (node (lf 8121147479) (lf 801730900605157412) (lf 8121147479) (lf 8121147479)) (lf 1135009371618508858)) (node (node (lf 11142328850567594852366) (lf 105014366601224) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076869) (lf 990882084149297160) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007727) (lf 1098971775352242218) (lf 1007727) (lf 1007727)) (lf 927851479636181008)))) (node (node (node (node (lf 7158066364012550996100) (lf 138546787287056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422855189) (lf 122610311200776) (lf 3422855189) (lf 3422855189)) (node (lf 135804250415303) (lf 101162049536008) (lf 135804250415303) (lf 135804250415303)) (node (lf 3285391) (lf 7969840217733447778360) (lf 3285391) (lf 3285391))) (node (node (lf 112160656171146) (lf 837755296490553372) (lf 112160656171146) (lf 112160656171146)) (node (lf 8389107771) (lf 1004400584444756004) (lf 8389107771) (lf 8389107771)) (node (lf 138553297944732) (lf 7231925394598193938444) (lf 138553297944732) (lf 138553297944732)) (lf 3293511)) (node (node (lf 1269787) (lf 5637668910) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 1004423675128807474) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266891) (lf 7453313349478921994260) (lf 8255266891) (lf 8255266891)) (lf 109964249595920)) (node (node (lf 1319068) (lf 963880277192114248) (lf 1319068) (lf 1319068)) (node (lf 990904631520952460) (lf 122609640210514) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 113643749955258445145505848) (lf 9002920925262728740900) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 119857706909780))) (node (node (node (lf 13221666949) (lf 5637505048) (lf 13221666949) (lf 13221666949)) (node (lf 65424633258023) (lf 1004406080392364044) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 972888576092618760) (lf 8120901717) (lf 8120901717)) (node (lf 3326229) (lf 8117513249515194957880) (lf 3326229) (lf 3326229))) (node (node (lf 2214731789) (lf 900805693018800156) (lf 2214731789) (lf 2214731789)) (node (lf 138551150198940) (lf 1004423674189283364) (lf 138551150198940) (lf 138551150198940)) (node (lf 843811) (lf 8117414146134136815628) (lf 843811) (lf 843811)) (lf 3490135)) (node (node (lf 51129505521677) (lf 900819986669961270) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933166948361) (lf 105015709335608) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852679251) (lf 8117450179329202356244) (lf 7852679251) (lf 7852679251)) (lf 89620667170844)) (node (node (lf 10847144912192639614982) (lf 9298122895628379537484) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 630857) (lf 801717702841434120) (lf 630857) (lf 630857)) (node (lf 16980599019) (lf 7453331373773036159014) (lf 16980599019) (lf 16980599019)) (lf 900805692213133328))) (node (node (node (lf 9740205143286557491204) (lf 102260219002904) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 35737953558553) (lf 860277698713649172) (lf 35737953558553) (lf 35737953558553)) (node (lf 50033349713947) (lf 7748299120674179547148) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 972880880585080892) (lf 3162407) (lf 3162407))) (node (node (lf 1220629) (lf 837769590141796396) (lf 1220629) (lf 1220629)) (node (lf 680003) (lf 1004423674323501094) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 972854492306014220) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178857)) (node (node (lf 6936696433977169445004) (lf 918836584202731578) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99739700883462732043010058) (lf 122608163815484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8389599349) (lf 6272640672762163413028) (lf 8389599349) (lf 8389599349)) (lf 138549404860460)) (node (node (lf 102266058326154) (lf 9298140915524447191126) (lf 102266058326154) (lf 102266058326154)) (node (lf 1089990970752647314) (lf 945837291111350280) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 14020102025498824769596) (lf 7969840210036866383914) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 900819985864507408))) (node (node (node (lf 11476885643) (lf 112155823800344) (lf 11476885643) (lf 11476885643)) (node (lf 138001394393267) (lf 1004413777510744084) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241869853) (lf 9002749775282748817420) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 9003002007648207601732) (lf 3350935) (lf 3350935))) (node (node (lf 5838659603) (lf 981894675969933356) (lf 5838659603) (lf 5838659603)) (node (lf 1630279) (lf 122606955855914) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 7231871355800711905300) (lf 7986815079) (lf 7986815079)) (lf 3375485)) (node (node (lf 1826971) (lf 117653516222528) (lf 1826971) (lf 1826971)) (node (lf 42336231399437) (lf 1004421477447696454) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 7969822192339821985828) (lf 16712130791) (lf 16712130791)) (lf 10939433024)) (node (node (lf 3691405331) (lf 122606955347976) (lf 3691405331) (lf 3691405331)) (node (lf 48933972254741) (lf 846767993437601800) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056383) (lf 9002839868166017318962) (lf 2056383) (lf 2056383)) (lf 1117002666804314128))))) (node (node (node (node (node (lf 155659) (lf 981896874993221648) (lf 155659) (lf 155659)) (node (lf 1089973376620322978) (lf 105015977410568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 93465468026888) (lf 64327135043605) (lf 64327135043605)) (node (lf 1056893) (lf 882803390479368242) (lf 1056893) (lf 1056893))) (node (node (lf 42333143965709) (lf 113255335444504) (lf 42333143965709) (lf 42333143965709)) (node (lf 9224227824150620029098) (lf 990896931314827284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369941) (lf 7969741114352389636108) (lf 8389369941) (lf 8389369941)) (node (lf 3506497) (lf 9002983996548232970314) (lf 3506497) (lf 3506497))) (node (node (lf 14429642887) (lf 963882476215304236) (lf 14429642887) (lf 14429642887)) (node (lf 98531217821732469624815622) (lf 1004406082942500914) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 6936741465019331723284) (lf 16577781927) (lf 16577781927)) (lf 3359103)) (node (node (lf 1826959) (lf 7600977402648716738632) (lf 1826959) (lf 1826959)) (node (lf 51132458639373) (lf 1099000917913403462) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577781975) (lf 7969840206738331500580) (lf 16577781975) (lf 16577781975)) (lf 963880282359513160))) (node (node (node (lf 4630585349) (lf 1135043453861691408) (lf 4630585349) (lf 4630585349)) (node (lf 7852236857) (lf 860268902083624972) (lf 7852236857) (lf 7852236857)) (node (lf 9076798002144061472918) (lf 1098981670956531720) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 7748515317645549535288) (lf 3227913) (lf 3227913))) (node (node (lf 3154255887) (lf 981870486713892892) (lf 3154255887) (lf 3154255887)) (node (lf 8389140541) (lf 882810541331480612) (lf 8389140541) (lf 8389140541)) (node (lf 1827023) (lf 9002812825677532119052) (lf 1827023) (lf 1827023)) (lf 3260747)) (node (node (lf 10537361555) (lf 117653516222510) (lf 10537361555) (lf 10537361555)) (node (lf 57729259987013) (lf 860290895269298232) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250155) (lf 9002839851673342902292) (lf 16846250155) (lf 16846250155)) (lf 138549404860432)) (node (node (lf 417827) (lf 9298122893429356281928) (lf 417827) (lf 417827)) (node (lf 5302181903) (lf 1098997069152944216) (lf 5302181903) (lf 5302181903)) (node (lf 136905708437720) (lf 9002983975657512042532) (lf 136905708437720) (lf 136905708437720)) (lf 100059182202896))) (node (node (node (lf 2617319431) (lf 100059182383128) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 909832137485139980) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043081) (lf 990910671452045320) (lf 136903762043081) (lf 136903762043081)) (node (lf 3391773) (lf 990893080071340088) (lf 3391773) (lf 3391773))) (node (node (lf 5570453523) (lf 7896125283639350624284) (lf 5570453523) (lf 5570453523)) (node (lf 516143) (lf 1004396186532397094) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 7969876222341210996748) (lf 1925349) (lf 1925349)) (lf 3277149)) (node (node (lf 85837127663781805736280084) (lf 9298077847537477845046) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57730333745161) (lf 1004410481660166204) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577896691) (lf 9002920916466635718676) (lf 16577896691) (lf 16577896691)) (lf 10939121708)) (node (node (lf 12416508069) (lf 1117005965339295822) (lf 12416508069) (lf 12416508069)) (node (lf 50033618231379) (lf 990868890009567240) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250203) (lf 9002956955159259398182) (lf 16846250203) (lf 16846250203)) (lf 981870486713761808))) (node (node (node (lf 2885787659) (lf 5637668888) (lf 2885787659) (lf 2885787659)) (node (lf 8120639513) (lf 860285395295158292) (lf 8120639513) (lf 8120639513)) (node (lf 138003542139083) (lf 6125057699778824273932) (lf 138003542139083) (lf 138003542139083)) (node (lf 3391789) (lf 891820485338775620) (lf 3391789) (lf 3391789))) (node (node (lf 5704491029) (lf 918836583665713196) (lf 5704491029) (lf 5704491029)) (node (lf 1613893) (lf 860290894329774122) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 6567779561946705330196) (lf 7852564549) (lf 7852564549)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 927851479636181056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129206509461643) (lf 1004413780731969604) (lf 129206509461643) (lf 129206509461643)) (node (lf 139104933028069) (lf 7969759141945038684196) (lf 139104933028069) (lf 139104933028069)) (lf 837769590745808950)) (node (node (lf 24741897609229) (lf 122609103093823) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972369429) (lf 765702099425329160) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980549853) (lf 9002893906963499352106) (lf 16980549853) (lf 16980549853)) (lf 109955995140112)))) (node (node (node (node (lf 1138821) (lf 963883575726948368) (lf 1138821) (lf 1138821)) (node (lf 4094107699) (lf 108864469516296) (lf 4094107699) (lf 4094107699)) (node (lf 47834326425623) (lf 882803388063301640) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056833) (lf 9002956961756329164850) (lf 1056833) (lf 1056833))) (node (node (lf 81000834017446539126980612) (lf 1135020364117164056) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1548349) (lf 1098983322371915796) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 6936741460621285212172) (lf 8389369885) (lf 8389369885)) (node (lf 3195205) (lf 990907373722501202) (lf 3195205) (lf 3195205))) (node (node (lf 48929945346069) (lf 119852807913516) (lf 48929945346069) (lf 48929945346069)) (node (lf 127008023060679) (lf 1004411580500721714) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621353597059760200) (lf 6936777493816350752788) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3539327)) (node (node (lf 270365) (lf 9150503904843137646664) (lf 270365) (lf 270365)) (node (lf 14832738507) (lf 111063493050442) (lf 14832738507) (lf 14832738507)) (node (lf 2039929) (lf 7453367401470543560740) (lf 2039929) (lf 2039929)) (lf 927853684363739212))) (node (node (node (lf 2483200005) (lf 85767544340504) (lf 2483200005) (lf 2483200005)) (node (lf 4093943829) (lf 1004393985764278284) (lf 4093943829) (lf 4093943829)) (node (lf 66526426882133) (lf 990899676335603720) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 9002893914660080746552) (lf 3178765) (lf 3178765))) (node (node (lf 5301985295) (lf 9297996768450533867548) (lf 5301985295) (lf 5301985295)) (node (lf 4094009373) (lf 909832139095752740) (lf 4094009373) (lf 4094009373)) (node (lf 761889) (lf 7453313345080875483148) (lf 761889) (lf 761889)) (lf 3195219)) (node (node (lf 12550627475) (lf 9150422830154240180278) (lf 12550627475) (lf 12550627475)) (node (lf 4899528713) (lf 891817741928415288) (lf 4899528713) (lf 4899528713)) (node (lf 16980467917) (lf 7748479269057321205780) (lf 16980467917) (lf 16980467917)) (lf 100066497314840)) (node (node (lf 1466531) (lf 7896134317226884448332) (lf 1466531) (lf 1466531)) (node (lf 122059683872910) (lf 1098999268176199772) (lf 122059683872910) (lf 122059683872910)) (node (lf 136905573990584) (lf 6789167522324991524902) (lf 136905573990584) (lf 136905573990584)) (lf 5637341200))) (node (node (node (lf 4765048839) (lf 900819985864507416) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651925142) (lf 1004421473555382284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006221000) (lf 134148204068872) (lf 136354006221000) (lf 136354006221000)) (node (lf 3440927) (lf 8117450201319434911804) (lf 3440927) (lf 3440927))) (node (node (lf 14161191059) (lf 8043708243428550230044) (lf 14161191059) (lf 14161191059)) (node (lf 11806492703664705601592) (lf 860290894061338662) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925351) (lf 7969903243938975268876) (lf 1925351) (lf 1925351)) (lf 3490145)) (node (node (lf 88521223348365) (lf 1116992771199762486) (lf 88521223348365) (lf 88521223348365)) (node (lf 118760746303684) (lf 945860937725395004) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880275) (lf 9002956945263654748180) (lf 16577880275) (lf 16577880275)) (lf 102259078152236)) (node (node (lf 32438747504683) (lf 981902372551442516) (lf 32438747504683) (lf 32438747504683)) (node (lf 102158438002440724053245970) (lf 765693303332175880) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2072701) (lf 8117369126630537445418) (lf 2072701) (lf 2072701)) (lf 109955994976272))) (node (node (node (lf 5033517067) (lf 918844280247222296) (lf 5033517067) (lf 5033517067)) (node (lf 33539064487979) (lf 1004403881905946644) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675162) (lf 6936714439023520940044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3359031) (lf 8117513256112264724548) (lf 3359031) (lf 3359031))) (node (node (lf 10470203538) (lf 112155286831148) (lf 10470203538) (lf 10470203538)) (node (lf 97926681115943859833552900) (lf 891817740988891178) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876165) (lf 7453223277486374420500) (lf 1876165) (lf 1876165)) (lf 3309941)) (node (node (lf 1319063) (lf 1135017065582231616) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 107764958167108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355885498596) (lf 6936777502612443775012) (lf 136355885498596) (lf 136355885498596)) (lf 918836589504331834)) (node (node (lf 1351112876580225036) (lf 122604941836296) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 64327135158341) (lf 882795691481792520) (lf 64327135158341) (lf 64327135158341)) (node (lf 1139548161054572732) (lf 972870984980430890) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 136347495432208)))) (node (node (node (node (lf 1204359) (lf 117653516222480) (lf 1204359) (lf 1204359)) (node (lf 4094058533) (lf 122609640030216) (lf 4094058533) (lf 4094058533)) (node (lf 119311441748167) (lf 846777889042399240) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 1098976173398753330) (lf 3219847) (lf 3219847))) (node (node (lf 85771370446980) (lf 138546787287064) (lf 85771370446980) (lf 85771370446980)) (node (lf 68723839311931) (lf 860280998322323492) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053652125) (lf 9002776796880513089548) (lf 139103053652125) (lf 139103053652125)) (node (lf 3162439) (lf 9003002018643323879512) (lf 3162439) (lf 3162439))) (node (node (lf 48932092846089) (lf 1135026961187029036) (lf 48932092846089) (lf 48932092846089)) (node (lf 127007486173319) (lf 972882534818578482) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925227) (lf 6936804515414115024916) (lf 1925227) (lf 1925227)) (lf 10939105296)) (node (node (lf 4362346513) (lf 8043708267617806041160) (lf 4362346513) (lf 4362346513)) (node (lf 121509793800333) (lf 1004421478253002834) (lf 121509793800333) (lf 121509793800333)) (node (lf 66528306077753) (lf 9002893903664964468772) (lf 66528306077753) (lf 66528306077753)) (lf 1135020366734786638))) (node (node (node (lf 11074117765) (lf 4295327768) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 860288693293219852) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 108858631045128) (lf 5973401625) (lf 5973401625)) (node (lf 3195157) (lf 7969903268128231079992) (lf 3195157) (lf 3195157))) (node (node (lf 9346855575561) (lf 1134992876326354972) (lf 9346855575561) (lf 9346855575561)) (node (lf 139100906021021) (lf 972882533879054372) (lf 139100906021021) (lf 139100906021021)) (node (lf 876647) (lf 9002839847275296391180) (lf 876647) (lf 876647)) (lf 3359063)) (node (node (lf 14698373275) (lf 100061195796534) (lf 14698373275) (lf 14698373275)) (node (lf 7047028805) (lf 972882535221231672) (lf 7047028805) (lf 7047028805)) (node (lf 138554170441932) (lf 9002857866071852417044) (lf 138554170441932) (lf 138554170441932)) (lf 138549404860440)) (node (node (lf 1368103) (lf 1117004865827668044) (lf 1368103) (lf 1368103)) (node (lf 5302231057) (lf 666609712007053320) (lf 5302231057) (lf 5302231057)) (node (lf 8255266907) (lf 6936804525309719674918) (lf 8255266907) (lf 8255266907)) (lf 138546786795536))) (node (node (node (lf 891803995751956615) (lf 963870381587218456) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 4362543159) (lf 122604942589964) (lf 4362543159) (lf 4362543159)) (node (lf 67626206978131) (lf 6936642381429482881036) (lf 67626206978131) (lf 67626206978131)) (node (lf 3195173) (lf 7969939299124273365052) (lf 3195173) (lf 3195173))) (node (node (lf 14161240211) (lf 1134992876326518812) (lf 14161240211) (lf 14161240211)) (node (lf 565315) (lf 1004413778718703654) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 8117513225325939146764) (lf 1925283) (lf 1925283)) (lf 3228003)) (node (node (lf 121506572181645) (lf 1135009369000771642) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081294923) (lf 990896933999181884) (lf 50033081294923) (lf 50033081294923)) (node (lf 16309182643) (lf 990873288862040084) (lf 16309182643) (lf 16309182643)) (lf 117658683621420)) (node (node (lf 58827831894059) (lf 1135026961187029076) (lf 58827831894059) (lf 58827831894059)) (node (lf 1089990970954113218) (lf 882786895388639240) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 14020102025499227619388) (lf 7969822195638356869162) (lf 14020102025499227619388) (lf 14020102025499227619388)) (lf 5637521424))) (node (node (node (lf 13624254603) (lf 1117002666804314136) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550600218) (lf 1004410478975811604) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241869909) (lf 7969732107153134878732) (lf 6241869909) (lf 6241869909)) (node (lf 3359035) (lf 972885278631592004) (lf 3359035) (lf 3359035))) (node (node (lf 3691192343) (lf 918844280247222316) (lf 3691192343) (lf 3691192343)) (node (lf 8412634141899923931268) (lf 990896932791222314) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 9002749779680795328532) (lf 15369543845) (lf 15369543845)) (lf 3539321)) (node (node (lf 1269911) (lf 1117004865827602496) (lf 1269911) (lf 1269911)) (node (lf 6241755211) (lf 1004413780866187334) (lf 6241755211) (lf 6241755211)) (node (lf 8121147447) (lf 9002812838871671652388) (lf 8121147447) (lf 8121147447)) (lf 109962102112320)) (node (node (lf 11142328850567594819598) (lf 122606552645640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672078421) (lf 90166933094408) (lf 64327672078421) (lf 64327672078421)) (node (lf 14093889000144529899582) (lf 6936804531906789441586) (lf 14093889000144529899582) (lf 14093889000144529899582)) (lf 109956800512016)))) (node (node (node (node (lf 1089541) (lf 1117010363385823248) (lf 1089541) (lf 1089541)) (node (lf 7852154917) (lf 12818645000) (lf 7852154917) (lf 7852154917)) (node (lf 119311441649815) (lf 1098979471933243400) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 8117414170323392626744) (lf 3293443) (lf 3293443))) (node (node (lf 918820095354028164) (lf 85766202294300) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33539064438813) (lf 860288694903832612) (lf 33539064438813) (lf 33539064438813)) (node (lf 1135028616763637916) (lf 7748434228663000907788) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3342663)) (node (node (lf 3959660571) (lf 109956800512046) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 105015306682418) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 7748461254658811691028) (lf 7181262891) (lf 7181262891)) (lf 112161125400592)) (node (node (lf 1335331) (lf 981894675970031688) (lf 1335331) (lf 1335331)) (node (lf 1695823) (lf 1098993770618060882) (lf 1695823) (lf 1695823)) (node (lf 136905775554777) (lf 8117513238520078680100) (lf 136905775554777) (lf 136905775554777)) (lf 136347495596067))) (node (node (node (lf 13221798021) (lf 117653515894808) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407855638) (lf 882810539720867852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 1098989367538040840) (lf 5973385241) (lf 5973385241)) (node (lf 3375385) (lf 9002956965054864048184) (lf 3375385) (lf 3375385))) (node (node (lf 1204243) (lf 8043681221830785957916) (lf 1204243) (lf 1204243)) (node (lf 16912982172) (lf 105014367158308) (lf 16912982172) (lf 16912982172)) (node (lf 942187) (lf 846753702739410956) (lf 942187) (lf 942187)) (lf 3539287)) (node (node (lf 33537050976269) (lf 9150485880549023481910) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729259970569) (lf 122607895380024) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852679219) (lf 882786897804951572) (lf 7852679219) (lf 7852679219)) (lf 918823944650850332)) (node (node (lf 15503646887) (lf 9150566957436944203852) (lf 15503646887) (lf 15503646887)) (node (lf 630801) (lf 828739301008310280) (lf 630801) (lf 630801)) (node (lf 16980599003) (lf 7969840207837843128358) (lf 16980599003) (lf 16980599003)) (lf 918820090991050768))) (node (node (node (lf 9740205143287027277830) (lf 1135009369000722456) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 66524816023607) (lf 1004392886789505044) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696388745191374874) (lf 7969660049559096819724) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3211559) (lf 9002983988851651575868) (lf 3211559) (lf 3211559))) (node (node (lf 1677893651) (lf 100059853537324) (lf 1677893651) (lf 1677893651)) (node (lf 1614019) (lf 122606687420454) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 9002983962463372509196) (lf 1876069) (lf 1876069)) (lf 3211625)) (node (node (lf 8117288054694580748428) (lf 7896125300132025040954) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291179273090748661770) (lf 1098983325056270396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121131093) (lf 6936723459416915230756) (lf 8121131093) (lf 8121131093)) (lf 100066497314862)) (node (node (lf 128655344099490) (lf 122605479125012) (lf 128655344099490) (lf 128655344099490)) (node (lf 8929206034056095482002) (lf 972858889278226440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599029) (lf 8117414162626811232298) (lf 16980599029) (lf 16980599029)) (lf 100061195714576))) (node (node (node (lf 13624500363) (lf 963882476215304216) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 945860935041040404) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 6272640659568023879692) (lf 68725718605909) (lf 68725718605909)) (node (lf 3375425) (lf 1098986069003403332) (lf 3375425) (lf 3375425))) (node (node (lf 5838921751) (lf 1117002666804314156) (lf 5838921751) (lf 5838921751)) (node (lf 56630687948871) (lf 1098983323848310826) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 7453232284685629177876) (lf 7047274567) (lf 7047274567)) (lf 3391869)) (node (node (lf 1237135) (lf 119852807913536) (lf 1237135) (lf 1237135)) (node (lf 51132458688525) (lf 1004423676470984774) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130775) (lf 8117396144929766834212) (lf 16712130775) (lf 16712130775)) (lf 119857706909760)) (node (node (lf 3959840787) (lf 105015306240008) (lf 3959840787) (lf 3959840787)) (node (lf 64327403610133) (lf 801734195516096520) (lf 64327403610133) (lf 64327403610133)) (node (lf 2023647) (lf 7231970451485188653106) (lf 2023647) (lf 2023647)) (lf 1135017065582231568))))))
set_option maxRecDepth 524288 in
private def p24365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1294767416d835e05b276dc2cb1db53ade01e8eb69e870e5429b4f4182b203ba79fc1191e7b1b34320c6f50c811936326816a9e77121c7904dc580620bb2339c6730d7b1b4435e46718dea19c267eccfd1b893ce603c81e09e6f141c2d44ebb89de3aea79ac52b0a621372799c13501e93cc602a850906410bb616b82ec9e5f183c2584dc39b860f941ff83fb1a71370e6e183f307de34ea6e1cd49080e39b2680c5bf092a17ba1edc2e507b533f667e8d01080e370a67ec3f307de33f2796c3f31cdd3cae20383f31ce13c860cd8f2088bf04942dc83c708bd3ca62e082868893129422446f38dea1bca793cd411cf20f9c7394f259ab239f41f88e9087b7155c1ed4dc7894a161c18784269b8b340c6e383f11b893c8e5488ba107e22dd21edc0d907b53c8630784b11daa0b4a1cbc039072d0a26164828885f70e2417d4f1f807e0bea78ec0cf07b93c6e252844c9e33128c25283d69e2f141c3024f1585ca033c1ed4f138b820a22788c2e507b53c3e27f80490a223c3602e8f0b8dc618ae364862a85170b241454f098592170414541b5835213d40da4f0789c6144247bc7f31172021447b4f05867e138c1764e6b870a0e0c1bc8e6a9e0306a478046938d921a4a781c4f50ad518ee364863a9e0300dc0da4eff89da17a42b54efd8bd615b277dc6950c7b19f431e4c2f988631341f78c2e9df33be420283ed18893be662183f31899051e07381469def10f42584ef58c120b42779c0a10c093bc617084a7094a0c82777c0d907bd08fe162823e9ddb009c17580591dd718843474ee7885a10dc43e4ed385823b4a772c02705d53b7e03b836a8cd719fc323c7090cd516f63808646814316f42dd84dc813b027400780a09db301dc1b64ed780ee0dba76ac6870d9f1b443674ed383360b52722c5b9024a09d26fcc2c90b921812690c4a30592172c302416d8aae036410441678a8e13742be856e82cb05940b681668d2f3a7c312c05b0cae188637d86248c27033426540999c8613c40e684ef09e235f42768e45099a13247148099046a08c410f8d211c3a37e4066820b04f2375c0d98cb1099700d4076c15501d5026660d8e29067e13b426580991c6e0b6c72284df0cb2188434982eb05da0df41bd84070c2632c47208d2100aa00d40ab8ee701d9184e60d8e29067e132c04c8e3705b613b472284df1c6213fc71d86130d2d38ee34686dd05da157c2884697983638c40248e29067e132c04c8e3705b61a5c1d08ebc8c2f170430244cb804e00947728e288133026416b84ca81330264265c4ef1c5102667698c1b09da391426584c7067e3b6434986210cb202641b784f109da391426684c91afa0e4c11a8231043e32c46908e1d1bf206cc066820b04f2375a04cc4ed1c8a3b4c60d833f1db21a3c30b862505ce02641b18c1b072632c41a980bb1c76016a766c6b70e1218fa71dc4cb098a01040248ed48133026472084ed1c8a38ec60d833f05ce0d4c1c08988813313b47228e3b1da6306c19f8ed90d1a184c35682e71dae3b34690838f06a626241c18cb1006a055c04c4edd807603ca76bced30996131c1c7836e9c77101c20083ef1a42390471d80cf1dad3b6626f84cb098e0bac176837308020fbc76e836e9da7306c2768e4509be006403b8cb1004213bc71482d7067e3b6476982ed1dbe3b5c7204ed9983601dc658802100fe375c76c84df0d26188432c84f11d3e35f2774c0bb011d3b7e1c3837b1dbd3b5e26584c907de3b5a773c0bf0cb2188434986550c261ab416b84ed1c8a137c06680cf1bf238ec29f83ef079e0bb420484cb098a0c8c193831f1c613b9627b8d7c9dc71a4c3108ee18cb23a7a76fce3700ee32c276ece4108c638ea76dc58b0212093a76cc1e709e235f276bce3b08c60f72350c6a10df21a3276ac31d1c6106ce01681a503ce13ac0d94ed385ae3b4c6908019001e0ba41758401005a3904658815701d93b4e2738031080e0bba1cbc39705f53b462aa85cb04153b3e2c5810908493b3622984631c760b7429e80c307a118e637386389d9711840b586c10e02193207ac5bf08dd03be07a801101dd3b262e482869d7f01d40f040cb819603240c4465d9d7e1972755c1af1d550ebe25383ae8d3b1b2434e4ec78df21a82762c2df05f53b0e30986969d831a5c75fc6f90db93ade16f8eb68cc71be433146b38d321a8a30ec61d0d653af627f83049d770e5417d4eb98a221b7e30b86de8d33185c34c42f985be0be232fc6fb0cbd3ade27982fa9d6b033407946a98c421aa2759c6f90cb93ac60d481b49273033c07941078206041c00e4105820a040400e486b8b7e04b4237485989460d8c1d746fd8cee1c2437e42d385820b4a2b9c0cd041115b62b984c90ad9213642c886b04ce096c426486b90b224e412c886a90b3099412b826310b13abe21f843d085a2262756c8f105322552755c0cd0a9a0822754c16f02ee058a4ddc883086e26ea753c17102f2058a752ce49046235fa750c40107d238fa74fc1a10365080e0d584d10406070a74ece9f1d423a72751cc9b18de087c6604ea19d4236341088e049d3f3a7c113820f044635da750c215045635ba74ece9d1d3f3a7c10d82311ad93a7e6c182171bf93a766bc8df7043e388a5dbc03501e500a60148bb7004200946284bb780522f340158bb68053008c014802f1771) (q (ReplayFast.packedGroup 6 0x298411a8ae09f3b17a415d49a5887226924a9c29d054e254a337c66f0cfd3e6e1ea84289ed715547b54f8f8b6a176a35bc57501f2065408c863f0d6e3dc620a82fd06993d8609b85cb08dd3d5e3038f8e9e9b162412942418af203fc1204f09856a073c7b049a581f215d4209492384c203dc2bb82408877248c44a843b10ed226644c89a49c77050c0a28c5e9133110c44c4d09821210a2419c47b106526fe0ca811a934b26fc4d2844510e926fe21a843710ed22662208433113126c62ba859a81af11144dd40d381ae034c0c449998916123423c88d892c3110c21f89a09247110421e88729217122c246848511ad208e0c982a70c12098c168430d81660c32409c12b051520264e383bb10351f9624387d9887e3c82384c0ff0af23d5c341423f81fe08fa33cc03d01e116e60fd8dca824b066c0e782930b72049471d82770cf21a02342c0750cd519f67c182ea8cd714940f046698cd607d2332c2b71ee115460cd8e3a83df1a140f78813076a14d440441ef8d0a1fbc253819b0fb21f5429a852b101219947a287e5039e0a4c75f8e3b0d0e1a0433e866703de020c1c283790aa219a441185b91e9915462f685e30bd22bdc6f98605046a087c6848dcf019a1544105468583320efc1dd85350a56248c4d889771216029c33289611e8a073c2f88293010602ec71d867f0d02191c33b866703ea07b42fa827304ee04944df86690bd2087c6044669892a16fc253886b15ce34040b28ea70c0a152c78a8421076119962e082b702563c247cd870903c117c60e7829303de199433486470d0a07d42f882d28feb1fd440983b90ff91fd61e083bb133112061da83bf077a1fd20a3c1210902051a7cdc1791e720a2a7ccc4ed0ad53e5e02381bc9f2b16cc2ed4e4583f639127c9c0cd04093e4608484269f1f12c436585d8847f15e411f4f8d88e205e41d74f8b8c82192a7c4c035012d3e1e0478f858c6a1a527c1c5111f031b7c3474f7f887e3cba7bec0391d753db61648f6c9ef7397c69884071c993de6320868305a93dde2788eb08d9b1aec366430d861a0ec27bac5510b19049e093812900393dce2a58f149ee304ac7844f6f8b0618127b6c5c505123dae2a886049ed314e40fa4f6780763ac27b2c6df0cad3d8e2e4828a9e1f0ab47874f61823e16d413b4f5f8a4a3d127aec6091eb70b4c2ed8f598dda1a0236cc6d91eaf1aec20a4f5585a2190c08d4f538b9611ca7a8c4a108e13d3e2bc864d81fe10522dec5bd0c993b9632386771dca07d27a6c12508c13d2e27782f49e4f03e408d4f0f8c120b4a782c12d08e13bde284831e9deb048424185b308c13bb609b85cb08e13b962fa82769d7f066c30782d30d02199c0f64ebd85a607c433486849c77183c169470f8c221a32321c6430d0d1c3625885db0d971bb4365470b80f21c2603f83ae8e0f05ac36d47018612109a37fc0d90df7155c10546f989ce38ea37ac3331e1d1bc616b8eec8dd3009434b46d19b863c9a364c60b1ded1b0e0138f0483bf06ac0ef42fb85c60bea160c2c11de91a2e16b8ee486bf0b6475e4307835a3afa16ac2c105a907d616381f483b706940ed42c585b20c1a120c2c5048106f60d181bc8377068c0dd41f7858e07da161c2db06bd09ce161827285a30b0416842cf85820b3a166c2c105990bae16b82ea85d30b5c17442ef85ae0bba1e7c2dd079d0c1616c8304879b0b741e6464f8d16193a344c68b0d1119d634586748cdb1a2c33646458d1619120b5c6d102d5192636886488cfb1b4436146438da2190a32dc67d0cb518d633e86348c5b19f4316400b8d92002a319c6c90c6519a637486688d771bd435d46ed8e021bfa360c7010d8119e638086788ccf1c0433346d78e121b5a30fc7090c3d1ade38486b68cef1c2433b466f8e1219ba373c6e70dd91b1e37386c68d4b1bc435246318de218c2355c6fb0d551b5637c86d48c231be430846ad8df21ab22fbc70f0bed1b6e38685f68db31c2c2fb46d78e0e17da261c6d709851b5636a84c28ca71b6c26146518db2130a0b5c65102d5193e329816a8c97193c0b5461f8c9605aa005c61f0015186e30d800a8c33186400546158c2a002a308c61100153d2601e8ec484eb0b0c13a4277858609da1aec2db06b90d8616d836087a30b741e84f39835a3ce275dc2df1d753cce2518f329e5f066c7974f2985923ca207ac4a301e90e5e16f83969e3f0b7c78f4f1385923c4a78ec2e51e393d1e3078ed29dbf0b8c76f4eef8aae3bba76bc2e31dad3b460d78ed09c8b0b0c7224ed985c63b62764c2c91d9121ae24a886a8767129c1d941dd835a07720f0c1ad03c13d160d681de85ef0b7c17b446b894611aa17ac2df05e90dc6171837086d70b8c1b5436985c60da22b9c1af0ae50eb625383ac8763129c1d8424d85960932128c2cb04a1094e165825287af0b941eb428d85920a32143c2c9050d0a161648284838706ac0e14205835e0812104c1af04110f7e17283de87b30b941ec431f85c20c7a214c4a50851109e2528426884b1294212424f8596093a106c1af0419081e0d78206841706bc10541e3835a078a190c2e106410c76170831c86330b8418c431b85c20c6a1b6c2e306d90dbe171836e87bb0b941ee4423894a108a239c4a308e511be251846e88db128c2364471894611c2798c2e11e613c661728f189d9f) (ReplayFast.packedGroup 6 0x281a34bca471fe63f7419484e514c23f3c5188aef13f60ccc02480bb0d2d291e5808fdd128629847e785fd030a05ec5c28ff71fe2291c0f38aef072a0e2c2388af707622bc405d83a10a6a204423d8814948f29845c2832912860dcc7e78a4314623fbc7f6838b148e0e840378fe89fe33fc45804ffb80b63fe6785850e9fef250c7fb839913d93fde5308b851fba079c4fd4ff5947e079c5754b0194c23f7419484e503622c027f9cfdd006600ac01289ed14163fc61cc8942896b0e84182432994c23f740d88943065212d41cc8b00896b3f740d8894307322eba194ca1f14aa0ca425a8ff0865329547fa8fdd0362250c53083291fe62bec28f8b8f07162c027facfdd14c2079c5c28afa9fe329847e78b8100923f740d8894306e612cc5d7838b171e0cbc1d080690d660c12194ca551fba287c0128e9f14c23f3c5c0894306e6195432c8ec70d260ca45b7838b171e0e8403482c286533f74012894306e60ca41754fdd9fea3f747f889f5004228aa7facff11fba250c5a78ff49fd73fac0138021147d3fae505802d13d93f767f58fdd12863fc47fac399154d3fce5c28a609fd729847f58ff1170a2a5a7f8c1c514c13fae53081c51fd53fbe4f6833314853fb64f6804914853fae7ee894306e629847e78abf15562a9c515838b00ce2abc19683a10a3e0b0c351869906be01244fa4fe98a3e0d7c359c6b305853f9e00682f89fbb29847ee81c5157d3f76271894306e629847e78fdd05d61a3c36f81c515563f9627f850e865329847e7833f06522e025a7c033169d3f86498826112d93f2e033806915d63f445b24f9d804e0bb4775805a928729840e289429ee7009c34a868f0c5a1b7c02e82611e0d237e130826911bd3b662678536970b0b241658f451f9607724a1c943170a2ebe5d784e509c62a9a5d7cb6f09d62afa5c2c943160229825afc33f1e0d2d5e2918ed8969f009c4fa4b4189aa14da593c04900b92c3626a856a96033f845808aa716123f9410b821d16e62d1453a84ed0bd22d3a580cfe11f9e0b2c5808abf15562a6c1938b0d153e27d40138b27158614fc10d8aa31f62173c2f68abb08020bb434886e71f5a158a593cb011fc22a6c5868a9f164e297410c8fb515452c9e2768fcf155627d40248027157e0c9c27f81810c022edc2138ab7169e179c55d83f505da1a3476182c508163dcc5594b0d859208541078ac31f3a2a8a580cb01161a085c10e8211168213b45ab8fb1164d2d3e165857109a2070c5a4c00d002e03c2593c0331f9e2d6c5a48b27064e2edc5a98a071fae0bb41f185710a962d3a5abc0331f9e17a42f38b5b16922c9c5ab8327176e2d4c1fa82ed1fae281a5a0c0331f9e2e145d98b5f151e13fc1938a2300922d0417580ef02b205545d7838714b12c4e2f48570961b3f847e78b23161a2c7c7f3803316263a7a7f3c2c915922b940f28f9d16092c4e19384ed0cb2195c34986df05da3ea42c7856f0ada152c2f38b1307d22c6a580cfe1043e08ac0e48b009fcb2a9c10f8b089fc70124089805c9fc30b241658207040a134400b81c29fbf0b241658b731f822c22586c2c905962c347e08b849fbb0c9c19f8a0e9fb7019c04746538ca63f6632d8e9e9faf13fc1998fd58d1e3f4e36f850e9fa30b247b2c52900fe078a5a0c2cb0d2a1a3c31686df00ba1444133858f04da2d025bcc6bd0db5250e277894292bf3d9428740d792be035c43f42f7801a0bda4a1c94314c207243008a0316f216a478f8eb713ea08a44f84b7985962132597c51f058529ee44189bb9fae25124afc409086a26ea4a1ca611f9e061416583b112863b14006800f0386133c1b6494394c23f3c0c283b1128610247e985fd059205ec1658f1f1d8a0034008803d0072070c268820d1e223f442398a7b1faa2de405d8803078e201a4a1c9431fa629847e782c9030a0b2c78f8ec505ea00340078011007a00e40e183b1099e13441b6820d1fa229ec4af8447039221345974fd784ba09844bb4b2f830a0ec45978fd581760e84400495f817620124a1cfd30c0229847e78181084e21fc4a18ec5136600f40728a829287298416482cb12863b14006801103861344106494385963f4c3008a611f9e060421389430592257c43f81151d8a00f40fd8a669fa73f4c530481f903e10dc3da47a78f4e097c3d44fd39f9e0b240c282cb07623c7c762800d001e004401e80390386133c268836d041a3f441bc8a7b94f62abc10e8b109fa3289c519821d14553f3e1658fcd8a1201540e14fcb899e00540e14fc98a463b5a7e3c4ef1d893f1603486590c6602427e1c4631dad3ef6037851f06c10af609c82bc9f6713cc1cb4f9f87323b12570c2c9059603642ab820c8cdb19b42fb4acf85923eba471c8f304ba238a564c2c91ebd2a4e0aa82b894c33ef41648a930576298456782c905962b22549ca611f3e2a4c16482cb1f662b3c564c23304322b845648fc18a9a081a7d9cfbf059205cc0bd8fb29f7f13c47804fbd9f3e2a4c7ddc03b1eed3ee601d81b49f6f019c0484f9f9f3e2b2410f8ae1042e2b3c7dac2c91f392ede16585a504d919ce0ab8bb6848319cc1204fb38bda057c15c4fb185920aea7d7c07503b93eb62c7826c9f5713bc1ca82f49f530c9c27f8f069f4f105c78a4fa5819e03c27d1c84d1f4318042d44f9f85920b2c1038f930a9a))) (q (ReplayFast.packedGroup 6 0x1b7c8088bf0a02b057424d5013819e0f62808c58f0899403e2d2844ca01b0b9477750098bda40160ac849c97b32f645ed8ee109c60bac801c68f0dbe2fc47adc58f1e353bde5228f31145d3b860198031145a3eec5144bd986e631345ec8bf514a5313625184a71873148c1b44bf5894617b424c4bf189c612942538fa9148a3cc451785010a222f6e19f89ee97b30dec1c38a488bbb181c2ee4bd191ae11ec46949438b9604dc14548338c1216cc7ad481f80aa3bda35ac8331061194e222881e8c5f01a41bf89428987130c10f82211799130e5e8823517d110261e286530812130c1ca8ef8898700fc2618bf90812194c00786b50a8a30541178c2717b218bc1c58c3e97b3079c6048525201118be26184090ca618bc0a08bd88c5f01a4261801f0d6a12fc3298373012218bc763836108aa2f6235ac03f09862fe420486b5045e309a35ac4c30d6a302401f8bf908120044007821d182a09e410584d503c52f3e1d0880c8d6b130c35a8c3f007e2fe4204865306e6007c0f38bcf17b30e546264bcf8186050422a8fb707a21ab431746b58716194a358c6331dc1130e204865306e600fc00f853d07e60e2c1ca823501862fc45fa8069028211541e886b50d6218d4352808d07760d72204c03d17c600f45f2853d007e2f3427481a10ca60bcc1b9800f001a0b741c5839517b62f84034845507d640145e783610d4a1ac426183cd09f213fc204831f17b12f3e28b851f179e078c13c900e8ca700f461c865317c93ffe1e780050589194e01f803d179a13bc17a900307d62f843298bcf1ffe4012329c03d07ca2f7c1a48bd917c613fc29e803f179a13a40d0801f05ba079c329803d007e2f341f58be109de145c29b85ed2009400e01f803d179a00448018bcf03ce40348088905007a13bc29b85ed070a2f82808c4d50a4227cc4f8821f04562f445e98209048a1812807c21f17a1401e1e28475200d403601f803d200a2f32801c03f007a2f34277800f078a14948018bdb06de40142928fff1ec2078a804c27903c5400e01f803d179a13bc801900584622f52801c355078a3fdc2f18fff08d640145f04fff8bda3fda61cc03f187208d47ff823317d93ffe01f823509de400c7ff8bf10bda3fdc5f3851f093200fc5f8806907e614f4061845307a21ac4352837906c13ffe29182331ffe2fb2801c03f046a27dc1f984ef001e0f145fa814120064024806836f10d60e14462500d97ea0f145f8845506fe26d4805c5bf08d540265fa83c50a42148c5f8900788d6401622a837f1369400e5fa83c5070a14dc290852317e211ac7fec45513693fde2928536987313bc17a8323007e007c1e28bf9189e13947fe83e71df2312c1a48c3909fe3fdc4afc95f20013fde0f38ff70a4a30227fec03f17f213bc0078ffca003139474f4ffd9ffa14942918c09187e079c1bc89049ffb3ff41178c27120a0e146268fff8bda14da7fec1eb03ce3fdc29b8c27181231340f18141070a0adc462436d8a460db27fbc1eb0a6e17b46134ff3888a21f27f8c49909423fbe09684729fdb11442bf844a9fd3140402381ba9fbf13fc199804906090ca627f833306513f762808f968cbf197c30a4d098b1634227e7c35306312f0e015802517853f2651982171f6a28ea7e1c6f70b352a7e2f4856c94cf2a7c30181d514cd3f0630f867e973f169477e4a67973e3ed4533823516452e7e7da821f043a2a3a5c9c5e916012d060638b40970b13ac0198e9e968315141e84a9f8c06075454f8a71043a2c1254fc60303aa2a7a586c11500b92c0627683931567148c29b4a9f845e085c5334a9b8bce255627685708def1a2437b460383aa2a6c559860314ba0864551493984da163c288460383aa2a9c515860315662a8c54f8a9b0596086c5618bb7156e24e44aa81fb052224da4aacaa71546086c5618bb7156e24e455182c912aa0a8c4744939806a0f8c1fa893895ff0e447e14ae18c1a0b52559c1d5153628ac16482bb0572055452e85e904422b0a4b1c4c7161924e65598abb02ae24e2301ca9b1456180c52e82c9041e2a4c551460384262a6a0eac1d515fe28ac57082c9059608147c98207003213542a681e3152e2c0415d8ab3154e29741f882c90c060ae40ad886b1576286c557845512c624a40e7890e96032b0c52e823315452bfe16482cb040a081c00884c91d6107560d88baf14c20754545823514fe2eca57bc0110032026a578c01501352bbe1308269126d29fe16482cb1f8129b611a8fde94c30b2c1648f92948713245a0425b808e01720eac2c905963e4c5218ae105920b2c0ea8a7f04b60fbc7e08a8e948f0af448dc1b70399096e16b82bd0a020b2c4f88047067e1b0c346868f1d661b7c0de8f0704b6163c1368a6c83ab290c01982d7057a140457081a305920b2c11a8205040e02fc00c853b09aa15340f18a5915fe2e7c1f88a471d3e0cdc176868d0daa074c0ea891a948f0b5c15e81a30caa196435686d50d260f4428f82ef08a62e4c1b98fc8948707e416482cb1f263f7c11a8a7494370e4c7e4494388aa0d8234bc33705d512d61a28fe48653012425a42bd9602250c1cc8b0112860e545238ff31fba0ca4272837314c20b245c286970a6a3a7c32c86570c661b7c5218fb7057a286a521cfdd065213945308fcf14863fbc7f24a1b9fb63edc05d8a1b028a) (q (ReplayFast.packedGroup 6 0x128c062834907721fea416cbad14ae05d40be901f151a057c0a087c2901f288452b800716e2192c25380bb1019192e5da864b151a10144478bac8c972ed480f8b9d07d62fd45d6463f894a128c253880f078e2042003cbb5105a001c0188a8d005a295c5da8ee1167e089c815864a800f2ed40038235045a2b040e58b3e86d711741c78b908153211457e40078286001c2c78f1b088a2e92003ca8d176a02a429e800709ce0bbc34886e70d2a18d42b1863f06d5192e10a822b1db90dae54685cf175a0dac325882f827203ba325c5cf07360e3c52b8b9100d202441588b5d02b20afa31fc4a3094e11542418b91108a31341c9852306e22bf452b8063105e0242054cbb5094a128c0544007976a12942518007015302a45ce461f8d76192a062c143094a17fc2518ba50b4e111421b89da81530b947778b21203e08845464007976a139c17786910dce1a3435681430a7a0f341e880c3000e031405485630b1e10e480240c5828617fc12a85a9086e4012054c14301f2065421b86071e7e12c2003cbb509ce0bbc34686ad0a7a0f440618a8d018a02fc0038143079a03e434886e70d2a18d44f585ff0946129c4da89c5112e065421b8f1b0b1e16a42b18255091e046407780f10c7e025430f8a5701520232416c40707de20b4546502d9f722b02815c15516b93b662628ed8a03b08d480e50298946179c1cd8498a04f0e6475b502584722c82801c0bb07422042780c08302ea05f425180dd0282057c22a83ed11a52fd61ca8efa97b30df41774897894617fc5d285a7086a2752449c49b17ea0572447c4a50946101c1f98b71173a222e75d801107b122262688208910f00fc75848458946129c03f852906e120c62a6820a905f079c8014389871202b23d9c0bb0f850d5e2f5849c828722242518357173a050c52b8a2101761ecc1e387ae86af3c64252901f151a152c5da83db04422c820a1c3570736050a416d01f1739131e19e8a2086af0d5c2e7814306d7128c24c40ad8946129c1b58369001e131c76240ab815602b430844978dce158a1abc14306ae20b4422849701dd20b625184a7105a222c1da8880905b31345c883571112129c80f8831078e2e721abc4a3094e2a344178c4d172220b444d888f06ae2212416ca8d105e31345c881430946129c2f385ed176a20b47be8b71080e224c418c87d06ae221a416cb5d151a05d40be84a3094e295c0ae813f105620c41ab882c905f050c1ca839b16e2295c42284970bda2f6c5ae813f105d211625386fb911e0eec3db414382862eb425186fa90833d642eb46fb88f6211235ac17502fa3eec7df815e8a5f13d47804143975a128c0a188411135050e35a8bd9111240945d6852f151a225c10e8b210dde2e741f681430df60adc2a682070d6a09ac44a50258b1e10d480248978a5e2a3411a8bb48df714bc5468bad043a2c843778b9d07da128c44b46ef894a128c806452f81de400c2978b210286087c2f48bb48a5f050c0aa8a57056e173c5d680cd04161bec29d84c90a9a2e747b38bb507d62b04274802b0a5e163c2b186ef0d26408433c8b70a0430e1c177452f975a2ed45ce83eb111212942268895086a2e920a1c17502fa2d740a1852f02c600d47df8ac1042e2c84394c0cd01e114be07781438bf617bc5ae8bad094a05d40be84a3094e2a340b08143045e0864418872915822c8423c8eef10562e742978455036a2e440078370a00b3c6c5d246b58d6a2ed459f822d200a2a3244bc89308fa20ba422c4871125210623b88968d6b2cfc5d684a320421ad48128ac1044608a41088b5d151a2c840aa854d019a295c105827915fa079c420847b108940965d690210d6a2cfc27a8fb920351ad625186b5204a2b0427a8f0114ae05047b38a8ca04b409c59f5021967e2eb481090251582409e11480ef1519409625184f51e02295c0778a8d028220c423b882ea04708941078223151a3b765908edd1581408659f817502fa17a45ae8163044640767df8ac0a03705d40be8a8d02be3c0480d4f69815e3da280dc2291581401611590039f762b02444c4a5094e22241dd87b09faf2d742f390049df713bc7a44ee180662f625f8cefb01d126be25284a713860eec40b4669815e14e43344805894a129c4d78805076a203a4d7c4a5094e0eec1df89ae97b7101c1f88bb520322e725ecc1cb158111062208ba5068a2862522ca5709c62f6c5ec8a4f2006406c5f88ee105da1a543168a57094a129c4f7901d1e623f5c522501d93de28bc023844500b92fc65ec8a4f2006406c5f88a56a0370f8c80f8a4aa02f033c1ef4bf185ae2fc437186930d8627ba801cbd9149e295c5ed84e3145200c41fe82ed0d1e1b7c8018a5b0b2a2fc2801ca2914ae2f6452783fd2006163c0188bdb09c60bb434786df17e1400e514803117b6138c52783fd05da1a3c36f8bf1149e166451c8a29200628f477f854d146a08740e58a2ca007405c5144bd994ae2f6c2718bd9145200c480d9002a02f13b42b7854d043228d25ecca57202e13b45ec80331ece28b25eccbd917b6138c252817502fa128c077844d02c6163c2f38bf109321b8c1b9869305d5405e80f8a4b14ae2f6c27184a514b640741f782ed202e1a3a80fc4a50946404a76ec0cd1db940760198fbb1459400e80182eca037101c1f88a5b149640662a58f18a02f) (ReplayFast.packedGroup 6 0x43e30886d500820c0408743a5874a0df480c8b9b094a128c48483c7120d0e967dc8abd03ce07ac57c8b5909da12ba17dc46100d240642fd837f09560e94271802d095a0bec19b82eb0d2a18d4276848901223ee455a81e703d62bd45a884af8bd23fda17dc37f01060bea256c3e9200d0e961bf9019010617ec0ba817d09462da422a9007090e12244e083a5119112ae041839c88c340640418b89171a2d9c1c383e9073a0bee0ba817d094626d423d847d13720e9446241b389e600f417c832320320bec1c881b317462e6c0268ba3094a10fc2168a1d01761ec2026c06905b612942538461009a2dfa230c4a50946129c7988add143a068c02389af004202ec02d88190c460f2c30841b3a03206cc2548b96874b17a40b141b388aa0d6c1f081b3017628620d9c083091206ca1adc4550946129c1ad439197160bfe2548b8c85f713cc01e82f920321294253834905fe279c5c48b8d142a2ddc17d80bb08b2115c23b880d102e12b425783a5074e1034207870685ff13cc01e82f90692406425382ff17360dae50e80ab16fd0bfe279803d05f20d2480c84a705f6115450b8b7b01760e8423b880c85f7020c0ba817d09460bfc1b5839103660bec0b188a68723128c487436b8946122448742ff89460bfc042848910310bfe25184a705fe0d6e4e283bb10310bfe041817502fa128c25381b305f6058c1dd88ce85f717a425184a7090e0eec4e641b382ea05f425187c702c6121c2f48824834b4064041817502fa128c5448a7d02be2a0422a81a513e602ec3e341a594fa2a2480c8a8108aa128c0a28a730912123c2f489d682d700ac74f414388aa2d02087c4f91de22dfa062c54d00db033410540659f722ac2025c38f189900ee0ca8064800f012c5d280c500da001c01d8b71072a02a67d9817502fa128c75b90148097001c01d8b7109e640645ce84a5094e112c1a4804b14422e0c546803d01522eb47d982fb14ae2e44055c0bb074218fc40640a980762dc44078475000e28840368b5d20322e74252817502fa128c52b8163017605143e287c7078e1f0a036c00700762dc42799019173a0b740368a8d007a0be407880ef064602fc06681551642295c0d38a21004202ac5d28349170602ec024805b0c4618440348067015102ae05580c589522eb2036c06d028502ae0038143094617ac24e8159151a01b60258ba5022a2882026c40b0742270a025c007028612942268a210b4a044c59f403b800e40645ce84a300762f6c1f48a8d175a3f5c0258ac1000e40645ce803b07c62e94252844d0b4a088c59f404b800e00ec5ed8fb9151900ee003804b007600c4019902d1519012e26f84eb1582072c59f804b1642084c7dd8a8c8097001c0ba817d0a9a15c454d8fbf0bd22d740b19022807703140039019173a129417686950cb6043c22685a5167e012c05f80c3018e2a34590854d041603c401a803b14ae2b040d9822315fa09e45ae404b821e0314176868d06b62e0c00384a508561ab480c8b9d05ba128c253804b138a1e6c4e783d101560c042a18611009a05ac035806d015105ae0039019173a128c25289cf081a050c07c84a7138a06544f580658c9e0e9425685f6809b050c25184a5139e03e40ca89eb175a013432786d31e5e25fa026c4a3094e01940368a5717220e4476f404b821e0314176868d06b62e0c0039019173a012c026845908ba2eb45c8836b1899013600384a5089a169459f83a1028606543568ec3000e40645ce82dd13d62e444228afd034a02ac0b583cf097214ec2a282c516420bfc2a1804d1d950bfe00384a508ea11ec23e89d311a2159c332820b019a406a0b5c2dd07920bfa025c10f018a0bb4346835b1706001c2159019173a0b7425184a70f26012c308806302d62e44181c52306e105ae0039019173a11540348bad2052295a025c00720322e7425384a5138610341e4814301f21e4c0ca82dd13d6012c18186d50a2e12ac327816b0da61b142308455175a12c430385e7139111862db89eb1722118442284ad15fa146c36d44ab8946129c22c845d175a2e441b58368815302a45c8404f809e140c182435b800e12940a1844d0b4a2cfc06281830bfe129c7988adf04a2288408980471f3a2a341dd8eab204a252217fc4a3094e0c0417f86110daa018c1ad851706e22e42087c0c5021e0bb21d1c3731899043e5d2868d0d5a001c80c8b9d028627ac25285ff0946129c21b844513861e644e789d10b5a12ac4e9847b175a12641b5838f1722043c54684c7105a2c842a283ce821f16cc3038437032a1ab416e80c3021e0f3c05585410c9e0e8c2fb44ab84aa050c21b84a5088a274425189cf0f32129c4e181950d5a001c80c8b9d05ba27ac41683cf0156151459084c7151a043c07088d1112e0a3c2f58bad12fa11642558fc105a1225e003817502fa0584814815c898f131c003482d800e40645ce80c3018e2a3459084c784d63aaa062c4a50646131c2258ba4800f128c5da800706e603145b88c4d17220dec1be8bad14ae126c0ab901d151903160038373101e295c1bc8c4d1721001e0038b71018a203e01c84ef1f3d03160038b71018a2e44325c38b0159186e30e861a818b203c5108a57000e2dc432580bb07422e0c062882d175a0e54401488f894a128c1ec8f19002e1344778482d88ea11544168b9c818b)))) (q (q (ReplayFast.packedGroup 6 0x27ca004c083000e12940ba817d094e06940048a8914fa277c0af8a9105b601a41bf84e1007629dc016840120421a3434a868f1d663b1c31686350dbe0134215813d016e0d8426085190a3a069c53c8f3114c627cc023833f01721844783805d037a03ec2c885970b260f7c08c41a795222a2453b840109c200b4810868d1d8e0dfc03480b707420d7205bc4a50946115454082e51dde02dc534413d894a129c28084ff14c63cc453c40b7842a087c53781cb14bd01365488a8914ee100400385ff09462a142d38595009a275201dca91000e17fc01d8a850b4e16541fb836b009b11f446a403b80762a0422a84a3009a27cc1a280b680b3128c253832d0742265a026c4a3094e0d2453c900313e500ee16f806905b612942518eef14d23c641ec81a709a202fc00b8ef113e629e401083a10092185434c8fde8013069425184a7009a002480f803b00b204f41d3834905fe2dec50b83a10176203423b881085ff069402680090076016409e83a705fe0fac1c843a7894a112a1c8c349170e2894180c3a1017618fa17fc1a5009a00241ad803a827b407c2ff85a70952128c5d48b9707d60f2202cc04d034a002401d901f1eb6016205bc0bb0ff5016625284a300b22ea45d083e1092d01660038595172e0fac1ad403b80b202dc5ca901f17120fac4f384a50bfe128c25385a708960d245bb8a15017620343d78819102e0e9c07c85b708b2103401d40b7894a0bfc2268b8a80b30e4480f8b89172a14f400384e107d60b74257803d097e194434e862b09de279c25284a305f20c8c1a48a1516ee008405d881700923f7c207840d074e016440c845908ae00ea004c04d034a001c180901f00120b5c271802d070e02dc09e8b89172a0fa429e82ef0d1a12bc36a84bf83423eec55844af894a129c28084ff15ae3cc45bb413d870e00b400384e305ae407c25284a700d212fc4f48ba1095e100419f86c30d1a1a543478ec31d8e18b436f83610586116c09e8b7b1e622b641d4c5010a1d04f627f8049075204f225fc387005a0fa431786a105dd12be80f8a1681fb163c7d440b7809a06941808009000e407c25b80fd17122e8403485190a3a285c80f80bb016d04f6162851100ba16442c98b79134902de1c38401016e00b427182ef0d2a18d405c833f0d1e1b7c4f4808d02762d7c7ce85910b26011438340b7867e138c02180b681fb01340d283010012001c07e84af142902de05b8f9c81730e1c016813d01720232257c33f070e00b427183e905de1a3c36f84b70a1d0f7e32285f6879b12fc25b8ffe81fb01340d2830100120e1c016800709c60fa417784b701fa289434786df09c60cfc28740fd897e0694026830100120fa41c3802d000e138c177868d0d5a11541e883cd017e3b1c034835d0286147c34786df0d221b9c34a86350a2e12dc04183df0ac617545af8a01141227f407e8279001e078a1efc5970b1e10ac252844f073a128c35b888081fb03ac09c83bb0119002680f842b000e12945b38b7516d2138429e83eb07be163c22784ad01fa115416d862f0d4e1aa430e865100120f42256c4a5094e140427f846195a63cc45b140fd93c6001c2c88593096e0c8c1f5853d09c203f47e986ae81fb146428e86db0d7a11541e683d101fa3dc21efcb75203e2da41f5853d000e13844f1842b07be11845858fbb1552068425684b70a3e2bb42578eb90dd512be2b185cf0baa2d1c13c82ba895b0fac22a853d09c20b6c31786a70d521b9c30e86510ac60f341e884fb09fa13fc2e885d301fa1b62230c21f08833eec55443df96ea407c5b483eb08aa001c2ff832306d616a41ef8b63066628321efd01f16d201a425284a71e620c6418d8ad309a201040d18a0d00420f7c585826b0ae50f7e16d8143018e186a180c04d034a001c2ff85a706022d9c5ba8b6b0b2a0fdc1b58455203e2da21b5c4a313a90c062ff81a50b4e013400384e3005a1184810868d1d860dac180859507be2864023844101763e721efc00709562e2c1948a18860300b4271846120421a3c36f83df060112ae25284a715b63cc45be436b800e0dac28084ff07950dae0038ba9067600b4271846120422e5434786df0d2a18b42ff85a7060212ac1b584d1095a11145938a24895b12942538fcf170d12ae5d484a509462e8424bc455086a273a230c40107ea2ea21efc02d09c6128c25c850109fe0f2c200902113aa1a4423d8496879712942538ae31e622e1a180c301172a2ea41fa901f09462e841e4c45513a90dae25284a3202d0c0601684e30bf6128c20090210d221b9c18089d508f611f42b189d911aa14ec29f853d0bde0adc0368b148603138c25284a305ca3bbc06783df09923d9c1b5821f06022c621b5c4e315720c0619d850c809b0694026410f894a0c8c227404d809a008450e404d9762407c5cd853d000e13845c68069009a0c0477d8b6d07de0df425284a3094e26cc4da89ad05de0f2c1ac810f0d1901365d8901f17362e3425383c916da00f427782f9064601345d1834906d501361f2804c8793020c173839c860306847dd8abc85f71294253850109fe06ce56e8f3116fd06960418007034a06cc23082fb16da0e7418043a58bd22d62087cec705b6043c161430186fa00b400384e320322e6c03482db094a128c25383a5136626d44d6879105de0f241e583590d1a) (q (ReplayFast.packedGroup 6 0x3cc45bd461b807e3aea2fbc4a5094e0c647788323008201722eac4a5094e284479889f88ba712942ff85b78b5211322c8c03b019a002428e822b0a76132c2a1c1c915a9132e25284a71e62132c568453b894a129c5988f311599146e28d80590122001c28084ff02860f2c29d821f1595150680f8ad88a77001c25284a71e6213fc10f8b0e8a3b12942538ef68a3700ec06680090a32291433c8a408a33033417fc03501e1050e25284a705fd016601d80910012001c251901f00b22ad45168a1b204e40a45588aa9157a138c1bd83e905d21a343568143153a00ec2a680c50012024451685fb02fa146c1b0c4ed1625016601d805903c6146481485fb02fa2d6410b851d1639078e01d800906c2294a02cc00709ca00ec00484a303c604f450d853b00b22d9c01983e905da1a5432d8519169a3a7c0f2868515e514ee28c901f0bf605f45a88217162a1476062851b8d0a0a2a28cc5e90a2f055415f44fb8b4a3c6a02cc45503c6001c27284a50946129c28b84fb06a6265c02c831b008212a45b58a1907763e7202cc455095201645be40ed806a17ec0be80cd018a007403a80ed051513ee1f484fa8a2f078c01d8009027a00d478d85a501de03c40aa80cd0a07140c1088223160d140e59482171605078e01d901f001200f475b838b204e292452581e30a063c6a286c62d0d3d140e2d28a3901e208440668a3489f70f845b544c7938a121c4e6449787d20dec7fe435b86ea2e320f1ca4f07c20d6a09eca45148100ee0488009000e28a452f803b03c6139401d880f14ee00cc09e84a3143629f4175837b20522a2201dc323007629dc22bc4ef098104f634786df0279078e54880091452001c0488a5f03c6203c53b413d89ca04f428741e388ae128c50d8a7d05b613940d0813d00660dd4175868d0daa145c28f8a6500ea078c10f8231092e29a2260c03905f112fe25184a7071a3b7a24bc27914e5115e25284a30a7a14fc540900d14d11106198832716d5103e1a482f886c329145fa8a40821f098c08c864305a102460048fbb1f7e28a2004c4a3094e00241b08c4d0a460e2c1b8800f081e02440878fbb13ed043e05d8c4d094e0e2c1b98007094a043c7dd8aa9066e1a5c34a868f0c5a1b7c25a805b155a011c7988a94881f3ddc52f440d9f023c1a1efc1cb16750f2602386e886c300ac00384e50012211425184a7189a148c1b9838b06e2018c1b081e714ca2bb434b86950c6a0f2409c808d017627f21e4c4a3094e148c1b883918032003c0794361801231341b9802b000e13941b086950d2e0e421b0c02b06c2001a1c8c4a30012129c291837100c631341c5802b000e139435884ad06e600ac272808f0782257a027c3a1009d0dae19f868a86af04e424e41a782b2128c1ab40b7867e3dca032c03d009b13dc7584009809a00245fa806501223eec2519009034e0dac80f8ab5000e2fd40878aa503d22a641c880b7158a1a441f7853d0dce0f2415885628793163c2ca8f1b15710e4629285fb02fa06941448f4486d7069c0038bf5021e17ec0be84a303ce07ac1c885e7034a0dac24e837302b21a5c57482890d1e0cdc29281df0dbe0ea4568439183d6069c0038bf5021e407c25180b7072240245b04391800e3d0434786df094a129c1c88fa916963cc4568850116be28221c8c58f0b2a3c6c5aa42ef894640220d3cbf50946069c55481eb20122d1a0d3c1b10881043e27281a680cb00240268bf5000e043c0488065034f138c2708aa91f722dd2048c02d00422832032c009009a043c1778695000e3eec31a806517ea407c0d340658946179c1b5849d06e604e4048806900c90dae251839085df2fd480f84a305de0dcc1b580b70723179c24c436b86f22d9a177c10f17ea001c2ff869715523ee40e58b750b522cb4506859701761f52087c10f17ea407c00384a309ca00ac17785e7093212741b9815906d61a5434b8b0b042e2d1a1b5c02b06c313947ec42ef8056001c2728bf505de0d845ba42ef8056001c2728bf505de0d8677180b685df043c5fa821f161502de17780b717120fbc5ca40b7800e12942ff837d016e0bac2d3835d8646112a177c38305dd0bfe28084ff05ef2a547988aac821f06943778bf5000e043c7dd81a7894e2aa45628ab51562138c01683ef00d20df45ec890d0d2a18d41dd808e821f06945fa810e834b153454d410f800e13940158e9f0cb21a4c37785ff034a16a40d380b7166608ac5ca40b786fa0bdc175810f016d069e5ba822b16590696272802b1d3e196434986ef039206940d342f786fa0cec17541a797122d9c50a8b9505ba0fbc36141a589ca00ac74f86590c66195475981a10dde0b6c0d28b7516d212b45068ad30a7a1b547ee851f046e2bb47c9827904622d1a0d2c06906fa20bc04840fb8336183c16a8ed51e5d02de5b58b8b17522e5c1f78bd8809b00240038a7d009a02dc53b84e3005a0df419382eb0d1a3b0c1d08fdf13e502e60ba817d0946224a054c4a3015217ac24c40b786f20e841ca89f3094e02ec400404d94fa002453c804d14ee27cc2778395016e0d2454280bb06f21eb421b8804816f129425382f7063501360048a7d00d2001c1be802d09c600ec17586950c6a128c026849d0272023405d89f2809b00ec271802d05d61a3c36f813d0a22163c2f38a910b2a3c6c542403b867e) (ReplayFast.packedGroup 6 0x2e5c5cd8b51173e2cd2180c1c702220c0411a8b748603071c08880dd094a128c2038f2305ca3bbc22e41c782220c040e38aa9080e2b120e3c359072e101c0e38ae2872f071c569435986b22dd41ff85d316d50d6620383fd0ba62ea2180c3590222029480c8b69156a2b64271803107fa2e5c0e38b350602285a1acc111014a0fc41f38b6b05fa12941a6844a86033c6c089858f0de9044627780a5094a128c0888359072e222c1808a1707e6050c512430181ba00a41c483cf145a2ac41808ab4879f0ccc02584e501ca3fe4593435986b2116425583cf07da2ad450b802506660124256805d022613ec59a44ad8c463b0c7ef83a10c962e221e7c3590956012c55e8a1d09ca0ccc7fc84fb079d12ae2558bb107e62e6a255c40507da2e8222cc2df094a128c777901908b21014230cac508bb08745924459957a2ec4207c21f16390d661ac9019081e2ec41ff8ba2881f10141fc8ba886b30d641fc83ed172d0d665cd83e71745044678f80a502220d621e7cb3b143a0f2e0118fe286b30d641e583ff0c362b745d181c70ba50f2e01f8ebb17610d6625285ff080a0fe45718ba9038e16da088c03f2032044475d8a1d1736203c1c58a5306022e32088d01901ba05d40be84a708ea0fb450b880f0716292c0af8b89074202ec0a087c0814b044417b80a509c6116401f84e10796137c048880f1d8a0d6475d851d07162dfc5bb90191e021872052c0a515aa04440e282f68243045443940a582220bdc04885d5094a129c447861d05ba02941e584f50242103c006803f0636116419183ce881f044417b8091014a0f2c27a8121111e187416e85d506b2116419f83cf8d861a3c36f83cf1e36175419f804b0b1e3c1a1e7c5d5095604541a9887286b3129c2528f3105f23b141a484ab09520e5456e4121911e187409083f10956103c22c40a5911e187408882f701220fcc447861d05ba02942c785950d31029617080a50ab2129c2528f3102220bdc2ea804b0bfe0d642d383cf0a221b8c34986c308b2112627b840f807e103a1e7c4a506b90d662ea804b06b214441918347089212aa1acc4a7138e128c4ea879f0baa012c36e86e30dc21b5434986e706b21b0c2b18ad708b211ec1c48adc85ef129425382f6822304441e783cb043e08c42c8862e879f044401d80090a3a0f3c8138458879f04441e785d488b31294253846087a3055475a43a786920e9a1e7c33f00b10bee7f3831a82870e540544111822212ac11a8229079613ec29d4111894a129c0908111045e18fa090c3ff07ce1942088c111046a0f2a088c5d5043a18bc1a384e50096153408885110b1e3bfa088c5d5022a009410e862f0dde187406186e30c7603a409c810d8bd20afa052c4a5094614f429f861d1dde18ba025c50109fe175427f850109f2012c31780a515aa3bc4006810d044208741e581b50285043627c850109fe029456a8ef1002e012c3178009012200ec28e8143042e132a052c50109fe012c31780a50a7612942538f31038e050c10e8217001200ec5a5851d01d7055407740a58422084c332404b809618d421584ff0a0217fc052853b0b5a045c2cc8894814b13fc28080a501d60f2c11a81cb028503ae02580a50a0213fc377861d0186045431a84f90a9a03ac11781430a5e008c28e813f01d2071c31b8ad50c4217da075c50109fe1bbc30e80a50186012c08a8023097612f427c84a5094e150c7988ef10bee03ac5688041002e188c28e86110416019c13c8ac681d7140427f86ef0c3a030c0258115004618d425d84bd09f212942538f311de217dc5688041002e188c316861104161a5413c86c3158e12b403784bf095d029627f8501001200ec28c851c809713fc280861f0796012c0048091007614740a18035043e08c431780cd01d605542658b4a809713fc280861f079612ac28d84ad067e009c34b84fd096612e4203822105da1a3434a86ad0c7a18b431786ef0c3a012c06181208097140427f861f0796088431786ef0c3a12ac28d84ad067e009c259840705da1a3435684b901be0f4408884ff0a0212ac28d84ad0c3e0f2c20380df014a1a5c08684fd09720cfc01384b305da1a3435682210c5e1bbc30e83cf082a1afc327845908ba0bec02584ae8c5f1294253862e814b0cfc01384b305da1a3425d84bd008618440528f9c8c3f13fc28084ab09f61a72090c3cf07a203a4090806100ba062c02280430c3e105234ec4ff0a02060c25285ff094e14ec34e83cb0d52024401d814304221a9c79882510d5f3aac56546a989fe140429d84ff0a021a741e584ab0a3612b419f80270966406478d861d0b1e0fc4176868f0dbe145228dc4ff0a0213e434f851b0a761a741e584f30d4e08a444381428d4f13fc2808009012200ec28e81430422088c587861316951a76115822d0cc9146e34e851b074d1a7627c869f09fe140435383cb0b4a13cc2b7854d161e087434e46a789fe140411a869d8d3a050a28dc3230a351a7e25284a706920c6234ec1c715a9194632883ca8d333c6c2554697894a129c4f28f3113c1199604881428ca3406430e463f96963cc4568415782ae03ba31ac4ff0a0218d41e590190c7e18741f184ac8c6b13fc28083e507fe18d430e463f89fe140480c861d07ce0f8400482fb1f66147231ad01f007518be5878f311595187625284a715b2))) (q (q (ReplayFast.packedGroup 6 0x9943da47db89020d743f942d18aee097c16847a78fc21e9c13482610fb51f863f787b504ba1f8240ac2a7054a1f22408c3b910292016184844c9003153410442d18c1a0b42375c5750dd50cbe1978345065a30d2197cc49065e3a023eac47d0912267a374c85b10be391444d42e585ca1ba23e2c291054a0a9c45747c389c6158a3e0c54d1e0501ce039807103111ece01c80968f3f07ec11f479b886a22423ccc3c10dc11e4e06686728937250c24d4791854a0a4444e47898ad63a723c3c13303c11bae13488230aba3f0a358c6eb0d62210a37cc1ab035e0932211c2b3113d0b9617282e108451bde46f88e28dd710f4358883c8b6f16dc41e80e710511ba608384268dcf00340e146e18fa60ee43e7455f9356157c4d145f38de61bb42ae85f28db7099413388368d6f09e47a2461f810e2282084c10904a5104e07f84128b6f03842db435986b21adc36d8daa8a1b143402d44c38986187a2f9c5d70be6166a36dc221046a35d236ccbf7043e304a369c607090e12c2362cecd02351b0e24782ad09750d3e00c8129069d18860bb82528c2b188430a46bd88e211ac0988f10882b15d420a46b786b233d22fbc0490bee3f92358c43f088a2442357cf8b02311ab609b812f07b9189601284ff0666012431246a98212094234cc0330d311a9e22286348d3b1b0434046999dc612b234bc02b0d623f6a261c1b109862f9410e8c148cdf21bc4b28269131d19960c98f54829b01cc0a6465d826e0a32328ceeb00c1193e5f983451b49192e02385628c7f1974287461f89862fe228cc60d0326187a168c2d10dee167221dc519087518f6311805a8c7719740de4637886a20fa31ac843086e24520a6c14d012d18be47f826911d9187e491866f05a1187612f88348c2f039408c415b82b6027225dcf2f1daa12ea2fbcf0b00b51756489855d1221174e00c80968b6f039445245918b4a11422b1c02700b63bac34545458a8a0a9c14888ea8a8b239414e88f48a8715842af89188a833f54175453b85ae1be2188c583062114760ea8fc881db138c076451b8592185a28cc44512c112b627584ac89ff009480044df80662f0a26cc5831f35132e0c68f0e897b0b5c36144bb8c1e0b3a25cc0dd012112be251886a817302e456f44ad80660baa255c1af035a117615d8459857e1106095828c86d7138c1b5440b867a0ff4176431189b61364083801d0622109a1ecc4771efd0f462c58f90879b0f343fd83bb132d0f3e096846e879b0f041dc8810872f08a41168bf886e3014c18d416f82ee05bc0af405180a206221aec3bd07820ee4400434f81e2057a192c34f06ba0c941968c3086bb0d741a7c339069d0d761928c28837714040dd435986b2385c11a8d1286b3087c10e8d5a869f0d141978e66864b0cdc1928c3686973dac10543318326046216cc1ab05c2142405042c5886a182c4d8424189ee3c7a0e3c23504422a72076c3271b8902a60ba817d094602a40769019038e09045278b97001203740a1815f1746050416282d9060331345c542d988aa0dfc46442c580122e8c780838b171509060769019095209040a18b9a84830294198824100b3037402c4241814a02a4198840b05fa129401d811106a226720e3c80f01db02a4052844100b203b408880a9014a1104271803105da1a3c36f82fd094a0d3c0e38241086e2672120c4e30152029425a8a18838f02a405282fd069e0444220887281db03b480c8b6881db03b405280a916d6102c0888441094a267405282fd069503b60548b6b014a024401d8aa9203e2da420584e516d6029422082fd094a28341a78025133a10fc21e86f48153129405480ad86ba0162054c0a901da13b40e38aa9045e2d1c2f48229043a2cb458585a50a9a15aa054c0ad0152071c08880a50172203c12083a10c962ac411481c916650906199804b094e3f7c4068ec301761b7451684e50a1d02b605280a906660162054c0a9001200ec81389ee8153406450b84f305b200e44f782c5015202b412042d99d8a0b164078395071627bc120ca1d1e0228520e3c1c5017104861128aa481fb3f5417640ed814a0c9c02c8031014a0c9c271811105da1a3c36f804b0a1d02e60768adb017200ec0048a2f01222a5401a80fd15c6087c1188acb07a22b4207ec1830bfe13ec566825104221aba05cc111014a02e4569832706b2138c176868f0dbe03b456d80fd1e3502e60908ad90222037405284a3094e071c56b83a1138a115456e880f0171071e4fc80dd02ea05f41c484bf15ba057c51781410f65048608880ed15b602940c184a50bfe128c25382e5078a3bbc12990191e320f642e984d5003209541b88ad70742270c4a4857901fe090420940ed814a0cc40e380ed15a60b14088812113f10b1625284a7001200ec517901f097e2b6456b840b07422652076c1c7014a0cc402584e306b20c040048091007628bc54a81a10a820b64252840b07c61e1c3c482ed0d1a3b0c35683cd058a1b54020853d0a8a2b8c0768aca8603071c0528331094a04441808ad908162672180c4a509460c021acc0310066024454a430185ca3bbc80c8acb04422b8a0e3c1c7014a0bf4215834a838f071c4078a2e838f071c00480dd010602e61ca80b8838f12a456e41118222071c1809019045e08a41ac8b69165a0f9c27d8b6a86b340641fe840307e2) (ReplayFast.packedGroup 6 0x30453a8fb916e616a42cb892e8247048c0e58b2a858b072c15e8b2b02462c2411c8fbb14162cac1658a750226211a091ca7f14c22dcc1168a7481bf0b241658204818f11141e086830de61aec32082690c160ecc07c859d058a26fc270804906bd0316462848f137101d650e800701be2db4063836b0d1e1b7c34a862d0d1a3acc2718075157a024401180c50c2612d402e80a502460f7a06fc0df00ea2af40488023018a291430984bf038a072c5c68add16760b6c0d1811300ba188c308806f0d0a2be206fc075157a013452980bb018a001c3098b6d0f86031e1c1835b14a502fe01f84f680eb031c05f800700ea012c28786e50cb613fc50e40bf817e037c5b6832308ad037e05f835b01be28721adc4a3094e0dcc76f835a817f02fc50e40c789ca001a05fca53017e2ec427480c7171a31344228af906e606ce05d869681e73e1c34540c7817e2ec42748a5300d20b6c062802b00ea068474f86550c22291400440bf817e031625284a7008e01240d940bf94a602fc1d18379171902fe52985fb02fa03cc5c6884515f2019c06f8b6d09e640645cd82dd074a02fc52280c7018a2a22079ca5305b601a41d28a4506f9031658e803d018a15340798a4105150e960158075034218643188ee886fb002452940df80ea13ac52b869880eb068403a840f16da0b5c01984eb149628741d28b8d01be294c004806906fa2914345870f008e02a206fc685074a2e3450e8a4b081e2db4275803305ae068425284a715f207940f3806f0a3e2d6452983750d421a2c1d0868d0d2a2dfc3168f3115ba011c02e861101be03ac54443a580ea211457c81e7074a2c045294a4b881e292c5b64a57867e001a525c337000d103e2078613800e0d1450e440f80ea40645cd82dd0342203c529802b03ce2be44228b8d000e02a4004806909ca012c2878a450dba103c3084075976201d457c81e503ce2d645298235043e2a243098b1c8d430dd435084ac881f011c50e4075976208d45d88a4b0012294c03a81dd04f2103a525cbb104622d621d2c1e50749291606180c1163a1bbc5cd45f38c12099416086830be61a02360c6c10d7104d65de8bcb043e2ee2098c13502611c1638285d694830adc2b843ab875a0eac1d74a3986120d322a5c4cd0a6d15262a4854b079d1c16382868905a50bd627982f4945f0c541d8447385c613b45174131826200721d5c179075611ca2e3c1371ea5170e2e185c709b928d601e82f8945f148c26e46ab86a20bd2351c6ab0d4528a62bf85a69443079c74f4a178272027204fc035013d285603b80350135261e1c980770135198e0078ec480e301c403b83ae83b70e6404e409f82aa027a091c501068a3f74130851080d7198c03581db024618423edc02100b502de28080470d1a02dc7598f96809b00fc026470b8e1619aa240c7db09020eec4c34a118596160430249e980aa27a24fec57f0b5127e6009801b013527964f28235043e344230fc0890c3d27ae63c821f194527a6284831c93cf161c21349e599da08846b849e39ed6081a2afc55f0ac215744d049e18aa6153c30245838b0618142a9842893bf0fac6c849db87de367a37ec38706d509de37e827693b315242a386048293062c15a80850291275627a857093a3170414649cd85560b4a4e3cb39166e06221afc6830d760ecc1dd8fe51d820d7a4e2c57d0af613724e1c60f03323de408c49b19e6a15ec2b285a88b3b15d421c859c934b15fc184870102fe0ec220ac0f90aea183416a86830c821aec3798331134a0fcc2cd43b381f210e420a436586ca0eca4d7c2691e8d265e2f6815e80c328dc1c18b2a80bf057c0418a6680030184000805e92a71414302453992a614e24cac39d12ff13bc17c44f789ee0be24adc3e908023a4a336c19705a514e64b7829112b507de16385390cda07da49ac693095923a675682a3052223a2354c9351cfd1a9e35388ed054e2402353c2a3056225ba054c0a9000d102e011840a8c6f162c35444d98206136231ac6350d4e18da435c60b09611e6e757886b088a1e6a4b3c6d11b860ff41f18d4e8c87362c65f81e71bc1046e08d8643059925861f98cc492bf0dd463a494998ce07a46ae49359d260fc46ad409f80ee0e4c04f492398360d14721491981f623c248ac06f165d24461f383f91d2124361ff83f707ca352a47fc1eb03ca31fa475ccbb1b0e079c6ee48e383ca2eea46fcf3306d9235620083e9188923460f48be6919f367c67983f31b51139e2738daa915f346469383ef1a3d229e453840707e238fa453ce2f07e6389a44ec89d17ae2f741f78be4913b227420383f11889227661983f318551a8635082c2910334fc19c8be290a7214c6018337180d214e1a28880906f20dc6128337184120de1a283391ca11fbe12f88528ca31a2c01386508aaf155c3f746f78dee20da44dc47d136920e613089348c3b1bdc30e88428c5f18bc41c48979a960fbc69e489389d6192a448c4e50d2d223e275869890a3097c1348850911706ac0d481cc91030ce46f2486b93a210dc44a485f888a10f43cd469783ce1a5a3c3cf290f0e3c4a42dcd53068a2f7a41fccdd068a2f12071c83901c623ea41ecfef093120d62ad843d090e3d5a417c3bb12cd20b615987f0853b0a6c14e88b69047099c43047ef81b20f723f0c7e10fde099c3d447e184c6)) (q (ReplayFast.packedGroup 6 0x4760d781ad050a04740958621026e065c0c6806b051a0b1c00d81ab00261dfc3b4873d09061c6c04b818b010a16f4642823b1935065e0c6806b035e06b415582b50e5a287439e418d8e4e0a3403581ad0f0606343ba8293039e065c3b586d7035235940d78dcb09b613342b5821f1bc5065e146806b035a1e0c0c687750526073c0d785b8831b1e0c0cb828d014e01ac16381af003606ac0d68013050a1884095811d0ed6025c3a282a9010a321464d823904763f0416641478c1219b4265871480d71d443ae8297033e1ce4265867f0cee1a1c324818d00d61d3409b8759028e1d520cfc75d052e1d443048a570e9a147412a82cf0cfe19dc035c5b50c121c440d781ab00d61d2408486d70eae1d6c39584390dd501ae14681af0352067c0d581ad03f6372c6b78db31c0609d460681d7037213fc012806b0ca9147652b874d0eba0a5c3a881af03561e2428e8a3f0e91147612b851c94af06bc0d68a1c852f1d440d781ad052e0ab4142812b0e711e2626d81af035213343c446d7835e06ac1358a3e8d4b1a9448a4297852e1d422bac5750dad18860d781ab035a0a1c14285f90c410a8614681ab035a073c1508db08ecb1cec04287188ec71de404487508e0f1c1c3a682af0e751c1e14c829b0e7108f6138823b047a1c1a3b0c4850e451b0646988330d811d7e4e882b8888306bc0d684408e831d7c3a184770e811d7e23e84890f390a5e14b874c8e8f1d1c39c82950e991d1e14982a90e751cb63a8878305421db2360c725026e1c6222fc6c108bd0a36396875f0e8e1d8452b82cd0d0619040d781ab0c1e1d8c21f80e50662043c3b280f70519295e3b081930e59294e23d8f5c949b079c60047478e8e0a8c3b04a459cc6362410f8e008ebf1d84131872c851b04243af4137826e0a32183c289050a149c1834331886e0cc22cfc59f0c09282e1ca8ec4929300c44a449678afa142a4a4cbf105d91b466e186d112ce282a1f2c3fb07ca39ba1f0c3f707ea0f84739479f8ce21e7a146c1af035a172c146418b831a062c38d4579891e176a170c57905c10b8e2f3853685bf0b7c52282e291ff160412845bd814e16f40a4459b87060fbc66944138aee097c2cd42778bf217ba0b4c16904ed0f1e47f894885c30f1c20942df85be0b841a646cb8c0e0aac79786cb1f2921ae79e886a9497373c10f8df2866303e41984a4585be0b841924a4182fa181251fc5810499287609582848f0b197c7348379198d1c7605b836a8247160409142e38e3a0b8c1dd8784942b11547de4a0b9aaa0fc474649678856259a171c2e105c60eb2309c44b1fda10a22cec6130b39238e5e088e3177127ae6d48d73042a35fa4f2c9eb19c526fe7458e7507de3a5a4cbc4471451104607c86410d760cc41f68410925f24bc118859c925f24bc67b821b19cd24be10c82331aed2376302846907b9236e2f0860491a70a5c7c748af88f2123424288d283ff27940ff48a78a421812423c381070a331a362c4eb108d19362bc80f90d8a19321b3c0b106cd15962b2856709b9211e0198ee305d921167bd88451a520fec69b484587fa0ffc72947c59a820fdc69e47c38dbe0ea23b3c5050afe0c823a7c383005a0baa3a5c39316ad1c3e034808e87ab0b84187810307a91bde29b852306b50f5621283d509b91a66016866189c614042a0465f86ea0e0c667436786ce0eba084c58b0211103619f840d06d507fe0ff8d968b931724146461f8a12072476d81c28a53187c3e745119e16144203fc07f0a5207821eec9e107b918767618fde8c27087c11882351a1d16762ce821d045e38122cecd37042e345214ec7c5053a22b22a5c54b15061674041861916a6184c58b8a7f04662e9a309c59d0106152c3098619859205cc0bd82b9132e0aea309c54b150608645a9454b9f76152a2cec54b1f7e29322a5c54b1f6a16722a5cab70a962c5c10b8b528b3b2adc2a58b17043e2e9a2a5c2c9059629fc5d382351f262a0a28ec1fb1bed13de2528f6e84f7032c078420d84f60832273c393142912fe45388ae881f155c68443df84ca098c44143a586f20e0c6c743a38a460dba1bec51d14550d7e26b854a86b70d6c6558375195d0d6e1c183791c490c0e1c1802d05d63e1404642db86060e72162c47f106509be30e86f683ff06c44f28e09043a35020fec4e309cd048e13585ac8017002c5538123058a29d2091c00b154e09bc0158fcb024607f415e81a305920b2c7c98b0903f61d2c0ff8b6f1416011c32f8fdc84df07f400582c9147e07545338acf16122bac1378a931689048e00582db0246299a0fec00b03fa29d455382c5843a29b20fec2c500162a9c15e81a305920b2c09188db0e9e06e41ad8fcb00563e4c58481fd0c2219545d78e9e86b7002c5538a3f03aa2c241ad821716890d6e1648a9282470b2409182db168a2a4c51f42c585920b2c46e82db03aa0b1458442db80162a9c0418ac91fe90b1616582c911ba048c5a2800b154e087c7da8b728247002c55381e515922baa005c00b02462c240e58b2b0a5e08545b9400b857a2dbc28081231612072c59582391416011c0de8661058a068c1658a3f1fd63f2c1ad835f00160b6c3a58b65039e3f44575435f824607fc584435b947e3f2c7f582bd16de14040918b0903962cac11c8a0b008e06f433081a305920b2c30087670016) (ReplayFast.packedGroup 6 0x71c5488a5f043e29a20e3c1c708c107d60e784a303db07b4244889a83db232423b88c4839f31341bb81cf07022d9a0e7c385101e29220d4c047009202920cfc00d15e1065e27084e51589051e1e38db1190a079c6af41378a5a14cc150411f823e2124222892a823f10f421f884a8037006c08f81370e62099439a4137823e1b5c255411f84ce0964131811e814f0c7c192401b80361c5c05383bf0ea5029e0358535014e0aea00dc01b00d6133426b8147056e14dc0a380a7803601ac15b819f088216c42fc8137014e0d8414781990782065c0d487830efe181c23d85db0e061b3c258842b0b4e0d4c3c08399072a157467141a9826e006c03582b7088216c40cc828f059a1a1c34086cf0dda06a43d187a107b21cda0d4c60f00d60a3c7ae827508f61e720cbc06b051e1ddc3c58a530f19051e146806b0576065c0e781470e31065e0538361032e14d44fc4197835e06a40d68c8b192e087c63440a785a6006c1b0806b014e065c15d85f90b6204dc1b0806b051e06640f6877f0f06181c23d85db0e061b3c258842b0b4e1e041c6877c83db0664035828f059a1a04376860f03da1e8c13a879c83db0664035828f059a1a0437686870d9e183c1b081ed0bb63c8421585a70f4a1b243d041ed88ee11ec3d040a78a6a1d8c03582b7051a029c14781ad0aa219fc34086470cee199c1df87530ede073c0f681f50bea09cc10f80bb18110b4e00d836100d60a3c14681af035a1c5c38d819f056e14d42f687190e3e073c75f87611495067e38d806b0e4e0aec09b872503360b4a00dc06b057e0ae426b801b033e04dc0d681af13a205e429a848289bb31b465b821f193112ce11a8d0c89571cc412b872e89533acc36f8fdd046e24e2087c0f9021d1256084826c86c301ac26d836089070dbc1d7419f833e12542418535032e16c4035828f07761e5c3ca860f0aa23d6413a449589060efc1dd878e89071c6c24187270e4212540c98712892b1c5c38d8609092a1c6409b872505a711ec38d860900d60a3c16986810dda1b02241c7230e42067c254871909061c4a254c19b0c1e1c5c24ac06b051e0a340e7866905a5120e035828f026e0adc3a087d880bf05ec0b9805e80a725542d3405180a60142240c12702bd117e6c682211add0e360cc883480ef01dc01c838d013510e628a84b30a250fde0118b0c85c3117c17042df85be15921f2c2df0b8504c616f8130824f0b7c093435f85be26c21aec2df13890b3e16f8f34858f0b7c779416785be059a050c2df0141041616f8104820f0b7c083401d85be0072150c2df09b90a5e21f861685270e3c61c4291866e1d3a13ac561090e176208dc193023509c62bf84470b5908f60bd8a40847711341a8420d87ee0f920fec28f125d07ce7df861883af015430f41d186ba12020dcc4471349065e255806a831b0354106418b89d607f20adc39b02b505a6019853a82930c8c3cc412587fe244208ec25d0a3101ae035853503160a340a4818d039e06b40b4811d00d61c7c4fc8c8f0e360e140928ddf092a1c920c5c28d029206340e781ad02d2062c4fc8c8f017630020c6c18b0ea60efc38b418b8a6a01aa0a4c1af035a01ac794814882d305a4148806b0a6a062c1df8778831705a438d82930e2d05a60d781ad00d63ca43b682a30e99047e3c086d70ed1047608e81af035a01ac7948706823b05a439c818f035e06b40358f290e9a047c08e801b00261c5c04b818d032e062c64d4197851a07cc38b80a7058e09c40cb8749047a183c3a84197851a0b1c0d781ab02121d5c3a8860f0aa21b5c33f85750eb50636009801b012e1c5c39c806b035632140c5c0870a6a1d4a0b4c11d035e06b40358f29051a073c0a4c719035e06b40358f29028f14d41df876e823b051c08e81af035a01ac794828d0ea21ce438b8747023e029c2a88ee50cfd051e08e81af035a01ac794874c823b06bc0d6806b1e52051c08e876c828f01ac00d8013012e04740a38715077e14d439f4147835a0a7c64780850e350476009801b012e06bc0d6806b1e521d1c6478535023a0214045871e823b1cfc1df871480d70a340d781a9035a01ac0c68197023a05240b4818b037218240a381cf0b6a1a046e581d11ac906e6247873a8317123c39e4169851a01ac0b481cf035a065c1af814908ea063426d81b903ae11ec254877f1bba04b40c541d7835a06a40cb828d00d605a40e78d65035e372c0c685b50c12154434081d18dda087c2eb41b980d60a340b481cf032e06340a4819f0aa219fc3238f69090e1e520cfc71b07761dea0c5c85906c60eb40b8846d1f4e05820b4c11d031a0524243877082930d7c146806b033e07440e9811d02d21db40a48197031a06a40c58d8903ce32f473083990726393c72a8719066e0eec350419f823a05a43b68149032e06340d68ddf06be062e2498773033620ca0b4c197031a01ac14681a9035a073c1508d651bbe0d7c1ca83731bb613ac6f08501066e3f542564149823a065c0c6806b051a052439e873b039e16d430488d302d23d720a4c11d031a01ac146818b0eda047c0a4418b80d60a340c684cb0cfe1a0433b8f090dda04740cb81af0352006c00985dd0ab2025c3b28ea282933c2433d864902921c6a08ec11d031a18240d781ad050a0a1c2d8812b026e065c0a386810dda176c2bc847b0e85))))) (q (q (q (ReplayFast.packedGroup 6 0xee05d83830de100be216843f10e9008e4b5843710c100264ce843710e5001e04881cb00b202b403a8f41005e0adc011803b158a297c004858f000e065c031804b07e60cb4052805d155102960568075094e0e244c983a11561018e2c783f3015a01d4253806315523df41c48a2d13ee044455840638646012c1f9805d9f0603b2004cf1b001100ee02e82350075017601780ad00ea01741c48b951efa296c01182b7094e02ac054405d805e01740038023152202dc79180ed0d1e1b7c512804b001212948088b5e8047002405b802f012212942538023014a3cc405c8007007602a40258235074e017479184bd0d1a1a3c75986df1fba2d7c11b8fac804700bc15b82dd001212942538ac508aa2ab417b8a5f07e6030c00389f7032e06a401180630d1a12f4554869f0692131417d406383461844031804b03463acc36a8611037607643358a98814b00bc53c8235170d00260528008815300bc512823513e5029601784a50bfe169c3cd405d805e2dd411a8a768013017405680751632029454280cd0ce6002452740a5805e2ea411a8ab8805f016404880ad00ea40645cf80c1005e02a40748007014a2ad455c8aa907e200c427182ed0d2a18b44fb81a907ed03a6056814300e902a60178059015a01d42f5805d064602a427980bf0ae2153454e40a980b202b403a8091173e02a4003833b08c102a602c80ad00ea02445cf8b6b01d2001a017c059012202b403a8b9f000e02a40178461067603a619f8a188153001c2728059015a01d42f581a701222e7c02e84f30ae2153458c80e9140100be054800702ea030401781a100b202b403a8091173e406425184a7052604f407e8a0d16d22dac5b3811503520b7406180690c2a048207ec0c100b202440568075173e406407e83fd04e903f6060800709ca012c01780fc82eb02b48148074818302b403a902903c50166052805d015a01d402c8a0913ee280411789f3019a19cc00489ee80b30164060809100ba02b403a817502fa002401d84fb16321e4c527417d81820244252822f201e2d520bac0c1014a0244252900f1571016606080a500ba02b403a8059034a2a7202cc007068e0304272805901d3001c1a381a90096129401d83f710be1442060c0a501822b145b0822f00ba2c9454880cd015a01d4339800914b5030606080e88243009412d40e980ba2c1c0528aa5046a29cc06680ad00ea00243398a3c8183029402e80ad00ea08c41198a9d14be03340048673145902de1e29019203e0ada052c1cb012302442ff85a9014a12940c3818302ea05f43cd844d138d0246052805d160602b403a81830bfe02a40db82511d56024409085eb07950246052805d160615342ff8183015206dc1288209002206d202ec05d0432085c0568075012200ec0048157145901760fc80a50bf605f405b822101822ca41448b6120322d445048023000e02a4025804709f62d541ef83e7068e01743118eb31f2e07ec42e40c1816e030400380a504422d0c10e8aa1015a01d42f584a31dfa12642c7837300960294502840d009a2cb2060c0b7043a030406e81f9015a01d425180070396071c5cf90190bd602a41668ab507ce27dc0118047068e04541fb86290c720d5c074427587e22e5a107c7b1086a1ed205bc0b705de00ea088c0bb179d02de53980ad00ea00240ab8a3c814b083c00384b9012208b405b80a9022202940268b75064e03b434a862d04aa120c13a8a24816f083c0488213045a12e400384a509460f1c592900d009a3c8c5ba80b714490f1e1078091042608941e340b7816e12f21e3c4f5000e06dc12a80ad00ea128c1e3858f092e2c1c2f5849906e6012c0268b0b081a280224bc4f50bfe060c128854d0412004475843c7815a01d477e856f0a9a2c1a107c0ad00ea083c1e38497158a089c7a08aa4892f083c1e3822b04462d84177c0ad05de01d2107c0a9041e095409080ad00ea0f1c2f5803b0452084c54e83cb8a9a25521e3c3c7158a08b452f43c7845208ac548420f84aa17fc0c181b704a2083c2d48f1b04aa17fc0c181b704a2083c1e585ab078d083e12a80ad00ea3aac0d38503153a083c55243cb975208ac55c4275804601741e5827489072d0c548811314490486090848314de088c5394483845208bc59441219542048452f446196d60d1c50642b7894612940e3900d056e2a0222ac53d0a7e2ad43778a9c88831f2423d87c687bf282408a8b54878f12943cd4301801e0064078410f8326043a139c91308f6243a133c48708ee245a056c0ad094e099c23b847b13920eec40e42678946129c0fa83bb098d07d640c8487104902b629a80ad03e9073e1ef897704ce218a056c1cf094a0e3422084750bf605d40be82730bde0584056830084e711d425184a71872115435a85e904e605542304273894a128c1394275808e0292139c1c704ea40341394275839e129425181c7201a0f1c15b823504e911860ba817d02be04f406e800884eb09d45ca445582ea05f44078efb02bd11060e784a306c10f1e2518ab51552125c558438d9dce21fc21f89b2815b037425280ac8603407c5cb84a31d6e2dac24b830086c30d84243847713810b4e16988cd08f623221b0c9b908f626d2169c47d091e2702166cb19043a2ae215bcba1046a2ad213ac45507da26d2139c4a314fa2a0424b8a76838f) (q (ReplayFast.packedGroup 6 0x1b5e244848711811b2e2fc85a68b730fa4746446581f61fb220ac46908ca0e72002c33d000900ee19c803a852f065414b4193832610522d5c2a30f21108e2d5842286670ccc2dc460d85461b2a1fec3ff07f9104e30684128b37155436b4137803604da0f9cfbb03e510c6298852b00360a82054c1b7015103ce01380f2885f0dd42cd44118862104220ac42f082912ae25587e88e2738a41ba8e368e2332c41bc8e368df308bc1188d2687f70fd41fd4583935a0eec40143f98b060fe43e245839cea39e42028d3a87f70fec2c146158462086c6b94105849e1be408245758c2a15d227dc3ed09f639ca387c36d18720064768470384c621da08dc11b0e060e14655470d84ae098c427470781aa0172144c54d05111c0e08d8e2a8583182442082c08de3211c66d83831ce91bbe06582928ddb121c4bc467b832a218a27acf2509ea3cb40cb40c5921603142438489119915d633d8e6b0ae91b6e2458485130513de36d884304c623ca167c531059e028427b45b5836e0af40d585b4898f131c03144238d96108c47a46eb832617ce15385f28d87228448086c311d91b862fc84c685170d7414585788daf09f41034541825a05ec11e812b0a811b2e15382a511511b2661183451cb91b061bc86968d6f1d7c15f46b58906142a359cf6107b61592054c2bd01511a8e1c58ab28d3f1384177467b9cd63322339c13108d909d60bd82748cdb31e40f48d688cd307ac0f28c928cbb38746be81eb1961195665c8d8503ce376a329c177010204122facac90be9192641b83a703ca214a323c3db0da118fe6548d7903ce374a31cc5310a560d74205828b8bbe018a097c28b025e07e414346299bbe32f40f38d888c4323ac3108c9103ca31da310c1e903d6359a2facaa31476079c57341f780320db2057c0af03ed0e961d285f518e1187e24788bc8c0f181c386461980a2102a30bc4ed1f6a16742384615870a0ddc1c08cc283db22bc0f646118e1619ac302c015064117fe22683528bf703a44f382a08b0f161c28545f7854212de2c384b68beb0e944af411b87020e0c65940f981f2046a2f2c2c900b906ee0dd87d51181177623b88d88bb7140431f8fdc8bb3139417745d78bae0d1419c8e2c8baf306419b8c1c8b873fcc4db45bd806619822dcc4e5004a17da18dc37906350f0e19c889286370e841e186a312290aa628f806f07421acc027429f800e0c6c02e4109821227a41e8429d853a0aa415a829f12ad16d60df859e89b3136443b884f04be21822d5c2a3055e0ac445b459f8a5614c405085108b3b178c29085368b13080415d44d99fc20974134893e836b29ec0da885110c506d60da89ba87ab00f44bf42538906094a188c31107aa13622c2c0c30add160e1fc8d58899b0aec048c2c900c6024426644278c020604213457986ba169a2bac37519a114ee79b85a90b02070a293c5270a7515962e5865c8a83050c2e6407382a601ca22fc01508bd14fe7e68edb103d14ee13f8f448a3b032c788451b91120c7228cc5f904fa094a28ac5e500c5144e29585310bc6144624180628a0717e413e824e8443360c6b6822119d113ee201819689eb065c2038f2489af1484266c5c50541131e27b8587054112e623d86ca896f0c3c28544ab877625c2253c4ef1fed07d60fa847708f62072252c1950f510fc61f8840719b102b60568f1084c3316463283ef18b906d60da82611265128e2518403080a38ba251ce2b080e392224bc4011a450ff620384051ce90fe61fe83ff07f239f2241c5890b0a0a82107c653041d042e20e8f3080e72bdc04d810b00e511c62d0806283ff07fc261833f06b1118629282a088bf00640854459816e15ca22ac5e300c510d62d18062885b002c503833f16b5109629b85bb0541102e1ae85a88117022c04487bc87ef17bc2fc850b01410f7e6d98cfb044237021eec14301fa14da1e5c1b7057a02dc125814305410ee61dc87ea878f05e40b88160878b17e42d443a7874e2fbc1a28d94874f0cdc19c8bf6864f0e9c19388b0874f0aac15488c0871302e4690849886f70dec15582a911ad0dee4c182b5116900161fe81150816252434a80050c5a0fda1abc3330bed0b8e27682e28697388c11a8d16814b0d74052432d80720e6404d4327856a25ba18dc41f06350bee271854085ef08d466042ef808e14047fd42dd845a3632169c07301350b3605481c2858f16b42d784ed06b90b0e63d859718f905260a486e0856f05ec0b9815e85270f94235427b92f609744a5414982920eec47c42758bfa11c212dc5250d6d0866015870e83f302dc10441e38462085c70741d9905e1f9a0e3c3c1102106ee247847b117d04ce099812f003906d612e8269128906a622c8286834f02ec61341a58b3a117c67541a386f62852081c425020603c20cbc1970346353c2008d3883470fa41f58d40832f225c6ac41899e720eba0c3c07d00b901460618954800f001c0284183800e254a0bec0070b3d05d600389e28287001c453413d800e2372088c00707b903f600388da81db001c13d40e9800e160a069c007069501ce00380728197001c4f040c3800e2762060c007142102e6003851a816f001c7b540ad800e034a055c0071ed902a60038f16814b001c1634091800e37e203ac0070195018e003860480bb001c0c4405993320b4a025c4b70585) (ReplayFast.packedGroup 6 0xa0c06845b9882e1d0a2a9c207034914a60c584e909ca39fa1d5c5290756154a2a6c0cb1e290b864ad854c841b0b84106455393be365a2a6ce7107d639fa294cda913b6364a278ce9b1cf60fbc74743e191aa30ac1f58c3285c30f84278840105c113c61f085b91cf10a1e4a18557050d08364df820d1cfa0f8c7484287850e0a142a986ac89b3121437644bf825a11b2216c55712861bfa1f8c35f14890fa610b81e304620fa470443ab88020fa46d043678b2a31ea1afc6151b52085c70a43478bf2180426340d581aa0822170c3eb1cd90b4e1b6857485a3053c16942618d523cac6a683ef1a7d0976470890711ce0b84484425984c20fc44b08cca84af0eec45d4239808e14043a4419181760bba0c3cf210c0e1fc2018c031004e2f5203cc079030d046e0558730820300442e9408b811623da053c3670c09022e045852880c3253c12e89808047008c030811b147e23fc2c081010b520d1c41840618046046c00d82568047046c16881cd00c2046c2c7801b1f7e3eec011863906be14d40bd8173059213d47d08a7f0472259c0ae84a30b5612aa011c1cd09e23ac4008800d1f763efc030811b0046006c21689fd0b523e841e2840b0afa14b42918191014e09620c8c34d0a3a0bf41908191075612642ba442d8236163c400805102f605cc164823902ba0a7614e854484b31c3443082591261018608d82d100c10d1e13e80c085a3160451f85a911fe040441880b90a9a27540e640618236006c0308257839a07cc27886391d620afc15d800f002204ac33581f90b921862030c11b0036095c0e682d10c723efc03042d1839a095c1b984f11f7e1bda12bc11b0b1e006c216863904ae046c2c7842d039a13c47df8fbb0bae3ac425f875b001e0044168866b03f20d1c50e81e90a8910b626c800a84730af4503842d16b62c1402384390a0208e431d44d9857a280c3938b3c89470c2c18a844a80e7027404d801500e50646251819109b209744a088e105561f9226cc83b10fa0aac79d41918fd224cc4b9897510c606447a786cd0da5128e4bc894704ba221224bc6090e0910462088682886701fc1ce435b93360eec3ff42579c42386460b833f04ad09961ad82650e050b4640a882d0f7509be2518d19092e349a08dc0230866046c168826f0c5d0b460e684f1023610cc011801b0eae0b4432982cb0c6e113c39b866f108e13640448cc719b6197c1ee8523090513663f387fd04d21eaa168c433039a046c2788023003614d429684d90c6e120c227824d0e6e3d9c3e082d089b31364228873686b7208c4b6426f84de18dc227873685a3191c091c9a110e609a44b4411b839a10cc01184f10bae048c39a844f02360dcc16884bf0f9d046e2eb801b0d32018408d835b07ba148c37042d180461cd422786370bae006c1b985350a5a1d543ad84bf098e1f743f387fd0f561ffc2d880f70c16065415582c10cca04743b082d08e6b175c7148cb107061cd2091c1cd0866008c01b898708a2175c60d8db91c52390c38981228d331a643f9475b8eb632d23aec07b06dd1cbe134872f0f55194e3d383c109b112fe2eb8698886712fc2198352899b05fc32944bf869a0d4c3ab81cd09e23ac400784bf06e60d6c402836c897f07342788757069a0d4c1918755097e095c226801b061e10743af84cc897f073419187570eaa13c47b38353089a0d341a9801b061e105c20e875f00a212fc04888e88d331d7434c875a8ec3008434f46998176306434c8bfa8ebf006c18782ce8eb72efc65580270eb6320a3aecc1d017632d23adc501196a0bec65547598186177c0c184308eaf3efc0e64755857a002c59e8699146d1d4e44f80870f991d4628580908e9b106441e472b92060eec3e845c38a6a0afa221c1b5077e1e9a219c44d0c6e21321a3cdd91baa36bc395866084af388460b8e191b6e048e0138660804710ac1a385c3087616b4091857f04ae008c221843310d1095e38684430866095c42b43478b860d1c215874d0b5a15fc004474d8876170e2158352887b170c21f843d11051d26786850e868f1d24716834718311d2619d833d18391d1e60f823517a51d16762801102211d0e06583d68b9b1734115821517d1173660a821117f112ae2e684aa805f1fdc1dd8992801300bc00447419c52223c6be420b8416069218cc9e906311cf61cd809c8e771b1470c473983ce292a1b8c155013909462418250863318dc18c83710a0a094239bc73718920cdc6164737868a0ce473b47359b72390c65886991c511cc67b182a08e5f0eec438472d80c6060c2c6472b804e00c45e9439187223e22393c50108191c8e2bf85ac86970d2c6bc40d181a2082a2eec489090e1772159c72312de0acc458421b8186086a1fdc3fb07f11c9607d89648e470a9c15288c08e4303ec4b445cd877e0ed43f540f9936621f407c897288e309fc15d437b98ae0de469640e781ce0394415421b8b9a11c20fec1fd0462085c70441fd9b2e086c6b841a583fa0692156c37b122623c415688a48e3f392c1bc8cb88e37177c28846c393a611ec4e74327864e1b0a383c6010b4d103e207844c81a303443834719896e028227dc50b026d13d630085ac832f13d40cb840509f517962c085a681ab035406885e5040d1c5e16585810285144616585108e2b336c09f8d50880f39dc6a984071d31))) (q (ReplayFast.packedGroup 6 0x384474b821f1b4507de0cd876883c714c429586b50b3d061e1c1838113c905d60fb833c82c7138c174410f8e72279207fc1fd0aa903161b38c7c80bf006c1a9834d018a017c223830f01f3167c136405f86a603fc07c80c50a6214ac29a83530856072c0e4832304da163c2d285a3031602e402f80ef060219a47c9810f0bda11540058b4f02c60bac34786df08722eac2008bb282c70e0c1c08a50821f006c680901306de078c087817b02e61b840b184ab08ea097415185f4821f163c05280fd09f20fc41d583e105c20fa4206855480bf017c0c581a502da05d467e889d04c2002c5a7819114cd03e61a980f901ff09ac22640f9818a14d41a682fd06a610ac0e5825506460814136858f0b4a168c0c580b91ebe23a407f86691f2603e422a800b169e0bb434a868f0cb61b7c21c8abf14aa288457d40f99d4615541c180f881ff03fc02fc5ed08aa017c15c40ff834a07e40ba8af70bea1812062c34d05fa0d4c21581cb0392095419180c5099a09ac22385a50b4603fc0cd82a70562096406e8533003603ec7a3860f08ea11dc341867f0c8219dc0c3830b026e024425284610dd2043c4ee42b192a21c244e942a78b4616942c783730856095430482d50d061a1c35d86cf0da6062c2158255054e03ec23d82b11a420aec7af82db1f2603bc2aa84f105d21a3c36f84390c310b6e208835e8563136436140ff86a61334223826b069a0bf421582550562260c4c2893b01fe21b2158c353099a168c2d2844704d603142998373069a0bf421581cb03920954191801b0562158412c80ef060219ac27882bb1e82145c32f8d2105b513c61418a1d08c2394c7328dc10b7a363212cc25902da06947d882bb1a421d0a12cc18b032e33f412c8260856325f447887ed10ce24dc158876901ee19347a786b90d7e199c33a8645047e04640f8c21d017607c226ccf4f12991336062834d06a607242ff830f04a609b409b82cb016d12961b1827488230aec23081a5016e0af40058aa30b7a2d6a1afc2bb0aa5061e37d833110420eec4e540c5869a0bf41a9842b0396095476c8a43018a09ac2238611030e0d7c2528487090a3d1c4de8411110912961af8475040a3d1c27883bf0d061acc4d989410f3e25721afc6db09b225ca0c3c42b04aa03ec2d185a50856095425284cd05920e24359843507ae16c40cb857306be061a266c2bb040e11840d285550cd23a8c1c188ef12f2158426644a5894a0812062c76514863e641a9842b069a072412a826d04a61134165858b0612105c031870f0ed603ec06284bf0eda19a42ba83608edb065c2c1476b88ea03ea3b2c353069a113418484aa8b0718a42c144a5877e25ca0c3c0fb030e0efc0cc8764830f12940c34769833212923b2c60712f108163b287ec83f308140fc42d1813a00d41684259913a0e6c014819104b11d963ef88170e131c247a3476381961cb23b0c565048a34823afc7ef10c91d6e6258c11043e2fca3aaccdf1942087c63b47198152070a314c3b5077e2032278c62906c10fce72f8e5707e634c216ec2e109e1089e63d83791b35088e38c82dd044e088c6d4407b80f60ec239acd3519d6341c5ea8c5709ca06ca314c4790916275a2cfc2cb0b3d09ee314827a87f710ac1fd419384d2064a230c7350a890f2e30489cc835b06b4230431189920c420d7c1af079517762ee8bd08cdb3304266cde303ce3632128c4cd04a118a6134883886970e741a483ac82ef0d2c3368628820f05dc0bf8106849f120c127474998c2338c1f98cd68e7723445f642db85b60c2c1a64299855e16ac14c88ac8e6f28e4226473585460a6415889568e633a8471747059df60d4a127c4cd049d1be629287871ebd19a601a8af701e10d2e334862885bb36241158e62846708cc112c705044a0b746754225844e089467b423386961be46c1823319d11c9e3f083bf039d1c7e39d8d788e333a9470f470d89de0d4a382c229044608ac69b4703818a3c821f0c3e1185d1bde6a3837918c91bbe7e681cc8ddb317c66f83f319a91b9e620840917891b860c283ae8d8b34cc6c482351cc51ab618583ac8d5302ec0fa41298252020213ac4d104ea1bba34cc529040d19be29082c91d9204bc294c2cb048a050a24dc8130935069e0d38cc089873b1405486e688db0d143de43ff86b20d1426143e787ce0ffc72c42a986f20aa2149ce8706f2337a0e0cd511d2e0fcc7454131852611b40e08130831714a40c58d9709c23652332cabb0282297232fc2c909ae10d2329cd29046a394a102c2c90409191e2828f748c2b185419b8339189d18ee40180f9817603e2207c26d081e094a31cc719098d18be29281ad0a123f3426b8510892b0c040d24313903e3b3c7e64297882e3cc207fc0ff1e9e3b3414b4287850e065a129c4950899090e189801c847b094c136415d82f205c40ae4217842e1cda068c243048a034411e805c8c33362c10f8e028c2b30cc1a28e7e8b930c541e8442f870a0e0463843a5876202c41d1433d91be30e219dc3150b0d07de1eb8f1103ee1af219ac00b0a960cf419d8a1e83c70e9419a871f0462078a19ac38306ea172210bc343066a0d0461841e3842e078c2178e088c0b002c3628aa2820f020408345d797960de461f45d3817627d22e4c42f199915566c28dff043e394a141cf930ae6155440940d180ba) (q (ReplayFast.packedGroup 6 0x86a09fcbe3066e2f5a04bc2bb05c1014e1d686e1012e131426984cf051614142688052812f0eb418a86ad012e085c26283af113202c428286e109a6134426782190c9e216c0b0813f059a130441f413f82721ecc41f82af027e05041a286c9188e145415f42cd855e0d1461e8c0506f2079c26c42af98923a146f780bb0d81058627484e51d320abc2b540978d5a0eb417e8315059a095444c85170a72025c23a8161033203ec25886cd0b55025e356809702c3182c307896c812f0ebc0b8817f059a095435683ad05fa0c5c18a88990a12145c29c80b102f2134c04b815f02c20efc1938535012a007413685891e9916ae4b683b310c1025e04b82cd04aa1ab41d682fd062a226428b85390b8602740458ccf19b60ddc193c965131e21bc0638ed2812f0ebc16682550d5a0eb418a8899016213e410c80d5012e027400f803906e614d41938e4d05f6397229cc2550ffa1eac1d9860b0d7e1a2476987e68a2f1fe428b896b01f614d44d384871339145e1df898a859b0eb428481cc855f1c6c1574247878e0e6c0ae4219899e01fc0c441bd824a0702079c33f09c603ca025c069004202ec025863c81e7158c00180f2832306f46328be51ab608640c88cf703961d5a10ccd5b003607140e48cf709ca08646a185091f9a167c6938cf7151e08cc108824705760004281824b00c508666ad8be5068a06f46328fe50dba3b0c7ef839f0742145a0dec21919ee356c5f28021068a02ec1668d03008e140402d86230c5a3acc37281bd0872072c11b858f0f4e349a166c5390433356c5f2819101760ccc6a18d5b04320d145f242198432079c0f58d0b1a6e0724693825b0ae508662728a8f02d6196431986930e9e350410c838b059908660418d470dee086405d8be4859b13bc29182cd0a6d10361a284e5004a16ac8004191804a0d1468184e5081a0644632440d9a0610344078d40881b14040238249037a08dc2d9871d081a3eb469345b3878631941a284e507023564342815b1a1634dc0f28b850b571f0c32b424989ca0d1475986dd0751091e12382491a4e15ce10880008a73071467b45178e96351a1f0c3e1098d0a5605d864a810f1d4c04382950f95139e05d869e85b337d467281e71b550b3600d805505b2144416644a98b6611ec30343f582f205c40af43059db606bc31b404b9d8e3b0c02483a100960c12126cf3104990fbe1f787311c910fbe1fa8e3d07de38aa1facea107d6389a0fdc68d09521a3a0abc157057a06dc3ab415782ae07ec2fe80eb0bde061427383af03962b3c15e82c907ea0dcc1cc800b00be0b845a786610a722d6a1facefb07c7017c0e841fb9f7207ea19ac80f00bd07ee5238bb703f60c04196835283f70af40db81fb0a962edc0e641fb854a10ac19a82cb1d560fd4152800b07c60b24165893d12b223a40fd43f5959e05ec0aa86b687c70fd41f1803502ae3e945cc43b58e560efc1da87d2850b04ac141828489e3073405f8022897b307c10f8c0a88bf18fc38f4425818a31da068c0b701a104ce035813301550e9601581e71fb5074e0e986d4848b17ac2d4407988be01e2090c24503f1045e27680dd02f904563fb83bf131103961d28c3881bb1484212407389e6130201dc1d7103d000601d8d77000236d470b84e5182a00941a280730322329a039c0731a2a00ec6bb8e17000236d42808c15068a13940758e050a1e1b9432d84ff03ca045a039c03b1aee385c0008db50a0230541a284e500e63fe40904073800236d460a803b1aee385c1a284e50a02039428786e30d2612f470484571c2e00ec6bb80011b6a305407284e50a020d1428786e30d2612f47048039045237f406e81a50dba3acc7cb823704da3b0c08a8e1316460d244cb8e0b00e6013c1c58e0c87870e0c05d83c2822f1a146e840018002345401d8d77039208a46fe40018ae6329c01d8d770002079c6e883010cd5000660a81c91bfa15cc6538117007635dc70b84ff0cb21a4c31586250001045e2b98517194d000670581d7103e13c41918e13022e0002278c03b1aee385c27281d7103e0c8c1a484f08aef0e440d24573807615cc0e48e9c8ae707246fe803b1aee03ac1148d14807700ec7df8ca68077385c60a81c5039637f40268e091f76345408984e31b6a011c01d4411839610422aac1cb0aa707142a2c2410045145e05d8c1489e31d3c70444818782200a056c01b0022005c57b848080bb02b402e44d980563f140b542e99b82357c10f8db281ab188417440d181a20352174c16505d212aa0fdc1fb160912ee2d4857b0afa04da255c4ab105212ec45144cd818e26ba25dc5351152227c452860d0fc90bc61b1839d1f1a1ab417883e489570efc3dc44a583c21ada08cc445032a21ac08c441b8aee02ba0cdc19b0cf510460e2802287d3105c2c343e186760f921b3cc4308122f1a08ec7e30fe2209c08e87b6863f238c39d81eb14990bde62b82f718dd0ba61748e3b0e290ba66988cbb0282396a170c8370c92151216dc6531b09094e0e48252853312ec47642598b560a6412c40ad883602b216ac5a703f2005c3b342b18c6a24620c1c183063d0abe2ef872c854f386c71183ef1c310a962798a3485370d1c214426184c2228415288ec84c30a8c15788b084bb09746098337181d09761a283391c0d0966472829b113d081636c8c4e83fb) (ReplayFast.packedGroup 6 0x2c09e40fd80160442079c00b01f903a600580e881a7002c06940cb8016032a061c00b018502de00580b680eb002c03a40638016018a076c363092604b41ce83d502bd0176005805c81cf039c1dc81d881cf0f040ec40e18bba11f4244848f13ad00e6201803881bf08ac0c8408f80162d2405a80ec80e7002c2d681170b51019e09c80e101ce21f2027c01104020412020c07f075900e6200819080632f540208c57101e010462b8d351a520b5c271833f0062072c0e48ceb19f60684280803906e610341c08375049234cc6968fe90a460b8c57f8685032234bc68381690a7a074a018cd291a6a0cfc027806719d600c4447404f9a2e34a40208c5706e60e041ba8d331a5a148c1718fbf0449010669a804119d6013c694838300cf072c0e28d170e3a33ea027c041009a33aa020cd3509ca0d1405d804f0322010468381e705520f2432b8cfb0dbe072421c85971a2d0106041804100fe0dea020c04f032234d41a2804109de01fc696804b1a56134c69a83450042020c1d785151e62018628481c9060a3f32027c0bb1a6a0d1402084ef09ca06c4010808300c21cd402783571a550186041838506f60d2c10c404f9a6a013c1778cfa809f1494035866b0a12077c03e82a109ae0a22020cd3509ca06c4041806b1a520cfc05d83c30706158c67d8735008219ac292804e806300c401c8cfa806333ac035803118ae079c683866b0a4a0054027c01903923d7c68b8233042213b41788d0e806333ac256868f0dbe1a3476384eb00620b9c3428d0708720bec7f284f91a560154027839b072634cc69681a3122a34bc1cf829706a60c72027c00b0d0a341c035809d15ee013c1cf89151a5a148c50d894301a6069423982e30a91013e02a858f063a017c0e78d1680732f5401881bc803f007c577885504be219a00fc0611129002e033801f0072002c02782a5157e05cc0bd89f500e628ac7d5866502be174c23640738016013c03940398072007c53f800b009e0a944f8821d13fd00e6005801f09e6013c16482f90982003c01c81dd011e28c47da81e50be9023e7da85848073013c005801f05ea13cc2608a7f054a0b240b9817b0072057c04784ab144e2a1c0a282b914e1023e00584f3009e130417a808f09fe196431984e506e60094164821d163628cc0a08fb709b22b947b28b10811f002c02782a51516087458f4039872a002a00fc01f009e25fc005401f80160af400f8039011e28ac4fa8ac30a722afa047c01f001600e401e808f057a289c54589f10a720642047c00b0072007c047821d057a28cc4ff8b1f0a720002047c01101bd020613d875f1119013e027880f0015013e19182bd059205cc0bd8081009e2b245188a5500ce28ac27283a90dca196c27f81e514760ae47da82bb01e617b4530815e80cf0134005404f857a002c0db84ef009e221c0e6404f810202ec01082bd008e0c8c02d86270c62188c761800b09de006c0c086010396013c2a5835100ce0e2c29182191d8a003c1b687010616083c16f870680cf2b2405d8021057a019c2ec8b8f15f60de41d24067959202ec01082bd157e2a5c55784e700ce0de4561808f1f6a07a42fa404f95920204191800b057a06141a483b103e6055c17784e51556013c5574081801608bc4f683490a96287c19182cb159227ec12286e50cb60aa44fa81cb09ea280c040838b08850206005822f143e27b456489fb06460d242a582450dca196c15489f50396280c27a803f030206140bd82cb0c02284c04083790f3606d46e38311026d0aa627281e702d5091615e83a9087213942cc89f50396280a117c9ed1592283c4fd818507620c8c15e82a9142607ce00584ef0716198c1b64157970229545c78afb01760c6a079ca331456087c52c400b83e6055c00580f313ea27c47da8235144507ce0ab800b01e629844fa89ff1f6a087c51141d589c619f20abc00b01e60b2c0e58a0302ae21340ea852f1f41075616482cb0c020ae442682bb048a0ada0abc2cb1f723e8a005c0f303e6002c0ea837d0c06299c0ab8a59043e28ca005c00b175e08bc15e833f0a02009c0de82ef0a1e0224372865b09fe174a117c589057903ce2088ac9045e03cc1be860314ce055c52c8231147503ce00582bd07860abc05d838301e62afa117cac9143e10440058b4f140e27d44fd81e520021964349822f02ae0a444f6422f882227d4503822f13e10abe0418585055d0a4627182908b130f0c55f437d86fa055c5334585836207ac2fa456b82fa0b1a21fc3b106d90bae25682eb09c636021f6c98910de10fc39241bd867e1982092c1bd024a10141f68e8c87fb0fe41fe83fb08063a5a29cc34509cd145e1c582408a2b315c69a84e719f504fe4408345027d1356135859b0869012e024804a86231354188445994c21162168c15705a10d96058836489a7149479c44c58bf21d32098c1ab0261046e035811a825f0b24097444f89e61612213c4270bf50c4626d831086d3135434c434b8bd2179c699407b86de01ec1b443278e920c9c0c883ed19b10c9e1f5840518b90c5e1f58bdc862b233c18a8cf707da368218ac3eb080a33c2178c203054206fc10442e19eee0732166c34706ba113a157c5f50c0607a454b421b98f635ac0f48642843313bc351416180be14cc296838b07320e541ae834b0d5a1b8417885a70122)))) (q (q (ReplayFast.packedGroup 6 0xae01585d880df12dc1a38090808b068406585f6808705dc18f80bb032d00ce1338272800700cc62a800304ad00ce5e98d250176000c68c888b09de00cc67481cd09ca0ccc68d80391a3a0de40d98d050c5e3d7a01cc50909de148c0ff84831f9900ce001804d1a31000e0198d0500061a1462a403380063154173804319d200cc02281e51a2e056c5e98d2306720e0469282eb0d1a1a4434786c70dbe10e42c78a9f032200e403782210aba34740b18a1b08a6285c24840458086000c62a8ce917a60ce4447837306ea0e0468e8d230a46056c171823280872f4c0018c55006e010c1ba89871a39010e6928027037a071467c40039a4a29ac5e9833709c602ec148868f0dbe1a54316838308721f6c3288003008601142228119032a0c0c09d86ae82c7348c7638d19072634747de81a308a6155c68f406f836208241198221047e02ec62a806f049a3412037c0bb18aa0d1403740af86520e84352869a80df147c037815b1a4608a40c884e9101e346413781630d42047c346868f1d8e1b7c2de850f08723ef427e859308b602ba11fc1b104120d140c884e904660884114823f073e096c682806f0a3e06cc3508c5504af203c68c423f8362082401280491a360d140c884e904660884114823f18aa1a5c12d8d04847f06c41198221047e093613c8fae847f06c4119815b1a460824682880f1a3209bc0b188930d1a33e476389e91e62068c1a984171a3d01261a2804884530ddc1bc8d2302b63152112ca431f3100b6016802700662ee2104c20901be1d1a104cbeb072e2f320ffc38b09de037403141bf8c6e06fc18241fb9db60c84282824c83e7138437a4081877602020ecc25503b2006c05141f1809a10420ecc5350e4d05b60b682768327121c43e40f7916620ac0ec80f7118e064c46240f781ee22e41e087be81ef07643df88b3105609a422280fb0776230c18483ad03e203dc45541f18612162c68481ed08d2018a07bc7bf1166076441589af0d061bcc134844501f603dc20989c3080a23120ecc7bf0332232c45981d9118607cc0fd82551e8e0f0434186811172190433886670372231c13584ab105622ac7938331047e0a8c0f841fb83e622cc465873f0956028c46682ab0e05028e29585310146102a0f9c1d911861efc465882b086e0f0446381b9117107661dd87be83a7044429b40f386ba03ca060c0c1028606320d4c5450399067e00d82bb09ae11720cbc441091e11f441240df8452037a0c6c7190399060e12b87bc829b053417641758bbe018c0b6c54709da15bc0a9c5670bbe17a4035852b06ba018a0a7c00f069d053628081fa828b14441ae826c827f39246bf821f1bf5049e1fd83f907fa00e46a84115885616bc21d4101822a03d61de8480815b08641a68353010620143a5407b8a62006c291816906ba178c0af81dd0bda040403f807b03e63f340568565079e0ae2056c52306de003c00a8ec50306017c011407b82d217b4291807b0a9e0cf41d8817901ea1d7203dc01b0a4614c42f185ed03ba05a4080815f00f605d41b283b102f205c407a81d902f602b4252410186ba057c05b864707b60634237807a81371b5c30f89a28107006c038809b010614ac051c5df0449026e0388083012f168408885a509da006c0ab408380a201c203ac2ab01cd01c6407801b082201d403880b701060e6c1c9852d097614cc02f826b08b215e40b682090016065c08083c7075e00bc30a83a7046a04fa041c0b715ee020c049c26b03f1020e2d48581041101d60e4853b0976067a038c411035217e40418071002e067c29a853300ea0bfc0d24075801a006c15d814d02a6001c3a84071810601c40d483c500be1b2c2fc841103a2006c29a8533012a024c09380b5003a025c0d2814f00e9025e00d82bb02a605143a840838822020a038c41100e2020e04e8535057e15da038c1a9078a017c36586850822163c00d808300e20dcc1cd83930a6a14cc1d783ad03ee028c25184d707ca025c15d81d301360b741d584390dc624d407f409b823e256447d85f112d101c60d483c500be1b2c038833b089501c6038809b006a1b2c1e2826b00be17e434284110036037426485310a820d7c2b283071436056c1d681d3032e07fc08a41a98d0a1044031857b0afa04dc218825f00e2026c01a81a90576069212fc3e30399034606881a4820b15fc082842884930e34138843c838300c41f383f280930e84024411f8fae0f0448f811f051a0eec1df8925124214b429a853300a20584205411f923a070408f8849049224ac3eb83bf077624844928535099a03ec496892708f60c24494836307590926495884904d224720e0c91f07821f5a024cfdf00921432025ce39009638d2092c1c1024a24340c842458a2207e2110c221048a064410e8000848b087c259422f9df2064418b8be0838304940e0819107d63522005c00b09a90896005856a8423002c1f04079801601e208bc00b022d080600587448307002c0c140d1801603420f9c00b0ec50776005851283b3002c2a641d3801616e20dac00b0c7106860058742830b002c3ac41818016113a0bec00b0e5905ee005851c82e7002c1674169801611520afc00b098d055e005828a828b002c14f4143801610d2052c00b014904f600583dc80a3002c02840078016001a096c00b02f904460058142820b) (q (ReplayFast.packedGroup 6 0x5142fc852704fa135c3a8812901b6090a0a2c01b028a018a047c14f011d02660b38098806b00d41c8421d84ba0e9c10f8614843723b4480883311f9085645888c1106622fa032c05f1df614d4032421389de3d0a058c0b10af106e6243860682430c54117832703ce02ec6f883331bd102961bc83851bd6079c6cc40718a6a006c0e8812101da020c298852b00e23a9c0528a2f0895048600d80f38a6214ac07940f581ea262409080f90426160c4b980f5131203ec13180370e6e160c4b980fb04c6084c48282a30aa21a0c320860f1006066407a8989037202c404189b30c763af465b82350661084e07a898902420922102c27d057507ee0fc8181034906567e3805e82e307ec7e641538bd2185c11240ed8a6214ac1ae81688163054c028409590361ebc13487ec803b268c04d87ff135621e44b789af088a1a0c34386bb0d9e00741ec89a8803b182c0ca84b108ea04fc3c683bb133621641b18171016602c41d684bf01da0bf404a83b3003a0f4c4d342038a460eb2082c44b020a11420f9c37305a5069e1c1829483230a9c22f416d997a0de472a41098f3600da05ccecf07a210842cf80b90b921bfc084415582aa08820b5c373013a15d20aac1f30456080a081c4cb0d3a3bd2053c4cf014d01c60b681530b4d00d6038803502aa3e940818ecf0afe09b20aac6690a6a0554038880f01060cd410b879b0ada157c3538e5e80e300d4394808304a5012e65b804b183d00062d2807104d6166c000858f036208740c883d51e82062c0b58693034e10e4372865b055211c46f38df30dfa30220d3c18b1cfe3a6c10283870d1505ae0d886590dc605ac21c847105b100ae66081a71b82309c6c6802b1cc907f62b088fa837b1d543ad86a903f901a60e58068804f009c0de420b89b6082a027c019009d021e09c8086841f179416a4021804214e2105c4c904e9080e10a822d19cd07ce0c880010426088208bc01b09da3b6429b811712c5074e20c80628327030c239413f827e074423a81930b7e3e340ba807b0bdd064e0c983c1077e264424389888327064c24583bd0ffd064e4058487100504fe09f83bd0782201c23b8802827f04fc4c68477131104fe1df84790ff504ee26e813b027e31f2090c0f900bd03ee07d825503a6218c43e82490326221424381211e41064e0ec80fb83a61eb439981f3077621ec07d80f900be00dc051873681f7218c0f9819301f507ce21e838d03a61eb41dd81b910f5064e0c9888483a71eb41e0886e82430aac41d40f981f213bc00d8121014614dc38b85211d8a0904006818c824303e427781210b42025c0e9412181f2072c09084ef1df63b140088093034903e609084ef03e6072c77d8ec5001e19ac0c080f90a6e19bc1b481a481f313bc762800f0cd63bec0e5801b0a56082c10184d101f1082e00d812e8407004410541ff8cda14e463741f3848207cc061856d0862177c05481cc83e7048477d823283d7018c28580dc833714a422e4121833613bc7fb801b03ca16740318ec50482004409081cc8337006c7a581e509de167403181a30a5617b42f4815f06ba3bec7628241002205ec0e6825503d6058c092819b100626dc4b989b310fa031c57041eb84820734805840f06a10796277859d00c607940ee84c283cb141c277859d1fee3b1400681c304961172090c12108b904be2e08511025d077e7af866b0df2170400c8244810302043d341b397ea01920d6c86f13121f944b2413f842a31aa016c02d09be2fbc0108c70815b01442bc409f81f625ba01cc039027d01de0ad83931726027c03b807b015a06b40938100835b0e4c03d80ad0357020c22841a38a4601ec29b4141863a111c1904115875a0742089c5430ba903c6321821b03ca07ac64a40d78a6a3b12064c5a51f3102662ef806280cb017c0288099066a019401e821901de3e943948301097e0eb433580c902a2023a064ca1d08c20fc40fa80331d4602ec18f409980be0264277803d069214b40e4801b00a21ca40788579019208f204ccefb00bd023608981f28113045401b406b8c6a035c044820e80d314d42a9405b80b614ac29885ed00d6178403183470146113202dc0370a5614c42f6806b0bc2018c1a380a30f35012644c8036808f03bc2db84f7000500e612a813b13d500de60d8e43006e36e40238cb1017601241a9835100b6375c01c8711112207146be4039835600e202dc509013206b4292805503be3f34101870b03f501260238cb10176008449180371b7207146be805b1bae01fc71b87cf00921974718825b0a7d016e65880bb03ce1f3a023c923006e36e404c81c50d0a35f46eb804708ae38a402d8e1d03ca1d041b987130702148c4c38a1b1c8214dc00684670b6a063202dc0371b7202640e28d7d09ca011c22b8e290d0a375c0d5815b1c820e041b5868d0d1e3b1c36f84b51c62207c4f4839f122a38dc29183930a6e0d1c0b44047901e0d4a01bc03706aa0d14023805b101e38a4389866080b7009c4078e28808f246c1a2803706aa011c04c8cb10e22008405d806900b6189c31686310d2a02341488e29007e05045058e40828305047dd8002806f06dc0e683451c6e011c01b8cb1004202ec02d862d0d2a0a4428b8e28806f00dc4c34197897a2faa066c0cd0cf10346068823282c70d247a5413b845615ca08cc5f90d79) (ReplayFast.packedGroup 6 0x17c00d843b001203b40288a28802b001400b81c9002a39d46238e951b92009c378837500ee3a0a00ac015003a14d4018809c803b005400280eb0106005c02f81f7042e072400d801d00a2049c4b488fb10e61fdc4d083cb08f604fc01780c7133e14b429982111339005600b86f1002a00840158031800a005c02f801b00e20774136402b802e085c02f8991003a14b429980b0804303bc002810d002e085c02f8127013614d407a4015802a173c02840158b9e001415d80170de2085c147805f039606b42968533028a09f42e581bc800b005c02f81cb000a0e9c10b88370462164430a4005802e017c02186a70042015c0fb81390392072c00a8083006a0e4c018856d05b6091c1d7818b00ba0d6c07380050be61fd200ac01700be010c02b852d0a6605140fb80650d4e0dcc0e481cb005a005401540658d4e16c412a88ed120207f4160401580ae14b429981450086072c3358f450502003c00a81330ae2125202bc0430042005c02f81c90396095452189550316015c136808300ca1a9c02e80670cd600640fc806f1d45019e353813900ce01e40b2803105b611d41c180050e4901e61428f9300df03fc0d382e880cf0bdc1418ea280cb005c0218a4312aa072c03240578086290c4aa80170396015c032c3a7106e08c430a4057802e017c021826b00ae10ac03781c90396290c4aa818b046e1a9c02e806700ca0e0c65f85db190901be4c880fb12ca1bac4c740679ca2176c6dd406595ee1a1401a81cb0392005c0218a4312aa017c353805d04d608dc0c5837500ca176c1ef8dbd0a52034c3b08ed680cb005c02f80430d4e290c4aa855f1cc901766108bed184e30945fe85bd070608d45e080350061015e1358237002e072c0218a4312aa062c02f81c9042e1a9c21d8dbf1846176c72e40438042005c02f801b00e214d4295853102ea340402b814504da16ec2f080b907ae08340804021804214d400b805f0086022c0e5809d0a6214ac00d8261013203bc17b4043804214c42958017003620dc0ef812f04b100860778020805703c40a386610ca900860e5801700560174016807f0042017c0e48051008620dc06d405d87260272021c29d050e0ab2015c423002e0084018802b010615b40e5801700be008441b809b0d8900ae0b5839d00ce03da010c01700be0674211883700560084292870b09a619ac7a28051093a00bc03e80ab0b8e0174422402b871e1282010c1cb002e1cf4016805f039220dc02880da802f005c056806f00ca134c0288021039606cc0ce80d0802f01bc02880ad0366086403283230042076c0e481cb003601e40088019002e065475d802b02c2067405a80d08057005c008801b005619cc06c81a48057108c01582f70086044a03cc06f00a200840ed81cb015a06cc01480650646072421181a5005600c404980e3022501be0e48535003602b4037834903c6035c03281cb00f2004477d81fa80df01e4037852b01ae003c0f084ef0036072405681b500ca00840ed81cb0f36188203cc52b00ca02b427781c90036025c079815706920fda037c1cb09de008405680650a56006c0e481b50a6a3bec06b8011001e0784255817b01f2076c12a86b1089a12341a880d5056206142f0849b0dda021c0e040658222178c29a807b0bda13bc295801b039202b40da80d7002205ec23580ed004201bc032810d04aa07b42268125056101be01080ad09de072400d80a50a4a19ac7a2852700de14440ce807881af13bc06b40a580ca008408680a480cb02b47a08064814b008405285c31f8d029601081db039602b4277801b00220bcc07c81a3022207742f681f9014a04841bb89e48243316c669823518e9044601082be81b700ac01880db01c70c7c0788147046a07fa06dc0e3095502b67a5852d09de0be400781e1002214d451a8fab0042076c0e580db022202b421d82bf01a904460e584510b22024c1ff40db9e9614b427782f9001e078429a8fab0042076c0e582550566026c06d842b05320afc0bb40db9e9614d4010809b056614b42778fab015a10ec15f8e5a815b006c05640c99eba039a035cbbd17fe079c5f44021804201ac22b84ef1e963eac51a85350a5a05bc0b280b10392051415d851904d902c600d80b080d7008422b84ef039628d47d5816507ea07dc147805704320ebc035800b0b4a0aec77680c581ce0ffc1e6802f058a0d6a035c02108a1015e0388450804313bc0e481cb00360c8c02b85350a5605d40da8335032a03e4007801103c205ec25783a300420d240f5835d089900867a4801b0af200a40f780c501920084212806b02510326373806b0b2a2f22010c85f01b60324010823518bd03260648379190d031614985d70c6a01ac22280c505b23224272823881b7089c11a8c6306f23512064cd61046a33fa02bc057072a3b64277801b01ba3fdc09e8a43042606cc10c81cb01b60d4406484c502861634294819b0349036e02b83951db213bc00d80dd027a08640ca8ff1002210840bd4057866a06cc10c84ef003605941fa83af01b63b6452180f9094e14dc06e81530336044402b8349024205f4107819e82431084092862880af05bc1fa81c903960d4402b80c10b1a10641da8629090a048206dc1b3043213bc29682f301b504a66b18bf31b4a139c6d340db82ca05bc1fa81c900360aec0958eed008a))) (q (q (ReplayFast.packedGroup 6 0x645218ed908e6008c29d8450803300340e8811501ca006c10185310b7e0b340314017800a06aa008c01f0039003e064801c801b07c4007801106920032008c001004600a400c8017001e00042848055021627a479882970282001420f8a4300c63f340eb802504660004168806d06020e240f981cf07de03d2006c019000227a418c802312fe0034008851b000d00a600b80508033003c0008019004611240e64019801e006440f841d0a12006c00080610a6601cc2284027906e09940c840258a060aea00cc005003217e400d830b0002003c03988048033000400783490046071418680c1100a003a00bc00f000214d40b180230b6a3f32007c01b0002006400780a300020764084400f802e009c0128019000a003c38683530a6e086405383af065a05745fa8ea6804b006400b80050002009400b800500523b6404e800f00361c341a98ff701ba086407c83af02f2046c7a8829d093e01640b64029802e006c2988027061a0c2c2cf80a1000201a40c640278032005c0028001004b3cc40d44019802e006c1878173002e00142aa800f0002005c0028a430e463e641198017000a1c1200bc0170031007e03a8148803300042784017801e27a4189803b0e1610b2007c017003202fc00b8001001e073200cc0170002008c007c81f001e0c4a00bc00506a600040d4800500360792007c42102d2018c102803a801714d415f80010976002c002800f002e007c0ac845101fa1b4400c401f8976114407e820d0033048c1e08094802f14d42e582ba801f12ec22880888017000400280230bf214d4299801b057602440278f370a1221342fc84510032004400d82e50091001629685330036005c0028353003e0d32002c5350002014425d800f05e60e641ca8535043214b42998eed041604dc00583491ebe00140e285870232142a002ceed003600040028007040e09442168130801f009429a800f00160d241798399072a086429685330036000411d815f004e149c083829b01d2155c0228f1d038a0552013c1651d520a6c0748f1c804b14d4007839500020384012804d0445009629a82190009002e29a821905e60004299801b073214b400582e0803f14cc0008023089a06fc7e64005809a203c01484ef0002009c7628ebb0a5a00ac2158349075a014425d8005057e00040e681b706e60c8c147801b047606fc0af80810a4e007c00080250062391c71983331afd00c60fa8f050b6207dc0dc811c803f047c404801f0c16012c0128465103a20343ef85d1083500ae00081cd09de009c762852d101e006c005c00b00020d4428482a1038602dc76d8611049d009e00d800105e6009a014c01b000214d4120802783ca0732012c0bb196a32b465780af19190086073801d03ee125a00ec1c706b5001e00d8001000e030c0c080a312a9001e0008155003a0e2c1cc852d007a006c2778021000e062412786ee800f000474e801d0a6a0afc01080011d3a05540a58151000e05c40e6402180023a740aa8bf5003a0e2c1cc8535007a0eb415f8151011d0076000815517ea00e474e80f906e20e1409d40178002028c028840a802b1ef43f387ff02061fea009c2f50005003e27780c30ad1002e02a835080131a142194005800208240008005019a065a002c0cd0b99000e000880f1df6000c0028ebb0c36002c00480f9001e0de42048c3a800b000c07c880f00020904002838500132f2c5dc822b177d001640784ef1d8a000c00583668007090440781631df6000c07c8009000a00a463d8c7318a231f4161808c800b203c07c800300123bec1bc8005001f13bc00081a3046500260008c6d070a0de46bf8d7b00b60862001c0031df6058c40781b101f200040e6800f001213bc762800d0362004c76c81c3035e0d62009c00101be016a007c00109de3b14007866b0026068c10c843f01e2028c0ae804680073bec07c816300023d2c19184e5004a005406f8003046a38d200acfe506ae1b741db861c801713bc76280110026002c5218ed91e2203740e9400b89de3b1400980110a5608040bd85bf02bd00260048d57046a3a6a004c00906fe318c11a8ce480133a2411a8d44800b36741168cee8003005c0058217000a00040ad8f410bda11d402f825500a2002439086d1002a12641f684630f09005600280010bda01447a0800b002e017c23a82170012095439086d10196101c04f81cb02b600b400d83730a5a14cc1c781370af213e402982fb0fea156c73c400b803a050c00280010bda0aec2e28527001615942d18b9f1e820a3c00b805f0392072c0fb8499026e13ec25180c48003000400a801d802e017c2284001802a10ac002801700be072c00d8255010603b42d2800b02860aec2e5821d00020074010809f0e4215846d44021885e0d8200ec0010396005c02f80150036001407685a500160aec0a1801d043a17142d181c9026e13ec25183e9075600ba000c005051e006c07680150856005c02f82bb0286172c12a81cb01061694005827f043a17140c5802d039200840198001026a00ac11a821f004e3c74629402b99960b6464481870cc1009e10f8c9f1902329464e83eb0299000600d800501da0aec0a1827f002e072c2d2818b0016020c02f81c90002079c10f8dcd00d6069c6d64021821e0a6200ec015002e017c2254015802a002600b8217000a) (ReplayFast.packedGroup 4 0x2c0078001000e004401b801b00120b1c3fa872f01cd002e008800f001614d42998001000e006c00482c7001a0eb41d8804106c60e2c1c9838f02fe109c2b681a1041a268c47d899f0fee066423d84a91bda07a466d40118002001c00d8009058e10ea007c00d001e0d0c1958341186d003e0068007065d002e000800700360024163843b0002001c00d8009058e1c9c01b4009801a14b410181d0800f004c00b800d000e004c29685350a6610ac0008015082200641ce801f001207dc03185b1004200740738011001e125c20a85590976002c0134021876205fc1fa8613019e0412007c013000e14cc296800d064a007c03185b103ee14d400e8011001e0f3423f802e803314d4006838f09260eb41e68149003a12e407340159fda00340038325002614d400a8475071e0eb40c18149003a0ad4073818f1eba16c40314015800e004c1ce8355001a0c9429a83730036000415984510b1e12ec0968559032610442d884f9005a00841b181bb002a006467081d5199100860c1801d01ce063c24b4019856602f410a80850435001e00c80b7017e001a00fc01b059900660098137002614d410c839508ae006401f8994803314d40068219075a00740088001039a02a42d880210ab212ec2ae87f48027004c006801b0002074408a83b10166)) (q (ReplayFast.packedGroup 1 0x1c002800d022e1aaa000c0090006001c00284ed001a006c000852b0146177c0af844d0d550026003800d0699000e0038005001a0d44001834c800f) (ReplayFast.packedGroup 0 0x4004800309da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24365 : (runProg 6 (evenMask 217) (s24365,get4 s24365 0) p24365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h68 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u120 (R u88 (R u84 Z1215 84) 88) 120)
  have u96 := (R u120 (R u88 (R u84 Z1226 84) 88) 120)
  have u72 := (R u120 (R u88 (R u84 Z1227 84) 88) 120)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u118 (R u88 Z2889 88) 118) 120)
  have u128 := (R u120 (R u118 (R u88 Z2900 88) 118) 120)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24365 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4868 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1273,(R Z5980 u68 68),Z1273,Z1273⟩,⟨Z2153,(R Z6782 u68 68),Z2153,Z2153⟩,⟨(R u127 Z3259 127),Z7584,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z244,(R Z5024 u76 76),Z244,Z244⟩,⟨Z1491,Z6148,Z1491,Z1491⟩,⟨Z2355,Z6919,Z2355,Z2355⟩,⟨Z3615,(R Z7788 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z550 79),(R Z5381 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1783,Z6402,Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z7062,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3875⟩,⟨⟨(R u79 Z752 79),(R (R Z5736 u96 96) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1935 40),(R Z6590 u116 116),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z3051 127),(R Z7235 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4546 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4893 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1298 26),(R (R Z6020 u68 68) u116 116),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2229,(R Z6829 u68 68),Z2229,Z2229⟩,⟨Z3326,(R Z7640 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R (R Z299 u72 72) u86 86),(R Z5078 u86 86),(R (R Z299 u72 72) u86 86),(R (R Z299 u72 72) u86 86)⟩,⟨Z1509,Z6188,Z1509,Z1509⟩,⟨(R (R Z2400 u106 106) u112 112),Z6966,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3661⟩,⟨⟨(R u15 Z622 15),(R (R Z5474 u87 87) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,(R Z6440 u116 116),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2731 113) 118),Z7113,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,(R Z4018 u72 72)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5772 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1978 40),Z6672,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3101,Z7282,Z3101,Z3101⟩,(R Z4670 u106 106)⟩⟩,⟨⟨⟨Z88,(R (R Z4947 u76 76) u86 86),Z88,Z88⟩,⟨Z1366,Z6064,Z1366,Z1366⟩,⟨(R u48 Z2259 48),(R Z6869 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3434,Z7678,Z3434,Z3434⟩⟩,⟨⟨(R u1 Z414 1),Z5156,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6224 u116 116),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2520 49),Z6991,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3735⟩,⟨⟨Z689,(R Z5618 u106 106),Z689,Z689⟩,⟨(R u40 Z1835 40),Z6490,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2926 49),Z7136,(R u49 Z2926 49),(R u49 Z2926 49)⟩,(R Z4162 u106 106)⟩,⟨⟨Z963,Z5810,Z963,Z963⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6720 u68 68),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z3154 127),Z7352,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4760 u72 72)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5002 u76 76) u96 96),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1404,Z6106,Z1404,Z1404⟩,⟨(R Z2319 u47 47),Z6897,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3505,(R Z7727 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u26 Z471 26),(R Z5343 u86 86),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6290,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),(R Z7031 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3797⟩,⟨⟨Z720,Z5678,Z720,Z720⟩,⟨Z1896,Z6532,Z1896,Z1896⟩,⟨(R u26 Z2984 26),Z7180,(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R (R Z4326 u87 87) u96 96)⟩,⟨⟨(R (R Z1072 u86 86) u87 87),Z5890,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨Z2137,(R Z6744 u68 68),Z2137,Z2137⟩,⟨(R u118 Z3211 118),(R Z7441 u116 116),(R u118 Z3211 118),(R u118 Z3211 118)⟩,(R Z4836 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4874 u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1285 u90 90),(R Z5988 u68 68),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,(R Z6792 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3268 63),Z7596,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z263,(R Z5030 u76 76),Z263,Z263⟩,⟨Z1496,Z6156,Z1496,Z1496⟩,⟨(R u48 Z2361 48),Z6931,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3619,(R Z7816 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z557 79),(R Z5385 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1796,Z6410,Z1796,Z1796⟩,⟨(R u113 Z2636 113),Z7078,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3881⟩,⟨⟨(R u79 Z757 79),(R Z5754 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1955,Z6608,Z1955,Z1955⟩,⟨(R u127 Z3062 127),Z7244,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4568⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4905 u76 76) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u26 Z1302 26),Z6032,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2241,(R Z6839 u68 68),Z2241,Z2241⟩,⟨Z3355,Z7647,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z309 15),(R Z5087 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1514,Z6196,Z1514,Z1514⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6971,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3668⟩,⟨⟨(R u79 Z646 79),(R (R Z5489 u87 87) u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1822,Z6452,Z1822,Z1822⟩,⟨(R u113 Z2745 113),Z7118,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5782,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1989,Z6688,Z1989,Z1989⟩,⟨(R (R Z3119 u116 116) u128 128),Z7289,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R (R Z4740 u72 72) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4959 u76 76) u87 87) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,Z6072,Z1381,Z1381⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6875 u68 68) u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3456,Z7684,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z434 65),Z5160,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6242,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6997,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3756⟩,⟨⟨Z695,(R Z5625 u106 106),Z695,Z695⟩,⟨Z1846,Z6498,Z1846,Z1846⟩,⟨(R u113 Z2943 113),Z7158,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4262 u86 86)⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5822 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2095,(R (R Z6728 u68 68) u116 116),Z2095,Z2095⟩,⟨(R u127 Z3165 127),Z7388,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5006 u76 76) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1413,Z6120,Z1413,Z1413⟩,⟨Z2338,Z6902,Z2338,Z2338⟩,⟨Z3531,Z7743,Z3531,Z3531⟩⟩,⟨⟨Z481,(R (R Z5356 u86 86) u106 106),Z481,Z481⟩,⟨Z1733,Z6308,Z1733,Z1733⟩,⟨(R u49 Z2550 49),Z7041,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3830⟩,⟨⟨(R u15 Z726 15),(R (R Z5710 u96 96) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1918,Z6548,Z1918,Z1918⟩,⟨(R Z3012 u106 106),Z7198,(R Z3012 u106 106),(R Z3012 u106 106)⟩,(R Z4426 u96 96)⟩,⟨⟨Z1084,Z5930,Z1084,Z1084⟩,⟨Z2141,(R Z6751 u68 68),Z2141,Z2141⟩,⟨(R u118 Z3221 118),Z7457,(R u118 Z3221 118),(R u118 Z3221 118)⟩,(R (R Z4850 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4878 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1290 26),(R Z5996 u68 68),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2211 u47 47),(R Z6813 u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3317,Z7623,Z3317,Z3317⟩⟩,⟨⟨Z272,(R (R Z5036 u76 76) u106 106),Z272,Z272⟩,⟨(R u26 Z1501 26),Z6168,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2373,Z6941,Z2373,Z2373⟩,⟨Z3637,Z7839,Z3637,Z3637⟩⟩,⟨⟨Z576,(R (R Z5401 u86 86) u106 106),Z576,Z576⟩,⟨Z1800,Z6418,Z1800,Z1800⟩,⟨(R Z2671 u20 20),Z7097,(R Z2671 u20 20),(R Z2671 u20 20)⟩,(R Z3911 u86 86)⟩,⟨⟨(R u15 Z763 15),Z5760,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1959,(R Z6620 u116 116),Z1959,Z1959⟩,⟨Z3073,Z7251,Z3073,Z3073⟩,(R Z4593 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4916 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u26 Z1306 26),Z6042,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2246,(R (R Z6845 u68 68) u116 116),Z2246,Z2246⟩,⟨Z3375,Z7655,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z341 79),(R Z5138 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1518 26),Z6204,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6977,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3701⟩,⟨⟨(R u79 Z657 79),(R Z5598 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1826,Z6460,Z1826,Z1826⟩,⟨(R u120 (R u118 Z2790 118) 120),Z7123,(R u120 (R u118 Z2790 118) 120),(R u120 (R u118 Z2790 118) 120)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z864,Z5794,Z864,Z864⟩,⟨(R (R Z2028 u104 104) u119 119),Z6700,(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨Z3124,Z7296,Z3124,Z3124⟩,(R (R Z4745 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4982 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1392,Z6086,Z1392,Z1392⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6884,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3465,(R Z7694 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u65 Z446 65),(R Z5172 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1629,Z6252,Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z7012,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3763⟩,⟨⟨Z709,(R Z5637 u106 106),Z709,Z709⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z6512,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2953 113),Z7163,(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4270 u86 86) u96 96)⟩,⟨⟨Z1026,(R Z5841 u106 106),Z1026,Z1026⟩,⟨Z2108,(R Z6735 u68 68),Z2108,Z2108⟩,⟨Z3183,Z7422,Z3183,Z3183⟩,(R (R Z4790 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5013 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1465,Z6126,Z1465,Z1465⟩,⟨Z2345,Z6907,Z2345,Z2345⟩,⟨Z3575,(R Z7756 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z5366 u86 86) u96 96) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1750,Z6318,Z1750,Z1750⟩,⟨(R u118 (R u113 Z2574 113) 118),Z7047,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3854⟩,⟨⟨(R u79 Z744 79),(R Z5717 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z6560 u116 116),Z1923,Z1923⟩,⟨(R (R Z3016 u90 90) u106 106),Z7217,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R Z4486 u106 106)⟩,⟨⟨(R (R Z1102 u24 24) u54 54),(R Z5958 u68 68),(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨Z2145,(R Z6756 u68 68),Z2145,Z2145⟩,⟨(R u63 Z3234 63),(R Z7483 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,(R (R Z4858 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4884 u72 72) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1294 26),(R Z6012 u68 68),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2218,(R Z6819 u68 68),Z2218,Z2218⟩,⟨Z3321,Z7633,Z3321,Z3321⟩⟩,⟨⟨(R Z295 u72 72),(R Z5045 u76 76),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u26 Z1505 26),Z6176,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6959,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3644,(R Z7847 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z588,(R Z5417 u86 86),Z588,Z588⟩,⟨Z1812,Z6432,Z1812,Z1812⟩,⟨(R u49 Z2712 49),Z7108,(R u49 Z2712 49),(R u49 Z2712 49)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5766,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u118 Z1969 118),Z6658,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3091,Z7268,Z3091,Z3091⟩,(R Z4649 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4942 u76 76) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,Z6056,Z1343,Z1343⟩,⟨Z2252,(R Z6855 u68 68),Z2252,Z2252⟩,⟨Z3417,Z7666,Z3417,Z3417⟩⟩,⟨⟨Z364,Z5148,Z364,Z364⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z6216,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2515 49),Z6982,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3718⟩,⟨⟨Z671,(R Z5606 u96 96),Z671,Z671⟩,⟨(R u40 Z1831 40),Z6476,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2826 63),Z7131,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4126 u86 86)⟩,⟨⟨Z934,(R Z5801 u106 106),Z934,Z934⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6714 u68 68),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u63 Z3140 63),Z7338,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4752 u72 72) u86 86)⟩⟩,⟨⟨⟨Z163,(R Z4989 u76 76),Z163,Z163⟩,⟨(R u26 Z1397 26),Z6098,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2302,Z6891,Z2302,Z2302⟩,⟨Z3495,Z7722,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z452 65),Z5186,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6272,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2537 113),Z7026,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3773⟩,⟨⟨Z716,(R Z5665 u106 106),Z716,Z716⟩,⟨Z1885,Z6520,Z1885,Z1885⟩,⟨Z2965,Z7169,Z2965,Z2965⟩,(R Z4294 u86 86)⟩,⟨⟨Z1039,(R Z5852 u106 106),Z1039,Z1039⟩,⟨(R Z2131 u106 106),(R Z6739 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3200,(R Z7431 u116 116),Z3200,Z3200⟩,(R (R Z4811 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5020 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1478,Z6136,Z1478,Z1478⟩,⟨(R u48 Z2350 48),Z6913,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3591,Z7762,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z519 15),(R Z5374 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1762 u106 106),Z6336,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2594,Z7056,Z2594,Z2594⟩,Z3866⟩,⟨⟨(R u79 Z748 79),(R Z5724 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1928 40),Z6578,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u63 Z3037 63),Z7227,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4518 u96 96)⟩,⟨⟨Z1235,(R Z5968 u68 68),Z1235,Z1235⟩,⟨Z2149,(R Z6763 u68 68),Z2149,Z2149⟩,⟨(R u127 Z3253 127),Z7573,(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4862 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4869 u72 72) u106 106),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1274,(R Z5982 u68 68),Z1274,Z1274⟩,⟨Z2154,(R Z6783 u68 68),Z2154,Z2154⟩,⟨(R u127 Z3262 127),(R Z7585 u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z247,(R Z5027 u76 76),Z247,Z247⟩,⟨Z1492,Z6150,Z1492,Z1492⟩,⟨Z2358,Z6920,Z2358,Z2358⟩,⟨Z3616,Z7808,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z551 79),(R Z5382 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1785,Z6404,Z1785,Z1785⟩,⟨(R u49 Z2610 49),Z7067,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3878⟩,⟨⟨(R u79 Z753 79),(R (R Z5737 u96 96) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1937 40),(R Z6592 u116 116),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z3056 127),Z7237,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4896 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u26 Z1299 26),(R Z6026 u68 68),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2236,(R Z6834 u68 68),Z2236,Z2236⟩,⟨Z3351,Z7642,Z3351,Z3351⟩⟩,⟨⟨Z300,(R Z5079 u86 86),Z300,Z300⟩,⟨(R u26 Z1511 26),Z6190,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6967,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3663⟩,⟨⟨(R u15 Z630 15),(R Z5479 u87 87),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1818,Z6446,Z1818,Z1818⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7114,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,(R (R Z4022 u72 72) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5773 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1980 40),Z6676,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z3107,Z7283,Z3107,Z3107⟩,Z4706⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4950 u76 76) u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1370,Z6066,Z1370,Z1370⟩,⟨(R u48 Z2260 48),(R Z6870 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3437,(R Z7679 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u1 Z415 1),Z5157,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6230,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6993,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3739⟩,⟨⟨Z690,Z5619,Z690,Z690⟩,⟨(R u40 Z1836 40),Z6492,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2929 49),Z7144,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z4170⟩,⟨⟨(R Z969 u87 87),(R Z5817 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R (R u40 Z2053 40) u56 56),(R Z6721 u68 68),(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R u127 Z3162 127),Z7356,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z5003 u76 76) u96 96),Z194,Z194⟩,⟨(R u26 Z1406 26),Z6108,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2326,(R Z6898 u116 116),Z2326,Z2326⟩,⟨Z3517,Z7729,Z3517,Z3517⟩⟩,⟨⟨Z472,(R Z5350 u86 86),Z472,Z472⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6292,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),Z7033,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3799⟩,⟨⟨Z721,(R Z5688 u106 106),Z721,Z721⟩,⟨Z1899,Z6536,Z1899,Z1899⟩,⟨Z2986,Z7183,Z2986,Z2986⟩,(R (R Z4342 u87 87) u106 106)⟩,⟨⟨(R Z1075 u87 87),Z5914,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2138,(R (R Z6745 u68 68) u116 116),Z2138,Z2138⟩,⟨(R u118 Z3212 118),Z7443,(R u118 Z3212 118),(R u118 Z3212 118)⟩,(R Z4837 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4875 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1286 u90 90),(R Z5990 u68 68),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2191,(R Z6806 u68 68),Z2191,Z2191⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7604,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z267,(R Z5031 u76 76),Z267,Z267⟩,⟨Z1497,(R Z6158 u116 116),Z1497,Z1497⟩,⟨(R u48 Z2362 48),Z6933,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3620,Z7833,Z3620,Z3620⟩⟩,⟨⟨(R Z562 u76 76),(R Z5388 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1797,Z6412,Z1797,Z1797⟩,⟨(R (R Z2645 u116 116) u119 119),Z7081,(R (R Z2645 u116 116) u119 119),(R (R Z2645 u116 116) u119 119)⟩,Z3883⟩,⟨⟨(R u15 Z760 15),Z5755,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u118 Z1956 118),Z6612,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u127 Z3063 127),(R Z7245 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4570⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4912 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1303 26),Z6034,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2242,(R Z6842 u68 68),Z2242,Z2242⟩,⟨Z3357,Z7648,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z315 15),Z5118,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1515,Z6198,Z1515,Z1515⟩,⟨(R u48 Z2466 48),Z6972,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3690⟩,⟨⟨(R u79 Z647 79),(R (R Z5492 u87 87) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1823 40),Z6454,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u120 (R u118 Z2781 118) 120),Z7119,(R u120 (R u118 Z2781 118) 120),(R u120 (R u118 Z2781 118) 120)⟩,(R (R Z4058 u76 76) u86 86)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5788,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2016,(R Z6690 u116 116),Z2016,Z2016⟩,⟨(R Z3120 u128 128),(R Z7291 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4741 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4964 u76 76) u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1382,Z6080,Z1382,Z1382⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6877 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3460,Z7689,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z437 65),Z5163,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6244,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z7000,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3759⟩,⟨⟨Z703,Z5630,Z703,Z703⟩,⟨(R (R Z1865 u104 104) u116 116),Z6500,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u113 Z2946 113),Z7159,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4263 u86 86)⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),Z5827,(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2096,(R Z6730 u68 68),Z2096,Z2096⟩,⟨(R u127 Z3166 127),Z7412,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4787 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5010 u76 76) u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u84 Z1429 84),Z6121,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2342,Z6904,Z2342,Z2342⟩,⟨Z3536,Z7744,Z3536,Z3536⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5362 u86 86),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1735,Z6310,Z1735,Z1735⟩,⟨(R u49 Z2551 49),Z7042,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3843⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5711 u96 96),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1919,Z6552,Z1919,Z1919⟩,⟨(R Z3013 u90 90),(R Z7199 u116 116),(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4466⟩,⟨⟨Z1093,(R Z5942 u116 116),Z1093,Z1093⟩,⟨Z2142,(R Z6752 u68 68),Z2142,Z2142⟩,⟨Z3222,Z7464,Z3222,Z3222⟩,(R (R Z4851 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4881 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1291 26),(R Z5998 u68 68),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2212 u47 47),(R (R Z6815 u68 68) u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3318,Z7626,Z3318,Z3318⟩⟩,⟨⟨Z282,(R (R Z5037 u76 76) u106 106),Z282,Z282⟩,⟨Z1502,Z6170,Z1502,Z1502⟩,⟨Z2383,Z6942,Z2383,Z2383⟩,⟨Z3639,(R Z7841 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z579,(R (R Z5402 u86 86) u106 106),Z579,Z579⟩,⟨Z1801,Z6426,Z1801,Z1801⟩,⟨(R (R Z2672 u20 20) u56 56),(R Z7104 u116 116),(R (R Z2672 u20 20) u56 56),(R (R Z2672 u20 20) u56 56)⟩,(R (R Z3974 u72 72) u76 76)⟩,⟨⟨(R u15 Z764 15),(R Z5761 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u118 Z1960 118),Z6626,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3082,Z7253,Z3082,Z3082⟩,(R Z4621 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4920 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1307 26),Z6050,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R u48 Z2247 48),(R Z6847 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3378,Z7656,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z344 79),(R Z5139 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1519 26),Z6210,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2509 49),Z6978,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3703⟩,⟨⟨(R u79 Z658 79),(R Z5599 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1828,Z6464,Z1828,Z1828⟩,⟨(R u120 (R u118 Z2791 118) 120),Z7124,(R u120 (R u118 Z2791 118) 120),(R u120 (R u118 Z2791 118) 120)⟩,(R Z4086 u76 76)⟩,⟨⟨(R Z887 u20 20),(R Z5796 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z2029 u119 119),(R Z6706 u116 116),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u63 Z3127 63),Z7321,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4746 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4983 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1393,Z6088,Z1393,Z1393⟩,⟨Z2295,Z6888,Z2295,Z2295⟩,⟨Z3467,Z7696,Z3467,Z3467⟩⟩,⟨⟨(R u65 Z447 65),(R Z5173 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1630 u24 24),Z6256,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),Z7015,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3764⟩,⟨⟨Z711,(R Z5653 u96 96),Z711,Z711⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z6514,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2955 113),(R Z7164 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4278 u86 86)⟩,⟨⟨Z1027,(R Z5842 u106 106),Z1027,Z1027⟩,⟨Z2122,(R Z6736 u68 68),Z2122,Z2122⟩,⟨Z3189,Z7423,Z3189,Z3189⟩,(R (R Z4791 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5014 u76 76) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1469,Z6128,Z1469,Z1469⟩,⟨Z2347,Z6908,Z2347,Z2347⟩,⟨Z3578,Z7758,Z3578,Z3578⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5371 u86 86) u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1751,Z6320,Z1751,Z1751⟩,⟨(R u113 Z2575 113),Z7049,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3860⟩,⟨⟨(R u79 Z745 79),(R (R Z5718 u96 96) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,Z6566,Z1924,Z1924⟩,⟨(R (R Z3017 u90 90) u106 106),Z7223,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4494⟩,⟨⟨Z1142,(R Z5960 u68 68),Z1142,Z1142⟩,⟨Z2146,(R Z6759 u68 68),Z2146,Z2146⟩,⟨(R u63 Z3237 63),Z7485,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R Z4859 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4887 u72 72) u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1295 26),(R Z6014 u68 68),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2219,(R Z6824 u68 68),Z2219,Z2219⟩,⟨Z3323,Z7637,Z3323,Z3323⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R Z5050 u76 76),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u26 Z1506 26),Z6182,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6960,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3645,(R Z7850 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z590,(R (R Z5447 u87 87) u106 106),Z590,Z590⟩,⟨Z1813,Z6434,Z1813,Z1813⟩,⟨(R u49 Z2713 49),Z7109,(R u49 Z2713 49),(R u49 Z2713 49)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5767,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u118 Z1970 118),Z6660,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3094,(R Z7269 u116 116),Z3094,Z3094⟩,(R Z4653 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4943 u76 76) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,Z6058,Z1355,Z1355⟩,⟨(R u48 Z2253 48),(R Z6857 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3418,Z7673,Z3418,Z3418⟩⟩,⟨⟨(R u40 Z366 40),Z5149,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6218,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2516 49),Z6987,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3719⟩,⟨⟨Z680,(R Z5607 u96 96),Z680,Z680⟩,⟨Z1832,Z6480,Z1832,Z1832⟩,⟨Z2912,Z7132,Z2912,Z2912⟩,Z4142⟩,⟨⟨(R Z940 u20 20),Z5805,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6716 u68 68),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3151 127),Z7343,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4990 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u26 Z1398 26),Z6100,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2303,Z6893,Z2303,Z2303⟩,⟨Z3496,Z7723,Z3496,Z3496⟩⟩,⟨⟨Z455,(R (R Z5315 u86 86) u87 87),Z455,Z455⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6276,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2538 113),Z7027,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3774⟩,⟨⟨Z717,Z5671,Z717,Z717⟩,⟨Z1886,(R Z6522 u116 116),Z1886,Z1886⟩,⟨Z2977,(R Z7171 u116 116),Z2977,Z2977⟩,(R Z4306 u86 86)⟩,⟨⟨Z1048,Z5855,Z1048,Z1048⟩,⟨(R Z2133 u106 106),(R Z6740 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3201 u54 54),Z7434,(R Z3201 u54 54),(R Z3201 u54 54)⟩,(R (R Z4827 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5021 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1479,Z6138,Z1479,Z1479⟩,⟨(R u48 Z2351 48),(R Z6914 u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3595,(R Z7763 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5375 u86 86) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1763 u106 106),(R Z6338 u116 116),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2595 49),Z7057,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3868⟩,⟨⟨(R u79 Z749 79),(R Z5730 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1929,Z6580,Z1929,Z1929⟩,⟨(R u127 Z3045 127),Z7230,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4522 u96 96)⟩,⟨⟨(R u26 Z1236 26),(R Z5970 u68 68),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2150,(R Z6767 u68 68),Z2150,Z2150⟩,⟨(R u127 Z3255 127),Z7574,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4863 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4870 u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1282 u90 90),(R Z5984 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2155,(R Z6788 u68 68),Z2155,Z2155⟩,⟨(R (R u127 (R Z3263 u119 119) 127) u128 128),Z7587,(R (R u127 (R Z3263 u119 119) 127) u128 128),(R (R u127 (R Z3263 u119 119) 127) u128 128)⟩⟩,⟨⟨Z261,(R Z5028 u76 76),Z261,Z261⟩,⟨Z1494,Z6152,Z1494,Z1494⟩,⟨(R u48 Z2359 48),Z6921,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3617,(R Z7809 u116 116),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5383 u86 86) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1788,Z6406,Z1788,Z1788⟩,⟨(R u113 Z2634 113),Z7070,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3879⟩,⟨⟨(R u79 Z754 79),(R Z5742 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1939 40),Z6598,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z3057 127),Z7238,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4560⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4897 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1300 26),(R Z6028 u68 68),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2238,(R (R Z6836 u68 68) u116 116),Z2238,Z2238⟩,⟨Z3352,Z7644,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z5081 u86 86) u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u26 Z1512 26),Z6192,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6968 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3665⟩,⟨⟨(R u15 Z634 15),(R (R Z5481 u87 87) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u40 Z1819 40),Z6448,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z7115 u116 116),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,(R Z4030 u72 72)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5777,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1983 40),(R Z6680 u116 116),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3113,(R Z7284 u116 116),Z3113,Z3113⟩,Z4730⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4951 u76 76) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1371,Z6068,Z1371,Z1371⟩,⟨(R u48 Z2261 48),(R Z6873 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3439,Z7681,Z3439,Z3439⟩⟩,⟨⟨(R u1 Z424 1),(R Z5158 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6232,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6995,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3741⟩,⟨⟨Z691,Z5623,Z691,Z691⟩,⟨(R u40 Z1837 40),Z6494,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2932 49),(R Z7149 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4186⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R Z5818 u106 106),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2083,(R Z6726 u68 68),Z2083,Z2083⟩,⟨(R u127 Z3163 127),Z7361,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4762 u72 72)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5004 u76 76) u96 96),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1407 26),Z6112,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2327,Z6900,Z2327,Z2327⟩,⟨Z3527,(R Z7731 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z5352 u86 86) u96 96),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6298,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),(R Z7035 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3800⟩,⟨⟨Z722,(R Z5708 u96 96),Z722,Z722⟩,⟨Z1912,Z6538,Z1912,Z1912⟩,⟨Z2992,Z7191,Z2992,Z2992⟩,(R Z4346 u87 87)⟩,⟨⟨Z1081,Z5918,Z1081,Z1081⟩,⟨Z2139,(R Z6747 u68 68),Z2139,Z2139⟩,⟨Z3213,(R Z7450 u116 116),Z3213,Z3213⟩,(R Z4847 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4876 u72 72) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1287,(R Z5992 u68 68),Z1287,Z1287⟩,⟨Z2203,(R Z6807 u68 68),Z2203,Z2203⟩,⟨(R u63 Z3271 63),Z7611,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z269,(R Z5034 u76 76),Z269,Z269⟩,⟨Z1499,(R Z6160 u116 116),Z1499,Z1499⟩,⟨(R u48 Z2363 48),Z6934,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3632,Z7836,Z3632,Z3632⟩⟩,⟨⟨Z567,(R (R Z5390 u86 86) u106 106),Z567,Z567⟩,⟨Z1798,Z6414,Z1798,Z1798⟩,⟨(R Z2668 u56 56),Z7095,(R Z2668 u56 56),(R Z2668 u56 56)⟩,Z3885⟩,⟨⟨(R u15 Z761 15),Z5756,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1957,Z6616,Z1957,Z1957⟩,⟨Z3068,Z7247,Z3068,Z3068⟩,Z4586⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4913 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1304 26),Z6036,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u48 Z2243 48),(R Z6843 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3359,(R Z7649 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z318 15),(R Z5127 u96 96),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1516,Z6200,Z1516,Z1516⟩,⟨(R u48 (R u40 Z2468 40) 48),Z6973,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3697⟩,⟨⟨(R u79 Z648 79),(R (R Z5493 u87 87) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1824 40),Z6456,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u120 (R u118 Z2782 118) 120),Z7120,(R u120 (R u118 Z2782 118) 120),(R u120 (R u118 Z2782 118) 120)⟩,(R (R Z4062 u76 76) u87 87)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5789 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6692 u116 116),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R (R Z3122 u116 116) u128 128),Z7294,(R (R Z3122 u116 116) u128 128),(R (R Z3122 u116 116) u128 128)⟩,(R (R Z4742 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4980 u76 76) u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1389,Z6082,Z1389,Z1389⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6880 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3462,Z7692,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z440 65),Z5164,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1627 u24 24),Z6248,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2529 113),Z7010,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3760⟩,⟨⟨Z705,(R Z5633 u106 106),Z705,Z705⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6504,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2947 113),(R Z7160 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4266 u86 86)⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5831,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z2104,(R Z6731 u68 68),Z2104,Z2104⟩,⟨Z3175,Z7413,Z3175,Z3175⟩,(R (R (R Z4788 u72 72) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z5011 u76 76) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z6122,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2343,Z6905,Z2343,Z2343⟩,⟨Z3543,Z7754,Z3543,Z3543⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5363 u86 86) u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1736,Z6312,Z1736,Z1736⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7043,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3847⟩,⟨⟨(R u79 Z742 79),(R Z5715 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,Z6556,Z1920,Z1920⟩,⟨(R (R Z3014 u90 90) u106 106),Z7215,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R Z4470 u96 96)⟩,⟨⟨(R (R Z1098 u24 24) u54 54),(R Z5954 u68 68),(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨Z2143,(R Z6753 u68 68),Z2143,Z2143⟩,⟨(R u118 Z3223 118),Z7479,(R u118 Z3223 118),(R u118 Z3223 118)⟩,(R (R (R Z4852 u72 72) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4882 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u26 Z1292 26),(R Z6000 u68 68),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2214 u47 47),(R Z6817 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3319,Z7629,Z3319,Z3319⟩⟩,⟨⟨Z291,(R (R Z5040 u76 76) u106 106),Z291,Z291⟩,⟨Z1503,Z6172,Z1503,Z1503⟩,⟨Z2384,(R Z6943 u116 116),Z2384,Z2384⟩,⟨Z3641,(R Z7843 u116 116),Z3641,Z3641⟩⟩,⟨⟨Z580,(R Z5406 u86 86),Z580,Z580⟩,⟨Z1808,Z6428,Z1808,Z1808⟩,⟨(R (R Z2673 u20 20) u56 56),Z7106,(R (R Z2673 u20 20) u56 56),(R (R Z2673 u20 20) u56 56)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5762,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u118 Z1967 118),Z6628,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3085,(R Z7254 u116 116),Z3085,Z3085⟩,(R Z4622 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4939 u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1308 26),Z6052,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u48 Z2248 48),(R Z6851 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3380,Z7659,Z3380,Z3380⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z5141 u96 96) u106 106),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1520,Z6212,Z1520,Z1520⟩,⟨(R u49 Z2510 49),(R Z6979 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3706⟩,⟨⟨(R u79 Z659 79),(R Z5600 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1829 40),Z6472,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u120 (R u118 Z2793 118) 120),(R Z7125 u116 116),(R u120 (R u118 Z2793 118) 120),(R u120 (R u118 Z2793 118) 120)⟩,(R Z4114 u76 76)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5797 u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6708 u116 116),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z3128 63),Z7331,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4749 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4984 u76 76) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,(R Z6090 u116 116),Z1394,Z1394⟩,⟨Z2300,Z6889,Z2300,Z2300⟩,⟨Z3488,Z7708,Z3488,Z3488⟩⟩,⟨⟨(R u65 Z449 65),(R Z5176 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1631 u24 24),Z6260,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z7022,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3765⟩,⟨⟨Z714,(R (R Z5656 u96 96) u106 106),Z714,Z714⟩,⟨Z1871,Z6516,Z1871,Z1871⟩,⟨(R u113 Z2956 113),Z7166,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4286 u86 86) u106 106)⟩,⟨⟨Z1032,(R Z5845 u106 106),Z1032,Z1032⟩,⟨Z2125,(R Z6737 u68 68),Z2125,Z2125⟩,⟨Z3196,Z7424,Z3196,Z3196⟩,(R (R Z4797 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5015 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1470,Z6130,Z1470,Z1470⟩,⟨Z2348,Z6909,Z2348,Z2348⟩,⟨Z3579,Z7759,Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z5372 u86 86) u96 96),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R Z1759 u106 106),Z6328,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2576 113),(R Z7050 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3861⟩,⟨⟨(R u79 Z746 79),(R Z5719 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1925 40),Z6568,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u63 Z3024 63),(R Z7224 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4510⟩,⟨⟨(R Z1153 u24 24),(R Z5962 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2147,(R Z6760 u68 68),Z2147,Z2147⟩,⟨(R u63 Z3238 63),(R Z7487 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R Z4860 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4888 u72 72) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1296 26),(R Z6016 u68 68),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2223,(R (R Z6826 u68 68) u116 116),Z2223,Z2223⟩,⟨Z3324,Z7638,Z3324,Z3324⟩⟩,⟨⟨(R (R Z297 u72 72) u86 86),(R Z5076 u86 86),(R (R Z297 u72 72) u86 86),(R (R Z297 u72 72) u86 86)⟩,⟨(R u26 Z1507 26),Z6184,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6961,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3649⟩,⟨⟨Z618,(R (R (R Z5457 u87 87) u96 96) u106 106),Z618,Z618⟩,⟨Z1814,Z6436,Z1814,Z1814⟩,⟨(R u49 Z2717 49),Z7110,(R u49 Z2717 49),(R u49 Z2717 49)⟩,(R Z4012 u72 72)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R Z5768 u106 106),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R Z1972 u104 104),(R Z6664 u116 116),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3096,Z7271,Z3096,Z3096⟩,(R Z4654 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1356,Z6060,Z1356,Z1356⟩,⟨(R u48 Z2254 48),(R Z6858 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3420,Z7674,Z3420,Z3420⟩⟩,⟨⟨(R u40 Z368 40),(R Z5150 u106 106),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6220,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2517 49),Z6988,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3722⟩,⟨⟨Z686,(R Z5610 u106 106),Z686,Z686⟩,⟨Z1833,(R Z6482 u116 116),Z1833,Z1833⟩,⟨(R u49 Z2920 49),Z7133,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R Z4146 u96 96)⟩,⟨⟨(R Z941 u20 20),Z5806,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6718 u68 68),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3152 127),Z7345,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4758 u72 72)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4995 u76 76) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1400,Z6102,Z1400,Z1400⟩,⟨Z2313,Z6895,Z2313,Z2313⟩,⟨Z3498,(R Z7724 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z459,(R Z5340 u86 86),Z459,Z459⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6280,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2540 113),(R Z7028 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3793⟩,⟨⟨Z718,(R Z5673 u106 106),Z718,Z718⟩,⟨Z1893,(R Z6524 u116 116),Z1893,Z1893⟩,⟨(R u26 Z2978 26),Z7173,(R u26 Z2978 26),(R u26 Z2978 26)⟩,(R Z4310 u86 86)⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z5856,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R Z2134 u106 106),(R Z6742 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3203 u54 54),Z7439,(R Z3203 u54 54),(R Z3203 u54 54)⟩,(R Z4828 u72 72)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5022 u76 76) u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1480,Z6140,Z1480,Z1480⟩,⟨(R u48 Z2352 48),Z6916,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3613,Z7765,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z525 15),(R Z5377 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1765,(R Z6340 u116 116),Z1765,Z1765⟩,⟨(R u49 Z2596 49),Z7058,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3873⟩,⟨⟨(R u79 Z750 79),(R (R Z5732 u96 96) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1931,Z6584,Z1931,Z1931⟩,⟨(R u127 Z3049 127),Z7233,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4526 u96 96) u106 106)⟩,⟨⟨(R u26 Z1238 26),(R Z5972 u68 68),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2151,(R Z6768 u68 68),Z2151,Z2151⟩,⟨(R u127 Z3256 127),Z7577,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4866 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4871 u72 72),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1283 u90 90),(R Z5986 u68 68),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2156,(R (R Z6790 u68 68) u116 116),Z2156,Z2156⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7594 u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z262,(R (R Z5029 u76 76) u106 106),Z262,Z262⟩,⟨Z1495,Z6154,Z1495,Z1495⟩,⟨(R u48 Z2360 48),Z6927,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3618,Z7811,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z556 79),(R Z5384 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1789,Z6408,Z1789,Z1789⟩,⟨(R u113 Z2635 113),Z7071,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3880⟩,⟨⟨(R u79 Z755 79),Z5753,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1942,Z6600,Z1942,Z1942⟩,⟨(R u127 Z3061 127),Z7243,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4903 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1301 26),Z6030,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2240,(R Z6838 u68 68),Z2240,Z2240⟩,⟨Z3353,Z7646,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z308 15),(R Z5083 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1513 26),Z6194,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6970,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3666⟩,⟨⟨(R u79 Z645 79),(R (R Z5488 u87 87) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1821,Z6450,Z1821,Z1821⟩,⟨(R u113 Z2744 113),Z7117,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5778,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1984 40),Z6686,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7286,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4738 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4953 u76 76) u87 87),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1375,Z6070,Z1375,Z1375⟩,⟨Z2276,(R Z6874 u68 68),Z2276,Z2276⟩,⟨Z3452,(R Z7682 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z426 1),Z5159,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6236,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6996,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3746⟩,⟨⟨Z694,Z5624,Z694,Z694⟩,⟨Z1838,Z6496,Z1838,Z1838⟩,⟨(R u113 Z2940 113),Z7151,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4254 u86 86) u87 87)⟩,⟨⟨(R u84 Z998 84),(R Z5821 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2084,(R Z6727 u68 68),Z2084,Z2084⟩,⟨(R u127 Z3164 127),Z7387,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4763 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5005 u76 76) u96 96) u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u26 Z1410 26),Z6118,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2329,Z6901,Z2329,Z2329⟩,⟨Z3528,(R Z7738 u116 116),Z3528,Z3528⟩⟩,⟨⟨(R u26 Z478 26),(R Z5354 u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1712,Z6306,Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z7040,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3823⟩,⟨⟨Z723,(R Z5709 u96 96),Z723,Z723⟩,⟨Z1913,Z6540,Z1913,Z1913⟩,⟨Z3002,Z7197,Z3002,Z3002⟩,Z4423⟩,⟨⟨Z1082,Z5922,Z1082,Z1082⟩,⟨Z2140,(R Z6749 u68 68),Z2140,Z2140⟩,⟨(R u118 Z3220 118),Z7452,(R u118 Z3220 118),(R u118 Z3220 118)⟩,(R (R Z4849 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4877 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1289 26),(R Z5994 u68 68),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2204,(R Z6808 u68 68),Z2204,Z2204⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7622,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z270,(R Z5035 u76 76),Z270,Z270⟩,⟨Z1500,Z6166,Z1500,Z1500⟩,⟨(R u48 Z2364 48),Z6935,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3633,(R Z7837 u116 116),Z3633,Z3633⟩⟩,⟨⟨Z569,(R (R Z5398 u86 86) u106 106),Z569,Z569⟩,⟨Z1799,Z6416,Z1799,Z1799⟩,⟨(R (R Z2670 u20 20) u56 56),Z7096,(R (R Z2670 u20 20) u56 56),(R (R Z2670 u20 20) u56 56)⟩,Z3886⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5759,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u118 Z1958 118),(R Z6618 u116 116),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z3071,Z7249,Z3071,Z3071⟩,Z4590⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4914 u76 76) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u26 Z1305 26),Z6040,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2245,(R Z6844 u68 68),Z2245,Z2245⟩,⟨Z3372,Z7651,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z320 15),Z5137,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1517 26),Z6202,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6974,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,Z3699⟩,⟨⟨(R u79 Z656 79),Z5596,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1825 40),Z6458,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u118 Z2787 118),Z7122,(R u118 Z2787 118),(R u118 Z2787 118)⟩,(R Z4070 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5790,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z2027 u104 104) u119 119),Z6698,(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7295,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R (R Z4744 u72 72) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4981 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1390,Z6084,Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6882 u68 68) u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3463,Z7693,Z3463,Z3463⟩⟩,⟨⟨(R u65 Z441 65),Z5167,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1628 u24 24),Z6250,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2530 113),Z7011,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3762⟩,⟨⟨Z708,(R Z5636 u106 106),Z708,Z708⟩,⟨(R (R Z1868 u68 68) u116 116),Z6510,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2952 113),Z7162,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4267 u86 86)⟩,⟨⟨Z1025,(R Z5838 u106 106),Z1025,Z1025⟩,⟨Z2107,(R Z6733 u68 68),Z2107,Z2107⟩,⟨Z3177,Z7419,Z3177,Z3177⟩,(R (R Z4789 u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5012 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1452,Z6124,Z1452,Z1452⟩,⟨Z2344,Z6906,Z2344,Z2344⟩,⟨Z3572,Z7755,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z5364 u86 86) u96 96),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1737,Z6314,Z1737,Z1737⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7045,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3848⟩,⟨⟨(R u79 Z743 79),(R Z5716 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,(R Z6558 u116 116),Z1922,Z1922⟩,⟨(R (R Z3015 u90 90) u106 106),Z7216,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4478⟩,⟨⟨(R (R Z1100 u24 24) u54 54),(R Z5956 u68 68),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2144,(R Z6754 u68 68),Z2144,Z2144⟩,⟨(R Z3226 u128 128),(R Z7480 u116 116),(R Z3226 u128 128),(R Z3226 u128 128)⟩,(R (R Z4857 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4883 u72 72) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z1293 26),(R Z6008 u68 68),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2217,(R Z6818 u68 68),Z2217,Z2217⟩,⟨Z3320,(R Z7631 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R (R Z5041 u76 76) u106 106),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1504,Z6174,Z1504,Z1504⟩,⟨Z2394,Z6945,Z2394,Z2394⟩,⟨Z3642,Z7845,Z3642,Z3642⟩⟩,⟨⟨Z585,(R Z5411 u86 86),Z585,Z585⟩,⟨Z1810,Z6430,Z1810,Z1810⟩,⟨Z2700,Z7107,Z2700,Z2700⟩,(R (R Z3986 u72 72) u86 86)⟩,⟨⟨(R u15 Z766 15),Z5763,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1968,Z6656,Z1968,Z1968⟩,⟨Z3086,Z7256,Z3086,Z3086⟩,Z4646⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z6054,Z1341,Z1341⟩,⟨(R u48 Z2249 48),(R (R Z6853 u68 68) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3413,Z7662,Z3413,Z3413⟩⟩,⟨⟨Z354,(R Z5147 u96 96),Z354,Z354⟩,⟨Z1536,Z6214,Z1536,Z1536⟩,⟨(R u49 Z2514 49),Z6981,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3716⟩,⟨⟨(R u79 Z660 79),(R (R Z5601 u96 96) u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1830 40),Z6474,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u118 (R Z2804 u86 86) 118),Z7127,(R u118 (R Z2804 u86 86) 118),(R u118 (R Z2804 u86 86) 118)⟩,(R Z4118 u76 76)⟩,⟨⟨Z917,(R Z5800 u106 106),Z917,Z917⟩,⟨(R u40 Z2034 40),(R Z6713 u68 68),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u63 Z3138 63),Z7332,(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4985 u76 76),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u26 Z1395 26),(R Z6092 u116 116),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2301,Z6890,Z2301,Z2301⟩,⟨Z3489,Z7718,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z450 65),(R Z5177 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6264,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2536 113),Z7023,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3769⟩,⟨⟨Z715,(R Z5662 u96 96),Z715,Z715⟩,⟨Z1873,Z6518,Z1873,Z1873⟩,⟨(R u113 Z2958 113),(R Z7167 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4290 u86 86)⟩,⟨⟨Z1038,(R Z5846 u106 106),Z1038,Z1038⟩,⟨(R Z2130 u106 106),(R Z6738 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3199 u54 54),Z7429,(R Z3199 u54 54),(R Z3199 u54 54)⟩,(R (R (R Z4806 u72 72) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5019 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1471,Z6132,Z1471,Z1471⟩,⟨(R u48 Z2349 48),Z6912,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3589,(R Z7760 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z518 15),(R Z5373 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1761,Z6334,Z1761,Z1761⟩,⟨(R u113 Z2577 113),Z7052,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3864⟩,⟨⟨(R u79 Z747 79),(R Z5723 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1926 40),Z6572,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u63 Z3025 63),Z7226,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4514 u96 96)⟩,⟨⟨(R Z1154 u24 24),(R Z5964 u68 68),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2148,(R (R Z6761 u68 68) u116 116),Z2148,Z2148⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7567,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩,(R (R Z4861 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4892 u72 72),Z35,Z35⟩,⟨(R u26 Z1297 26),(R (R Z6018 u68 68) u116 116),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2224,(R Z6828 u68 68),Z2224,Z2224⟩,⟨Z3325,Z7639,Z3325,Z3325⟩⟩,⟨⟨(R Z298 u86 86),(R (R Z5077 u86 86) u96 96),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1508,Z6186,Z1508,Z1508⟩,⟨(R Z2398 u112 112),Z6965,(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3651⟩,⟨⟨(R u15 Z621 15),(R (R Z5466 u87 87) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,(R Z6438 u116 116),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z7112,(R u49 Z2719 49),(R u49 Z2719 49)⟩,(R Z4014 u72 72)⟩,⟨⟨Z811,(R Z5769 u106 106),Z811,Z811⟩,⟨Z1977,Z6670,Z1977,Z1977⟩,⟨Z3100,Z7279,Z3100,Z3100⟩,(R Z4665 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4946 u76 76) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1364,Z6062,Z1364,Z1364⟩,⟨(R u48 Z2255 48),(R Z6862 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3432,Z7677,Z3432,Z3432⟩⟩,⟨⟨Z406,Z5152,Z406,Z406⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z6222 u116 116),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2518 49),(R Z6989 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3724⟩,⟨⟨Z688,Z5615,Z688,Z688⟩,⟨Z1834,(R Z6484 u116 116),Z1834,Z1834⟩,⟨(R u49 Z2921 49),(R Z7134 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4154⟩,⟨⟨(R u84 Z952 84),Z5809,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z6719 u68 68),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3153 127),Z7348,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4759 u72 72)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5001 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1401,Z6104,Z1401,Z1401⟩,⟨(R Z2318 u47 47),Z6896,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3500,Z7726,Z3500,Z3500⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z5341 u86 86) u96 96),(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6284 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2541,Z7030,Z2541,Z2541⟩,Z3794⟩,⟨⟨Z719,Z5674,Z719,Z719⟩,⟨Z1894,Z6530,Z1894,Z1894⟩,⟨(R u26 Z2981 26),Z7177,(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R Z4318 u87 87)⟩,⟨⟨(R (R Z1071 u86 86) u87 87),Z5882,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨Z2135,(R Z6743 u68 68),Z2135,Z2135⟩,⟨(R u118 Z3208 118),Z7440,(R u118 Z3208 118),(R u118 Z3208 118)⟩,(R (R Z4831 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5023 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1482,Z6146,Z1482,Z1482⟩,⟨Z2354,Z6917,Z2354,Z2354⟩,⟨Z3614,(R Z7767 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z531 15),(R Z5380 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1782,Z6346,Z1782,Z1782⟩,⟨(R u49 Z2597 49),Z7060,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3874⟩,⟨⟨(R u79 Z751 79),(R (R Z5733 u96 96) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1933,Z6588,Z1933,Z1933⟩,⟨(R u127 Z3050 127),Z7234,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4534 u96 96)⟩,⟨⟨(R u26 Z1241 26),(R Z5978 u68 68),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2152,(R Z6780 u68 68),Z2152,Z2152⟩,⟨(R u127 Z3258 127),Z7578,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4867 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24365 ok24365)
